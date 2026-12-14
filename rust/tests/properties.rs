//! What must hold for any key, width, alphabet and input at all.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing, clippy::arithmetic_side_effects, clippy::wildcard_enum_match_arm)]

use std::collections::HashSet;

use gfc64::{Alphabet, AlphabetBuilder, CodeCipher, CodeFormat, Codes, Error, Ff1, Gfc64};
use proptest::prelude::*;

// ---- the Feistel cipher ---------------------------------------------------------

fn feistel() -> impl Strategy<Value = Gfc64> {
    (
        proptest::collection::vec(any::<u8>(), 0..80),
        8_u32..=32,
        proptest::option::of(1_u32..=14),
        proptest::option::of(proptest::collection::vec(any::<u8>(), 0..40)),
    )
        .prop_map(|(key, half, rounds, tweak)| {
            let mut builder = Gfc64::builder(&key).bits(half * 2).insecure_test_key(true);
            if let Some(rounds) = rounds {
                builder = builder.rounds(rounds);
            }
            if let Some(tweak) = tweak {
                builder = builder.tweak(tweak);
            }
            builder.build().unwrap()
        })
}

proptest! {
    #[test]
    fn feistel_decrypts_what_it_encrypts(gfc in feistel(), seed in any::<u64>()) {
        let number = seed & gfc.max();
        let hidden = gfc.encrypt(number).unwrap();
        prop_assert!(hidden <= gfc.max());
        prop_assert_eq!(gfc.decrypt(hidden).unwrap(), number);
        prop_assert_eq!(gfc.encrypt(gfc.decrypt(number).unwrap()).unwrap(), number);
        if gfc.max() < u64::MAX {
            prop_assert_eq!(gfc.encrypt(gfc.max() + 1), Err(Error::OutOfRange { max: u128::from(gfc.max()) }));
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(12))]

    /// Every one of the 65,536 values, under any key, rounds and tweak: each goes to a different one.
    #[test]
    fn feistel_at_16_bits_is_a_permutation(key in proptest::collection::vec(any::<u8>(), 0..40), rounds in 1_u32..=12, tweak in proptest::option::of(".{0,12}")) {
        let mut builder = Gfc64::builder(&key).bits(16).rounds(rounds).insecure_test_key(true);
        if let Some(tweak) = tweak {
            builder = builder.tweak(tweak);
        }
        let gfc = builder.build().unwrap();
        let mut seen = vec![false; 65_536];
        for number in 0..=u64::from(u16::MAX) {
            let hidden = gfc.encrypt(number).unwrap();
            prop_assert!(!std::mem::replace(&mut seen[usize::try_from(hidden).unwrap()], true), "{} is given twice", hidden);
        }
        prop_assert!(seen.iter().all(|taken| *taken));
    }
}

#[test]
fn feistel_at_18_and_20_bits_is_a_permutation() {
    for bits in [18_u32, 20] {
        let gfc = Gfc64::builder(b"a key for a test of permutations").bits(bits).tweak("exhaustive").build().unwrap();
        let mut seen = vec![false; 1 << bits];
        for number in 0..1_u64 << bits {
            let hidden = usize::try_from(gfc.encrypt(number).unwrap()).unwrap();
            assert!(!std::mem::replace(&mut seen[hidden], true), "{hidden} is given twice at {bits} bits");
        }
    }
}

// ---- FF1 ------------------------------------------------------------------------

fn least_length(radix: u32) -> usize {
    (2..).find(|length| u64::from(radix).checked_pow(*length).is_none_or(|values| values >= 1_000_000)).map(|length| usize::try_from(length).unwrap()).unwrap()
}

fn aes_key() -> impl Strategy<Value = Vec<u8>> {
    prop_oneof![proptest::collection::vec(any::<u8>(), 16), proptest::collection::vec(any::<u8>(), 24), proptest::collection::vec(any::<u8>(), 32)]
}

fn radix() -> impl Strategy<Value = u32> {
    prop_oneof![2_u32..=65_536, 2_u32..=64, Just(10_u32), Just(32_u32), Just(65_536_u32)]
}

/// A cipher and a string of digits it can take.
fn ff1_and_digits() -> impl Strategy<Value = (Ff1, Vec<u16>, Vec<u8>)> {
    (aes_key(), radix(), proptest::collection::vec(any::<u8>(), 0..40), proptest::collection::vec(any::<u8>(), 0..40), 0_usize..60).prop_flat_map(
        |(key, radix, tweak, other, extra)| {
            let ff1 = Ff1::builder(&key, radix).tweak(tweak).insecure_test_key(true).build().unwrap();
            let digit = (0..radix).prop_map(|digit| u16::try_from(digit).unwrap());
            (Just(ff1), proptest::collection::vec(digit, least_length(radix) + extra), Just(other))
        },
    )
}

proptest! {
    #[test]
    fn ff1_decrypts_what_it_encrypts((ff1, digits, other) in ff1_and_digits()) {
        let hidden = ff1.encrypt_digits(&digits).unwrap();
        prop_assert_eq!(hidden.len(), digits.len());
        prop_assert!(hidden.iter().all(|digit| u32::from(*digit) < ff1.radix()));
        prop_assert_eq!(ff1.decrypt_digits(&hidden).unwrap(), digits.clone());
        prop_assert_eq!(ff1.encrypt_digits(&ff1.decrypt_digits(&digits).unwrap()).unwrap(), digits.clone());
        // Another tweak is another permutation, with its own way back.
        let elsewhere = ff1.encrypt_digits_with_tweak(&digits, &other).unwrap();
        prop_assert_eq!(ff1.decrypt_digits_with_tweak(&elsewhere, &other).unwrap(), digits);
        if other == ff1.tweak() {
            prop_assert_eq!(elsewhere, hidden);
        }
    }

    #[test]
    fn ff1_whole_numbers_come_back(key in aes_key(), radix in radix(), extra in 0_usize..12, tweak in proptest::collection::vec(any::<u8>(), 0..20), seed in any::<u128>()) {
        let length = least_length(radix) + extra;
        let ff1 = Ff1::builder(&key, radix).length(length).tweak(tweak).insecure_test_key(true).build().unwrap();
        match ff1.max() {
            Some(max) => {
                let number = if max == u128::MAX { seed } else { seed % (max + 1) };
                let hidden = ff1.encrypt(number).unwrap();
                prop_assert!(hidden <= max);
                prop_assert_eq!(ff1.decrypt(hidden).unwrap(), number);
                // The whole number is its digits.
                let digits = |mut n: u128| { let mut out = vec![0_u16; length]; for slot in out.iter_mut().rev() { *slot = u16::try_from(n % u128::from(radix)).unwrap(); n /= u128::from(radix); } out };
                prop_assert_eq!(ff1.encrypt_digits(&digits(number)).unwrap(), digits(hidden));
                if max < u128::MAX {
                    prop_assert_eq!(ff1.encrypt(max + 1), Err(Error::OutOfRange { max }));
                }
            }
            None => prop_assert_eq!(ff1.encrypt(seed), Err(Error::TooWide)),
        }
    }
}

/// The smallest domains the standard allows, each just at or over 1,000,000 values.
const SMALL_DOMAINS: [(u32, usize); 8] = [(10, 6), (100, 3), (1000, 2), (2, 20), (32, 4), (1024, 2), (101, 3), (1001, 2)];

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    /// A sample of a small domain: 4,000 values in a row from anywhere in it, each given a different value of the domain.
    #[test]
    fn ff1_on_a_small_domain_gives_each_value_once(key in aes_key(), domain in proptest::sample::select(SMALL_DOMAINS.to_vec()), tweak in ".{0,10}", start in any::<u64>()) {
        let (radix, length) = domain;
        let ff1 = Ff1::builder(&key, radix).length(length).tweak(tweak).insecure_test_key(true).build().unwrap();
        let size = ff1.domain_size().unwrap();
        let mut seen = HashSet::new();
        for offset in 0..4_000_u128 {
            let number = (u128::from(start) + offset) % size;
            let hidden = ff1.encrypt(number).unwrap();
            prop_assert!(hidden < size);
            prop_assert!(seen.insert(hidden), "{} is given twice", hidden);
        }
    }
}

/// Every one of 1,000,000 values (radix 10, length 6) and of 1,048,576 (radix 32, length 4). Slow unoptimised, so on request:
/// `cargo test -p gfc64 --release --test properties -- --ignored`.
#[test]
#[ignore = "about two million encryptions; run with --release -- --ignored"]
fn ff1_on_the_smallest_domains_is_a_permutation() {
    for (radix, length) in [(10_u32, 6_usize), (32, 4)] {
        let ff1 = Ff1::builder(b"sixteen byte key", radix).length(length).tweak("exhaustive").build().unwrap();
        let size = usize::try_from(ff1.domain_size().unwrap()).unwrap();
        let mut seen = vec![false; size];
        for number in 0..size {
            let hidden = usize::try_from(ff1.encrypt(u128::try_from(number).unwrap()).unwrap()).unwrap();
            assert!(!std::mem::replace(&mut seen[hidden], true), "{hidden} is given twice in radix {radix}");
        }
    }
}

// ---- formats --------------------------------------------------------------------

fn run_of(first: u32, count: u32) -> String {
    (first..first + count).map(|point| char::from_u32(point).unwrap()).collect()
}

/// Alphabets of every kind: the three named ones, each size that takes a check character, and sizes that don't.
fn alphabets() -> Vec<(AlphabetBuilder, String)> {
    let own = |chars: &str| (Alphabet::builder(chars), chars.to_owned());
    vec![
        (Alphabet::crockford32(), gfc64::CROCKFORD32.to_owned()),
        (Alphabet::base58(), gfc64::BASE58.to_owned()),
        (Alphabet::decimal(), gfc64::DECIMAL.to_owned()),
        own("ab"),
        own("xyz"),
        own("ACGT"),
        own("01234567"),
        (Alphabet::builder("0123456789abcdef").case_sensitive(false).alias('o', '0'), "0123456789abcdef".to_owned()),
        own("ybndrfg8ejkmcpqxot1uwisza345h769"),
        own("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+_"),
        own(&run_of(0x100, 128)),
        own(&run_of(0x4E00, 256)),
        own(&run_of(0x4E00, 1000)),
        (Alphabet::builder("αβγδεζηθ").case_sensitive(false), "αβγδεζηθ".to_owned()),
    ]
}

#[derive(Debug, Clone)]
enum Width {
    Bits(u32),
    Length(usize),
}

/// A format, the characters of its alphabet, and a number it holds.
fn format() -> impl Strategy<Value = (Alphabet, Vec<char>, u128)> {
    let width = prop_oneof![(1_u32..=128).prop_map(Width::Bits), (1_usize..=40).prop_map(Width::Length)];
    let groups = prop_oneof![Just(None), (1_usize..7).prop_map(|size| Some(vec![size])), proptest::collection::vec(1_usize..6, 1..4).prop_map(Some)];
    (proptest::sample::select(alphabets()), width, groups, proptest::sample::select(vec!["-", " ", "", "--", ".", " - "]), any::<bool>(), any::<u128>())
        .prop_filter_map("more than 128 bits", |((builder, chars), width, groups, separator, check, seed)| {
            let checkable = matches!(chars.chars().count(), 4 | 8 | 16 | 32 | 64 | 128 | 256);
            let builder = match width {
                Width::Bits(bits) => builder.bits(bits),
                Width::Length(length) => builder.length(length),
            };
            let builder = match groups {
                Some(sizes) => builder.groups(sizes),
                None => builder,
            };
            match builder.separator(separator).check(check && checkable).build() {
                Ok(format) => {
                    let number = if format.max() == u128::MAX { seed } else { seed % (format.max() + 1) };
                    Some((format, chars.chars().collect(), number))
                }
                Err(Error::TooWide) => None,
                Err(other) => panic!("{other}"),
            }
        })
}

/// Text made of a format's own characters, what it ignores, and strangers.
fn typed(chars: &[char]) -> impl Strategy<Value = String> + use<> {
    let own = proptest::sample::select(chars.to_vec());
    let other = proptest::sample::select(vec![' ', '-', '.', 'O', 'o', 'I', 'l', 'L', 'U', 'ı', 'ß', '!', '0', 'Z', 'α', 'Α']);
    proptest::collection::vec(prop_oneof![4 => own, 1 => other, 1 => any::<char>()], 0..30).prop_map(|chars| chars.into_iter().collect())
}

proptest! {
    #[test]
    fn a_code_reads_back_as_its_number((format, _, number) in format()) {
        let code = format.encode(number).unwrap();
        prop_assert_eq!(format.decode(&code).unwrap(), number);
        prop_assert_eq!(format.decode_strict(&code).unwrap(), number);
        prop_assert!(format.is_canonical(&code) && format.is_valid(&code) && format.is_valid_strict(&code));
        prop_assert_eq!(format.normalize(&code), Some(code.clone()));
        // Fixed length: every code has as many characters, however small the number.
        let separators: usize = code.matches(format.separator()).count() * format.separator().chars().count();
        if !format.separator().is_empty() {
            prop_assert_eq!(code.chars().count() - separators, format.code_length());
        }
        // Without its separators it is still the same code.
        if !format.separator().is_empty() {
            prop_assert_eq!(format.decode(&code.replace(format.separator(), "")).unwrap(), number);
        }
        if format.max() < u128::MAX {
            prop_assert_eq!(format.encode(format.max() + 1), Err(Error::OutOfRange { max: format.max() }));
        }
    }

    /// However a real code is typed (spaces and hyphens anywhere), it is still that code, and normalizes to the way it is written.
    #[test]
    fn a_code_typed_loosely_is_the_same_code((format, _, number) in format(), gaps in proptest::collection::vec((any::<prop::sample::Index>(), proptest::sample::select(vec![' ', '-'])), 0..8)) {
        let code = format.encode(number).unwrap();
        let mut typed: Vec<char> = code.chars().collect();
        for (at, gap) in gaps {
            typed.insert(at.index(typed.len() + 1), gap);
        }
        let typed: String = typed.into_iter().collect();
        prop_assert_eq!(format.decode(&typed), Ok(number));
        prop_assert_eq!(format.normalize(&typed), Some(code.clone()));
        prop_assert_eq!(format.normalize(&format.normalize(&typed).unwrap()), Some(code.clone()));
        prop_assert_eq!(format.is_canonical(&typed), typed == code);
        prop_assert_eq!(format.decode_strict(&typed).is_ok(), typed == code);
    }

    #[test]
    fn two_numbers_never_share_a_code((format, _, number) in format(), other in any::<u128>()) {
        let other = if format.max() == u128::MAX { other } else { other % (format.max() + 1) };
        prop_assert_eq!(format.encode(number).unwrap() == format.encode(other).unwrap(), number == other);
    }

    #[test]
    fn normalizing_twice_changes_nothing(((format, _, _), input) in format().prop_flat_map(|made| { let input = typed(&made.1); (Just(made), input) })) {
        match format.normalize(&input) {
            Some(canonical) => {
                prop_assert_eq!(format.normalize(&canonical), Some(canonical.clone()));
                prop_assert!(format.is_canonical(&canonical));
                // What it normalizes to is what its number is written as, and strict reading takes only that.
                let number = format.decode(&input).unwrap();
                prop_assert_eq!(format.encode(number).unwrap(), canonical.clone());
                prop_assert_eq!(format.decode_strict(&input).is_ok(), input == canonical);
            }
            None => {
                prop_assert!(format.decode(&input).is_err() && !format.is_valid(&input) && !format.is_canonical(&input));
            }
        }
    }

    /// Sampled on any alphabet and length: one wrong character anywhere, or two neighbours swapped, is caught by the check character.
    #[test]
    fn the_check_character_catches_a_typo((format, chars, number) in format().prop_filter("a check character", |made| made.0.has_check()), at in any::<prop::sample::Index>(), wrong in any::<prop::sample::Index>()) {
        // The same characters with nothing between them. (A format made from bits can have room for more than 128 bits
        // of numbers in its characters, which one made from that length can't be.)
        let plain = match Alphabet::builder(format.alphabet()).length(format.length()).check(true).build() {
            Ok(plain) => plain,
            Err(Error::TooWide) => return Ok(()),
            Err(other) => panic!("{other}"),
        };
        let code: Vec<char> = plain.encode(number).unwrap().chars().collect();
        let at = at.index(code.len());
        let replacement = chars[wrong.index(chars.len())];
        if replacement != code[at] {
            let mut typo = code.clone();
            typo[at] = replacement;
            prop_assert_eq!(plain.decode(&typo.iter().collect::<String>()), Err(Error::Check));
        }
        if at + 1 < code.len() && code[at] != code[at + 1] {
            let mut typo = code.clone();
            typo.swap(at, at + 1);
            prop_assert_eq!(plain.decode(&typo.iter().collect::<String>()), Err(Error::Check));
        }
    }
}

/// Every code of a small format, every wrong character in every place, and every swap of neighbours.
fn every_typo_is_caught(alphabet: &str, length: usize) -> usize {
    let format = Alphabet::builder(alphabet).length(length).check(true).build().unwrap();
    let chars: Vec<char> = alphabet.chars().collect();
    let mut tried = 0;
    for number in 0..=format.max() {
        let code: Vec<char> = format.encode(number).unwrap().chars().collect();
        assert_eq!(code.len(), length + 1);
        assert_eq!(format.decode(&code.iter().collect::<String>()), Ok(number));
        for at in 0..code.len() {
            for wrong in chars.iter().filter(|c| **c != code[at]) {
                let mut typo = code.clone();
                typo[at] = *wrong;
                assert_eq!(format.decode(&typo.iter().collect::<String>()), Err(Error::Check), "{typo:?} for {code:?}");
                tried += 1;
            }
            if at + 1 < code.len() && code[at] != code[at + 1] {
                let mut typo = code.clone();
                typo.swap(at, at + 1);
                assert_eq!(format.decode(&typo.iter().collect::<String>()), Err(Error::Check), "{typo:?} for {code:?}");
                tried += 1;
            }
        }
    }
    tried
}

#[test]
fn the_check_character_catches_every_typo_in_every_field() {
    // GF(4) to GF(256): every code of each format below, exhaustively.
    let fields = [
        ("ACGT", vec![1, 2, 3, 4, 5]),
        ("01234567", vec![1, 2, 3]),
        ("0123456789abcdef", vec![1, 2, 3]),
        (gfc64::CROCKFORD32, vec![1, 2]),
        ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+_", vec![1, 2]),
    ];
    let mut tried = 0;
    for (alphabet, lengths) in fields {
        for length in lengths {
            tried += every_typo_is_caught(alphabet, length);
        }
    }
    tried += every_typo_is_caught(&run_of(0x100, 128), 1);
    tried += every_typo_is_caught(&run_of(0x4E00, 256), 1);
    assert!(tried > 1_000_000, "{tried}");
}

// ---- codes ----------------------------------------------------------------------

/// A key of 64 hex characters.
fn key_hex() -> impl Strategy<Value = String> {
    "[0-9a-f]{64}"
}

/// Any prefix that doesn't start with white space: typed input is trimmed before the prefix is looked for (as the gem
/// trims it), so a code under such a prefix would not read back.
fn prefix() -> impl Strategy<Value = String> {
    prop_oneof![Just(String::new()), "[A-Za-z0-9]{1,4}-?", "[A-Z]{1,3}[-_ #.]{1,2}", ".{0,5}"]
        .prop_filter("starts with white space", |prefix| !prefix.starts_with(['\0', '\t', '\n', '\u{b}', '\u{c}', '\r', ' ']))
}

proptest! {
    #[test]
    fn an_id_comes_back_from_its_code(key in key_hex(), prefix in prefix(), tweak in proptest::option::of(".{0,20}"), length in 4_usize..=12, check in any::<bool>(), group in proptest::option::of(1_usize..6), feistel in any::<bool>(), seed in any::<u128>()) {
        let mut format = Alphabet::crockford32().length(length).check(check);
        if let Some(group) = group {
            format = format.group(group);
        }
        let mut builder = Codes::builder(&key, format.build().unwrap()).prefix(&prefix).insecure_test_key(true);
        if let Some(tweak) = &tweak {
            builder = builder.tweak(tweak);
        }
        // The Feistel cipher takes Crockford's widths that are an even number of bits: an even number of characters.
        if feistel && length % 2 == 0 {
            builder = builder.cipher(CodeCipher::Feistel { bits: None });
        }
        let codes = builder.build().unwrap();
        let id = seed % (codes.max() + 1);
        let code = codes.encode(id).unwrap();
        prop_assert!(code.starts_with(&prefix));
        prop_assert_eq!(codes.decode(&code), Some(id));
        prop_assert_eq!(codes.decode_strict(&code), Some(id));
        prop_assert_eq!(codes.normalize(&code), Some(code.clone()));
        prop_assert_eq!(codes.written().normalize(&code), Some(code.clone()));
        // Typed in lower case with spaces around it, it is the same code.
        prop_assert_eq!(codes.normalize(&format!("  {}\n", code.to_lowercase())).is_some(), codes.written().normalize(&code.to_lowercase()).is_some());
        prop_assert_eq!(codes.encode(codes.max() + 1), Err(Error::OutOfRange { max: codes.max() }));
    }

    // Formats that hold fewer values than their characters could write, where FF1's results are walked back into range.
    #[test]
    fn an_id_comes_back_when_the_format_is_not_full(key in key_hex(), bits in 24_u32..=100, preset in 0_usize..3, seed in any::<u128>()) {
        let format = [Alphabet::base58(), Alphabet::decimal(), Alphabet::crockford32()].into_iter().nth(preset).unwrap().bits(bits).build().unwrap();
        let codes = Codes::builder(&key, format).insecure_test_key(true).build().unwrap();
        let max = codes.max();
        for id in [0, max, seed % (max + 1)] {
            let code = codes.encode(id).unwrap();
            prop_assert_eq!(codes.decode(&code), Some(id));
        }
        prop_assert_eq!(codes.encode(max + 1), Err(Error::OutOfRange { max }));
    }

    #[test]
    fn normalizing_a_typed_code_twice_changes_nothing(prefix in prefix(), check in any::<bool>(), input in "[ -~]{0,4}[0-9A-Za-z -]{0,14}") {
        let written = CodeFormat::new(&prefix, Alphabet::crockford32().length(6).group(3).check(check).build().unwrap());
        if let Some(canonical) = written.normalize(&input) {
            prop_assert_eq!(written.normalize(&canonical), Some(canonical.clone()));
            prop_assert_eq!(written.read(&canonical), written.read(&input));
            prop_assert!(canonical.starts_with(&prefix));
        }
    }
}

#[test]
fn keys_never_show_in_debug_output() {
    let hex = "7d1e4b9a03c85f6e2a41d7b09c3e5f8a6b2d4c1e9f0a7b3c5d8e2f4a6b1c9d0e";
    let raw: Vec<u8> = hex.as_bytes().chunks(2).map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()).collect();
    let format = Alphabet::crockford32().length(8).build().unwrap();
    let shown = [
        format!("{:?}", Gfc64::builder(hex.as_bytes()).tweak("t")),
        format!("{:?}", Gfc64::builder(hex.as_bytes()).tweak("t").build().unwrap()),
        format!("{:?}", Ff1::builder(&raw, 32).length(8)),
        format!("{:?}", Ff1::builder(&raw, 32).length(8).build().unwrap()),
        format!("{:?}", Codes::builder(hex, format.clone())),
        format!("{:?}", Codes::builder(hex, format.clone()).build().unwrap()),
        format!("{:?}", Codes::builder(hex, format).cipher(CodeCipher::Feistel { bits: None }).build().unwrap()),
    ];
    for text in shown {
        assert!(!text.to_lowercase().contains(&hex[..8]), "{text}");
        // The key's first bytes, as a list of numbers would show them.
        assert!(!text.contains("125, 30, 75"), "{text}");
    }
}

#[test]
fn every_id_of_a_format_that_is_not_full_has_its_own_code() {
    // 2^20 ids written in 7 digits (10^7 values): nine in ten first results don't fit.
    let key = "5e8c1f3a9b0d47e2a6c4f8b17d2e95a03c6b1e7f4a9d82c5b0e3f6a1d4c7b98e";
    let codes = Codes::builder(key, Alphabet::decimal().bits(20).build().unwrap()).build().unwrap();
    let mut seen = vec![false; 1 << 20];
    for id in 0..20_000_u128 {
        let number = codes.encrypt(id).unwrap();
        assert!(number <= codes.max() && codes.decrypt(number) == Ok(id));
        assert!(!std::mem::replace(&mut seen[usize::try_from(number).unwrap()], true), "{id} shares a code");
    }
}
