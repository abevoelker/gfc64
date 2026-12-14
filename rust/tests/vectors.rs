//! The Ruby gem's answers (the gem in this repository), written by `tests/vectors/generate.rb`
//! into `tests/vectors/*.json`: this crate must give every one of them.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing, clippy::arithmetic_side_effects, clippy::wildcard_enum_match_arm)]

use gfc64::{Alphabet, AlphabetBuilder, CodeCipher, Codes, Error, Ff1, Gfc64, WeakKey, keys};
use serde_json::Value;

fn bytes(hex: &Value) -> Vec<u8> {
    hex.as_str().unwrap().as_bytes().chunks(2).map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()).collect()
}

fn number(text: &Value) -> u128 {
    text.as_str().unwrap().parse().unwrap()
}

fn small(value: &Value) -> u32 {
    u32::try_from(value.as_u64().unwrap()).unwrap()
}

fn size(value: &Value) -> usize {
    usize::try_from(value.as_u64().unwrap()).unwrap()
}

fn digits(list: &Value) -> Vec<u16> {
    list.as_array().unwrap().iter().map(|digit| u16::try_from(digit.as_u64().unwrap()).unwrap()).collect()
}

fn rows<'a>(file: &'a Value, section: &str) -> &'a Vec<Value> {
    file[section].as_array().unwrap()
}

/// The word `generate.rb` has for the gem's refusal that this error stands for.
fn kind(error: &Error) -> String {
    match error {
        Error::WeakKey(WeakKey::Published) => "weak_published",
        Error::WeakKey(WeakKey::NotRandom) => "weak_not_random",
        Error::KeyLength(_) => "key_length",
        Error::KeyHex => "key_hex",
        Error::Bits(_) => "bits",
        Error::Rounds => "rounds",
        Error::Radix(_) => "radix",
        Error::LengthTooShort(_) => "length",
        Error::DomainTooSmall { .. } => "domain",
        Error::Digit { .. } => "digit",
        Error::NoLength => "no_length",
        Error::OutOfRange { .. } => "range",
        Error::Alphabet => "alphabet",
        Error::Width => "width",
        Error::Group => "group",
        Error::CheckUnsupported(_) => "check_unsupported",
        Error::AliasTarget(_) => "alias_target",
        Error::AmbiguousCase(_) => "ambiguous_case",
        Error::AliasShadows(_) => "alias_shadows",
        Error::CodeLength { .. } => "code_length",
        Error::InvalidCharacter(_) => "character",
        Error::Check => "check",
        Error::NotCanonical => "not_canonical",
        other => return format!("only in the crate: {other:?}"),
    }
    .to_owned()
}

fn refusal<T: std::fmt::Debug>(result: Result<T, Error>) -> String {
    kind(&result.expect_err("the gem refuses this"))
}

// ---- the Feistel cipher ---------------------------------------------------------

/// Holds the Feistel cipher to every case in a file; how many numbers that was.
fn same_feistel(file: &Value) -> usize {
    let mut pairs = 0;
    for case in rows(file, "cases") {
        let key = bytes(&case["key"]);
        let mut builder = Gfc64::builder(&key).bits(small(&case["bits"])).insecure_test_key(case["insecure"].as_bool().unwrap());
        if !case["rounds"].is_null() {
            builder = builder.rounds(small(&case["rounds"]));
        }
        if !case["tweak"].is_null() {
            builder = builder.tweak(bytes(&case["tweak"]));
        }
        let gfc = builder.build().unwrap_or_else(|error| panic!("{error}: {case}"));
        assert_eq!(gfc.rounds(), size(&case["effective_rounds"]), "{case}");
        assert_eq!(gfc.bits(), small(&case["bits"]));
        for pair in case["pairs"].as_array().unwrap() {
            let (plain, cipher) = (u64::try_from(number(&pair[0])).unwrap(), u64::try_from(number(&pair[1])).unwrap());
            assert_eq!(gfc.encrypt(plain).unwrap(), cipher, "encrypt {plain} in {case}");
            assert_eq!(gfc.decrypt(cipher).unwrap(), plain, "decrypt {cipher} in {case}");
            pairs += 1;
        }
    }
    pairs
}

#[test]
fn the_feistel_cipher_gives_the_gems_numbers() {
    let file: Value = serde_json::from_str(include_str!("vectors/feistel.json")).unwrap();
    let pairs = same_feistel(&file);
    assert!(rows(&file, "cases").len() >= 485 && pairs >= 3880, "{pairs} pairs");

    for case in rows(&file, "errors") {
        let key = bytes(&case["key"]);
        let mut builder = Gfc64::builder(&key).bits(small(&case["bits"]));
        if let Some(rounds) = case.get("rounds") {
            builder = builder.rounds(small(rounds));
        }
        let got = match (case.get("encrypt"), case.get("decrypt")) {
            (Some(n), _) => refusal(u64::try_from(number(n)).map_err(|_| Error::OutOfRange { max: 0 }).and_then(|n| builder.build().unwrap().encrypt(n))),
            (_, Some(n)) => refusal(u64::try_from(number(n)).map_err(|_| Error::OutOfRange { max: 0 }).and_then(|n| builder.build().unwrap().decrypt(n))),
            (None, None) => refusal(builder.build()),
        };
        assert_eq!(got, case["error"].as_str().unwrap(), "{case}");
    }
    assert!(rows(&file, "errors").len() >= 33);
}

// ---- FF1 ------------------------------------------------------------------------

/// Holds FF1 on digits to every case in a file.
fn same_ff1_digits(file: &Value) {
    for case in rows(file, "digits") {
        let (key, tweak) = (bytes(&case["key"]), bytes(&case["tweak"]));
        let ff1 = Ff1::builder(&key, small(&case["radix"])).tweak(&tweak).build().unwrap();
        let (plain, cipher) = (digits(&case["plain"]), digits(&case["cipher"]));
        let (encrypted, decrypted) = match &case["call_tweak"] {
            Value::Null => (ff1.encrypt_digits(&plain), ff1.decrypt_digits(&cipher)),
            other => (ff1.encrypt_digits_with_tweak(&plain, &bytes(other)), ff1.decrypt_digits_with_tweak(&cipher, &bytes(other))),
        };
        let about = format!("radix {} length {} tweak {} / {}", case["radix"], plain.len(), case["tweak"], case["call_tweak"]);
        assert_eq!(encrypted.unwrap(), cipher, "{about}");
        assert_eq!(decrypted.unwrap(), plain, "{about}");
    }
}

#[test]
fn ff1_gives_the_gems_digits() {
    let file: Value = serde_json::from_str(include_str!("vectors/ff1.json")).unwrap();
    same_ff1_digits(&file);
    assert!(rows(&file, "digits").len() >= 1090);
}

/// Holds FF1 on whole numbers to every case in a file.
fn same_ff1_numbers(file: &Value) {
    for case in rows(file, "numbers") {
        let (key, tweak) = (bytes(&case["key"]), bytes(&case["tweak"]));
        let ff1 = Ff1::builder(&key, small(&case["radix"])).length(size(&case["length"])).tweak(&tweak).build().unwrap();
        let (plain, cipher) = (number(&case["plain"]), number(&case["cipher"]));
        let (encrypted, decrypted) = match &case["call_tweak"] {
            Value::Null => (ff1.encrypt(plain), ff1.decrypt(cipher)),
            other => (ff1.encrypt_with_tweak(plain, &bytes(other)), ff1.decrypt_with_tweak(cipher, &bytes(other))),
        };
        assert_eq!(encrypted.unwrap(), cipher, "{case}");
        assert_eq!(decrypted.unwrap(), plain, "{case}");
        // The gem's domain size, when a u128 holds it (2^128 itself doesn't).
        assert_eq!(ff1.domain_size(), case["domain_size"].as_str().unwrap().parse().ok(), "{case}");
        assert_eq!(
            ff1.max().map(|max| max.to_string()),
            Some((case["domain_size"].as_str().unwrap().parse::<num_bigint::BigUint>().unwrap() - 1_u32).to_string())
        );
    }
}

#[test]
fn ff1_gives_the_gems_whole_numbers() {
    let file: Value = serde_json::from_str(include_str!("vectors/ff1.json")).unwrap();
    same_ff1_numbers(&file);
    assert!(rows(&file, "numbers").len() >= 168);
}

#[test]
fn ff1_refuses_what_the_gem_refuses() {
    let file: Value = serde_json::from_str(include_str!("vectors/ff1.json")).unwrap();
    for case in rows(&file, "errors") {
        let key = bytes(&case["key"]);
        let mut builder = Ff1::builder(&key, small(&case["radix"]));
        if !case["length"].is_null() {
            builder = builder.length(size(&case["length"]));
        }
        let wanted = case["error"].as_str().unwrap();
        let got = if let Some(plain) = case.get("encrypt_digits") {
            // A digit the crate's type can't even hold is refused before the call.
            refusal(builder.build().unwrap().encrypt_digits(&digits(plain)))
        } else if let Some(cipher) = case.get("decrypt_digits") {
            refusal(builder.build().unwrap().decrypt_digits(&digits(cipher)))
        } else if let Some(plain) = case.get("encrypt") {
            refusal(builder.build().unwrap().encrypt(number(plain)))
        } else if let Some(cipher) = case.get("decrypt") {
            refusal(builder.build().unwrap().decrypt(number(cipher)))
        } else {
            refusal(builder.build())
        };
        assert_eq!(got, wanted, "{case}");
    }
    assert!(rows(&file, "errors").len() >= 50);
    for case in rows(&file, "allowed") {
        assert!(Ff1::new(&bytes(&case["key"]), small(&case["radix"]), size(&case["length"])).is_ok(), "{case}");
    }
}

#[test]
fn the_gem_gives_nists_samples_too() {
    // tests/nist.rs has the samples from the standard; this is the gem's own output for them, so all three agree.
    let file: Value = serde_json::from_str(include_str!("vectors/ff1.json")).unwrap();
    let text = |digits: &[u16]| digits.iter().map(|digit| char::from_digit(u32::from(*digit), 36).unwrap()).collect::<String>();
    for case in rows(&file, "nist") {
        let plain: Vec<u16> = case["plain"].as_str().unwrap().chars().map(|c| u16::try_from(c.to_digit(36).unwrap()).unwrap()).collect();
        let ff1 = Ff1::builder(&bytes(&case["key"]), small(&case["radix"])).tweak(case["tweak"].as_str().unwrap()).insecure_test_key(true).build().unwrap();
        assert_eq!(text(&ff1.encrypt_digits(&plain).unwrap()), case["cipher"].as_str().unwrap(), "{case}");
    }
    assert_eq!(rows(&file, "nist").len(), 9);
}

// ---- formats --------------------------------------------------------------------

/// The builder for a format as `generate.rb` describes it.
fn format_builder(options: &Value) -> AlphabetBuilder {
    let mut builder = match options["preset"].as_str() {
        Some("crockford32") => Alphabet::crockford32(),
        Some("base58") => Alphabet::base58(),
        Some("decimal") => Alphabet::decimal(),
        Some(other) => panic!("no preset {other}"),
        None => {
            let mut builder = Alphabet::builder(options["alphabet"].as_str().unwrap());
            if let Some(case_sensitive) = options["case_sensitive"].as_bool() {
                builder = builder.case_sensitive(case_sensitive);
            }
            for alias in options["aliases"].as_array().into_iter().flatten() {
                let one = |value: &Value| value.as_str().unwrap().chars().next().unwrap();
                builder = builder.alias(one(&alias[0]), one(&alias[1]));
            }
            if let Some(ignore) = options["ignore"].as_str() {
                builder = builder.ignore(ignore);
            }
            builder
        }
    };
    if let Some(bits) = options["bits"].as_u64() {
        builder = builder.bits(u32::try_from(bits).unwrap());
    }
    if let Some(length) = options["length"].as_u64() {
        builder = builder.length(usize::try_from(length).unwrap());
    }
    builder = match &options["group"] {
        Value::Number(one) => builder.group(usize::try_from(one.as_u64().unwrap()).unwrap()),
        Value::Array(sizes) => builder.groups(sizes.iter().map(size)),
        _ => builder,
    };
    if let Some(separator) = options["separator"].as_str() {
        builder = builder.separator(separator);
    }
    builder.check(options["check"].as_bool().unwrap_or(false))
}

/// A decode's answer the way `generate.rb` writes the gem's: the number, or `!` and the kind of refusal.
fn outcome(result: Result<u128, Error>) -> String {
    match result {
        Ok(number) => number.to_string(),
        Err(error) => format!("!{}", kind(&error)),
    }
}

/// Holds formats to every refusal in a file.
fn same_refusals(file: &Value) {
    for case in rows(file, "refused") {
        assert_eq!(refusal(format_builder(&case["options"]).build()), case["error"].as_str().unwrap(), "{case}");
    }
}

/// Holds formats to every case in a file; how many numbers were written and how many codes read.
fn same_formats(file: &Value) -> (usize, usize) {
    let (mut encodes, mut typed) = (0, 0);
    for case in rows(file, "cases") {
        let options = &case["options"];
        let format = format_builder(options).build().unwrap_or_else(|error| panic!("{error}: {options}"));
        assert_eq!(format.radix(), small(&case["radix"]), "{options}");
        assert_eq!(format.bits(), small(&case["bits"]), "{options}");
        assert_eq!(format.length(), size(&case["length"]), "{options}");
        assert_eq!(format.code_length(), size(&case["code_length"]), "{options}");
        assert_eq!(format.max(), number(&case["max"]), "{options}");
        assert_eq!(format.has_check(), case["check"].as_bool().unwrap(), "{options}");
        assert_eq!(format.alphabet(), options["alphabet"].as_str().unwrap(), "{options}");
        for pair in case["encodes"].as_array().unwrap() {
            let code = pair[1].as_str().unwrap();
            assert_eq!(format.encode(number(&pair[0])).unwrap(), code, "{options}");
            encodes += 1;
        }
        // One past the largest: refused by both, unless a u128 can't even hold it.
        if let Ok(over) = case["over"][0].as_str().unwrap().parse::<u128>() {
            assert_eq!(format!("!{}", refusal(format.encode(over))), case["over"][1].as_str().unwrap(), "{options}");
        }
        for row in case["typed"].as_array().unwrap() {
            let input = row[0].as_str().unwrap();
            let about = format!("{input:?} in {options}");
            assert_eq!(outcome(format.decode(input)), row[1].as_str().unwrap(), "decode {about}");
            assert_eq!(outcome(format.decode_strict(input)), row[2].as_str().unwrap(), "strict decode {about}");
            assert_eq!(format.normalize(input).as_deref(), row[3].as_str(), "normalize {about}");
            assert_eq!(format.is_canonical(input), row[4].as_bool().unwrap(), "canonical? {about}");
            assert_eq!(format.is_valid(input), row[5].as_bool().unwrap(), "valid? {about}");
            assert_eq!(format.is_valid_strict(input), row[6].as_bool().unwrap(), "strict valid? {about}");
            typed += 1;
        }
    }
    (encodes, typed)
}

#[test]
fn formats_write_and_read_as_the_gems_do() {
    let file: Value = serde_json::from_str(include_str!("vectors/format.json")).unwrap();
    let (encodes, typed) = same_formats(&file);
    assert!(rows(&file, "cases").len() >= 87 && encodes >= 600 && typed >= 16_000, "{encodes} encodes, {typed} typed");

    same_refusals(&file);
    assert!(rows(&file, "refused").len() >= 26);
}

#[test]
fn every_check_character_size_is_in_the_vectors() {
    let file: Value = serde_json::from_str(include_str!("vectors/format.json")).unwrap();
    let mut sizes: Vec<u64> = rows(&file, "cases").iter().filter(|case| case["check"].as_bool().unwrap()).map(|case| case["radix"].as_u64().unwrap()).collect();
    sizes.sort_unstable();
    sizes.dedup();
    assert_eq!(sizes, [4, 8, 16, 32, 64, 128, 256]);
}

// ---- keys -----------------------------------------------------------------------

#[test]
fn keys_are_refused_as_the_gem_refuses_them() {
    let file: Value = serde_json::from_str(include_str!("vectors/keys.json")).unwrap();
    for case in rows(&file, "keys") {
        let key = bytes(&case["key"]);
        let verdict = keys::check(&key).map_or_else(|error| kind(&error), |()| "ok".to_owned());
        assert_eq!(verdict, case["verdict"].as_str().unwrap(), "{case}");
        // The ciphers say the same, and take the key anyway when a test asks.
        assert_eq!(Gfc64::new(&key).map_or_else(|error| kind(&error), |_| "ok".to_owned()), case["verdict"].as_str().unwrap(), "{case}");
        assert!(Gfc64::builder(&key).insecure_test_key(true).build().is_ok());
        if matches!(key.len(), 16 | 24 | 32) {
            assert_eq!(Ff1::new(&key, 10, 6).map_or_else(|error| kind(&error), |_| "ok".to_owned()), case["verdict"].as_str().unwrap(), "{case}");
            assert!(Ff1::builder(&key, 10).insecure_test_key(true).build().is_ok());
        }
    }
    assert!(rows(&file, "keys").len() >= 36);
}

// ---- has_code and has_public_id ---------------------------------------------------

fn codes_for(case: &Value, key: &str) -> Result<Codes, Error> {
    let format = format_builder(&case["format"]).build().unwrap();
    let mut builder = Codes::builder(key, format).prefix(case["prefix"].as_str().unwrap_or_default());
    if let Some(tweak) = case["tweak"].as_str() {
        builder = builder.tweak(tweak);
    }
    builder = match case["cipher"].as_str() {
        Some("feistel") => builder.cipher(CodeCipher::Feistel { bits: case["bits"].as_u64().map(|bits| u32::try_from(bits).unwrap()) }),
        _ => builder,
    };
    builder.build()
}

/// Holds `Codes` to every case in a file; how many ids and how many typed codes that was.
fn same_codes(file: &Value) -> (usize, usize) {
    let (mut ids, mut typed) = (0, 0);
    for case in rows(file, "cases") {
        let about = format!("{} {} {:?} {}", case["kind"], case["cipher"], case["prefix"], case["format"]);
        let codes = codes_for(case, case["key"].as_str().unwrap()).unwrap_or_else(|error| panic!("{error}: {about}"));
        assert_eq!(codes.max(), number(&case["largest"]), "{about}");
        assert_eq!(refusal(codes.encode(codes.max() + 1)), case["over"].as_str().unwrap(), "{about}");
        for pair in case["ids"].as_array().unwrap() {
            let (id, code) = (number(&pair[0]), pair[1].as_str().unwrap());
            assert_eq!(codes.encode(id).unwrap(), code, "{id} in {about}");
            assert_eq!(codes.decode(code), Some(id), "{code} in {about}");
            assert_eq!(codes.decode_strict(code), Some(id), "{code} in {about}");
            ids += 1;
        }
        for row in case["typed"].as_array().unwrap() {
            let input = row[0].as_str().unwrap();
            assert_eq!(codes.normalize(input).as_deref(), row[1].as_str(), "normalize {input:?} in {about}");
            // A stored code (has_code) is put in its written form without the key; a computed one has to decrypt, to know it is one.
            if case["kind"] == "code" {
                assert_eq!(codes.written().normalize(input).as_deref(), row[1].as_str(), "normalize without the key {input:?} in {about}");
            }
            assert_eq!(codes.decode(input).map(|id| id.to_string()).as_deref(), row[2].as_str(), "decode {input:?} in {about}");
            assert_eq!(codes.decode_strict(input).map(|id| id.to_string()).as_deref(), row[3].as_str(), "strict decode {input:?} in {about}");
            typed += 1;
        }
    }
    (ids, typed)
}

#[test]
fn codes_are_the_ones_the_gems_rails_helpers_make() {
    let file: Value = serde_json::from_str(include_str!("vectors/codes.json")).unwrap();
    let (ids, typed) = same_codes(&file);
    assert!(rows(&file, "cases").len() >= 24 && ids >= 280 && typed >= 2400, "{ids} ids, {typed} typed");

    let plain = serde_json::json!({ "preset": "crockford32", "length": 8 });
    for case in rows(&file, "refused") {
        let asked = serde_json::json!({ "format": plain, "prefix": "", "tweak": "t.c", "cipher": case.get("cipher").cloned().unwrap_or_default() });
        assert_eq!(refusal(codes_for(&asked, case["key"].as_str().unwrap())), case["error"].as_str().unwrap(), "{case}");
    }
    assert!(rows(&file, "refused").len() >= 15);

    for case in rows(&file, "upper_case_keys") {
        let asked = serde_json::json!({ "format": plain, "prefix": "", "tweak": case["tweak"], "cipher": case["cipher"] });
        let key = case["key"].as_str().unwrap();
        assert_eq!(codes_for(&asked, key).unwrap().encode(7_u32).unwrap(), case["lower"].as_str().unwrap(), "{case}");
        assert_eq!(codes_for(&asked, &key.to_uppercase()).unwrap().encode(7_u32).unwrap(), case["upper"].as_str().unwrap(), "{case}");
    }
}

#[test]
fn a_fixed_key_keeps_its_codes() {
    let file: Value = serde_json::from_str(include_str!("vectors/codes.json")).unwrap();
    let case = rows(&file, "cases").iter().find(|case| case["note"] == "fixed-key").unwrap();
    assert_eq!(case["ids"][0], serde_json::json!(["1", "INV-74M0-BX3F0"]));
}

// ---- what the crate doesn't hold ---------------------------------------------------

#[test]
fn more_than_128_bits_of_values_are_refused() {
    let file: Value = serde_json::from_str(include_str!("vectors/divergences.json")).unwrap();
    for case in rows(&file, "wider_than_128_bits") {
        assert!(case["gem_max"].as_str().unwrap().parse::<u128>().is_err());
        assert_eq!(format_builder(&case["options"]).build().unwrap_err(), Error::TooWide, "{case}");
    }

    let case = &rows(&file, "ff1_whole_numbers_wider_than_128_bits")[0];
    let ff1 = Ff1::new(b"0123456789abcdef", small(&case["radix"]), size(&case["length"])).unwrap();
    assert_eq!(ff1.encrypt(1), Err(Error::TooWide));
    assert_eq!((ff1.max(), ff1.domain_size()), (None, None));
    assert_eq!(ff1.decrypt_digits(&ff1.encrypt_digits(&[7; 39]).unwrap()).unwrap(), [7; 39]);

    // The format's values fit, but FF1 works over every value its characters could write.
    let case = &rows(&file, "ff1_characters_wider_than_128_bits")[0];
    let format = format_builder(&case["format"]).build().unwrap();
    assert_eq!(format.max(), u128::MAX);
    let key = "5e8c1f3a9b0d47e2a6c4f8b17d2e95a03c6b1e7f4a9d82c5b0e3f6a1d4c7b98e";
    assert_eq!(Codes::builder(key, format).build().unwrap_err(), Error::TooWide);
}

// ---- answers written just now -----------------------------------------------------

/// The same comparisons with the files in `GFC64_VECTORS`: `compare/run` in the repository has the gem answer for
/// settings, keys and numbers picked at random, then runs this and the Lean model on them.
#[test]
#[ignore = "needs GFC64_VECTORS, a folder written by compare/random.rb"]
fn the_gem_agrees_on_random_settings() {
    let folder = std::env::var("GFC64_VECTORS").expect("GFC64_VECTORS names the folder");
    let load = |name: &str| -> Value { serde_json::from_str(&std::fs::read_to_string(format!("{folder}/{name}.json")).unwrap()).unwrap() };
    let pairs = same_feistel(&load("feistel"));
    let ff1 = load("ff1");
    same_ff1_digits(&ff1);
    same_ff1_numbers(&ff1);
    let formats = load("format");
    let (encodes, typed) = same_formats(&formats);
    same_refusals(&formats);
    let (ids, codes) = same_codes(&load("codes"));
    assert!(pairs > 0 && encodes > 0 && typed > 0 && ids > 0 && codes > 0, "nothing was compared");
    println!(
        "feistel: {pairs} numbers, ff1: {}, formats: {encodes} written and {typed} read, {} refused, codes: {ids} ids and {codes} read",
        rows(&ff1, "digits").len() + rows(&ff1, "numbers").len(),
        rows(&formats, "refused").len()
    );
}
