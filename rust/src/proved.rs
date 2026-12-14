//! The parts of the crate whose source is proved: `proofs/rust` translates this file to Lean and shows that it gives
//! what the model in `proofs/` gives, and never overflows or panics.
//!
//! It stays within what the translator (Aeneas) reads: plain numbers, lists and loops, and no `?` on an `Option`.
#![allow(clippy::arithmetic_side_effects, clippy::as_conversions, clippy::indexing_slicing)] // proved not to overflow, lose anything or go past an end
#![allow(clippy::question_mark, clippy::manual_unwrap_or_default, clippy::manual_ok_err)] // these have no translation

/// The function the Feistel cipher mixes one half into the other with. The proofs hold for any.
pub(crate) trait RoundFunction {
    fn value(&self, round: usize, half: u32) -> u32;
}

/// The Feistel cipher on a number of two halves, each `half_bits` wide (1 to 32). The number must fit.
pub(crate) fn feistel_encrypt<F: RoundFunction>(f: &F, rounds: usize, half_bits: u32, number: u64) -> u64 {
    let mask = (1_u64 << half_bits) - 1;
    let mut left = number >> half_bits;
    let mut right = number & mask;
    let mut round = 0;
    while round < rounds {
        let mixed = left ^ (f.value(round, right as u32) as u64 & mask);
        left = right;
        right = mixed;
        round += 1;
    }
    (left << half_bits) | right
}

/// The number that `feistel_encrypt` made this one from.
pub(crate) fn feistel_decrypt<F: RoundFunction>(f: &F, rounds: usize, half_bits: u32, number: u64) -> u64 {
    let mask = (1_u64 << half_bits) - 1;
    let mut left = number >> half_bits;
    let mut right = number & mask;
    let mut round = rounds;
    while round > 0 {
        round -= 1;
        let unmixed = right ^ (f.value(round, left as u32) as u64 & mask);
        right = left;
        left = unmixed;
    }
    (left << half_bits) | right
}

/// One pass of a cipher, for `walk`.
pub(crate) trait Step {
    type Error;
    fn step(&self, number: u128) -> Result<u128, Self::Error>;
}

/// Cycle walking (Black and Rogaway): a result above `max` is put through the cipher again until one fits. The cipher
/// is one-to-one, so from a number that fits this always comes back to one that does.
pub(crate) fn walk<S: Step>(cipher: &S, max: u128, number: u128) -> Result<u128, S::Error> {
    let mut number = cipher.step(number)?;
    while number > max {
        number = cipher.step(number)?;
    }
    Ok(number)
}

/// The irreducible polynomial of GF(2^k) used by the check character, for an alphabet of 2^k characters, k from 2 to 8.
fn polynomial(base: u32) -> Option<u32> {
    match base {
        4 => Some(0b111),
        8 => Some(0b1011),
        16 => Some(0b1_0011),
        32 => Some(0b10_0101),
        64 => Some(0b100_0011),
        128 => Some(0b1000_0011),
        256 => Some(0b1_0001_1011),
        _ => None,
    }
}

/// Doubling in GF(2^k), whose size is `base`.
fn double(base: u32, polynomial: u32, x: u32) -> u32 {
    let doubled = x << 1;
    if doubled >= base { doubled ^ polynomial } else { doubled }
}

/// Damm's algorithm over GF(2^k) with `x * y = 2x + y`, on the first `length` digits: any one changed digit, or a swap
/// of two neighbouring digits, changes the result.
fn damm(base: u32, polynomial: u32, digits: &[u32], length: usize) -> u32 {
    let mut sum = 0;
    let mut at = 0;
    while at < length {
        sum = double(base, polynomial, sum) ^ digits[at];
        at += 1;
    }
    sum
}

/// Writes a number over the first `length` digits, the most significant first.
fn write_digits(base: u32, number: u128, digits: &mut [u32], length: usize) {
    let mut rest = number;
    let mut at = length;
    while at > 0 {
        at -= 1;
        digits[at] = (rest % base as u128) as u32;
        rest /= base as u128;
    }
}

/// The number the first `length` digits stand for; none when it is above `max`.
fn read_digits(base: u32, max: u128, digits: &[u32], length: usize) -> Option<u128> {
    let mut number: u128 = 0;
    let mut at = 0;
    while at < length {
        let Some(shifted) = number.checked_mul(base as u128) else { return None };
        let Some(sum) = shifted.checked_add(digits[at] as u128) else { return None };
        number = sum;
        at += 1;
    }
    if number <= max { Some(number) } else { None }
}

/// The digit each character stands for, however it was typed: a table under what a character folds to, so that `a` and
/// `A` can be one entry. The proofs take it to keep what it is given.
pub(crate) trait Values {
    fn value(&self, c: char) -> Option<u32>;
    fn set(&mut self, c: char, value: u32);
}

/// How codes are written and read. Made by `build`.
pub(crate) struct Format<V> {
    /// The alphabet, lowest value first, and its size.
    pub(crate) chars: Vec<char>,
    pub(crate) base: u32,
    /// The largest number.
    pub(crate) max: u128,
    /// How many characters carry the number.
    pub(crate) length: usize,
    pub(crate) values: V,
    pub(crate) groups: Vec<usize>,
    pub(crate) separator: Vec<char>,
    /// Characters dropped on reading.
    pub(crate) ignore: Vec<char>,
    /// The check character's polynomial, when codes end in one.
    pub(crate) check: Option<u32>,
}

/// What a format is made from.
pub(crate) struct Options {
    pub(crate) chars: Vec<char>,
    /// One of these two.
    pub(crate) bits: Option<u32>,
    pub(crate) length: Option<usize>,
    /// Characters read as another one: the alias, then its target.
    pub(crate) aliases: Vec<(char, char)>,
    pub(crate) groups: Option<Vec<usize>>,
    pub(crate) separator: Vec<char>,
    pub(crate) ignore: Vec<char>,
    pub(crate) check: bool,
}

/// Why `build` has no format.
pub(crate) enum Refused {
    Alphabet,
    Width,
    TooWide,
    Group,
    Check,
    AmbiguousCase(char),
    AliasTarget(char),
    AliasShadows(char),
}

/// Whether the character in this place is also in an earlier one.
fn repeats(chars: &[char], place: usize) -> bool {
    let mut at = 0;
    while at < place {
        if chars[at] == chars[place] {
            return true;
        }
        at += 1;
    }
    false
}

fn distinct(chars: &[char]) -> bool {
    let mut at = 0;
    while at < chars.len() {
        if repeats(chars, at) {
            return false;
        }
        at += 1;
    }
    true
}

/// The fewest digits that can write every number up to `max`.
fn least_length(base: u32, max: u128) -> usize {
    let mut length = 1;
    let mut rest = max / base as u128;
    while rest > 0 {
        rest /= base as u128;
        length += 1;
    }
    length
}

/// The largest number this many digits can write; none when it is past a `u128`.
fn largest(base: u32, length: usize) -> Option<u128> {
    let mut max: u128 = 0;
    let mut at = 0;
    while at < length {
        let Some(shifted) = max.checked_mul(base as u128) else { return None };
        let Some(next) = shifted.checked_add((base - 1) as u128) else { return None };
        max = next;
        at += 1;
    }
    Some(max)
}

/// The largest number and the length, from either the width in bits or the length.
fn size(base: u32, bits: Option<u32>, length: Option<usize>) -> Result<(u128, usize), Refused> {
    match (bits, length) {
        (Some(bits), None) => {
            if bits == 0 {
                return Err(Refused::Width);
            }
            if bits > 128 {
                return Err(Refused::TooWide);
            }
            let max = u128::MAX >> (128 - bits);
            Ok((max, least_length(base, max)))
        }
        (None, Some(length)) => {
            if length == 0 {
                return Err(Refused::Width);
            }
            match largest(base, length) {
                Some(max) => Ok((max, length)),
                None => Err(Refused::TooWide),
            }
        }
        _ => Err(Refused::Width),
    }
}

/// Gives each character its place in the alphabet as its value. Refused when two fold to the same thing.
fn set_values<V: Values>(values: &mut V, chars: &[char]) -> Result<(), Refused> {
    let mut at = 0;
    while at < chars.len() {
        if values.value(chars[at]).is_some() {
            return Err(Refused::AmbiguousCase(chars[at]));
        }
        values.set(chars[at], at as u32);
        at += 1;
    }
    Ok(())
}

/// Adds the aliases. Refused when one would change how a character already in use reads.
fn set_aliases<V: Values>(values: &mut V, aliases: &[(char, char)]) -> Result<(), Refused> {
    let mut at = 0;
    while at < aliases.len() {
        let (alias, target) = aliases[at];
        let Some(value) = values.value(target) else { return Err(Refused::AliasTarget(target)) };
        match values.value(alias) {
            Some(already) => {
                if already != value {
                    return Err(Refused::AliasShadows(alias));
                }
            }
            None => values.set(alias, value),
        }
        at += 1;
    }
    Ok(())
}

/// Adds the characters that the alphabet doesn't use.
fn push_unused(out: &mut Vec<char>, alphabet: &[char], chars: &[char]) {
    let mut at = 0;
    while at < chars.len() {
        if !contains(alphabet, chars[at]) {
            out.push(chars[at]);
        }
        at += 1;
    }
}

fn has_zero(sizes: &[usize]) -> bool {
    let mut at = 0;
    while at < sizes.len() {
        if sizes[at] == 0 {
            return true;
        }
        at += 1;
    }
    false
}

/// The alphabet's size, when it can be one.
fn alphabet_size(chars: &[char]) -> Result<u32, Refused> {
    if chars.len() < 2 || chars.len() as u64 > u32::MAX as u64 || !distinct(chars) {
        return Err(Refused::Alphabet);
    }
    Ok(chars.len() as u32)
}

fn group_sizes(groups: Option<Vec<usize>>) -> Result<Vec<usize>, Refused> {
    match groups {
        Some(sizes) => {
            if sizes.is_empty() || has_zero(&sizes) {
                return Err(Refused::Group);
            }
            Ok(sizes)
        }
        None => Ok(Vec::new()),
    }
}

fn check_polynomial(base: u32, check: bool) -> Result<Option<u32>, Refused> {
    if !check {
        return Ok(None);
    }
    match polynomial(base) {
        Some(polynomial) => Ok(Some(polynomial)),
        None => Err(Refused::Check),
    }
}

/// The format with these options. `values` is a table with nothing in it.
pub(crate) fn build<V: Values>(options: Options, values: V) -> Result<Format<V>, Refused> {
    let Options { chars, bits, length, aliases, groups, separator, ignore, check } = options;
    let base = alphabet_size(&chars)?;
    let (max, length) = size(base, bits, length)?;
    let groups = group_sizes(groups)?;
    let check = check_polynomial(base, check)?;
    let mut values = values;
    set_values(&mut values, &chars)?;
    set_aliases(&mut values, &aliases)?;
    let mut dropped = Vec::new();
    push_unused(&mut dropped, &chars, &ignore);
    push_unused(&mut dropped, &chars, &separator);
    Ok(Format { chars, base, max, length, values, groups, separator, ignore: dropped, check })
}

/// Why `read_code` has no number.
pub(crate) enum Misread {
    /// This many characters count.
    Length(usize),
    Character(char),
    Check,
    TooLarge,
}

fn push_all(out: &mut Vec<char>, chars: &[char]) {
    let mut at = 0;
    while at < chars.len() {
        out.push(chars[at]);
        at += 1;
    }
}

/// The characters for some digits, with the separator after each group. The last group size repeats.
fn write_groups(chars: &[char], groups: &[usize], separator: &[char], digits: &[u32]) -> Vec<char> {
    let mut out = Vec::new();
    let mut group = 0;
    let mut filled = 0;
    let mut at = 0;
    while at < digits.len() {
        if group < groups.len() && filled == groups[group] {
            push_all(&mut out, separator);
            if group + 1 < groups.len() {
                group += 1;
            }
            filled = 0;
        }
        out.push(chars[digits[at] as usize]);
        filled += 1;
        at += 1;
    }
    out
}

/// The code for a number; none when it is above `max`.
pub(crate) fn write_code<V>(format: &Format<V>, number: u128) -> Option<Vec<char>> {
    if number > format.max {
        return None;
    }
    let check = format.check;
    let mut digits = vec![0_u32; format.length];
    write_digits(format.base, number, &mut digits, format.length);
    if let Some(polynomial) = check {
        // The digit that brings the running value to zero.
        let sum = damm(format.base, polynomial, &digits, format.length);
        digits.push(double(format.base, polynomial, sum));
    }
    Some(write_groups(&format.chars, &format.groups, &format.separator, &digits))
}

fn contains(chars: &[char], c: char) -> bool {
    let mut at = 0;
    while at < chars.len() {
        if chars[at] == c {
            return true;
        }
        at += 1;
    }
    false
}

/// The characters of a typed code that count.
fn keep(ignore: &[char], code: &[char]) -> Vec<char> {
    let mut kept = Vec::new();
    let mut at = 0;
    while at < code.len() {
        if !contains(ignore, code[at]) {
            kept.push(code[at]);
        }
        at += 1;
    }
    kept
}

/// The digits some characters stand for, or the first character that isn't one.
fn read_values<V: Values>(values: &V, chars: &[char]) -> Result<Vec<u32>, char> {
    let mut digits = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        match values.value(chars[at]) {
            Some(digit) => digits.push(digit),
            None => return Err(chars[at]),
        }
        at += 1;
    }
    Ok(digits)
}

/// The number a typed code carries.
pub(crate) fn read_code<V: Values>(format: &Format<V>, code: &[char]) -> Result<u128, Misread> {
    let kept = keep(&format.ignore, code);
    let check = format.check;
    let expected = match check {
        Some(_) => format.length + 1,
        None => format.length,
    };
    if kept.len() != expected {
        return Err(Misread::Length(kept.len()));
    }
    let digits = match read_values(&format.values, &kept) {
        Ok(digits) => digits,
        Err(c) => return Err(Misread::Character(c)),
    };
    if let Some(polynomial) = check {
        if damm(format.base, polynomial, &digits, expected) != 0 {
            return Err(Misread::Check);
        }
    }
    match read_digits(format.base, format.max, &digits, format.length) {
        Some(number) => Ok(number),
        None => Err(Misread::TooLarge),
    }
}

/// The Feistel cipher as one pass for `walk`, either way. Numbers must fit its width.
pub(crate) struct FeistelPass<'a, F> {
    pub(crate) f: &'a F,
    pub(crate) rounds: usize,
    pub(crate) half_bits: u32,
    pub(crate) back: bool,
}

/// The error of a pass that has none.
pub(crate) enum Never {}

impl<F: RoundFunction> Step for FeistelPass<'_, F> {
    type Error = Never;

    fn step(&self, number: u128) -> Result<u128, Never> {
        let number = number as u64;
        let result =
            if self.back { feistel_decrypt(self.f, self.rounds, self.half_bits, number) } else { feistel_encrypt(self.f, self.rounds, self.half_bits, number) };
        Ok(result as u128)
    }
}

/// The number this one becomes, by `walk`; none when it is above `max`.
pub(crate) fn convert<S: Step>(cipher: &S, max: u128, number: u128) -> Result<Option<u128>, S::Error> {
    if number > max {
        return Ok(None);
    }
    Ok(Some(walk(cipher, max, number)?))
}

/// How typed text is taken. The proofs hold whatever the answers are, as long as a character is the same as itself.
pub(crate) trait Letters {
    /// Whether this is dropped from both ends.
    fn is_space(&self, c: char) -> bool;
    /// Whether a typed character will do for one of a prefix: in either case, say.
    fn same(&self, typed: char, written: char) -> bool;
}

/// How codes look around their format: the text in front, and its letters and digits alone, which are enough in front of
/// a typed code.
pub(crate) struct Prefix<L> {
    pub(crate) letters: L,
    pub(crate) text: Vec<char>,
    pub(crate) core: Vec<char>,
}

/// The characters from `from` up to `to`.
fn part(text: &[char], from: usize, to: usize) -> Vec<char> {
    let mut out = Vec::new();
    let mut at = from;
    while at < to {
        out.push(text[at]);
        at += 1;
    }
    out
}

/// The text without the white space around it.
fn strip<L: Letters>(letters: &L, text: &[char]) -> Vec<char> {
    let mut from = 0;
    while from < text.len() && letters.is_space(text[from]) {
        from += 1;
    }
    let mut to = text.len();
    while to > from && letters.is_space(text[to - 1]) {
        to -= 1;
    }
    part(text, from, to)
}

/// The text after a prefix; none when it doesn't start with it.
fn without<L: Letters>(letters: &L, text: &[char], prefix: &[char]) -> Option<Vec<char>> {
    if text.len() < prefix.len() {
        return None;
    }
    let mut at = 0;
    while at < prefix.len() {
        if !letters.same(text[at], prefix[at]) {
            return None;
        }
        at += 1;
    }
    Some(part(text, prefix.len(), text.len()))
}

fn read_number<V: Values>(format: &Format<V>, code: &[char]) -> Option<u128> {
    match read_code(format, code) {
        Ok(number) => Some(number),
        Err(_) => None,
    }
}

/// The number some text carries once a prefix is off it.
fn read_without<L: Letters, V: Values>(letters: &L, format: &Format<V>, prefix: &[char], text: &[char]) -> Option<u128> {
    match without(letters, text, prefix) {
        Some(code) => read_number(format, &code),
        None => None,
    }
}

/// The number a typed code carries, with its prefix, the prefix's letters and digits alone, or no prefix. At most one
/// number can come out: codes have a fixed length.
pub(crate) fn read_typed<L: Letters, V: Values>(format: &Format<V>, prefix: &Prefix<L>, typed: &[char]) -> Option<u128> {
    let text = strip(&prefix.letters, typed);
    if let Some(number) = read_without(&prefix.letters, format, &prefix.text, &text) {
        return Some(number);
    }
    if let Some(number) = read_without(&prefix.letters, format, &prefix.core, &text) {
        return Some(number);
    }
    read_number(format, &text)
}

/// The prefix, then the code for a number; none when it is above the format's largest.
pub(crate) fn write_prefixed<L, V>(format: &Format<V>, prefix: &Prefix<L>, number: u128) -> Option<Vec<char>> {
    match write_code(format, number) {
        Some(code) => {
            let mut out = Vec::new();
            push_all(&mut out, &prefix.text);
            push_all(&mut out, &code);
            Some(out)
        }
        None => None,
    }
}

/// The code for an id; none when it is above `max`, the largest id.
pub(crate) fn write_id<S: Step, L, V>(encrypt: &S, max: u128, format: &Format<V>, prefix: &Prefix<L>, id: u128) -> Result<Option<Vec<char>>, S::Error> {
    match convert(encrypt, max, id)? {
        Some(number) => Ok(write_prefixed(format, prefix, number)),
        None => Ok(None),
    }
}

/// The id a typed code was made from, when it is one.
pub(crate) fn read_id<S: Step, L: Letters, V: Values>(decrypt: &S, max: u128, format: &Format<V>, prefix: &Prefix<L>, typed: &[char]) -> Option<u128> {
    match read_typed(format, prefix, typed) {
        Some(number) => match convert(decrypt, max, number) {
            Ok(id) => id,
            Err(_) => None,
        },
        None => None,
    }
}
