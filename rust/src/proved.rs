//! The parts of the crate whose source is proved: `proofs/rust` translates this file to Lean and shows that it gives
//! what the model in `proofs/` gives, and never overflows or panics.
//!
//! It stays within what the translator (Aeneas) reads: plain numbers, lists and loops, and no `?` on an `Option`.
#![allow(clippy::arithmetic_side_effects, clippy::as_conversions, clippy::indexing_slicing)] // proved not to overflow, lose anything or go past an end
#![allow(clippy::question_mark)] // `?` on an `Option` has no translation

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
pub(crate) fn polynomial(base: u32) -> Option<u32> {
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

/// The digit each character stands for, however it was typed.
pub(crate) trait Values {
    fn value(&self, c: char) -> Option<u32>;
}

/// What `write_code` and `read_code` need of a format.
pub(crate) struct Layout<'a, V> {
    /// The alphabet, lowest value first, and its size.
    pub(crate) chars: &'a [char],
    pub(crate) base: u32,
    /// The largest number.
    pub(crate) max: u128,
    /// How many characters carry the number.
    pub(crate) length: usize,
    pub(crate) values: &'a V,
    pub(crate) groups: &'a [usize],
    pub(crate) separator: &'a [char],
    /// Characters dropped on reading.
    pub(crate) ignore: &'a [char],
    /// The check character's polynomial, when codes end in one.
    pub(crate) check: Option<u32>,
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
pub(crate) fn write_code<V>(layout: &Layout<'_, V>, number: u128) -> Option<Vec<char>> {
    if number > layout.max {
        return None;
    }
    let check = layout.check;
    let mut digits = vec![0_u32; layout.length];
    write_digits(layout.base, number, &mut digits, layout.length);
    if let Some(polynomial) = check {
        // The digit that brings the running value to zero.
        let sum = damm(layout.base, polynomial, &digits, layout.length);
        digits.push(double(layout.base, polynomial, sum));
    }
    Some(write_groups(layout.chars, layout.groups, layout.separator, &digits))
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
pub(crate) fn read_code<V: Values>(layout: &Layout<'_, V>, code: &[char]) -> Result<u128, Misread> {
    let kept = keep(layout.ignore, code);
    let check = layout.check;
    let expected = match check {
        Some(_) => layout.length + 1,
        None => layout.length,
    };
    if kept.len() != expected {
        return Err(Misread::Length(kept.len()));
    }
    let digits = match read_values(layout.values, &kept) {
        Ok(digits) => digits,
        Err(c) => return Err(Misread::Character(c)),
    };
    if let Some(polynomial) = check {
        if damm(layout.base, polynomial, &digits, expected) != 0 {
            return Err(Misread::Check);
        }
    }
    match read_digits(layout.base, layout.max, &digits, layout.length) {
        Some(number) => Ok(number),
        None => Err(Misread::TooLarge),
    }
}
