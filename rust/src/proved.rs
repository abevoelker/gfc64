//! The parts of the crate whose source is proved: `proofs/rust` translates this file to Lean and shows that it gives
//! what the model in `proofs/` gives, and never overflows or panics.
//!
//! It stays within what the translator (Aeneas) reads: plain numbers and loops.
#![allow(clippy::arithmetic_side_effects, clippy::as_conversions)] // proved not to overflow or lose anything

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
