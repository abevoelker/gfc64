//! The balanced Feistel cipher over whole numbers of 16 to 64 bits.

use std::fmt;

use aes::Aes128;
use aes::cipher::{BlockEncrypt, KeyInit};
use sha2::{Digest, Sha256};

use crate::error::Error;
use crate::keys;

/// The narrowest width, in bits.
pub const MIN_BITS: u32 = 16;
/// The widest width, in bits (and the default).
pub const MAX_BITS: u32 = 64;
/// Rounds at 64 bits, unless told otherwise: 3, as the gem's first version used, so its values don't change.
pub const DEFAULT_ROUNDS: u32 = 3;
/// Rounds below 64 bits, unless told otherwise: narrower blocks have smaller halves, so they get more (NIST's FF1 uses 10).
pub const DEFAULT_NARROW_ROUNDS: u32 = 10;

/// A balanced Feistel cipher over the numbers `0..2^bits`: every value maps
/// to exactly one other value of the same width, and back again with the
/// same key. The Ruby gem's `GFC64` class, with the same results.
///
/// The round function is AES-128 of the half block, cut to the half's width,
/// under a round key derived from the key (and the width and tweak) with
/// SHA-256. This construction has not been reviewed by a cryptographer; see
/// the README. Use [`Ff1`](crate::Ff1) when a standard should stand behind
/// the numbers.
///
/// ```
/// use gfc64::Gfc64;
///
/// let key = b"8d3f6e0a41c79b25d0e8a7f31c4b96527a0d3e8f9c1b24a65d7e80f3a9c2b417";
/// let customers = Gfc64::builder(key).bits(40).tweak("customers").build()?;
/// let hidden = customers.encrypt(1)?;
/// assert!(hidden < 1 << 40);
/// assert_eq!(customers.decrypt(hidden)?, 1);
/// # Ok::<(), gfc64::Error>(())
/// ```
#[derive(Clone)]
pub struct Gfc64 {
    bits: u32,
    half_bits: u32,
    half_mask: u32,
    max: u64,
    tweak: Option<Vec<u8>>,
    round_keys: Vec<Aes128>,
}

impl fmt::Debug for Gfc64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Gfc64").field("bits", &self.bits).field("rounds", &self.round_keys.len()).field("tweak", &self.tweak).finish_non_exhaustive()
    }
}

/// The options of a [`Gfc64`]; made by [`Gfc64::builder`].
#[derive(Clone)]
pub struct Gfc64Builder<'k> {
    key: &'k [u8],
    bits: u32,
    rounds: Option<u32>,
    tweak: Option<Vec<u8>>,
    insecure_test_key: bool,
}

impl fmt::Debug for Gfc64Builder<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Gfc64Builder").field("bits", &self.bits).field("rounds", &self.rounds).field("tweak", &self.tweak).finish_non_exhaustive()
    }
}

impl<'k> Gfc64Builder<'k> {
    /// The width of the numbers encrypted: an even number from 16 to 64
    /// (64 unless set). Every number from 0 to `2^bits − 1` encrypts to a
    /// different number in the same range. The width is part of the round
    /// keys, so one key at two widths gives unrelated ciphers.
    #[must_use]
    pub fn bits(mut self, bits: u32) -> Self {
        self.bits = bits;
        self
    }

    /// How many rounds, instead of the default (3 at 64 bits, 10 below).
    #[must_use]
    pub fn rounds(mut self, rounds: u32) -> Self {
        self.rounds = Some(rounds);
        self
    }

    /// A public string that selects one of many independent ciphers under
    /// the same key (say `"invoices"` and `"orders"`). It isn't a secret and
    /// isn't per record: values are only collision-free within one key and
    /// tweak. An empty tweak is still a tweak, different from none.
    #[must_use]
    pub fn tweak(mut self, tweak: impl AsRef<[u8]>) -> Self {
        self.tweak = Some(tweak.as_ref().to_vec());
        self
    }

    /// Tests only: accept a published example key or one that isn't random.
    #[must_use]
    pub fn insecure_test_key(mut self, allowed: bool) -> Self {
        self.insecure_test_key = allowed;
        self
    }

    /// The cipher, or why these options can't make one.
    pub fn build(self) -> Result<Gfc64, Error> {
        let Self { key, bits, rounds, tweak, insecure_test_key } = self;
        if !(MIN_BITS..=MAX_BITS).contains(&bits) || bits % 2 != 0 {
            return Err(Error::Bits(bits));
        }
        if !insecure_test_key {
            keys::check(key)?;
        }
        let rounds = rounds.unwrap_or(if bits == MAX_BITS { DEFAULT_ROUNDS } else { DEFAULT_NARROW_ROUNDS });
        if rounds == 0 {
            return Err(Error::Rounds);
        }
        let half_bits = bits / 2;
        let half_mask = u32::MAX.checked_shr(32_u32.saturating_sub(half_bits)).unwrap_or(u32::MAX);
        let max = u64::MAX.checked_shr(64_u32.saturating_sub(bits)).unwrap_or(u64::MAX);
        let round_keys = (0..rounds).map(|round| round_key(key, bits, tweak.as_deref(), round)).collect::<Result<_, _>>()?;
        Ok(Gfc64 { bits, half_bits, half_mask, max, tweak, round_keys })
    }
}

/// One round's AES-128 key: the first half of a SHA-256 over the key and what the round is for.
///
/// Three derivations, as in the gem:
/// - with a tweak: `key ‖ 0 ‖ "gfc64" ‖ 0 ‖ "bits=<bits>" ‖ 0 ‖ "tweak=" ‖ length ‖ tweak ‖ round`, the length and
///   the round as 4 bytes, big-endian;
/// - without one, below 64 bits: `key ‖ 0 ‖ "gfc64" ‖ 0 ‖ "bits=<bits>" ‖ 0 ‖ round`, the round big-endian;
/// - without one, at 64 bits (the gem's first version): `key ‖ round`, the round as 4 bytes **little-endian**. The
///   gem writes it in the machine's own byte order (`pack("L")`), which is little-endian everywhere it is used
///   (x86-64, ARM64); this crate always writes little-endian, on any machine.
fn round_key(key: &[u8], bits: u32, tweak: Option<&[u8]>, round: u32) -> Result<Aes128, Error> {
    let mut hash = Sha256::new();
    hash.update(key);
    match tweak {
        Some(tweak) => {
            let length = u32::try_from(tweak.len()).map_err(|_| Error::TooLong(tweak.len()))?;
            hash.update(format!("\0gfc64\0bits={bits}\0tweak="));
            hash.update(length.to_be_bytes());
            hash.update(tweak);
            hash.update(round.to_be_bytes());
        }
        None if bits == MAX_BITS => hash.update(round.to_le_bytes()),
        None => {
            hash.update(format!("\0gfc64\0bits={bits}\0"));
            hash.update(round.to_be_bytes());
        }
    }
    let digest = hash.finalize();
    let mut key = [0_u8; 16];
    for (slot, byte) in key.iter_mut().zip(digest.iter()) {
        *slot = *byte;
    }
    Ok(Aes128::new(&key.into()))
}

impl Gfc64 {
    /// A 64-bit cipher with 3 rounds and no tweak: what the gem's
    /// `GFC64.new(key)` is, and all its first version did.
    ///
    /// The key is any secret, random bytes. The gem's keys are strings of 64
    /// hex characters ([`generate_key`](crate::generate_key)) used as
    /// written, not decoded: pass such a key as `hex.as_bytes()`.
    pub fn new(key: &[u8]) -> Result<Self, Error> {
        Self::builder(key).build()
    }

    /// A cipher with options: [`bits`](Gfc64Builder::bits),
    /// [`rounds`](Gfc64Builder::rounds), [`tweak`](Gfc64Builder::tweak).
    #[must_use]
    pub fn builder(key: &[u8]) -> Gfc64Builder<'_> {
        Gfc64Builder { key, bits: MAX_BITS, rounds: None, tweak: None, insecure_test_key: false }
    }

    /// The width of the numbers, in bits.
    #[must_use]
    pub fn bits(&self) -> u32 {
        self.bits
    }

    /// How many rounds.
    #[must_use]
    pub fn rounds(&self) -> usize {
        self.round_keys.len()
    }

    /// The tweak, when there is one.
    #[must_use]
    pub fn tweak(&self) -> Option<&[u8]> {
        self.tweak.as_deref()
    }

    /// The largest number this cipher takes and gives: `2^bits − 1`.
    #[must_use]
    pub fn max(&self) -> u64 {
        self.max
    }

    fn halves(&self, number: u64) -> Result<(u32, u32), Error> {
        if number > self.max {
            return Err(Error::OutOfRange { max: u128::from(self.max) });
        }
        let left = number.checked_shr(self.half_bits).unwrap_or(0);
        let right = number & u64::from(self.half_mask);
        // Both fit: the number is no wider than two halves of at most 32 bits.
        Ok((u32::try_from(left).unwrap_or(u32::MAX), u32::try_from(right).unwrap_or(u32::MAX)))
    }

    fn whole(&self, left: u32, right: u32) -> u64 {
        u64::from(left).checked_shl(self.half_bits).unwrap_or(0) | u64::from(right)
    }

    /// The round function: AES-128 of the half (4 bytes, big-endian, padded to a block as PKCS#7 pads it), cut to the half's width.
    fn f(&self, key: &Aes128, half: u32) -> u32 {
        let mut block = [12_u8; 16];
        for (slot, byte) in block.iter_mut().zip(half.to_be_bytes()) {
            *slot = byte;
        }
        let mut block = block.into();
        key.encrypt_block(&mut block);
        let [a, b, c, d, ..] = <[u8; 16]>::from(block);
        u32::from_be_bytes([a, b, c, d]) & self.half_mask
    }

    /// The number this one becomes. An error when it is above [`max`](Self::max).
    pub fn encrypt(&self, number: u64) -> Result<u64, Error> {
        let (mut left, mut right) = self.halves(number)?;
        for key in &self.round_keys {
            (left, right) = (right, left ^ self.f(key, right));
        }
        Ok(self.whole(left, right))
    }

    /// The number that became this one. An error when it is above [`max`](Self::max).
    pub fn decrypt(&self, number: u64) -> Result<u64, Error> {
        let (mut left, mut right) = self.halves(number)?;
        for key in self.round_keys.iter().rev() {
            (left, right) = (right ^ self.f(key, left), left);
        }
        Ok(self.whole(left, right))
    }
}
