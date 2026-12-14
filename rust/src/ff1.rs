//! FF1 format-preserving encryption, NIST SP 800-38G (Algorithms 7 and 8).

use std::fmt;
use std::ops::{Add, Div, Mul, Rem, Sub};

use aes::cipher::{BlockEncrypt, KeyInit};
use aes::{Aes128, Aes192, Aes256};
use num_bigint::BigUint;

use crate::error::Error;
use crate::keys;

/// FF1's rounds.
const ROUNDS: u8 = 10;
/// SP 800-38G Rev. 1 requires `radix^minlen >= 1,000,000`.
pub const MIN_DOMAIN: u64 = 1_000_000;
/// The largest radix: digits are 16 bits.
pub const MAX_RADIX: u32 = 65_536;

/// AES under one key, whichever size the key was.
#[derive(Clone)]
enum Aes {
    Aes128(Box<Aes128>),
    Aes192(Box<Aes192>),
    Aes256(Box<Aes256>),
}

impl Aes {
    fn new(key: &[u8]) -> Result<Self, Error> {
        let wrong = |_| Error::KeyLength(key.len());
        Ok(match key.len() {
            16 => Self::Aes128(Box::new(Aes128::new_from_slice(key).map_err(wrong)?)),
            24 => Self::Aes192(Box::new(Aes192::new_from_slice(key).map_err(wrong)?)),
            32 => Self::Aes256(Box::new(Aes256::new_from_slice(key).map_err(wrong)?)),
            other => return Err(Error::KeyLength(other)),
        })
    }

    fn encrypt(&self, block: [u8; 16]) -> [u8; 16] {
        let mut block = block.into();
        match self {
            Self::Aes128(aes) => aes.encrypt_block(&mut block),
            Self::Aes192(aes) => aes.encrypt_block(&mut block),
            Self::Aes256(aes) => aes.encrypt_block(&mut block),
        }
        block.into()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    Encrypt,
    Decrypt,
}

/// FF1 format-preserving encryption (NIST SP 800-38G): encrypts a string of
/// digits in base `radix` into another string of the same length and base,
/// with AES (a 128, 192 or 256-bit key) and an optional tweak. The Ruby
/// gem's `GFC64::FF1`, with the same results, and checked against NIST's
/// published FF1 sample vectors.
///
/// Pair it with an [`Alphabet`](crate::Alphabet) of the same radix and
/// length for codes.
///
/// ```
/// use gfc64::Ff1;
///
/// let key = [0x3c, 0x91, 0x0b, 0xf2, 0x47, 0xe5, 0x6a, 0xd8, 0x15, 0xa3, 0x7e, 0xc0, 0x29, 0x84, 0x5d, 0xb6];
/// let invoices = Ff1::builder(&key, 32).length(8).tweak("invoices").build()?;
/// let hidden = invoices.encrypt(42)?;
/// assert!(hidden < 32_u128.pow(8));
/// assert_eq!(invoices.decrypt(hidden)?, 42);
/// # Ok::<(), gfc64::Error>(())
/// ```
#[derive(Clone)]
pub struct Ff1 {
    aes: Aes,
    radix: u32,
    length: Option<usize>,
    /// The largest whole number of `length` digits, when there is a length and it fits 128 bits.
    max: Option<u128>,
    tweak: Vec<u8>,
}

impl fmt::Debug for Ff1 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ff1").field("radix", &self.radix).field("length", &self.length).field("tweak", &self.tweak).finish_non_exhaustive()
    }
}

/// The options of an [`Ff1`]; made by [`Ff1::builder`].
#[derive(Clone)]
pub struct Ff1Builder<'k> {
    key: &'k [u8],
    radix: u32,
    length: Option<usize>,
    tweak: Vec<u8>,
    insecure_test_key: bool,
}

impl fmt::Debug for Ff1Builder<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ff1Builder").field("radix", &self.radix).field("length", &self.length).field("tweak", &self.tweak).finish_non_exhaustive()
    }
}

impl Ff1Builder<'_> {
    /// Digits per value, for [`encrypt`](Ff1::encrypt) and
    /// [`decrypt`](Ff1::decrypt) on whole numbers. (The digit interface
    /// takes any length the standard allows, with or without this.)
    #[must_use]
    pub fn length(mut self, length: usize) -> Self {
        self.length = Some(length);
        self
    }

    /// Public bytes that select an independent permutation (none unless set).
    #[must_use]
    pub fn tweak(mut self, tweak: impl AsRef<[u8]>) -> Self {
        self.tweak = tweak.as_ref().to_vec();
        self
    }

    /// Tests only: accept a published example key or one that isn't random.
    #[must_use]
    pub fn insecure_test_key(mut self, allowed: bool) -> Self {
        self.insecure_test_key = allowed;
        self
    }

    /// The cipher, or why these options can't make one.
    pub fn build(self) -> Result<Ff1, Error> {
        let Self { key, radix, length, tweak, insecure_test_key } = self;
        let aes = Aes::new(key)?;
        if !insecure_test_key {
            keys::check(key)?;
        }
        if !(2..=MAX_RADIX).contains(&radix) {
            return Err(Error::Radix(radix));
        }
        check_tweak(&tweak)?;
        let max = match length {
            Some(length) => {
                check_length(radix, length)?;
                u128::try_from(power(radix, length).sub(1_u32)).ok()
            }
            None => None,
        };
        Ok(Ff1 { aes, radix, length, max, tweak })
    }
}

fn check_tweak(tweak: &[u8]) -> Result<(), Error> {
    u32::try_from(tweak.len()).map(|_| ()).map_err(|_| Error::TooLong(tweak.len()))
}

/// The standard's limits on a length: at least 2 digits, at least 1,000,000 values, and (its `n` is written in 4 bytes) below 2³².
fn check_length(radix: u32, length: usize) -> Result<(), Error> {
    if length < 2 {
        return Err(Error::LengthTooShort(length));
    }
    if u32::try_from(length).is_err() {
        return Err(Error::TooLong(length));
    }
    let mut values = 1_u64;
    for _ in 0..length {
        values = values.saturating_mul(u64::from(radix));
        if values >= MIN_DOMAIN {
            return Ok(());
        }
    }
    Err(Error::DomainTooSmall { radix, length })
}

/// `radix^digits`.
fn power(radix: u32, digits: usize) -> BigUint {
    BigUint::from(radix).pow(u32::try_from(digits).unwrap_or(u32::MAX))
}

/// A number as exactly `length` bytes, big-endian (it is never wider).
fn bytes_of(number: &BigUint, length: usize) -> Vec<u8> {
    let bytes = number.to_bytes_be();
    let mut out = vec![0_u8; length.saturating_sub(bytes.len())];
    out.extend_from_slice(&bytes);
    out
}

fn xor(mut a: [u8; 16], b: &[u8]) -> [u8; 16] {
    for (byte, other) in a.iter_mut().zip(b) {
        *byte ^= other;
    }
    a
}

impl Ff1 {
    /// A cipher over `length` digits in base `radix`, with no tweak: the
    /// short way to write `Ff1::builder(key, radix).length(length).build()`.
    ///
    /// The key is the AES key as raw bytes (16, 24 or 32 bytes), secret and
    /// random: [`Ff1::generate_key`] makes one.
    pub fn new(key: &[u8], radix: u32, length: usize) -> Result<Self, Error> {
        Self::builder(key, radix).length(length).build()
    }

    /// A cipher with options: [`length`](Ff1Builder::length) and
    /// [`tweak`](Ff1Builder::tweak). The radix is from 2 to 65,536.
    #[must_use]
    pub fn builder(key: &[u8], radix: u32) -> Ff1Builder<'_> {
        Ff1Builder { key, radix, length: None, tweak: Vec::new(), insecure_test_key: false }
    }

    /// A new random AES-256 key, as raw bytes.
    #[cfg(feature = "getrandom")]
    pub fn generate_key() -> Result<[u8; 32], Error> {
        keys::random()
    }

    /// A new random AES-256 key as 64 hex characters, for an environment variable or a secrets manager.
    #[cfg(feature = "getrandom")]
    pub fn generate_key_hex() -> Result<String, Error> {
        keys::generate_key()
    }

    /// The base of each digit.
    #[must_use]
    pub fn radix(&self) -> u32 {
        self.radix
    }

    /// Digits per whole number, when a length was given.
    #[must_use]
    pub fn length(&self) -> Option<usize> {
        self.length
    }

    /// The tweak used when a call doesn't bring its own.
    #[must_use]
    pub fn tweak(&self) -> &[u8] {
        &self.tweak
    }

    /// The largest whole number [`encrypt`](Self::encrypt) takes and gives
    /// (`radix^length − 1`). `None` without a length, or when it is more
    /// than 128 bits.
    #[must_use]
    pub fn max(&self) -> Option<u128> {
        self.max
    }

    /// The number of values (`radix^length`). `None` without a length, or
    /// when it doesn't fit a `u128`.
    #[must_use]
    pub fn domain_size(&self) -> Option<u128> {
        self.max?.checked_add(1)
    }

    /// Whole number in, whole number out, both from 0 to [`max`](Self::max).
    pub fn encrypt(&self, number: u128) -> Result<u128, Error> {
        self.whole(number, &self.tweak, Direction::Encrypt)
    }

    /// The number that [`encrypt`](Self::encrypt) turned into this one.
    pub fn decrypt(&self, number: u128) -> Result<u128, Error> {
        self.whole(number, &self.tweak, Direction::Decrypt)
    }

    /// [`encrypt`](Self::encrypt) under another tweak than the cipher's own.
    pub fn encrypt_with_tweak(&self, number: u128, tweak: &[u8]) -> Result<u128, Error> {
        self.whole(number, tweak, Direction::Encrypt)
    }

    /// [`decrypt`](Self::decrypt) under another tweak than the cipher's own.
    pub fn decrypt_with_tweak(&self, number: u128, tweak: &[u8]) -> Result<u128, Error> {
        self.whole(number, tweak, Direction::Decrypt)
    }

    /// Digits in (each below the radix, most significant first), as many
    /// digits out, as in the standard. Any length the standard allows: at
    /// least 2 digits and at least 1,000,000 possible values.
    pub fn encrypt_digits(&self, digits: &[u16]) -> Result<Vec<u16>, Error> {
        self.feistel(digits, &self.tweak, Direction::Encrypt)
    }

    /// The digits that [`encrypt_digits`](Self::encrypt_digits) turned into these.
    pub fn decrypt_digits(&self, digits: &[u16]) -> Result<Vec<u16>, Error> {
        self.feistel(digits, &self.tweak, Direction::Decrypt)
    }

    /// [`encrypt_digits`](Self::encrypt_digits) under another tweak than the cipher's own.
    pub fn encrypt_digits_with_tweak(&self, digits: &[u16], tweak: &[u8]) -> Result<Vec<u16>, Error> {
        self.feistel(digits, tweak, Direction::Encrypt)
    }

    /// [`decrypt_digits`](Self::decrypt_digits) under another tweak than the cipher's own.
    pub fn decrypt_digits_with_tweak(&self, digits: &[u16], tweak: &[u8]) -> Result<Vec<u16>, Error> {
        self.feistel(digits, tweak, Direction::Decrypt)
    }

    fn whole(&self, number: u128, tweak: &[u8], direction: Direction) -> Result<u128, Error> {
        let length = self.length.ok_or(Error::NoLength)?;
        let max = self.max.ok_or(Error::TooWide)?;
        if number > max {
            return Err(Error::OutOfRange { max });
        }
        let radix = u128::from(self.radix);
        let mut digits = vec![0_u16; length];
        let mut rest = number;
        for slot in digits.iter_mut().rev() {
            *slot = u16::try_from(rest.checked_rem(radix).unwrap_or(0)).unwrap_or(0);
            rest = rest.checked_div(radix).unwrap_or(0);
        }
        let out = self.feistel(&digits, tweak, direction)?;
        // Below radix^length, which is at most 2^128: neither step can overflow.
        Ok(out.iter().fold(0_u128, |sum, digit| sum.wrapping_mul(radix).wrapping_add(u128::from(*digit))))
    }

    /// NUM: the number a string of digits writes.
    fn number(&self, digits: &[u16]) -> BigUint {
        digits.iter().fold(BigUint::default(), |sum, digit| sum.mul(self.radix).add(u32::from(*digit)))
    }

    /// STR: a number as exactly `length` digits.
    fn digits(&self, number: &BigUint, length: usize) -> Vec<u16> {
        let mut out = vec![0_u16; length];
        let mut rest = number.clone();
        for slot in out.iter_mut().rev() {
            if rest.bits() == 0 {
                break;
            }
            *slot = u16::try_from((&rest).rem(self.radix)).unwrap_or(0);
            rest = rest.div(self.radix);
        }
        out
    }

    fn feistel(&self, x: &[u16], tweak: &[u8], direction: Direction) -> Result<Vec<u16>, Error> {
        check_length(self.radix, x.len())?;
        let tweak_length = u32::try_from(tweak.len()).map_err(|_| Error::TooLong(tweak.len()))?;
        if let Some((index, digit)) = x.iter().enumerate().find(|(_, digit)| u32::from(**digit) >= self.radix) {
            return Err(Error::Digit { index, digit: *digit, radix: self.radix });
        }
        let n = u32::try_from(x.len()).map_err(|_| Error::TooLong(x.len()))?;
        let u = x.len() / 2;
        let v = x.len().saturating_sub(u);
        let (a, b) = x.split_at_checked(u).unwrap_or((x, &[]));
        let (span_u, span_v) = (power(self.radix, u), power(self.radix, v));
        // b in the standard: the bytes that hold any number of v digits.
        let half_bytes = usize::try_from((&span_v).sub(1_u32).bits().div_ceil(8)).map_err(|_| Error::TooLong(x.len()))?;
        // d in the standard: the bytes of each round's number.
        let wide = half_bytes.div_ceil(4).saturating_mul(4).saturating_add(4);

        // P, then the part of Q that is the same every round: the tweak, and zeros so that all of it ends on a block.
        let [_, radix_high, radix_mid, radix_low] = self.radix.to_be_bytes();
        let [.., left_length] = u.to_be_bytes();
        let mut fixed = vec![1, 2, 1, radix_high, radix_mid, radix_low, ROUNDS, left_length];
        fixed.extend_from_slice(&n.to_be_bytes());
        fixed.extend_from_slice(&tweak_length.to_be_bytes());
        fixed.extend_from_slice(tweak);
        let filled = tweak.len().saturating_add(half_bytes).saturating_add(1) % 16;
        fixed.resize(fixed.len().saturating_add(16_usize.saturating_sub(filled) % 16), 0);

        let round_value = |round: u8, half: &BigUint| {
            let mut data = fixed.clone();
            data.push(round);
            data.extend_from_slice(&bytes_of(half, half_bytes));
            // PRF: AES-CBC-MAC with a zero IV.
            let r = data.chunks(16).fold([0_u8; 16], |y, block| self.aes.encrypt(xor(y, block)));
            // S: R, then as many more blocks as the round's number needs.
            let mut s = r.to_vec();
            let mut j = 1_u128;
            while s.len() < wide {
                s.extend_from_slice(&self.aes.encrypt(xor(r, &j.to_be_bytes())));
                j = j.saturating_add(1);
            }
            s.truncate(wide);
            BigUint::from_bytes_be(&s)
        };

        let (mut a, mut b) = (self.number(a), self.number(b));
        match direction {
            Direction::Encrypt => {
                for round in 0..ROUNDS {
                    let span = if round % 2 == 0 { &span_u } else { &span_v };
                    let c = (&a).add(round_value(round, &b)).rem(span);
                    (a, b) = (b, c);
                }
            }
            Direction::Decrypt => {
                for round in (0..ROUNDS).rev() {
                    let span = if round % 2 == 0 { &span_u } else { &span_v };
                    let y = round_value(round, &a).rem(span);
                    // b − y, kept from going below zero; b is already below the span.
                    let c = (&b).add(span).sub(y).rem(span);
                    (b, a) = (a, c);
                }
            }
        }
        let mut out = self.digits(&a, u);
        out.extend(self.digits(&b, v));
        Ok(out)
    }
}
