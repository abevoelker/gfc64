//! Keys: refusing the ones anybody could know, and making new ones.
//!
//! The key is what makes encrypted values unpredictable: two apps with the
//! same tweak but their own random keys get unrelated sequences. A key copied
//! from documentation or test vectors makes every value computable by anyone,
//! so those are refused unless a test says otherwise
//! (`insecure_test_key(true)` on the builders).

use crate::error::{Error, WeakKey};

/// The example key the Ruby gem's README used to show.
const README_KEY: &str = "ffb5e3600fc27924f97dc055440403b10ce97160261f2a87eee576584cf942e5";
/// The keys of NIST's FF1 sample vectors (AES-128, 192 and 256).
const NIST_FF1_KEYS: [&str; 3] = [
    "2b7e151628aed2a6abf7158809cf4f3c",
    "2b7e151628aed2a6abf7158809cf4f3cef4359d8d580aa4f",
    "2b7e151628aed2a6abf7158809cf4f3cef4359d8d580aa4f7f036d6f04fc6a94",
];

fn known() -> impl Iterator<Item = &'static str> {
    std::iter::once(README_KEY).chain(NIST_FF1_KEYS)
}

/// The bytes a string of hex characters stands for. `None` unless it is whole pairs of hex digits.
pub(crate) fn from_hex(hex: &str) -> Option<Vec<u8>> {
    let nibble = |byte: u8| char::from(byte).to_digit(16).and_then(|digit| u8::try_from(digit).ok());
    if hex.len() % 2 != 0 {
        return None;
    }
    hex.as_bytes()
        .chunks(2)
        .map(|pair| match pair {
            [high, low] => nibble(*high)?.checked_mul(16)?.checked_add(nibble(*low)?),
            _ => None,
        })
        .collect()
}

/// Bytes as lowercase hex characters.
#[cfg(feature = "getrandom")]
pub(crate) fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().flat_map(|byte| [byte >> 4, byte & 0x0f]).filter_map(|nibble| char::from_digit(u32::from(nibble), 16)).collect()
}

/// Whether a key may be used: `Err` for a published example key (as hex
/// characters in any case, or as the bytes they stand for) and for a key
/// that repeats one or two bytes, as the gem's `GFC64::Keys.check!` refuses
/// them.
///
/// The ciphers' builders call this themselves; it is public for checking a
/// key where it is configured.
///
/// ```
/// use gfc64::{Error, WeakKey, keys};
///
/// assert_eq!(keys::check(b"kkkkkkkkkkkkkkkk"), Err(Error::WeakKey(WeakKey::NotRandom)));
/// assert_eq!(keys::check(b"2B7E151628AED2A6ABF7158809CF4F3C"), Err(Error::WeakKey(WeakKey::Published)));
/// assert_eq!(keys::check(b"9f1c0b52e47a4d6883b2f0a7c5d91e36"), Ok(()));
/// ```
pub fn check(key: &[u8]) -> Result<(), Error> {
    let published = known().any(|hex| key.eq_ignore_ascii_case(hex.as_bytes()) || from_hex(hex).is_some_and(|raw| raw == key));
    if published {
        return Err(Error::WeakKey(WeakKey::Published));
    }
    let mut seen = [false; 256];
    for byte in key {
        if let Some(slot) = seen.get_mut(usize::from(*byte)) {
            *slot = true;
        }
    }
    if seen.iter().filter(|byte| **byte).count() <= 2 {
        return Err(Error::WeakKey(WeakKey::NotRandom));
    }
    Ok(())
}

/// Random bytes from the operating system.
#[cfg(feature = "getrandom")]
pub(crate) fn random<const N: usize>() -> Result<[u8; N], Error> {
    let mut bytes = [0_u8; N];
    getrandom::fill(&mut bytes).map_err(|_| Error::Random)?;
    Ok(bytes)
}

/// A new random key as 64 hex characters (fine in an environment variable):
/// what [`Codes`](crate::Codes) takes, and, as its bytes, a key for
/// [`Gfc64`](crate::Gfc64). The gem's `GFC64.generate_key`.
///
/// ```
/// let key = gfc64::generate_key()?;
/// assert_eq!(key.len(), 64);
/// # Ok::<(), gfc64::Error>(())
/// ```
#[cfg(feature = "getrandom")]
pub fn generate_key() -> Result<String, Error> {
    Ok(to_hex(&random::<32>()?))
}
