//! Turn sequential ids into short, unguessable codes, and back again,
//! without storing anything extra.
//!
//! A Rust port of the Ruby gem [gfc64](https://github.com/abevoelker/gfc64)
//! (1.1.0), giving the same results byte for byte: a code minted by a Rails
//! app with the gem reads back here, and the other way round.
//!
//! - [`Ff1`]: NIST SP 800-38G FF1 format-preserving encryption, with AES-128,
//!   192 or 256, any radix from 2 to 65,536, and tweaks.
//! - [`Gfc64`]: a balanced Feistel cipher over whole numbers of 16 to 64 bits.
//! - [`Alphabet`]: fixed-length codes in Crockford base32, base58, digits or
//!   your own alphabet, forgiving of how people type, with an optional check
//!   character.
//! - [`Codes`]: the three put together the way the gem's `has_code` and
//!   `has_public_id` do for a Rails model.
//! - [`keys`]: published example keys and keys that aren't random are
//!   refused; [`generate_key`] makes a good one.
//!
//! ```
//! use gfc64::{Alphabet, Codes};
//!
//! // Once: `gfc64::generate_key()?`, kept with your other secrets.
//! let key = "0b6d2f9e4a71c385d9e0f1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d5e6";
//! let format = Alphabet::crockford32().length(8).groups([4, 5]).check(true).build()?;
//! let invoices = Codes::builder(key, format).prefix("INV-").tweak("invoices.number").build()?;
//!
//! let number = invoices.encode(42_u32)?; // like "INV-7K2M-9QX4C"
//! assert_eq!(invoices.decode(&number), Some(42));
//! # Ok::<(), gfc64::Error>(())
//! ```
//!
//! # What this is for, and what it isn't
//!
//! A code hides how many records there are and in what order, and the next
//! one can't be guessed without the key. It is not permission: anyone who
//! has a code can use it, so check that the reader may see the record, as
//! for a plain id. The key is a single point of failure: whoever has it can
//! compute every code, past and future.
//!
//! The Feistel cipher ([`Gfc64`]) has not been reviewed by a cryptographer,
//! and neither the gem nor this crate has had a security audit. FF1 is a
//! NIST standard with published test vectors, which this crate passes.
//!
//! No function in this crate panics, and there is no `unsafe` code.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

mod codes;
mod error;
mod feistel;
mod ff1;
mod format;
pub mod keys;
mod proved;

pub use codes::{CodeCipher, CodeFormat, Codes, CodesBuilder};
pub use error::{Error, WeakKey};
pub use feistel::{DEFAULT_NARROW_ROUNDS, DEFAULT_ROUNDS, Gfc64, Gfc64Builder, MAX_BITS, MIN_BITS};
pub use ff1::{Ff1, Ff1Builder, MAX_RADIX, MIN_DOMAIN};
pub use format::{Alphabet, AlphabetBuilder, BASE58, CROCKFORD32, DECIMAL};
#[cfg(feature = "getrandom")]
pub use keys::generate_key;

/// The README's examples, compiled and run with the other documentation tests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;
