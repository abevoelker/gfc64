//! The one error type of this crate.

use std::fmt;

/// Why a key was refused (see [`crate::keys::check`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum WeakKey {
    /// A key copied from documentation: the Ruby gem's old README example, or one of NIST's FF1 sample keys.
    Published,
    /// A key that repeats one or two bytes (including the empty key).
    NotRandom,
}

/// Everything that can go wrong building a cipher or a format, or using one.
///
/// Nothing in this crate panics; every refusal is one of these.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Error {
    /// The key is a published example or isn't random, so anyone could compute every value.
    /// Tests can opt in to such keys with `insecure_test_key(true)`.
    WeakKey(WeakKey),
    /// An FF1 key must be 16, 24 or 32 bytes (AES-128/192/256); this is the length given.
    KeyLength(usize),
    /// A [`Codes`](crate::Codes) key must be exactly 64 hex characters.
    KeyHex,
    /// The operating system's random source failed while generating a key.
    Random,
    /// The Feistel cipher's width must be an even number of bits from 16 to 64; this is the width given.
    Bits(u32),
    /// The Feistel cipher needs at least one round.
    Rounds,
    /// FF1's radix must be from 2 to 65,536; this is the radix given.
    Radix(u32),
    /// FF1 needs at least 2 digits; this is the length given.
    LengthTooShort(usize),
    /// FF1 lengths and tweaks are limited to 2³² − 1 (their sizes are written in 4 bytes); this is the size given.
    TooLong(usize),
    /// FF1 needs at least 1,000,000 possible values (`radix` to the power `length`), as SP 800-38G Rev. 1 requires.
    DomainTooSmall {
        /// The radix.
        radix: u32,
        /// The number of digits.
        length: usize,
    },
    /// FF1's whole-number interface was used without a fixed length; give one, or use the digit interface.
    NoLength,
    /// The value space is wider than 128 bits, more than this crate's whole numbers hold.
    /// For FF1, use the digit interface, which has no such limit.
    TooWide,
    /// A digit isn't below the radix.
    Digit {
        /// Where it is (0 is the most significant digit).
        index: usize,
        /// The digit given.
        digit: u16,
        /// The radix it must be below.
        radix: u32,
    },
    /// The number is above the largest value this cipher or format holds.
    OutOfRange {
        /// The largest value allowed.
        max: u128,
    },
    /// An alphabet needs at least 2 characters, each different.
    Alphabet,
    /// With case folding on, two characters of the alphabet are the same letter; this is the second.
    /// (The Ruby gem accepts such alphabets, and its codes then don't decode to the numbers they were made from.)
    AmbiguousCase(char),
    /// A format takes exactly one of `bits` and `length`, each positive.
    Width,
    /// Group sizes must be positive, and a list of them not empty.
    Group,
    /// A check character needs an alphabet of 4, 8, 16, 32, 64, 128 or 256 characters; this is the size given.
    CheckUnsupported(usize),
    /// An alias must point at a character of the alphabet (or an earlier alias); this target isn't one.
    AliasTarget(char),
    /// An alias would give a character of the alphabet another character's value; this is that character.
    /// (The Ruby gem accepts such aliases, and its codes then don't decode to the numbers they were made from.)
    AliasShadows(char),
    /// A code has the wrong number of characters (after dropping ignored ones).
    CodeLength {
        /// How many a code has, counting any check character.
        expected: usize,
        /// How many were given.
        got: usize,
    },
    /// A character that isn't in the alphabet, an alias, or ignored.
    InvalidCharacter(char),
    /// The check character doesn't match: the code has a typo.
    Check,
    /// With strict decoding: a real code, but not written exactly as `encode` writes it.
    NotCanonical,
    /// A format and a cipher that can't be used together (see [`CodesBuilder`](crate::CodesBuilder)).
    FormatMismatch,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WeakKey(WeakKey::Published) => {
                f.write_str("this key is a published example key (README or NIST test vectors), so anyone could compute every value")
            }
            Self::WeakKey(WeakKey::NotRandom) => f.write_str("this key isn't random (it repeats one or two bytes), so anyone could compute every value"),
            Self::KeyLength(got) => write!(f, "key must be 16, 24 or 32 bytes (AES-128/192/256), not {got}"),
            Self::KeyHex => f.write_str("the key must be 64 hex characters"),
            Self::Random => f.write_str("the operating system's random source failed"),
            Self::Bits(bits) => write!(f, "bits must be an even number from 16 to 64, not {bits}"),
            Self::Rounds => f.write_str("rounds must be positive"),
            Self::Radix(radix) => write!(f, "radix must be from 2 to 65536, not {radix}"),
            Self::LengthTooShort(length) => write!(f, "length must be at least 2, not {length}"),
            Self::TooLong(size) => write!(f, "{size} is more than FF1 can take (4294967295)"),
            Self::DomainTooSmall { radix, length } => write!(f, "radix**length must be at least 1000000 (SP 800-38G); {radix}**{length} is less"),
            Self::NoLength => f.write_str("no length given; give one or use the digit interface"),
            Self::TooWide => f.write_str("more than 128 bits of values"),
            Self::Digit { index, digit, radix } => write!(f, "digit {digit} at position {index} must be below {radix}"),
            Self::OutOfRange { max } => write!(f, "number must be from 0 to {max}"),
            Self::Alphabet => f.write_str("alphabet needs at least 2 distinct characters"),
            Self::AmbiguousCase(c) => write!(f, "{c:?} is the same letter as another character of the alphabet when case is ignored"),
            Self::Width => f.write_str("give exactly one of bits or length, and make it positive"),
            Self::Group => f.write_str("group must be a positive number or a list of them"),
            Self::CheckUnsupported(size) => write!(f, "a check character needs an alphabet of 4 to 256 characters, a power of two (this one has {size})"),
            Self::AliasTarget(c) => write!(f, "alias target {c:?} isn't in the alphabet"),
            Self::AliasShadows(c) => write!(f, "an alias can't change how {c:?} reads: it's in the alphabet, or already an alias"),
            Self::CodeLength { expected, got } => write!(f, "expected {expected} characters, got {got}"),
            Self::InvalidCharacter(c) => write!(f, "{c:?} isn't a valid character"),
            Self::Check => f.write_str("the code has a typo (its check character doesn't match)"),
            Self::NotCanonical => f.write_str("the code isn't in canonical form"),
            Self::FormatMismatch => f.write_str("this format's values don't fit this cipher"),
        }
    }
}

impl std::error::Error for Error {}
