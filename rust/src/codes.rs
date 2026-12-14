//! Codes from ids, the way the gem's Rails helpers compute them.

use std::fmt;

use crate::error::Error;
use crate::feistel::{Gfc64, MAX_BITS, MIN_BITS};
use crate::ff1::Ff1;
use crate::format::Alphabet;
use crate::keys;
use crate::proved::{self, Never, Step};

/// A prefix and a format: how a code is written and read, with no cipher
/// and no key. What the gem's `normalize_code` does to typed input.
///
/// Reading is forgiving. The prefix is optional and matched in any (ASCII)
/// case; only the prefix itself is removed, and the format alone decides
/// which of the remaining characters (spaces, separators, look-alikes) it
/// can safely ignore. Tried in order: without the whole prefix (`INV-`),
/// without its letters and digits alone (`inv tcnh…`), then as given (a
/// code may itself start with the prefix's letters).
///
/// ```
/// use gfc64::{Alphabet, CodeFormat};
///
/// let numbers = CodeFormat::new("APP-", Alphabet::crockford32().length(8).group(4).build()?);
/// assert_eq!(numbers.write(12345_u32)?, "APP-0000-0C1S");
/// assert_eq!(numbers.normalize(" app 0000 oc1s "), Some("APP-0000-0C1S".to_owned()));
/// assert_eq!(numbers.read("0000-0C1S"), Some(12345));
/// assert_eq!(numbers.normalize("APP-0000"), None);
/// # Ok::<(), gfc64::Error>(())
/// ```
#[derive(Debug, Clone)]
pub struct CodeFormat {
    prefix: String,
    format: Alphabet,
}

/// Ruby's `String#strip`: ASCII whitespace and nulls off both ends.
fn strip(text: &str) -> &str {
    text.trim_matches(|c| matches!(c, '\0' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | ' '))
}

/// The text after its first `prefix.chars().count()` characters, when those are the prefix in any ASCII case.
fn without<'a>(text: &'a str, prefix: &str) -> Option<&'a str> {
    let end = text.char_indices().map(|(at, _)| at).chain([text.len()]).nth(prefix.chars().count())?;
    let (head, rest) = text.split_at_checked(end)?;
    head.eq_ignore_ascii_case(prefix).then_some(rest)
}

impl CodeFormat {
    /// Codes written as `prefix` then the format's code. The prefix may be empty.
    #[must_use]
    pub fn new(prefix: &str, format: Alphabet) -> Self {
        Self { prefix: prefix.to_owned(), format }
    }

    /// What goes in front of every code.
    #[must_use]
    pub fn prefix(&self) -> &str {
        &self.prefix
    }

    /// The format of the rest.
    #[must_use]
    pub fn format(&self) -> &Alphabet {
        &self.format
    }

    /// What typed input might be, once the prefix is off: see the type's description.
    fn candidates<'a>(&self, typed: &'a str) -> Vec<&'a str> {
        let text = strip(typed);
        if self.prefix.is_empty() {
            return vec![text];
        }
        let core: String = self.prefix.chars().filter(|c| c.is_alphanumeric()).collect();
        let without_core = if core.is_empty() || core == self.prefix { None } else { without(text, &core) };
        let mut out: Vec<&str> = Vec::new();
        for candidate in [without(text, &self.prefix), without_core, Some(text)].into_iter().flatten() {
            if !out.contains(&candidate) {
                out.push(candidate);
            }
        }
        out
    }

    /// A number as a code: the prefix, then the format's code. An error above the format's largest value.
    pub fn write(&self, number: impl Into<u128>) -> Result<String, Error> {
        Ok(format!("{}{}", self.prefix, self.format.encode(number)?))
    }

    /// The number a typed code carries; `None` when it isn't a code.
    #[must_use]
    pub fn read(&self, typed: &str) -> Option<u128> {
        self.candidates(typed).into_iter().find_map(|candidate| self.format.decode(candidate).ok())
    }

    /// A code as it is written (and stored), from however it was typed;
    /// `None` when it isn't a code.
    #[must_use]
    pub fn normalize(&self, typed: &str) -> Option<String> {
        self.write(self.read(typed)?).ok()
    }
}

/// Which cipher a [`Codes`] uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum CodeCipher {
    /// [`Ff1`] under AES-256, over the format's radix and length: the
    /// default, and what the gem's `has_code` uses unless told otherwise.
    /// A format made with `bits` may hold fewer values than its characters
    /// could write (base58 at 40 bits); then a value that doesn't fit is
    /// encrypted again until one does (cycle walking), as the gem does.
    Ff1,
    /// [`Gfc64`], for alphabets whose size is a power of two.
    Feistel {
        /// The cipher's width. `None` takes the format's own width, which
        /// must then be filled exactly and be an even 16 to 64 bits (the
        /// gem's `has_code cipher: :feistel`). A width given here only has
        /// to fit the format (the gem's `has_public_id bits:`).
        bits: Option<u32>,
    },
}

#[derive(Clone)]
enum Cipher {
    Ff1(Ff1),
    Feistel(Gfc64),
}

/// Codes from ids and back: a cipher, a format and a prefix, put together
/// the way the gem's `has_code` and `has_public_id` do for a Rails model.
/// With the same key, tweak, format and prefix, this gives the codes Rails
/// gives, so one system can mint codes and the other read them.
///
/// The key is the gem's: 64 hex characters
/// ([`generate_key`](crate::generate_key)). FF1 uses the 32 bytes they
/// stand for (AES-256); the Feistel cipher uses the characters as written.
///
/// The gem picks a tweak by default, from the model: `"table.column"` for
/// `has_code` (say `"invoices.number"`), the table name for
/// `has_public_id`. Here there is no model, so say it: without
/// [`tweak`](CodesBuilder::tweak), there is none (the gem's `tweak: false`).
///
/// ```
/// use gfc64::{Alphabet, Codes};
///
/// let key = "5e8c1f3a9b0d47e2a6c4f8b17d2e95a03c6b1e7f4a9d82c5b0e3f6a1d4c7b98e";
/// let format = Alphabet::crockford32().length(8).group(4).build()?;
/// let numbers = Codes::builder(key, format).prefix("APP-").tweak("invoices.number").build()?;
///
/// let number = numbers.encode(1042_u32)?; // like "APP-F4CP-ZTDP"; yours depends on your key
/// assert_eq!(numbers.decode(&number.to_lowercase().replace('-', " ")), Some(1042));
/// assert_eq!(numbers.normalize(&number.to_lowercase()), Some(number));
/// # Ok::<(), gfc64::Error>(())
/// ```
#[derive(Clone)]
pub struct Codes {
    cipher: Cipher,
    written: CodeFormat,
}

impl fmt::Debug for Codes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let cipher: &dyn fmt::Debug = match &self.cipher {
            Cipher::Ff1(ff1) => ff1,
            Cipher::Feistel(feistel) => feistel,
        };
        f.debug_struct("Codes").field("cipher", cipher).field("written", &self.written).finish()
    }
}

/// The options of a [`Codes`]; made by [`Codes::builder`].
#[derive(Clone)]
pub struct CodesBuilder<'k> {
    key_hex: &'k str,
    format: Alphabet,
    prefix: String,
    tweak: Option<String>,
    cipher: CodeCipher,
    insecure_test_key: bool,
}

impl fmt::Debug for CodesBuilder<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CodesBuilder")
            .field("format", &self.format)
            .field("prefix", &self.prefix)
            .field("tweak", &self.tweak)
            .field("cipher", &self.cipher)
            .finish_non_exhaustive()
    }
}

impl CodesBuilder<'_> {
    /// Text in front of every code, like `"INV-"`; optional, in any case, when reading one.
    #[must_use]
    pub fn prefix(mut self, prefix: &str) -> Self {
        prefix.clone_into(&mut self.prefix);
        self
    }

    /// What these codes are, so that each kind gets its own mapping under
    /// one key. To match a Rails model: `"table.column"` for `has_code`,
    /// the table name for `has_public_id`, unless the model names another.
    #[must_use]
    pub fn tweak(mut self, tweak: &str) -> Self {
        self.tweak = Some(tweak.to_owned());
        self
    }

    /// The cipher ([`CodeCipher::Ff1`] unless set).
    #[must_use]
    pub fn cipher(mut self, cipher: CodeCipher) -> Self {
        self.cipher = cipher;
        self
    }

    /// Tests only: accept a published example key or one that isn't random.
    #[must_use]
    pub fn insecure_test_key(mut self, allowed: bool) -> Self {
        self.insecure_test_key = allowed;
        self
    }

    /// The codes, or why these options can't make them: a key that isn't
    /// 64 hex characters ([`Error::KeyHex`]) or is refused
    /// ([`Error::WeakKey`]), a format the Feistel cipher can't fill
    /// ([`Error::FormatMismatch`]), one whose characters could write more
    /// than 2^128 values, for FF1 ([`Error::TooWide`]), or anything the
    /// cipher itself refuses (FF1 needs 1,000,000 values).
    pub fn build(self) -> Result<Codes, Error> {
        let Self { key_hex, format, prefix, tweak, cipher, insecure_test_key } = self;
        let key = keys::from_hex(key_hex).filter(|key| key.len() == 32).ok_or(Error::KeyHex)?;
        let cipher = match cipher {
            CodeCipher::Ff1 => {
                let ff1 = Ff1::builder(&key, format.radix()).length(format.length()).tweak(tweak.unwrap_or_default()).insecure_test_key(insecure_test_key);
                let ff1 = ff1.build()?;
                // Its whole numbers have to fit a u128, whatever the format's do.
                if ff1.max().is_none() {
                    return Err(Error::TooWide);
                }
                Cipher::Ff1(ff1)
            }
            CodeCipher::Feistel { bits } => {
                let fills = |bits: u32| 1_u128.checked_shl(bits).map(|span| span.wrapping_sub(1));
                let bits = match bits {
                    Some(bits) if fills(bits).is_none_or(|most| most > format.max()) => return Err(Error::FormatMismatch),
                    Some(bits) => bits,
                    None if fills(format.bits()) == Some(format.max()) && format.bits() % 2 == 0 && (MIN_BITS..=MAX_BITS).contains(&format.bits()) => {
                        format.bits()
                    }
                    None => return Err(Error::FormatMismatch),
                };
                let feistel = Gfc64::builder(key_hex.as_bytes()).bits(bits).insecure_test_key(insecure_test_key);
                let feistel = match tweak {
                    Some(tweak) => feistel.tweak(tweak),
                    None => feistel,
                };
                Cipher::Feistel(feistel.build()?)
            }
        };
        Ok(Codes { cipher, written: CodeFormat::new(&prefix, format) })
    }
}

impl From<Never> for Error {
    fn from(never: Never) -> Self {
        match never {}
    }
}

/// One pass of FF1, for cycle walking.
enum Pass<'a> {
    Encrypt(&'a Ff1),
    Decrypt(&'a Ff1),
}

impl Step for Pass<'_> {
    type Error = Error;

    fn step(&self, number: u128) -> Result<u128, Error> {
        match self {
            Self::Encrypt(ff1) => ff1.encrypt(number),
            Self::Decrypt(ff1) => ff1.decrypt(number),
        }
    }
}

impl Codes {
    /// Codes under this key (64 hex characters) in this format, with
    /// options: [`prefix`](CodesBuilder::prefix),
    /// [`tweak`](CodesBuilder::tweak), [`cipher`](CodesBuilder::cipher).
    #[must_use]
    pub fn builder(key_hex: &str, format: Alphabet) -> CodesBuilder<'_> {
        CodesBuilder { key_hex, format, prefix: String::new(), tweak: None, cipher: CodeCipher::Ff1, insecure_test_key: false }
    }

    /// How these codes are written and read (the prefix and the format),
    /// which takes no key: [`CodeFormat::normalize`] can run anywhere.
    #[must_use]
    pub fn written(&self) -> &CodeFormat {
        &self.written
    }

    /// The largest id that has a code.
    #[must_use]
    pub fn max(&self) -> u128 {
        match &self.cipher {
            Cipher::Ff1(_) => self.written.format.max(),
            Cipher::Feistel(feistel) => u128::from(feistel.max()),
        }
    }

    /// The cipher's step alone: the number an id becomes, before it is written as a code.
    pub fn encrypt(&self, id: u128) -> Result<u128, Error> {
        let max = self.max();
        let number = match &self.cipher {
            Cipher::Ff1(ff1) => proved::convert(&Pass::Encrypt(ff1), max, id)?,
            Cipher::Feistel(feistel) => proved::convert(&feistel.pass(false), max, id)?,
        };
        number.ok_or(Error::OutOfRange { max })
    }

    /// The cipher's step alone, back: the id that became this number.
    pub fn decrypt(&self, number: u128) -> Result<u128, Error> {
        let max = self.max();
        let id = match &self.cipher {
            Cipher::Ff1(ff1) => proved::convert(&Pass::Decrypt(ff1), max, number)?,
            Cipher::Feistel(feistel) => proved::convert(&feistel.pass(true), max, number)?,
        };
        id.ok_or(Error::OutOfRange { max })
    }

    /// The code for an id: encrypted, formatted, prefixed. The gem's
    /// `generate_code(column, id)` and `encode_public_id(id)`. An error
    /// above [`max`](Self::max).
    pub fn encode(&self, id: impl Into<u128>) -> Result<String, Error> {
        let (max, format) = (self.max(), self.written.format.proved());
        let code = match &self.cipher {
            Cipher::Ff1(ff1) => proved::write_id(&Pass::Encrypt(ff1), max, format, id.into())?,
            Cipher::Feistel(feistel) => proved::write_id(&feistel.pass(false), max, format, id.into())?,
        };
        let code: String = code.ok_or(Error::OutOfRange { max })?.into_iter().collect();
        Ok(format!("{}{code}", self.written.prefix))
    }

    /// The id a code was made from, however the code was typed; `None`
    /// when it isn't one. The gem's `code_sequence_value` and
    /// `decode_public_id`.
    ///
    /// A code that decodes is not proof that a record exists, and never
    /// permission to see it.
    #[must_use]
    pub fn decode(&self, typed: &str) -> Option<u128> {
        let (max, format) = (self.max(), self.written.format.proved());
        self.written.candidates(typed).into_iter().find_map(|candidate| {
            let code: Vec<char> = candidate.chars().collect();
            match &self.cipher {
                Cipher::Ff1(ff1) => proved::read_id(&Pass::Decrypt(ff1), max, format, &code),
                Cipher::Feistel(feistel) => proved::read_id(&feistel.pass(true), max, format, &code),
            }
        })
    }

    /// [`decode`](Self::decode), accepting only the exact form
    /// [`encode`](Self::encode) writes, for input from machines.
    #[must_use]
    pub fn decode_strict(&self, code: &str) -> Option<u128> {
        self.decode(code).filter(|id| self.encode(*id).is_ok_and(|canonical| canonical == code))
    }

    /// A code as [`encode`](Self::encode) writes it, from however it was
    /// typed; `None` when it isn't one. The gem's `normalize_code` and
    /// `canonical_public_id`.
    #[must_use]
    pub fn normalize(&self, typed: &str) -> Option<String> {
        self.encode(self.decode(typed)?).ok()
    }
}
