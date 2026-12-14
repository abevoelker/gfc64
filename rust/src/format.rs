//! Numbers as short strings people can read and type, and back.

use std::collections::HashMap;

use crate::error::Error;

/// Douglas Crockford's base32: digits and capitals without I, L, O, U.
pub const CROCKFORD32: &str = "0123456789ABCDEFGHJKMNPQRSTVWXYZ";
/// Bitcoin's base58: digits and both cases without 0, O, I, l.
pub const BASE58: &str = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
/// The ten digits.
pub const DECIMAL: &str = "0123456789";

/// The irreducible polynomial of GF(2^k) used by the check character, for k from 2 to 8.
fn polynomial(field_bits: u32) -> Option<u32> {
    Some(match field_bits {
        2 => 0b111,
        3 => 0b1011,
        4 => 0b1_0011,
        5 => 0b10_0101,
        6 => 0b100_0011,
        7 => 0b1000_0011,
        8 => 0b1_0001_1011,
        _ => return None,
    })
}

/// A fixed-length format over any alphabet: numbers up to a known size
/// become strings of exactly one length, so codes line up and a missing or
/// extra character is an error instead of some other number. The Ruby gem's
/// `GFC64::Format::Alphabet`, with the same results.
///
/// [`crockford32`](Self::crockford32), [`base58`](Self::base58) and
/// [`decimal`](Self::decimal) start from the usual alphabets;
/// [`builder`](Self::builder) from your own.
///
/// ```
/// use gfc64::Alphabet;
///
/// let codes = Alphabet::crockford32().length(8).groups([4, 5]).check(true).build()?;
/// assert_eq!(codes.encode(12345_u32)?, "0000-0C1SW");
/// assert_eq!(codes.decode("0000 oc1sw")?, 12345); // any case, O for 0, spaces or hyphens
/// assert!(!codes.is_valid("0000-0C1SX")); // a typo: the check character doesn't match
/// # Ok::<(), gfc64::Error>(())
/// ```
#[derive(Debug, Clone)]
pub struct Alphabet {
    alphabet: String,
    chars: Vec<char>,
    base: u32,
    bits: u32,
    length: usize,
    max: u128,
    case_sensitive: bool,
    groups: Vec<usize>,
    separator: String,
    ignore: Vec<char>,
    values: HashMap<String, u32>,
    /// The check character's polynomial, when codes end in one.
    check: Option<u32>,
}

/// The options of an [`Alphabet`]; made by [`Alphabet::builder`] and the
/// named starting points.
#[derive(Debug, Clone)]
pub struct AlphabetBuilder {
    alphabet: String,
    bits: Option<u32>,
    length: Option<usize>,
    case_sensitive: bool,
    aliases: Vec<(char, char)>,
    groups: Option<Vec<usize>>,
    separator: String,
    ignore: String,
    check: bool,
}

impl AlphabetBuilder {
    /// The width of the numbers: codes hold 0 to `2^bits − 1` in the fewest
    /// characters that can (match [`Gfc64`](crate::Gfc64)'s bits). Give
    /// this or [`length`](Self::length), not both.
    #[must_use]
    pub fn bits(mut self, bits: u32) -> Self {
        self.bits = Some(bits);
        self
    }

    /// A fixed number of characters: codes hold 0 to `radix^length − 1`
    /// (match [`Ff1`](crate::Ff1)'s length when its radix is this
    /// alphabet's size). Give this or [`bits`](Self::bits), not both.
    #[must_use]
    pub fn length(mut self, length: usize) -> Self {
        self.length = Some(length);
        self
    }

    /// `false` reads input in either case (by upper-casing it and the
    /// alphabet). Alphabets are case-sensitive unless told otherwise.
    #[must_use]
    pub fn case_sensitive(mut self, case_sensitive: bool) -> Self {
        self.case_sensitive = case_sensitive;
        self
    }

    /// An extra input character read as a character of the alphabet, for
    /// look-alikes: `alias('O', '0')`.
    #[must_use]
    pub fn alias(mut self, from: char, to: char) -> Self {
        self.aliases.push((from, to));
        self
    }

    /// On output, put the separator every `size` characters.
    #[must_use]
    pub fn group(mut self, size: usize) -> Self {
        self.groups = Some(vec![size]);
        self
    }

    /// On output, groups of these sizes: `[4, 5]` gives `XXXX-XXXXX`. The
    /// last size repeats for anything longer.
    #[must_use]
    pub fn groups(mut self, sizes: impl IntoIterator<Item = usize>) -> Self {
        self.groups = Some(sizes.into_iter().collect());
        self
    }

    /// What goes between groups (`"-"` unless set). Its characters are
    /// dropped from input, unless the alphabet uses them.
    #[must_use]
    pub fn separator(mut self, separator: &str) -> Self {
        separator.clone_into(&mut self.separator);
        self
    }

    /// Input characters dropped before decoding (spaces and hyphens unless
    /// set), unless the alphabet uses them.
    #[must_use]
    pub fn ignore(mut self, ignore: &str) -> Self {
        ignore.clone_into(&mut self.ignore);
        self
    }

    /// `true` ends every code in one check character from the alphabet
    /// itself, for alphabets of 4, 8, 16, 32, 64, 128 or 256 characters. It
    /// catches every single wrong character and every swap of two
    /// neighbours (Damm's algorithm over GF(2^k)).
    #[must_use]
    pub fn check(mut self, check: bool) -> Self {
        self.check = check;
        self
    }

    /// The format, or why these options can't make one.
    pub fn build(self) -> Result<Alphabet, Error> {
        let Self { alphabet, bits, length, case_sensitive, aliases, groups, separator, ignore, check } = self;
        let chars: Vec<char> = alphabet.chars().collect();
        let distinct = chars.iter().enumerate().all(|(at, c)| !chars.iter().take(at).any(|earlier| earlier == c));
        let base = u32::try_from(chars.len()).map_err(|_| Error::Alphabet)?;
        if !distinct || base < 2 {
            return Err(Error::Alphabet);
        }
        let (bits, length, max) = match (bits, length) {
            (Some(bits), None) if bits > 0 => {
                let max = match bits {
                    128 => u128::MAX,
                    narrower => 1_u128.checked_shl(narrower).and_then(|span| span.checked_sub(1)).ok_or(Error::TooWide)?,
                };
                // The fewest characters whose values go past max.
                let length = (1..=bits).find(|length| u128::from(base).checked_pow(*length).is_none_or(|span| span > max)).unwrap_or(bits);
                (bits, usize::try_from(length).map_err(|_| Error::TooWide)?, max)
            }
            (None, Some(length)) if length > 0 => {
                let exponent = u32::try_from(length).map_err(|_| Error::TooWide)?;
                let max = match u128::from(base).checked_pow(exponent) {
                    Some(span) => span.saturating_sub(1),
                    // Exactly 2^128 values still fit.
                    None if base.is_power_of_two() && base.trailing_zeros().checked_mul(exponent) == Some(128) => u128::MAX,
                    None => return Err(Error::TooWide),
                };
                (128_u32.saturating_sub(max.leading_zeros()), length, max)
            }
            (None | Some(_), None | Some(_)) => return Err(Error::Width),
        };
        let groups = match groups {
            Some(sizes) if sizes.is_empty() || sizes.contains(&0) => return Err(Error::Group),
            Some(sizes) => sizes,
            None => Vec::new(),
        };
        let check = match check {
            true => Some(base.is_power_of_two().then(|| polynomial(base.trailing_zeros())).flatten().ok_or(Error::CheckUnsupported(chars.len()))?),
            false => None,
        };

        let fold = |c: char| if case_sensitive { c.to_string() } else { c.to_uppercase().collect() };
        let mut values = HashMap::new();
        for (value, c) in (0_u32..).zip(&chars) {
            if values.insert(fold(*c), value).is_some() {
                return Err(Error::AmbiguousCase(*c));
            }
        }
        for (from, to) in aliases {
            let value = *values.get(&fold(to)).ok_or(Error::AliasTarget(to))?;
            let from_folded = fold(from);
            if values.get(&from_folded).is_some_and(|already| *already != value) {
                return Err(Error::AliasShadows(from));
            }
            values.insert(from_folded, value);
        }

        let mut dropped: Vec<char> = Vec::new();
        for c in ignore.chars().chain(separator.chars()) {
            if !chars.contains(&c) && !dropped.contains(&c) {
                dropped.push(c);
            }
        }
        Ok(Alphabet { alphabet, chars, base, bits, length, max, case_sensitive, groups, separator, ignore: dropped, values, check })
    }
}

impl Alphabet {
    /// A format over your own characters, lowest value first.
    #[must_use]
    pub fn builder(alphabet: &str) -> AlphabetBuilder {
        AlphabetBuilder {
            alphabet: alphabet.to_owned(),
            bits: None,
            length: None,
            case_sensitive: true,
            aliases: Vec::new(),
            groups: None,
            separator: "-".to_owned(),
            ignore: " -".to_owned(),
            check: false,
        }
    }

    /// [Crockford's base32](https://www.crockford.com/base32.html), for
    /// reading aloud and typing: no I, L, O or U, and input is forgiving
    /// (any case, O read as 0, I and L as 1). 40 bits is exactly 8
    /// characters. The gem's `Crockford32`.
    ///
    /// Its check character ([`check`](AlphabetBuilder::check)) is one of
    /// the same 32, not Crockford's own mod-37 symbols (`*~$=U`).
    #[must_use]
    pub fn crockford32() -> AlphabetBuilder {
        Self::builder(CROCKFORD32).case_sensitive(false).alias('O', '0').alias('I', '1').alias('L', '1')
    }

    /// Bitcoin's base58, for links and QR codes: shorter than base32 (40
    /// bits is 7 characters) but case-sensitive. The gem's `Base58`.
    #[must_use]
    pub fn base58() -> AlphabetBuilder {
        Self::builder(BASE58)
    }

    /// Plain digits, zero-padded (40 bits is 13 digits), for phone keypads.
    /// The gem's `Decimal`.
    #[must_use]
    pub fn decimal() -> AlphabetBuilder {
        Self::builder(DECIMAL)
    }

    /// The characters, lowest value first.
    #[must_use]
    pub fn alphabet(&self) -> &str {
        &self.alphabet
    }

    /// The alphabet's size: FF1's radix for these codes.
    #[must_use]
    pub fn radix(&self) -> u32 {
        self.base
    }

    /// The width of the numbers in bits: what was given, or the bits of the largest value `length` characters hold.
    #[must_use]
    pub fn bits(&self) -> u32 {
        self.bits
    }

    /// Characters of a code that carry its number (not the check character or separators): FF1's length for these codes.
    #[must_use]
    pub fn length(&self) -> usize {
        self.length
    }

    /// Characters in a code, counting the check character but not separators.
    #[must_use]
    pub fn code_length(&self) -> usize {
        self.length.saturating_add(usize::from(self.check.is_some()))
    }

    /// The largest value a code can hold.
    #[must_use]
    pub fn max(&self) -> u128 {
        self.max
    }

    /// The group sizes on output; empty when codes aren't grouped.
    #[must_use]
    pub fn groups(&self) -> &[usize] {
        &self.groups
    }

    /// What goes between groups.
    #[must_use]
    pub fn separator(&self) -> &str {
        &self.separator
    }

    /// Whether codes end in a check character.
    #[must_use]
    pub fn has_check(&self) -> bool {
        self.check.is_some()
    }

    fn fold(&self, c: char) -> String {
        if self.case_sensitive { c.to_string() } else { c.to_uppercase().collect() }
    }

    /// Doubling in GF(2^k).
    fn double(&self, polynomial: u32, x: u32) -> u32 {
        let doubled = x.wrapping_shl(1);
        if doubled >= self.base { doubled ^ polynomial } else { doubled }
    }

    /// Damm's algorithm over GF(2^k) with `x * y = 2x + y`: any one changed digit, or a swap of two neighbouring digits, changes the result.
    fn damm(&self, polynomial: u32, digits: &[u32]) -> u32 {
        digits.iter().fold(0, |sum, digit| self.double(polynomial, sum) ^ digit)
    }

    /// The code for a number: fixed length, zero-padded, with the check
    /// character and separators this format has. An error above
    /// [`max`](Self::max).
    pub fn encode(&self, number: impl Into<u128>) -> Result<String, Error> {
        let number = number.into();
        if number > self.max {
            return Err(Error::OutOfRange { max: self.max });
        }
        let base = u128::from(self.base);
        let mut digits = vec![0_u32; self.length];
        let mut rest = number;
        for slot in digits.iter_mut().rev() {
            *slot = u32::try_from(rest.checked_rem(base).unwrap_or(0)).unwrap_or(0);
            rest = rest.checked_div(base).unwrap_or(0);
        }
        if let Some(polynomial) = self.check {
            // The digit that brings the running value to zero.
            digits.push(self.double(polynomial, self.damm(polynomial, &digits)));
        }
        let mut out = String::new();
        let mut sizes = self.groups.iter().copied();
        let mut size = sizes.next();
        let mut filled = 0_usize;
        for digit in digits {
            if size.is_some_and(|size| filled == size) {
                out.push_str(&self.separator);
                size = sizes.next().or(size);
                filled = 0;
            }
            // Every digit is below the alphabet's size.
            out.extend(usize::try_from(digit).ok().and_then(|at| self.chars.get(at)));
            filled = filled.saturating_add(1);
        }
        Ok(out)
    }

    /// The number a code carries, however a person typed it: this format's
    /// ignored characters dropped, and case and aliases read as the
    /// alphabet allows. Errors say what is wrong: the length
    /// ([`Error::CodeLength`]), a character ([`Error::InvalidCharacter`]),
    /// a typo caught by the check character ([`Error::Check`]), or a number
    /// past [`max`](Self::max) ([`Error::OutOfRange`]).
    pub fn decode(&self, code: &str) -> Result<u128, Error> {
        let kept: Vec<char> = code.chars().filter(|c| !self.ignore.contains(c)).collect();
        if kept.len() != self.code_length() {
            return Err(Error::CodeLength { expected: self.code_length(), got: kept.len() });
        }
        let mut digits =
            kept.iter().map(|c| self.values.get(&self.fold(*c)).copied().ok_or(Error::InvalidCharacter(*c))).collect::<Result<Vec<u32>, Error>>()?;
        if let Some(polynomial) = self.check {
            if self.damm(polynomial, &digits) != 0 {
                return Err(Error::Check);
            }
            digits.pop();
        }
        let base = u128::from(self.base);
        digits
            .iter()
            .try_fold(0_u128, |sum, digit| sum.checked_mul(base)?.checked_add(u128::from(*digit)))
            .filter(|number| *number <= self.max)
            .ok_or(Error::OutOfRange { max: self.max })
    }

    /// [`decode`](Self::decode), accepting only the exact canonical form
    /// (what [`encode`](Self::encode) returns: its case, its separators, no
    /// look-alikes or extra spaces), for input from machines. Anything else
    /// that is still a code is [`Error::NotCanonical`].
    pub fn decode_strict(&self, code: &str) -> Result<u128, Error> {
        let number = self.decode(code)?;
        if self.encode(number)? != code {
            return Err(Error::NotCanonical);
        }
        Ok(number)
    }

    /// The canonical form of a code however it was typed; `None` when it isn't one.
    #[must_use]
    pub fn normalize(&self, code: &str) -> Option<String> {
        self.encode(self.decode(code).ok()?).ok()
    }

    /// Whether the string is exactly the canonical form of a code.
    #[must_use]
    pub fn is_canonical(&self, code: &str) -> bool {
        self.normalize(code).is_some_and(|canonical| canonical == code)
    }

    /// Whether the string decodes (right length, characters, check character and range).
    #[must_use]
    pub fn is_valid(&self, code: &str) -> bool {
        self.decode(code).is_ok()
    }

    /// Whether the string decodes strictly: the same as [`is_canonical`](Self::is_canonical).
    #[must_use]
    pub fn is_valid_strict(&self, code: &str) -> bool {
        self.decode_strict(code).is_ok()
    }
}
