# Changelog

## Unreleased

- The Feistel cipher's rounds, cycle walking, building a format, writing and
  reading codes and their prefixes, and the steps from an id to a code and back moved to
  `src/proved.rs`, which is translated to Lean and proved to match the model
  in the repository's `proofs/` folder. Results don't change.
- The README says what is proved about the crate, and how.
- The README says more of what a check character catches: swaps of characters
  that aren't neighbours, too.
- The README says that an alphabet for `Codes` shouldn't contain white space.

## 0.1.0 (2026-12-14)

The first version: a port of the Ruby gem gfc64, with the same results as
version 1.1.1 of the gem.

- `Gfc64`: the Feistel cipher over whole numbers of an even 16 to 64 bits,
  with tweaks; 3 rounds by default at 64 bits and 10 below, as in the gem.
- `Ff1`: NIST SP 800-38G FF1 with AES-128/192/256, radix 2 to 65,536, tweaks
  on the cipher or per call, on whole numbers (up to 128 bits) or on digits
  of any length the standard allows.
- `Alphabet`: fixed-length codes over any alphabet, by `bits` or `length`;
  case folding, aliases, grouping (one size or a list), separator, ignored
  characters, and a check character for alphabets of 4 to 256 characters
  (Damm's algorithm over GF(2^k)); `encode`, `decode`, `decode_strict`,
  `normalize`, `is_canonical`, `is_valid`. Crockford base32, base58 and
  decimal to start from.
- `Codes` and `CodeFormat`: codes from ids as the gem's `has_code` and
  `has_public_id` compute them, with an optional prefix. With FF1 and a
  format made by `bits`, values that don't fit are walked back into range.
- `keys::check` and `generate_key`: published example keys and keys that
  aren't random are refused unless a test opts in.
- Checked against all nine NIST FF1 sample vectors and about 24,000 vectors
  written by the gem itself.
