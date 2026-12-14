# gfc64

Turn sequential database ids into short, unguessable codes, and back again,
without storing anything extra.

This is the Rust version of the Ruby gem
[gfc64](https://github.com/abevoelker/gfc64/tree/master/ruby), in the same repository. It
gives **the same results as the gem, byte for byte**, so
one system can mint codes and the other read them: a Rails app with the gem
and a Rust service with this crate, sharing a key, agree on every code.

| | |
|---|---|
| `Ff1` | [NIST SP 800-38G][sp800-38g] FF1 format-preserving encryption: AES-128/192/256, any radix from 2 to 65,536, tweaks |
| `Gfc64` | a [generalized Feistel cipher][paper] over whole numbers of 16 to 64 bits |
| `Alphabet` | fixed-length codes in [Crockford base32][crockford], base58, digits or your own alphabet; forgiving of how people type; optional check character |
| `Codes` | the three together, the way the gem's `has_code` and `has_public_id` compute a code for a Rails model |
| `keys` | example keys and keys that aren't random are refused; `generate_key` makes one |

## Quick examples

### Codes people read and type, such as invoice numbers

```rust
use gfc64::{Alphabet, Codes};

fn main() -> Result<(), gfc64::Error> {
    // Made once with `gfc64::generate_key()` and kept with your other secrets.
    let key = "5e8c1f3a9b0d47e2a6c4f8b17d2e95a03c6b1e7f4a9d82c5b0e3f6a1d4c7b98e";

    let format = Alphabet::crockford32().length(8).group(4).build()?;
    let invoices = Codes::builder(key, format).prefix("APP-").tweak("invoices.number").build()?;

    assert_eq!(invoices.encode(1042_u32)?, "APP-9FDJ-8S0T");
    assert_eq!(invoices.decode("app 9fdj 8s0t"), Some(1042)); // any case or spacing, prefix optional
    assert_eq!(invoices.normalize("9FDJ8SOT"), Some("APP-9FDJ-8S0T".to_owned())); // O read as 0
    assert_eq!(invoices.decode("APP-9FDJ-8S0"), None); // 7 characters: not a code
    Ok(())
}
```

The gem gives the same code for the same key:

```ruby
class Invoice < ApplicationRecord
  has_code :number, prefix: "APP-", format: GFC64::Format::Crockford32.new(length: 8, group: 4)
end
Invoice.generate_code(:number, 1042) # => "APP-9FDJ-8S0T"
```

(`has_code`'s default tweak is `"table.column"`, here `"invoices.number"`;
`has_public_id`'s is the table name. This crate has no model to take a
default from, so name the tweak.)

### The pieces on their own

FF1 encrypts a counter into 8 base-32 digits, and Crockford base32 writes
them out:

```rust
use gfc64::{Alphabet, Ff1};

fn main() -> Result<(), gfc64::Error> {
    let key = [0x5e, 0x8c, 0x1f, 0x3a, 0x9b, 0x0d, 0x47, 0xe2, 0xa6, 0xc4, 0xf8, 0xb1, 0x7d, 0x2e, 0x95, 0xa0]; // 16, 24 or 32 bytes
    let orders = Ff1::builder(&key, 32).length(8).tweak("orders").build()?;
    let codes = Alphabet::crockford32().length(8).group(4).build()?;

    let number = codes.encode(orders.encrypt(1042)?)?; // like "F4CP-ZTDP"
    assert_eq!(orders.decrypt(codes.decode(&number.to_lowercase())?)?, 1042);
    Ok(())
}
```

Public ids in URLs: the Feistel cipher at 40 bits, shown in base58.

```rust
use gfc64::{Alphabet, Gfc64};

fn main() -> Result<(), gfc64::Error> {
    let key = "5e8c1f3a9b0d47e2a6c4f8b17d2e95a03c6b1e7f4a9d82c5b0e3f6a1d4c7b98e";
    let customers = Gfc64::builder(key.as_bytes()).bits(40).tweak("customers").build()?;
    let ids = Alphabet::base58().bits(40).build()?;

    assert_eq!(ids.encode(customers.encrypt(1)?)?, "NpTB4kB");
    let hidden = u64::try_from(ids.decode("NpTB4kB")?).expect("40 bits fit");
    assert_eq!(customers.decrypt(hidden)?, 1);

    // Full 64-bit integers, as the gem's first version did:
    assert_eq!(Gfc64::new(key.as_bytes())?.encrypt(1)?, 8041787105437330402);
    Ok(())
}
```

A check character catches every single wrong character and every swap of two
neighbouring characters (with Crockford base32, of any two characters up to 30
places apart), so an app can say "that code has a typo" without a lookup:

```rust
use gfc64::{Alphabet, Error};

fn main() -> Result<(), gfc64::Error> {
    let codes = Alphabet::crockford32().length(8).groups([4, 5]).check(true).build()?;
    assert_eq!(codes.encode(12345_u32)?, "0000-0C1SW");
    assert_eq!(codes.decode("0000-0C1SX"), Err(Error::Check));
    Ok(())
}
```

## Keys

The key is what makes the output unpredictable. Two apps using the same
tweak (say `"invoices"`) get unrelated sequences as long as each has its own
random key; anyone who has a key can compute every value under it.

- Generate keys, don't write them: `gfc64::generate_key()` (64 hex
  characters) for `Codes` and, as its bytes, for `Gfc64`;
  `Ff1::generate_key()` (32 raw bytes) for FF1. Never derive one from a
  password.
- Keep it with your other secrets, one per environment, and don't change it:
  a new key changes every value.
- The gem's old README example key, NIST's FF1 test keys and keys that repeat
  one or two bytes are refused (`Error::WeakKey`). In tests,
  `insecure_test_key(true)` on a builder takes one anyway.
- If the key leaks, past and future values become computable. When values
  must stay unguessable even then, use random values with a uniqueness check
  instead of a cipher.

`Debug` output never shows a key. The expanded AES keys are wiped when a
cipher is dropped (the `aes` crate's `zeroize` feature); the copies made
while a cipher is being built are not.

## Security notes

These are the gem's, carried over; nothing here is a stronger claim than the
gem makes.

- **A code isn't permission.** It hides how many records you have and in what
  order, and it can't be guessed, but anyone who has one can use it: a
  forwarded email or a shared link carries it along. Check that the current
  user may see the record, as you would for a plain id.
- **The key is a single point of failure.** Lose it and computed codes can't
  be decoded; leak it and every code, past and future, can be computed and
  listed.
- **Computed codes change if the key, format, prefix or tweak changes.**
  Store the code when it is printed or sent anywhere.
- **The width caps your ids.** `bits` (or `radix^length` with FF1) is the
  largest value that can be encoded; beyond it, encoding is an error.
- **Small widths are small domains:** at 16 bits there are only 65,536
  values, so don't rely on unguessability there. FF1 refuses fewer than
  1,000,000 values, as SP 800-38G Rev. 1 requires.
- **The Feistel cipher hasn't been reviewed;** FF1 is a NIST standard with
  published test vectors. Use FF1 when you need a standard behind the
  numbers. `Gfc64` at 64 bits uses 3 rounds by default (so the gem's oldest
  values don't change) and 10 below 64 bits.

**Disclaimer** (the gem's, and as true here): this code has not been vetted
by a security audit or a professional cryptographer, so it may be wrong
and/or insecure.

## How it is checked

- **Proofs**: the Feistel cipher's rounds, cycle walking, formats, prefixes
  and the steps from an id to a code and back are in `src/proved.rs`, which
  [Aeneas](https://github.com/AeneasVerif/aeneas) translates to
  [Lean](https://lean-lang.org). There it is proved that every id's code reads
  back as that id, that no two ids share one, and that this code never
  overflows or panics. FF1's own rounds, AES and the key derivation are only
  tested. [`proofs/rust`](https://github.com/abevoelker/gfc64/tree/master/proofs/rust)
  says exactly what is proved, for which settings, and what is taken for
  granted.
- **NIST's FF1 samples**: all nine published FF1 sample vectors (AES-128,
  192 and 256; radix 10 and 36; with and without a tweak), in `tests/nist.rs`.
- **The gem's own answers**: `tests/vectors/generate.rb` runs the gem and
  writes what it answers to `tests/vectors/*.json` (about 24,000 vectors):
  the Feistel cipher at every width from 16 to 64 bits, with and without
  tweaks, at several round counts; FF1 at 22 radixes from 2 to 65,536 and
  lengths up to 1,025 digits, with tweaks of every length from 0 to 50 bytes
  and each AES key size; every formatter option, including the check
  character at each of its seven alphabet sizes and what each kind of
  mistyped input is refused as; the refused keys; and `has_code` /
  `has_public_id`. `tests/vectors.rs` holds this crate to every one, and the
  repository's tests check that the gem still writes the same files.
- **Properties** (`tests/properties.rs`, proptest): decrypting gives back
  what was encrypted, for both ciphers at any parameters; the Feistel cipher
  is a permutation of all 65,536 values at 16 bits (and of every value at 18
  and 20); FF1 never gives a value twice on the smallest domains; a code
  reads back as its number; the check character catches every wrong
  character and every swap of neighbours (every code of small formats in
  each field from GF(4) to GF(256), samples of large ones); normalizing
  twice changes nothing.

To write the vectors again after a change to the gem (the same files, byte
for byte, when its answers haven't changed: everything random in the script
comes from one seed), from the top of the repository with Ruby 3.0 or newer:

```sh
ruby rust/tests/vectors/generate.rb
cd rust && cargo test
```

## Differences from the gem

Not ported:

- The Rails side: `has_code` / `has_public_id` as model macros, the finders
  (`find_by_code!`, `find_by_public_id!`), `guard_find`, assigning a code on
  create, sequences, `GFC64.configure` / `GFC64_KEY`, and the deprecated
  `GFC64::ActiveRecord` mixin. `Codes` is the computation they share: key,
  tweak, format and prefix in; the code for an id, and back.
- `has_public_id` without a format (the plain encrypted number): use `Gfc64`.
- The [Postgres version](https://github.com/abevoelker/gfc64/tree/master/postgres) (FF1 and the trigger in PL/pgSQL). It gives the gem's codes, so it gives this crate's too.

Narrower than the gem:

- Whole numbers are at most 128 bits (`u128`); Ruby's are unbounded. A format
  holding more is refused (`Error::TooWide`), as is one for `Codes` with FF1
  whose characters could write more (base58 at 128 bits). FF1 itself over
  more than 2^128 values works on digits (`encrypt_digits`) only.
- Aliases are one character to one character.

The gem before 1.1.1 differs in four places, all fixed there: it built
formats whose codes read back as other numbers (an alphabet with both cases
of a letter when case is ignored, an alias that takes over a character
already in use), raised for some ids with FF1 and a format made by `bits`,
and couldn't use a Feistel key with non-ASCII characters beyond 128 rounds.

One place the gem depends on the machine: without a tweak at 64 bits the
round number goes into the round key in the machine's own byte order
(`pack("L")`). That is little-endian on every platform the gem is used on
(x86-64, ARM64); this crate always writes it little-endian.

Kept as the gem has them, so that results stay the same:

- A grouped format whose separator is one of its alphabet's characters (a
  64-character alphabet with `-` in it, and the default separator) writes
  codes that it can't read back: the separator isn't dropped on input when
  the alphabet uses it. Choose a separator from outside the alphabet.
- The prefix of a `Codes` or `CodeFormat` should not start with white space,
  and its alphabet should not contain any: typed input is trimmed before the
  prefix is looked for, so a code with white space at either end doesn't read
  back. (An `Alphabet` on its own doesn't trim.)

What counts as a letter or digit of a prefix
(read as optional punctuation around it, `INV-` typed as `inv`) is Rust's
`char::is_alphanumeric`, which agrees with Ruby's `[[:alnum:]]` on ASCII and
on everything Ruby 3.4 counts, and counts some characters more (other
numerals such as `²`, and newer Unicode).

## Minimum Rust version

Rust 1.85 (edition 2024).

## License

MIT; see `LICENSE`.

As the gem's README says of the gem: this was written with AI tool
assistance. If any code mirrors existing copyrighted works, it was not the
intent, and the copyright remains with the original works.

## References

Black, John, and Phillip Rogaway. ["Ciphers with Arbitrary Finite Domains."][paper]
In Topics in Cryptology — CT-RSA 2002, LNCS 2271, 114–30.

Dworkin, Morris. [NIST SP 800-38G][sp800-38g], "Recommendation for Block Cipher
Modes of Operation: Methods for Format-Preserving Encryption."

[paper]: https://web.cs.ucdavis.edu/~rogaway/papers/subset.pdf
[crockford]: https://www.crockford.com/base32.html
[sp800-38g]: https://csrc.nist.gov/pubs/sp/800/38/g/r1/2pd
