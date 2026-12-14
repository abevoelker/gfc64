# GFC64's proofs

Proofs, in [Lean 4](https://lean-lang.org), that the codes do what the main
README says: every ID has a code, the code reads back as that ID, and no two
IDs share one. They hold for every key, every tweak and every size, not just
the ones a test tries.

## What is proved

| | Theorem | File |
|---|---|---|
| Decrypting undoes encrypting, and no two numbers encrypt to the same one, for the Feistel cipher at any width and number of rounds | `Feistel.decrypt_encrypt`, `Feistel.encrypt_injective` | [`Feistel.lean`](Gfc64/Feistel.lean) |
| The same for FF1, in any base and length | `FF1.decrypt_encrypt`, `FF1.encrypt_injective` | [`FF1.lean`](Gfc64/FF1.lean) |
| Cycle walking (encrypting again until a number fits the format) always ends, and walking back gives the number it started from | `walk_complete` | [`Walk.lean`](Gfc64/Walk.lean) |
| Every code reads back as its number, with any alphabet, grouping, aliases and check character that a format accepts | `Format.decode_encode`, `build_sound` | [`Format.lean`](Gfc64/Format.lean) |
| A check character catches every single wrong character and every swap of two different neighbours, at any length | `Format.read_single`, `Format.read_swap`, and as typed, `Format.decode_single`, `Format.decode_swap` | [`Format.lean`](Gfc64/Format.lean), [`Check.lean`](Gfc64/Check.lean) |
| It also catches every swap of two different characters further apart, and one character mistyped as another in two places (`AA` as `BB`), up to the distance below | `Format.decode_apart`, `Format.decode_twin` | the same |
| A typed code has at most one reading. With its prefix (`INV-`), the prefix's letters and digits alone, or no prefix, and with white space around it, every reading that is a code gives the same number | `Prefix.one_reading`, `Prefix.read_of` | [`Prefix.lean`](Gfc64/Prefix.lean) |
| A code written with its prefix reads back, and strict reading takes exactly what is written | `Prefix.read_write`, `Prefix.strict_write` | the same |
| All of it together: an ID's code reads back as that ID, and no two IDs share a code | `Codes.decode_encode`, `Codes.encode_injective` | [`Codes.lean`](Gfc64/Codes.lean) |

That distance depends on the size of the alphabet (`Check.reach`). The two
places have to be fewer than this many characters apart, separators not
counted:

| Alphabet | 4 | 8 | 16 | 32 | 64 | 128 | 256 |
|---|---|---|---|---|---|---|---|
| Fewer than | 3 | 7 | 15 | 31 | 63 | 127 | 51 |

The theorems about codes need the separator to be made of characters outside
the alphabet. A format whose alphabet uses its own separator can't read its
grouped codes back, which the READMEs also say. Those about prefixed codes
reading back also need a prefix that doesn't start with white space and an
alphabet without any, since white space around a typed code is dropped.

## What isn't

- **That codes are unguessable.** That rests on AES, SHA-256 and the design
  of the ciphers. The proofs treat the round functions as unknown functions:
  the theorems would hold with a bad one too.
- **The Ruby and SQL code, and the rest of the Rust.** The proofs are about a
  model, written in Lean. For the Rust version's Feistel rounds, cycle
  walking, formats, and the steps from an id to a code and back,
  [`rust/`](rust/) proves that the crate's own source matches it. For the
  rest, the model also runs: `vectors` gives it real keys and compares it
  with the answers the Ruby version wrote for the Rust version's tests,
  NIST's samples included, and [`compare/`](../compare/) does the same with
  random settings.
- **The canonical form of a typed code** (`normalize`).

## Running them

Install [Lean](https://lean-lang.org/install/), then in this folder:

```sh
lake build          # checks every proof
lake exe vectors    # runs the model against ../rust/tests/vectors
```

There are no dependencies. `Audit.lean` stops the build if a theorem rests on
anything but Lean's three standard axioms, so an unfinished proof can't slip
in.
