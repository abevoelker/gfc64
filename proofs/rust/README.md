# The Rust code and the model

The proofs in the folder above are about a model. These are about the Rust
crate's own source: `rust/src/proved.rs`, which holds the Feistel cipher's
rounds, cycle walking, building a format, writing and reading codes, and the
whole way from an id to a code and back, prefix included. The crate runs it for every code.

[Aeneas](https://github.com/AeneasVerif/aeneas) puts that file into Lean, as
[`Translated.lean`](Translated.lean). [`RustProofs.lean`](RustProofs.lean)
(the ciphers), [`RustFormat.lean`](RustFormat.lean) (codes),
[`RustBuild.lean`](RustBuild.lean) (building a format),
[`RustPrefix.lean`](RustPrefix.lean) (prefixes) and
[`RustCodes.lean`](RustCodes.lean) (ids) prove that it gives what the model
gives:

| | Theorem |
|---|---|
| `feistel_encrypt` and `feistel_decrypt` give the model's `encrypt` and `decrypt` | `feistel_encrypt_spec`, `feistel_decrypt_spec` |
| Decrypting undoes encrypting | `feistel_round_trip` |
| `walk` always ends, with the number the model's walk gives | `walk_spec` |
| Walking back ends where the walk started | `walk_round_trip` |
| `damm` and `polynomial`, the check character, give the model's | `damm_spec`, `polynomial_spec` |
| `write_digits` and `read_digits` give the model's digits and number, or none when it is too large | `write_digits_spec`, `read_digits_spec` |
| `write_code` gives the model's code, with its check character and groups | `write_code_spec` |
| `read_code` gives a number just when the model does, and the same one | `read_code_spec` |
| Every code that `write_code` writes, `read_code` reads back | `code_round_trip` |
| With a check character, `read_code` refuses a valid code with one character wrong, or two different neighbours swapped | `code_single`, `code_swap` |
| The same for two different characters swapped further apart, and for one character mistyped as another in two places, up to the distance in [the model's README](../README.md) | `code_apart`, `code_twin` |
| `build`, when it makes a format, makes the one the model builds from the same options, with the fewest characters for the width or exactly the length asked for | `build_spec` |
| In every format that `build` makes, codes read back | `built_round_trip` |
| `read_typed` reads a typed code as the model does, so it has at most one reading, with the prefix, part of it or none | `read_typed_spec`, `typed_reading` |
| `write_prefixed` gives the model's code after the prefix, and it reads back | `write_prefixed_spec`, `prefixed_round_trip` |
| With the Feistel cipher, every id up to the largest has a code (`write_id`), and it reads back as that id (`read_id`) | `feistel_ids` |
| The same with FF1, walked into the format | `ff1_ids` |
| So no two ids share a code | `ids_distinct` |

Each also says that the code finishes, and that nothing in it overflows or
panics. The ones about ciphers hold for every key, number of rounds and width
up to 64 bits; the ones about codes for every format the model accepts whose
codes fit in memory. As in the model, reading back needs a separator made of
characters outside the alphabet, and behind a prefix it needs one that doesn't
start with white space and an alphabet without any. `build` may refuse options; that it refuses
no more than it should is tested, not proved.

## What it rests on

- **Aeneas, and the Rust compiler.** Aeneas's translation is trusted, not
  proved here.
- **The code around it.** The theorems take for granted that the round
  function (AES) and one pass of FF1 answer without panicking, the same way
  each time, and that a pass of FF1 is what the model's is, which tests check.
- **The table of characters.** `build` fills a table (`Table` in
  `rust/src/format.rs`: a `HashMap` under each character's upper case, when
  case is ignored). The theorems take for granted that it keeps what it is
  given and that a character always has the same upper case, and hold
  whatever that upper case is.
- **The letters of a prefix.** That a character always matches itself. Which
  others match it (either case), and what counts as white space, makes no
  difference to the theorems.
- **What calls it.** `rust/src/codes.rs` hands over the cipher and the
  largest id, after checking that the format has room for the cipher's
  numbers, and puts text into lists of characters and back.

The rest of the crate isn't covered: FF1's rounds (which use a big-number
library), the key derivation, which error a refusal gives, and the strict
and canonical forms of codes. Tests hold those to the Ruby version and the model, on fixed answers and on
random ones (`compare/`).

## Running them

```sh
lake exe cache get    # Lean's maths library, ready-built; about 7 GB unpacked
lake build
```

After a change to `rust/src/proved.rs`, translate it again and mend the
proofs. This needs an Aeneas release,
[nightly-2026.12.14-b89ab1e](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.14-b89ab1e),
and the Rust toolchain named in its `rust-toolchain` file, with `rustc-dev`,
`llvm-tools` and `rust-src`:

```sh
AENEAS=/where/it/was/unpacked ./translate
```

GitHub checks that `Translated.lean` is what `proved.rs` translates to, and
that the proofs hold for it.
