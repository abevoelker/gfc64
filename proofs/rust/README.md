# The Rust code and the model

The proofs in the folder above are about a model. These are about the Rust
crate's own source: `rust/src/proved.rs`, which holds the Feistel cipher's
rounds, cycle walking, and the writing and reading of codes. The crate runs
it for every code.

[Aeneas](https://github.com/AeneasVerif/aeneas) puts that file into Lean, as
[`Translated.lean`](Translated.lean). [`RustProofs.lean`](RustProofs.lean)
(the ciphers) and [`RustFormat.lean`](RustFormat.lean) (formats) prove that
it gives what the model gives:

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

Each also says that the code finishes, and that nothing in it overflows or
panics. The ones about ciphers hold for every key, number of rounds and width
up to 64 bits; the ones about codes for every format the model accepts whose
codes fit in memory. As in the model, reading back needs a separator made of
characters outside the alphabet.

## What it rests on

- **Aeneas, and the Rust compiler.** Aeneas's translation is trusted, not
  proved here.
- **The code around it.** The theorems take for granted that the round
  function (AES) and one pass of FF1 answer without panicking, the same way
  each time, and that FF1 is one-to-one, which the model proves of its own FF1
  and tests check of the crate's.
- **How a format is set up.** The theorems about codes take for granted that
  the `Layout` the crate hands over has the settings of a format the model
  accepts, and that looking up a typed character answers what the model's
  lookup does. Upper and lower case and look-alikes are settled there, with
  text, Unicode and hash tables, which stay in `rust/src/format.rs`.

The rest of the crate isn't covered: FF1's rounds (which use a big-number
library), the key derivation, building a format from its options, which error
a refused code gets, the strict and canonical forms of codes, and prefixes.
Tests hold those to the Ruby version and the model, on fixed answers and on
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
