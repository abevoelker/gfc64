# The Rust code and the model

The proofs in the folder above are about a model. These are about the Rust
crate's own source: `rust/src/proved.rs`, the Feistel cipher's rounds and
cycle walking, which the crate runs for every code.

[Aeneas](https://github.com/AeneasVerif/aeneas) puts that file into Lean, as
[`Translated.lean`](Translated.lean). [`RustProofs.lean`](RustProofs.lean)
proves that it gives what the model gives:

| | Theorem |
|---|---|
| `feistel_encrypt` and `feistel_decrypt` give the model's `encrypt` and `decrypt` | `feistel_encrypt_spec`, `feistel_decrypt_spec` |
| Decrypting undoes encrypting | `feistel_round_trip` |
| `walk` always ends, with the number the model's walk gives | `walk_spec` |
| Walking back ends where the walk started | `walk_round_trip` |

Each also says that the code finishes, and that nothing in it overflows or
panics. They hold for every key, number of rounds and width up to 64 bits.

## What it rests on

- **Aeneas, and the Rust compiler.** Aeneas's translation is trusted, not
  proved here.
- **The code around it.** The theorems take for granted that the round
  function (AES) and one pass of FF1 answer without panicking, the same way
  each time, and that FF1 is one-to-one, which the model proves of its own FF1
  and tests check of the crate's.

The rest of the crate isn't covered: FF1's rounds (which use a big-number
library), the key derivation, formats, the check character and prefixes.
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
