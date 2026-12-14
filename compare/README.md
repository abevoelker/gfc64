# Comparing the versions

The Ruby version, the Rust version and the [Lean model](../proofs/) have to
give the same results for the same key. `rust/tests/vectors` holds the last
two to a fixed list of the Ruby version's answers. This folder does it with
settings, keys and numbers picked at random, so every run tries cases nobody
wrote down:

```sh
compare/run              # one round, about 65,000 comparisons
compare/run 20           # 20 rounds
SEED=123 compare/run     # the round with that seed again
```

It needs Ruby 3.0 or newer, Rust and Lean. Each round prints its seed, so a
disagreement can be repeated. GitHub runs some rounds on every push.

What it picks:

- **Feistel cipher:** width, rounds, tweak, keys of 1 to 90 bytes.
- **FF1:** radix, length, tweaks (the cipher's and the call's), key size.
- **Formats:** alphabet, width or length, groups, separator, ignored
  characters, upper and lower case, aliases, check character; and for every
  code, the ways of typing it right and wrong. Options that make no format
  have to be refused for the same reason.
- **Codes:** the Rails helpers' whole path from id to code and back, with
  prefixes. (The Lean model isn't run on prefixes, or on the strict and
  canonical forms.)
