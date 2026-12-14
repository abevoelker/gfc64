# GFC64

Turn sequential database IDs into short, unguessable codes, and back
again, without storing anything extra.

| Instead of | People see |
|---|---|
| `/customers/1` | `/customers/BQZbwjf` |
| `/customers/2` | `/customers/F5WTxhS` |
| invoice 1042 | `APP-TCNH-R99B` |

Each number is encrypted with a secret key into another number of the same
size, then written as a short string. No two IDs ever share a code, and
without the key nobody can work out the next one. The database keeps its
ordinary auto-incrementing IDs and indexes.

(The codes above are illustrations; yours depend on your key.)

## Versions

| Language | Folder | Package | |
|---|---|---|---|
| Ruby | [`ruby/`](ruby/) | [`gfc64` on RubyGems](https://rubygems.org/gems/gfc64) | the ciphers and formats, Rails helpers, and an experimental Postgres version |
| Rust | [`rust/`](rust/) | `gfc64`, not on crates.io yet | the ciphers and formats |

Both give the same results for the same key, so one app can make codes and
another read them. The tests hold them to it: the Rust version has to match
about 24,000 answers written by the Ruby version.

Each folder has its own README, changelog and version number.

## What's inside

- **FF1**, the format-preserving cipher in [NIST SP 800-38G][sp800-38g].
  Both versions pass all nine of NIST's FF1 sample vectors.
- **A [generalized Feistel cipher][paper]** over 16 to 64-bit integers.
  It's faster than FF1, but hasn't been reviewed.
- **Formats** for [Crockford base32][crockford], base58, digits or your own
  alphabet, with forgiving decoding and an optional check character.

A code isn't permission: anyone who has one can use it, so check access as
you would for a plain ID.

## The name

GFC64 stands for "generalized Feistel cipher, 64-bit", which is all the first
version had. That cipher still takes integers of up to 64 bits, the size of
an ordinary database ID. FF1, which is also a Feistel design, goes beyond
that.

## Disclaimer

This code has not been vetted by a security audit or a professional
cryptographer so may be wrong and/or insecure.

## License

This was written with AI tool assistance. If any code mirrors existing
copyrighted works, it was not my intent, and the copyright remains with the
original works. My contributions are MIT licensed.

[paper]: https://web.cs.ucdavis.edu/~rogaway/papers/subset.pdf
[crockford]: https://www.crockford.com/base32.html
[sp800-38g]: https://csrc.nist.gov/pubs/sp/800/38/g/r1/2pd
