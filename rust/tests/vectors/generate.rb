# frozen_string_literal: true

# Writes the vectors this crate is held to, from the Ruby gem in this
# repository: what the gem answers is what the crate must answer.
#
#   ruby rust/tests/vectors/generate.rb      # Ruby 3.0 or newer
#
# Everything random comes from one seeded generator, so running it again
# writes the same files byte for byte. The keys are made up here (or are the
# published examples, where a vector is about refusing them); none is a real
# key.

GEM = File.expand_path("../../../ruby/lib", __dir__)
$LOAD_PATH.unshift(GEM)
require File.join(GEM, "gfc64.rb")
require "json"
require "openssl"

other = $LOADED_FEATURES.grep(%r{/gfc64(/\w+)?\.rb\z}).reject { |file| file.start_with?(GEM) }
abort "these vectors are for the gem in this repository, not #{other.first}" if other.any?

ENV.delete("GFC64_KEY") # the gem would fall back to it
RNG = Random.new(defined?(SEED) ? SEED : 2026_12_14) # compare/random.rb sets its own
OUT = defined?(FOLDER) ? FOLDER : __dir__

def hex(bytes) = bytes.b.unpack1("H*")
def pick(list) = list[RNG.rand(list.size)]

# One made-up key per size; random-looking, never used anywhere.
def random_key(bytes) = RNG.bytes(bytes)

def write(name, sections)
  body = sections.map do |key, rows|
    rows = [rows] unless rows.is_a?(Array)
    "#{key.to_json}: [\n#{rows.map { |row| "  #{JSON.generate(row)}" }.join(",\n")}\n]"
  end
  File.write(File.join(OUT, "#{name}.json"), "{\n#{body.join(",\n")}\n}\n")
  warn format("%-12s %s", name, sections.map { |key, rows| "#{key}=#{rows.is_a?(Array) ? rows.size : 1}" }.join(" ")) unless defined?(FOLDER)
end

# What kind of refusal an error from the gem is; the crate's errors map to the same words.
def kind(error)
  return "check" if error.is_a?(GFC64::Format::Alphabet::CheckError)

  case error.message
  when /published example key/ then "weak_published"
  when /isn't random/ then "weak_not_random"
  when /bits must be an even Integer/ then "bits"
  when /rounds must be a positive/ then "rounds"
  when /key must be 16, 24 or 32 bytes/ then "key_length"
  when /radix must be an Integer from/ then "radix"
  when /length must be an Integer of at least 2/ then "length"
  when /radix\*\*length must be at least/ then "domain"
  when /every digit must be/ then "digit"
  when /no length: given/ then "no_length"
  when /at least 2 distinct characters/ then "alphabet"
  when /exactly one of bits: or length:/, /bits must be a positive Integer/, /length must be a positive Integer/ then "width"
  when /group must be a positive Integer/ then "group"
  when /check: needs an alphabet/ then "check_unsupported"
  when /alias target/ then "alias_target"
  when /the alphabet has both/ then "ambiguous_case"
  when /already reads as/ then "alias_shadows"
  when /expected \d+ characters, got/ then "code_length"
  when /isn't a valid character/ then "character"
  when /is out of range/, /\ANumber must be/ then "range"
  when /isn't in canonical form/ then "not_canonical"
  when /must be 64 hex characters/ then "key_hex"
  else raise "an error this script doesn't know: #{error.class}: #{error.message}"
  end
end

def refused
  yield
  raise "expected a refusal"
rescue ArgumentError => e
  kind(e)
end

# ---- the Feistel cipher ---------------------------------------------------------

def feistel_vectors
  keys = [random_key(32).unpack1("H*"), random_key(32), "k3y!", random_key(100), "clé-ключ-鍵", random_key(1) + random_key(2) * 8]
  tweaks = [nil, "", "invoices", "customers.id", RNG.bytes(40), "tweak-é", "\0"]
  rounds = [nil, 1, 2, 3, 10, 300]
  cases = []
  add = lambda do |key, bits, round_count, tweak, insecure: false|
    gfc = GFC64.new(key, bits: bits, rounds: round_count, tweak: tweak, insecure_test_key: insecure)
    max = 2**bits - 1
    numbers = ([0, 1, max - 1, max] + Array.new(4) { RNG.rand(max + 1) }).uniq
    pairs = numbers.map do |n|
      c = gfc.encrypt(n)
      raise "decrypt" unless gfc.decrypt(c) == n

      [n.to_s, c.to_s]
    end
    cases << { key: hex(key), bits: bits, rounds: round_count, effective_rounds: gfc.rounds, tweak: tweak && hex(tweak), insecure: insecure, pairs: pairs }
  end

  (16..64).step(2).each_with_index do |bits, w|
    if [16, 40, 64].include?(bits)
      tweaks.each_with_index { |tweak, t| rounds.each_with_index { |r, i| add.call(keys[(w + t + i) % keys.size], bits, r, tweak) } }
    else
      tweaks.each_with_index do |tweak, t|
        add.call(keys[(w + t) % keys.size], bits, nil, tweak)
        add.call(keys[(w + t + 1) % keys.size], bits, rounds[1 + (w + t) % (rounds.size - 1)], tweak)
      end
    end
  end
  # Every key with and without a tweak at the three main widths (the rotation above doesn't pair them all).
  keys.each { |key| [16, 40, 64].each { |bits| [nil, "t"].each { |tweak| add.call(key, bits, nil, tweak) } } }
  # Keys the gem only takes in tests.
  [GFC64::Keys::README_KEY, "", "aaaaaaaa", "abababab"].each do |key|
    [[64, nil], [40, nil], [40, "invoices"], [16, ""]].each { |bits, tweak| add.call(key, bits, nil, tweak, insecure: true) }
  end

  good = keys[0]
  errors = []
  [0, 8, 14, 15, 17, 63, 65, 66, 128].each { |bits| errors << { key: hex(good), bits: bits, error: refused { GFC64.new(good, bits: bits) } } }
  errors << { key: hex(good), bits: 40, rounds: 0, error: refused { GFC64.new(good, bits: 40, rounds: 0) } }
  [GFC64::Keys::README_KEY, GFC64::Keys::README_KEY.upcase, "", "kkkkkkkkkkkkkkkkkkkkkkkkkkkkkkkk", "abababab"].each do |key|
    errors << { key: hex(key), bits: 64, error: refused { GFC64.new(key) } }
  end
  [16, 40, 62].each do |bits|
    gfc = GFC64.new(good, bits: bits)
    [2**bits, 2**bits + 1, 2**64 - 1].each do |n|
      errors << { key: hex(good), bits: bits, encrypt: n.to_s, error: refused { gfc.encrypt(n) } }
      errors << { key: hex(good), bits: bits, decrypt: n.to_s, error: refused { gfc.decrypt(n) } }
    end
  end
  { cases: cases, errors: errors }
end

# ---- FF1 ------------------------------------------------------------------------

def min_length(radix)
  len = 2
  len += 1 while radix**len < 1_000_000
  len
end

def ff1_vectors
  keys = [random_key(16), random_key(24), random_key(32)]
  tweaks = ["", "invoices.number", "t", RNG.bytes(7), RNG.bytes(15), RNG.bytes(16), RNG.bytes(17), RNG.bytes(33), "\0" * 5]
  digits = []
  count = 0
  add = lambda do |radix, plain, tweak: nil, call_tweak: nil, key: nil|
    count += 1
    key ||= keys[count % 3]
    tweak ||= tweaks[count % tweaks.size]
    ff1 = GFC64::FF1.new(key, radix: radix, tweak: tweak)
    cipher = ff1.encrypt_digits(plain, tweak: call_tweak)
    raise "decrypt" unless ff1.decrypt_digits(cipher, tweak: call_tweak) == plain
    raise "same length" unless cipher.size == plain.size

    digits << { key: hex(key), radix: radix, tweak: hex(tweak), call_tweak: call_tweak && hex(call_tweak), plain: plain, cipher: cipher }
  end
  random_digits = ->(radix, length) { Array.new(length) { RNG.rand(radix) } }

  long = { 2 => [127, 128, 512, 513, 1000, 1025], 10 => [57, 58, 59, 77, 513, 600], 36 => [19, 37, 74, 255, 256], 256 => [25, 26, 57, 58, 512],
           65_536 => [13, 14, 15, 16, 17, 29, 30, 57, 58, 64, 511, 512, 515] }
  [2, 3, 4, 7, 10, 16, 26, 31, 32, 36, 58, 62, 64, 85, 255, 256, 257, 1000, 1024, 4096, 65_535, 65_536].each do |radix|
    min = min_length(radix)
    lengths = (min..min + 4).to_a + [20, 21, 33, 40].select { |l| l > min + 4 } + long.fetch(radix, [])
    lengths.uniq.each do |length|
      add.call(radix, random_digits.call(radix, length))
      add.call(radix, random_digits.call(radix, length), call_tweak: pick(tweaks))
      add.call(radix, Array.new(length, 0))
      add.call(radix, Array.new(length, radix - 1))
    end
  end
  # Every tweak length around the block boundaries, at an even and an odd length, with each key size.
  (0..50).each do |size|
    add.call(10, random_digits.call(10, 10), tweak: RNG.bytes(size), key: keys[size % 3])
    add.call(32, random_digits.call(32, 9), tweak: RNG.bytes(size), key: keys[(size + 1) % 3])
    add.call(65_536, random_digits.call(65_536, 5), tweak: "", call_tweak: RNG.bytes(size), key: keys[(size + 2) % 3])
  end
  add.call(10, random_digits.call(10, 12), tweak: RNG.bytes(300))
  # Every key size at each of a few shapes.
  keys.each { |key| [[10, 6], [32, 8], [36, 19], [65_536, 40]].each { |radix, length| add.call(radix, random_digits.call(radix, length), key: key, tweak: "same") } }

  numbers = []
  [[32, 8], [10, 6], [10, 38], [2, 20], [2, 128], [65_536, 8], [58, 7], [36, 10], [3, 13], [255, 3], [1000, 2], [65_536, 2], [16, 32], [7, 45]].each_with_index do |(radix, length), i|
    max = radix**length - 1
    raise "too wide for the crate's whole numbers" if max >= 2**128

    key = keys[i % 3]
    tweak = tweaks[i % tweaks.size]
    ff1 = GFC64::FF1.new(key, radix: radix, length: length, tweak: tweak)
    ([0, 1, 2, 42, max - 1, max] + Array.new(6) { RNG.rand(max + 1) }).uniq.each_with_index do |n, j|
      call_tweak = j.odd? ? nil : pick([nil, "other", RNG.bytes(20)])
      c = ff1.encrypt(n, tweak: call_tweak)
      raise "decrypt" unless ff1.decrypt(c, tweak: call_tweak) == n

      numbers << { key: hex(key), radix: radix, length: length, tweak: hex(tweak), call_tweak: call_tweak && hex(call_tweak), domain_size: ff1.domain_size.to_s,
                   plain: n.to_s, cipher: c.to_s }
    end
  end

  good = keys[2]
  errors = []
  [0, 1, 15, 17, 23, 25, 31, 33, 64].each { |size| key = RNG.bytes(size); errors << { key: hex(key), radix: 10, length: 6, error: refused { GFC64::FF1.new(key, radix: 10, length: 6) } } }
  GFC64::Keys::NIST_FF1_KEYS.each do |nist|
    raw = [nist].pack("H*")
    errors << { key: hex(raw), radix: 10, length: 10, error: refused { GFC64::FF1.new(raw, radix: 10, length: 10) } }
  end
  # NIST's AES-128 key written as 32 hex characters is 32 bytes, so it's a possible AES-256 key; and keys that aren't random.
  [GFC64::Keys::NIST_FF1_KEYS[0], GFC64::Keys::NIST_FF1_KEYS[0].downcase, [GFC64::Keys::README_KEY].pack("H*"), "k" * 16, "ab" * 12, "\0" * 32].each do |key|
    errors << { key: hex(key), radix: 10, length: 10, error: refused { GFC64::FF1.new(key, radix: 10, length: 10) } }
  end
  [0, 1, 65_537, 100_000].each { |radix| errors << { key: hex(good), radix: radix, length: 30, error: refused { GFC64::FF1.new(good, radix: radix, length: 30) } } }
  [[10, 0], [10, 1], [65_536, 1], [10, 5], [2, 19], [999, 2], [99, 3], [65_535, 1]].each do |radix, length|
    errors << { key: hex(good), radix: radix, length: length, error: refused { GFC64::FF1.new(good, radix: radix, length: length) } }
  end
  # The edges that are allowed, for the same check the other way.
  allowed = [[10, 6], [2, 20], [1000, 2], [100, 3], [65_536, 2], [2, 1000]].map do |radix, length|
    GFC64::FF1.new(good, radix: radix, length: length)
    { key: hex(good), radix: radix, length: length }
  end
  ten = GFC64::FF1.new(good, radix: 10, length: 6)
  [[1, 2, 3, 4, 5], [1], [], [1, 2, 3, 4, 5, 10], [10, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 65_535]].each do |plain|
    errors << { key: hex(good), radix: 10, length: 6, encrypt_digits: plain, error: refused { ten.encrypt_digits(plain) } }
    errors << { key: hex(good), radix: 10, length: 6, decrypt_digits: plain, error: refused { ten.decrypt_digits(plain) } }
  end
  [1_000_000, 1_000_001, 2**64].each do |n|
    errors << { key: hex(good), radix: 10, length: 6, encrypt: n.to_s, error: refused { ten.encrypt(n) } }
    errors << { key: hex(good), radix: 10, length: 6, decrypt: n.to_s, error: refused { ten.decrypt(n) } }
  end
  open_length = GFC64::FF1.new(good, radix: 10)
  errors << { key: hex(good), radix: 10, length: nil, encrypt: "5", error: refused { open_length.encrypt(5) } }
  errors << { key: hex(good), radix: 10, length: nil, decrypt: "5", error: refused { open_length.decrypt(5) } }

  # NIST SP 800-38G's FF1 samples as the gem computes them (the crate's tests/nist.rs has them from the standard).
  nist = [[10, "", "0123456789"], [10, "9876543210", "0123456789"], [36, "7777pqrs777", "0123456789abcdefghi"]].flat_map do |radix, tweak, plain|
    GFC64::Keys::NIST_FF1_KEYS.map do |key|
      ff1 = GFC64::FF1.new([key].pack("H*"), radix: radix, tweak: tweak, insecure_test_key: true)
      { key: key.downcase, radix: radix, tweak: tweak, plain: plain, cipher: ff1.encrypt_digits(plain.chars.map { |c| c.to_i(36) }).map { |d| d.to_s(36) }.join }
    end
  end

  { digits: digits, numbers: numbers, errors: errors, allowed: allowed, nist: nist }
end

# ---- formats --------------------------------------------------------------------

PRESETS = { "crockford32" => GFC64::Format::Crockford32, "base58" => GFC64::Format::Base58, "decimal" => GFC64::Format::Decimal }.freeze

# A format's options as the crate's tests read them, and the gem's formatter for them.
def describe(preset: nil, alphabet: nil, **options)
  given = { bits: nil, length: nil, case_sensitive: true, aliases: {}, group: nil, separator: "-", ignore: " -", check: false }.merge(options)
  fmt =
    if preset
      PRESETS.fetch(preset).new(**options)
    else
      GFC64::Format::Alphabet.new(alphabet, **options)
    end
  given.merge!(case_sensitive: false, aliases: { "O" => "0", "I" => "1", "L" => "1" }) if preset == "crockford32"
  given[:aliases] = given[:aliases].to_a
  [{ preset: preset, alphabet: alphabet || fmt.alphabet }.merge(given), fmt]
end

def outcome
  yield.to_s
rescue ArgumentError => e
  "!#{kind(e)}"
end

STRANGERS = ["!", "U", "u", "é", "€", "ı", "ſ", "K", "ß", "_", ".", "\t", " ", "0", "O", "l", "😀"].freeze

def typed_variants(fmt, code, aliases)
  chars = code.chars
  alphabet = fmt.alphabet.chars
  at = RNG.rand(chars.size)
  swap = RNG.rand([chars.size - 1, 1].max)
  out = [code, code.downcase, code.upcase, code.swapcase, " #{code} ", "\t#{code}\n", chars.join(" "), chars.join("-"), code.delete(" -"), code.tr("-", " "),
         code.delete(fmt.separator.to_s), code[0...-1], code + code[-1], code + alphabet[0], alphabet[-1] + code, code.reverse, code * 2]
  # One wrong character, and two neighbours swapped.
  out << chars.dup.tap { |c| c[at] = (alphabet - [c[at]]).then { |others| others[RNG.rand(others.size)] } }.join
  out << chars.dup.tap { |c| c[swap], c[swap + 1] = c[swap + 1], c[swap] if c[swap + 1] }.join
  # A look-alike in place of what it stands for.
  aliases.each { |from, to| out << code.sub(to, from) << code.sub(to, from.downcase) << code.gsub(to, from) }
  # A character from outside, in place of one and added to the end.
  3.times do
    stranger = pick(STRANGERS)
    out << chars.dup.tap { |c| c[RNG.rand(c.size)] = stranger }.join << code + stranger << stranger + code
  end
  out
end

def format_case(description, fmt)
  max = fmt.max
  numbers = ([0, 1, max / 2, max - 1, max] + Array.new(3) { RNG.rand(max + 1) }).select { |n| n.between?(0, max) }.uniq
  encodes = numbers.map { |n| [n.to_s, fmt.encode(n)] }
  alphabet = fmt.alphabet.chars
  inputs = encodes.flat_map { |_, code| typed_variants(fmt, code, description[:aliases]) }
  # The largest string of the right length, which may be past the largest number; and the edges of the length.
  inputs += [alphabet[-1] * fmt.code_length, alphabet[-1] * fmt.length, alphabet[0] * fmt.code_length, alphabet[0] * (fmt.code_length + 1), "", " ", "-", fmt.separator.to_s]
  typed = inputs.uniq.map do |input|
    [input, outcome { fmt.decode(input) }, outcome { fmt.decode(input, strict: true) }, fmt.normalize(input), fmt.canonical?(input), fmt.valid?(input), fmt.valid?(input, strict: true)]
  end
  { options: description, radix: fmt.radix, bits: fmt.bits, length: fmt.length, code_length: fmt.code_length, max: max.to_s, check: fmt.check?,
    encodes: encodes, over: [(max + 1).to_s, outcome { fmt.encode(max + 1) }], typed: typed }
end

GF_ALPHABETS = {
  4 => "ACGT",
  8 => "01234567",
  16 => "0123456789abcdef",
  32 => "ybndrfg8ejkmcpqxot1uwisza345h769",
  64 => "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_",
  128 => (0x100...0x180).map { |cp| [cp].pack("U") }.join,
  256 => (0x4E00...0x4F00).map { |cp| [cp].pack("U") }.join
}.freeze

# Options no format can be made from, and why.
def format_refused(preset: nil, alphabet: nil, **options)
  given = { preset: preset, alphabet: alphabet, bits: nil, length: nil, case_sensitive: true, aliases: [], group: nil, separator: "-", ignore: " -", check: false }
          .merge(options).merge(aliases: options.fetch(:aliases, {}).to_a)
  error = refused { preset ? PRESETS.fetch(preset).new(**options) : GFC64::Format::Alphabet.new(alphabet, **options) }
  { options: given, error: error }
end

def format_vectors
  crockford_aliases = { "O" => "0", "I" => "1", "L" => "1" }
  specs = []
  spec = ->(**options) { specs << options }

  spec.call(preset: "crockford32", bits: 40)
  spec.call(preset: "crockford32", length: 8)
  spec.call(preset: "crockford32", length: 8, group: 4)
  spec.call(preset: "crockford32", length: 8, group: [4, 5], check: true)
  spec.call(preset: "crockford32", length: 8, check: true)
  spec.call(preset: "crockford32", bits: 64, group: [3, 2, 4], separator: " ")
  spec.call(preset: "crockford32", length: 12, check: true, group: 5, separator: "--")
  spec.call(preset: "crockford32", bits: 16, check: true, group: 1)
  spec.call(preset: "crockford32", bits: 1)
  spec.call(preset: "crockford32", length: 1, check: true)
  spec.call(preset: "crockford32", bits: 128, group: [8], separator: ":")
  spec.call(preset: "crockford32", bits: 127, check: true)
  spec.call(preset: "crockford32", length: 25, group: 5, check: true)
  spec.call(preset: "crockford32", bits: 41)
  spec.call(preset: "crockford32", length: 8, group: 100)
  spec.call(preset: "crockford32", length: 8, group: [1, 2], separator: "")
  spec.call(preset: "base58", bits: 40)
  spec.call(preset: "base58", bits: 64)
  spec.call(preset: "base58", length: 7)
  spec.call(preset: "base58", length: 10, group: 5)
  spec.call(preset: "base58", bits: 128, group: [6, 4], separator: "_")
  spec.call(preset: "base58", bits: 24, separator: "1", group: 2)
  spec.call(preset: "decimal", bits: 40)
  spec.call(preset: "decimal", length: 6, group: 3, separator: " ")
  spec.call(preset: "decimal", length: 13, group: [1, 3, 3, 4])
  spec.call(preset: "decimal", length: 4, group: 2, separator: "")
  spec.call(preset: "decimal", bits: 64, group: 4, separator: ".")
  spec.call(preset: "decimal", length: 38)
  spec.call(preset: "decimal", bits: 128, group: 3, separator: ",")

  GF_ALPHABETS.each do |size, alphabet|
    field = size.bit_length - 1
    spec.call(alphabet: alphabet, length: 3, check: true)
    spec.call(alphabet: alphabet, length: 6, check: true, group: [2, 3], separator: "/")
    spec.call(alphabet: alphabet, bits: field * 5, check: true, group: 3, separator: " ")
    spec.call(alphabet: alphabet, bits: (field * 4) + 1, check: true)
    spec.call(alphabet: alphabet, length: 4)
    spec.call(alphabet: alphabet, length: 9, check: true, ignore: " .", separator: ".", group: 3)
  end
  # 64 characters with "-" among them: the default separator and ignore list can't drop it on input.
  spec.call(alphabet: GF_ALPHABETS[64], length: 8, group: 4, check: true)
  spec.call(alphabet: GF_ALPHABETS[64], length: 8, group: 4, separator: "_")
  spec.call(alphabet: "0123456789abcdef", length: 8, case_sensitive: false, aliases: { "o" => "0", "l" => "1" }, check: true, group: 4)
  spec.call(alphabet: "0123456789ABCDEF", bits: 32, case_sensitive: false, aliases: { "O" => "0", "Q" => "O", "I" => "1" })
  spec.call(alphabet: "0123456789ABCDEF", bits: 32, aliases: { "O" => "0", "o" => "0" }, check: true)
  spec.call(alphabet: "01AB", length: 10, case_sensitive: false, aliases: { "a" => "A", "o" => "0", "O" => "0" }) # aliases that change nothing
  spec.call(alphabet: "αβγδεζηθ", length: 7, case_sensitive: false, check: true, group: [3, 4])
  spec.call(alphabet: "ΑΒΓΔΕΖΗΘ", length: 7, case_sensitive: false, aliases: { "A" => "Α", "B" => "Β" }, check: true)
  spec.call(alphabet: "ßabc", length: 10, case_sensitive: false, check: true)
  spec.call(alphabet: "ab", bits: 20)
  spec.call(alphabet: "ab", length: 20, group: 5, separator: " ")
  spec.call(alphabet: " -", length: 8)
  spec.call(alphabet: "abcdefghijklmnopqrstuvwxyz", length: 5, case_sensitive: false, ignore: " -_.,;:/|")
  spec.call(alphabet: "abcdefghijklmnopqrstuvwxyz", bits: 40, ignore: "")
  spec.call(alphabet: "23456789BCDFGHJKMNPQRTVWXZ", length: 8, case_sensitive: false, group: 4, aliases: { "S" => "5", "s" => "5" }, separator: "·", ignore: " -·")
  spec.call(alphabet: "0123456789ABCDEFGHJKMNPQRSTVWXYZ*~$=U", length: 6, case_sensitive: false, aliases: crockford_aliases)
  spec.call(alphabet: (0x1F600...0x1F620).map { |cp| [cp].pack("U") }.join, length: 4, check: true, group: 2)

  cases = specs.map { |options| format_case(*describe(**options)) }

  bad = []
  refuse = ->(**options) { bad << format_refused(**options) }
  refuse.call(alphabet: "", length: 4)
  refuse.call(alphabet: "a", length: 4)
  refuse.call(alphabet: "aa", length: 4)
  refuse.call(alphabet: "abca", length: 4)
  refuse.call(alphabet: "ab")
  refuse.call(alphabet: "ab", bits: 8, length: 8)
  refuse.call(alphabet: "ab", bits: 0)
  refuse.call(alphabet: "ab", length: 0)
  refuse.call(preset: "crockford32")
  refuse.call(preset: "base58", bits: 40, length: 7)
  refuse.call(preset: "decimal", length: 6, group: 0)
  refuse.call(preset: "decimal", length: 6, group: [])
  refuse.call(preset: "decimal", length: 6, group: [3, 0])
  refuse.call(alphabet: "ab", length: 8, check: true)
  refuse.call(alphabet: "abc", length: 8, check: true)
  refuse.call(alphabet: "0123456789", length: 8, check: true)
  refuse.call(alphabet: GFC64::Format::Base58::ALPHABET, length: 8, check: true)
  refuse.call(alphabet: (0x4E00...0x5000).map { |cp| [cp].pack("U") }.join, length: 8, check: true)
  refuse.call(alphabet: "0123456789", length: 8, aliases: { "O" => "Q" })
  refuse.call(alphabet: "0123456789", length: 8, aliases: { "O" => "0", "I" => "L" })
  refuse.call(alphabet: "abcd", length: 8, aliases: { "x" => "A" })
  refuse.call(alphabet: "aAbB", length: 2, case_sensitive: false)
  refuse.call(alphabet: "abcdB", length: 4, case_sensitive: false)
  refuse.call(alphabet: "0123", length: 3, aliases: { "1" => "2" })
  refuse.call(alphabet: "ABCD", length: 3, case_sensitive: false, aliases: { "a" => "B" })
  refuse.call(alphabet: "01AB", length: 3, case_sensitive: false, aliases: { "o" => "0", "O" => "1" })

  { cases: cases, refused: bad }
end

# ---- keys -----------------------------------------------------------------------

def key_vectors
  readme = GFC64::Keys::README_KEY
  nist = GFC64::Keys::NIST_FF1_KEYS
  keys = [readme, readme.upcase, readme.capitalize, [readme].pack("H*"), readme[0, 63], readme + "0", " #{readme}"] +
         nist + nist.map(&:downcase) + nist.map { |h| [h].pack("H*") } + nist.map { |h| h.downcase.swapcase.sub("b", "B") } +
         ["", "k", "k" * 32, "kj" * 16, "kkj", "abc", "abcabcabc", "\0" * 16, "\0\xFF".b * 8, "\0\x01\x02".b, RNG.bytes(16), RNG.bytes(24), RNG.bytes(32),
          RNG.bytes(32).unpack1("H*"), "aab", "ab", "a"]
  rows = keys.map do |key|
    verdict =
      begin
        GFC64::Keys.check!(key, false)
        "ok"
      rescue ArgumentError => e
        kind(e)
      end
    GFC64::Keys.check!(key, true) # never raises
    { key: hex(key), verdict: verdict }
  end
  { keys: rows }
end

# ---- has_code and has_public_id ---------------------------------------------------

def model(table, &declaration)
  Class.new do
    include GFC64::Model
    define_singleton_method(:table_name) { table }
    define_singleton_method(:name) { "Model" }
    class_eval(&declaration)
  end
end

def code_typed(code, prefix, format_code)
  core = prefix.gsub(/[^[:alnum:]]/, "")
  variants = [code, code.downcase, code.upcase, " #{code} ", "\t#{code}\r\n", "\0#{code}\0", " #{code}", format_code, format_code.downcase, " #{format_code}",
              "#{prefix.downcase}#{format_code}", "#{prefix.swapcase}#{format_code.downcase}", "#{prefix}#{prefix}#{format_code}", "#{prefix} #{format_code}",
              "#{core}#{format_code}", "#{core} #{format_code.tr('-', ' ')}", "#{core.downcase} #{format_code.downcase}", "#{core}-#{format_code}",
              "#{prefix[0...-1]}#{format_code}", "#{prefix}#{format_code[0...-1]}", "#{prefix}#{format_code}#{format_code[-1]}", "XYZ-#{format_code}", "#{format_code}#{prefix}",
              code.delete("- "), code.chars.join(" "), prefix, core, "", " ", code.reverse]
  chars = format_code.chars
  at = RNG.rand(chars.size)
  variants << prefix + chars.dup.tap { |c| c[at] = c[at] == "7" ? "8" : "7" }.join
  variants.uniq
end

# What the Rails helper declared by `d` makes of some ids, and of codes typed in many ways.
def code_case(d)
  description, fmt = d[:format]
  key = d[:key] || RNG.bytes(32).unpack1("H*")
  cipher = d[:cipher] || (d[:kind] == "code" ? :ff1 : :feistel)
  GFC64.configure { |c| c.key = key }
  column = d[:column]&.to_sym
  options = { format: fmt, prefix: d[:prefix], cipher: cipher }
  options[:tweak] = d[:tweak] if d.key?(:tweak)
  klass =
    if d[:kind] == "code"
      model(d[:table]) { has_code column, **options }
    else
      model(d[:table]) { has_public_id bits: d[:bits], **options }
    end
  tweak = d.key?(:tweak) ? d[:tweak] : (d[:kind] == "code" ? "#{d[:table]}.#{d[:column]}" : d[:table])
  tweak = nil if tweak == false
  encode = ->(id) { d[:kind] == "code" ? klass.generate_code(column, id) : klass.encode_public_id(id) }
  largest = cipher == :ff1 ? fmt.max : 2**(d[:kind] == "code" ? fmt.bits : d[:bits]) - 1
  ids = (d[:ids] || ([0, 1, 2, 3, 42, 1042, largest - 1, largest] + Array.new(4) { RNG.rand(largest + 1) })).select { |id| id <= largest }.uniq
  pairs = ids.map { |id| [id.to_s, encode.call(id)] }
  inputs = pairs.first(5).flat_map { |_, code| code_typed(code, d[:prefix], code[d[:prefix].length..]) }
  inputs += [fmt.encode(fmt.max), d[:prefix] + fmt.encode(fmt.max), fmt.alphabet[-1] * fmt.code_length]
  typed = inputs.uniq.map do |input|
    if d[:kind] == "code"
      normal = klass.normalize_code(column, input)
      value = klass.code_sequence_value(column, input)
      strict = normal == input ? value : nil
      [input, normal, value&.to_s, strict&.to_s]
    else
      [input, klass.canonical_public_id(input), klass.decode_public_id(input)&.to_s, klass.decode_public_id(input, strict: true)&.to_s]
    end
  end
  over = refused { encode.call(largest + 1) }
  { kind: d[:kind], note: d[:note], key: key, tweak: tweak, prefix: d[:prefix], cipher: cipher.to_s, bits: d[:kind] == "public_id" ? d[:bits] : nil, format: description,
    largest: largest.to_s, over: over, ids: pairs, typed: typed }
end

def codes_vectors
  phrase = "gfc64 test vectors: a fixed key, used nowhere"
  made_up = -> { RNG.bytes(32).unpack1("H*") }
  crockford = ->(**o) { describe(preset: "crockford32", **o) }
  declarations = [
    # A key that never changes, whatever else here does.
    { kind: "code", key: OpenSSL::Digest::SHA256.hexdigest(phrase), note: "fixed-key", table: "invoices", column: "number", prefix: "INV-",
      format: crockford.call(length: 8, group: [4, 5], check: true), ids: [1, 2, 3, 10, 100, 1000, 123_456, 2**40 - 1] },
    { kind: "code", table: "invoices", column: "number", prefix: "APP-", format: crockford.call(length: 8, group: 4) },
    { kind: "code", table: "orders", column: "code", prefix: "", tweak: "orders-v2", format: describe(preset: "decimal", length: 9, group: 3) },
    { kind: "code", table: "tickets", column: "ref", prefix: "T-", cipher: :feistel, format: crockford.call(length: 8) },
    { kind: "code", table: "tickets", column: "ref", prefix: "T", cipher: :feistel, format: crockford.call(bits: 40, group: 4, check: true) },
    { kind: "code", table: "things", column: "code", prefix: "№-", format: describe(alphabet: "0123456789ABCDEFGHJKMNPQRSTVWXY", length: 8, case_sensitive: false) },
    { kind: "code", table: "things", column: "code", prefix: "Réf ", format: describe(alphabet: "0123456789ABCDEFGHJKMNPQRSTVWXY", length: 8, case_sensitive: false, group: 4) },
    { kind: "code", table: "a", column: "b", prefix: "A1-", format: crockford.call(length: 6, check: true) },
    { kind: "code", table: "a", column: "b", prefix: "--", format: crockford.call(length: 6) },
    { kind: "code", table: "a", column: "b", prefix: "ab", format: describe(alphabet: "abcdefghijklmnopqrstuvwxyz", length: 6) },
    { kind: "code", table: "a", column: "b", prefix: "0-", tweak: "", format: describe(preset: "decimal", length: 6) },
    { kind: "code", table: "wide", column: "code", prefix: "W", format: describe(preset: "base58", length: 12, group: 4) },
    { kind: "code", table: "words", column: "code", prefix: "", cipher: :feistel, format: describe(alphabet: GF_ALPHABETS[256], length: 4, check: true) },
    { kind: "public_id", table: "customers", prefix: "", bits: 40, format: describe(preset: "base58", bits: 40) },
    { kind: "public_id", table: "invoices", prefix: "INV-", cipher: :ff1, bits: 64, format: crockford.call(length: 8, group: 4) },
    { kind: "public_id", table: "customers", prefix: "c_", bits: 64, tweak: false, format: describe(preset: "decimal", length: 20) },
    { kind: "public_id", table: "customers", prefix: "", bits: 24, tweak: "people", format: crockford.call(bits: 25) },
    { kind: "public_id", table: "customers", prefix: "ID", cipher: :ff1, bits: 64, tweak: false, format: describe(preset: "decimal", length: 8, group: 4, separator: " ") },
    { kind: "public_id", table: "customers", prefix: "", bits: 16, format: describe(alphabet: "0123456789abcdef", bits: 16, case_sensitive: false) },
    # FF1 in formats that hold fewer values than their characters could write (cycle walking).
    { kind: "code", table: "customers", column: "code", prefix: "B-", format: describe(preset: "base58", bits: 40) },
    { kind: "code", table: "customers", column: "code", prefix: "", format: describe(preset: "decimal", bits: 40, group: 4) },
    { kind: "code", table: "customers", column: "code", prefix: "C", format: crockford.call(bits: 38, check: true) },
    { kind: "code", table: "customers", column: "code", prefix: "", format: describe(preset: "base58", bits: 122) },
    { kind: "public_id", table: "customers", prefix: "", cipher: :ff1, bits: 64, format: describe(preset: "base58", bits: 24) }
  ]
  cases = declarations.map { |d| code_case(d) }

  refusals = []
  good = made_up.call
  ["", "abc", good[0, 63], "#{good}0", "#{good[0, 63]}g", " #{good[0, 62]} ", "#{good[0, 63]}\n"].each do |key|
    GFC64.configure { |c| c.key = key }
    fmt = GFC64::Format::Crockford32.new(length: 8)
    error =
      begin
        model("t") { has_code :c, format: fmt }.generate_code(:c, 1)
        raise "expected a refusal"
      rescue GFC64::KeyMissing
        "key_hex"
      rescue ArgumentError => e
        kind(e)
      end
    refusals << { key: key, error: error }
  end
  [GFC64::Keys::README_KEY, GFC64::Keys::README_KEY.upcase, "ab" * 32, GFC64::Keys::NIST_FF1_KEYS[2]].each do |key|
    GFC64.configure { |c| c.key = key }
    fmt = GFC64::Format::Crockford32.new(length: 8)
    %i[ff1 feistel].each do |cipher|
      refusals << { key: key, cipher: cipher.to_s, error: refused { model("t") { has_code :c, format: fmt, cipher: cipher }.generate_code(:c, 1) } }
    end
  end
  GFC64.configure { |c| c.key = good }
  # An upper-case key is the same FF1 key (the same bytes) but another Feistel key (other characters).
  upper = %i[ff1 feistel].map do |cipher|
    fmt = GFC64::Format::Crockford32.new(length: 8)
    codes = [good, good.upcase].map do |key|
      GFC64.configure { |c| c.key = key }
      model("t") { has_code :c, format: fmt, cipher: cipher }.generate_code(:c, 7)
    end
    { key: good, cipher: cipher.to_s, tweak: "t.c", lower: codes[0], upper: codes[1] }
  end
  { cases: cases, refused: refusals, upper_case_keys: upper }
end

# ---- what the crate doesn't hold --------------------------------------------------

# The crate's whole numbers stop at 128 bits; Ruby's don't.
def divergences
  wide = GFC64::Format::Crockford32.new(length: 26)
  ff1 = GFC64::FF1.new(RNG.bytes(16), radix: 10, length: 39)
  GFC64.configure { |c| c.key = RNG.bytes(32).unpack1("H*") }
  loose = model("t") { has_code :c, format: GFC64::Format::Base58.new(bits: 128) }
  raise "reads back" unless loose.code_sequence_value(:c, loose.generate_code(:c, 1)) == 1

  {
    wider_than_128_bits: [
      { options: { preset: "crockford32", length: 26 }, gem_max: wide.max.to_s, gem_encode_max: wide.encode(wide.max) },
      { options: { preset: "decimal", length: 39 }, gem_max: GFC64::Format::Decimal.new(length: 39).max.to_s },
      { options: { preset: "base58", bits: 129 }, gem_max: GFC64::Format::Base58.new(bits: 129).max.to_s }
    ],
    ff1_whole_numbers_wider_than_128_bits: [{ radix: 10, length: 39, gem_encrypts_to_a_number_of_bits: ff1.encrypt(10**39 - 1).bit_length <= 130 }],
    ff1_characters_wider_than_128_bits: [{ format: { preset: "base58", bits: 128 }, gem_max: loose.code_cipher(:c).max.to_s }]
  }
end

if __FILE__ == $PROGRAM_NAME
  write("feistel", feistel_vectors)
  write("ff1", ff1_vectors)
  write("format", format_vectors)
  write("keys", key_vectors)
  write("codes", codes_vectors)
  write("divergences", divergences)
end
