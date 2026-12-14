# frozen_string_literal: true

# Has the Ruby version answer for settings, keys and numbers picked at random,
# in the same form as rust/tests/vectors, so that the Rust version and the
# Lean model can be held to them. `compare/run` does all of it.
#
#   ruby compare/random.rb <folder> <seed>      # Ruby 3.0 or newer

FOLDER = ARGV.fetch(0)
SEED = Integer(ARGV.fetch(1))
CASES = Integer(ENV.fetch("CASES", "400"))
require_relative "../rust/tests/vectors/generate"

def chance(share) = RNG.rand < share
def between(low, high) = low + RNG.rand(high - low + 1)
def some_bytes(most) = RNG.bytes(between(0, most))

# Numbers of every size, and the edges.
def numbers_up_to(max, count)
  ([0, max] + Array.new(count) { chance(0.5) ? RNG.rand(max + 1) : RNG.rand(2**between(1, [max.bit_length, 1].max)) }).select { |n| n <= max }.uniq
end

def random_feistel
  bits = between(8, 32) * 2
  rounds = chance(0.4) ? nil : between(1, 24)
  tweak = chance(0.3) ? nil : some_bytes(60)
  key = chance(0.5) ? random_key(32).unpack1("H*") : random_key(between(1, 90))
  gfc = GFC64.new(key, bits: bits, rounds: rounds, tweak: tweak, insecure_test_key: true)
  { key: hex(key), bits: bits, rounds: rounds, effective_rounds: gfc.rounds, tweak: tweak && hex(tweak), insecure: true,
    pairs: numbers_up_to(2**bits - 1, 8).map { |n| [n.to_s, gfc.encrypt(n).to_s] } }
end

# Small bases as often as large ones.
def random_radix = [[(2**(RNG.rand * 16)).round, 2].max, 65_536].min

def random_ff1_digits
  radix = random_radix
  length = min_length(radix) + between(0, chance(0.1) ? 300 : 40)
  key = random_key(pick([16, 24, 32]))
  tweak = some_bytes(70)
  call_tweak = chance(0.5) ? some_bytes(70) : nil
  plain = Array.new(length) { RNG.rand(radix) }
  cipher = GFC64::FF1.new(key, radix: radix, tweak: tweak).encrypt_digits(plain, tweak: call_tweak)
  { key: hex(key), radix: radix, tweak: hex(tweak), call_tweak: call_tweak && hex(call_tweak), plain: plain, cipher: cipher }
end

def random_ff1_numbers
  radix = random_radix
  longest = min_length(radix)
  longest += 1 while radix**(longest + 1) <= 2**128
  length = between(min_length(radix), longest)
  key = random_key(pick([16, 24, 32]))
  tweak = some_bytes(40)
  ff1 = GFC64::FF1.new(key, radix: radix, length: length, tweak: tweak)
  numbers_up_to(radix**length - 1, 4).map do |n|
    { key: hex(key), radix: radix, length: length, tweak: hex(tweak), call_tweak: nil, domain_size: ff1.domain_size.to_s, plain: n.to_s, cipher: ff1.encrypt(n).to_s }
  end
end

LETTERS = [*"0".."9", *"A".."Z", *"a".."z", *"α".."θ", *"Α".."Θ", "-", "_", ".", "*", "~", "$", "=", " "].freeze
SIGNS = ["-", " ", ".", "_", "--", "/", " - ", "", ":"].freeze

def random_alphabet
  size = chance(0.5) ? 2**between(1, 6) : between(2, 60)
  return (0x4E00...0x4E00 + pick([64, 128, 256, 300])).map { |cp| [cp].pack("U") }.join if chance(0.05)

  LETTERS.sample(size, random: RNG).join
end

# Options for a format, most of which can be one and some of which can't.
def random_options(codes: false)
  preset = chance(0.35) ? pick(PRESETS.keys) : nil
  options = {}
  alphabet = preset ? PRESETS.fetch(preset).new(length: 1).alphabet : random_alphabet
  options[:alphabet] = alphabet unless preset
  options[:preset] = preset if preset
  size = alphabet.length
  most = (1..128).take_while { |length| size**length <= 2**(codes ? 127 : 128) }.last
  if chance(0.5)
    options[:length] = between(1, [most, 24].min)
  else
    options[:bits] = between(1, codes ? 120 : 128)
  end
  options[:group] = chance(0.5) ? between(1, 6) : Array.new(between(1, 4)) { between(1, 5) } if chance(0.5)
  options[:separator] = pick(SIGNS) if chance(0.5)
  field = size.between?(4, 256) && (size & (size - 1)).zero?
  options[:check] = true if (preset.nil? || preset == "crockford32") && chance(field ? 0.6 : 0.03)
  return options if preset

  options[:case_sensitive] = false if chance(0.4)
  options[:ignore] = Array.new(between(0, 4)) { pick([" ", "-", ".", "_", "/", ":"]) }.join if chance(0.3)
  options[:aliases] = Array.new(between(1, 4)) { [pick(LETTERS), chance(0.95) ? pick(alphabet.chars) : pick(LETTERS)] }.to_h if chance(0.4)
  options
end

def random_formats
  formats = { cases: [], refused: [] }
  CASES.times do
    options = random_options
    begin
      made = describe(**options)
    rescue ArgumentError
      formats[:refused] << format_refused(**options)
    else
      formats[:cases] << format_case(*made)
    end
  end
  formats
end

def random_code
  loop do
    options = random_options(codes: true)
    description, fmt = describe(**options)
    # These don't always read back, in either version (rust/README.md says so): a separator that the alphabet uses,
    # and an alphabet with a space, which is trimmed from the ends of what is typed.
    next if fmt.separator.chars.any? { |c| fmt.alphabet.include?(c) } || fmt.alphabet.include?(" ")
    next if fmt.radix**fmt.length > 2**128

    declared = { table: pick(%w[invoices orders t]), prefix: pick(["", "INV-", "a_", "T", "No. ", "9-", "ab-CD-"]), format: [description, fmt] }
    declared[:tweak] = pick(["", "orders-v2", "é"]) if chance(0.3)
    ff1 = chance(0.7)
    if ff1
      next if fmt.radix**fmt.length < 1_000_000

      declared.merge!(chance(0.5) ? { kind: "code", column: "number" } : { kind: "public_id", cipher: :ff1, bits: 64 })
    else
      widest = [(fmt.max + 1).bit_length - 1, 64].min / 2 * 2
      next if widest < 16

      declared.merge!(kind: "public_id", bits: between(8, widest / 2) * 2)
    end
    return code_case(declared)
  rescue ArgumentError
    next # options that make no format
  end
end

write("feistel", { cases: Array.new(CASES) { random_feistel }, errors: [] })
write("ff1", { digits: Array.new(CASES) { random_ff1_digits }, numbers: Array.new(CASES / 4) { random_ff1_numbers }.flatten, errors: [], allowed: [], nist: [] })
write("format", random_formats)
write("codes", { cases: Array.new(CASES / 4) { random_code }, refused: [], upper_case_keys: [] })
