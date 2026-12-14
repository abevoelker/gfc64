import Lean
import Gfc64.Codes
import Gfc64.Prefix

/-!
Stops the build if a theorem rests on anything but Lean's three standard
axioms: an unfinished proof (`sorry`), or a result taken on trust.
-/

open Lean Elab Command

elab "#audit " names:ident* : command => do
  for name in names do
    let full ← liftCoreM (realizeGlobalConstNoOverloadWithInfo name)
    for ax in ← liftCoreM (collectAxioms full) do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwErrorAt name "{full} rests on {ax}"

#audit
  Gfc64.Feistel.decrypt_encrypt
  Gfc64.Feistel.encrypt_decrypt
  Gfc64.Feistel.encrypt_injective
  Gfc64.FF1.decrypt_encrypt
  Gfc64.FF1.encrypt_decrypt
  Gfc64.FF1.encrypt_injective
  Gfc64.walk_complete
  Gfc64.walk_mono
  Gfc64.build_sound
  Gfc64.leastLength_enough
  Gfc64.Format.decode_encode
  Gfc64.Format.decode_kept
  Gfc64.Format.decode_value
  Gfc64.Format.read_single
  Gfc64.Format.read_swap
  Gfc64.Format.decode_single
  Gfc64.Format.decode_swap
  Gfc64.Format.decode_apart
  Gfc64.Format.decode_twin
  Gfc64.Prefix.one_reading
  Gfc64.Prefix.read_of
  Gfc64.Prefix.read_write
  Gfc64.Prefix.strict_write
  Gfc64.Codes.decode_encode
  Gfc64.Codes.encode_injective
  Gfc64.Codes.decodeFeistel_encodeFeistel
