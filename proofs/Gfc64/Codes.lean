import Gfc64.Feistel
import Gfc64.FF1
import Gfc64.Walk
import Gfc64.Format

/-!
The whole way from an id to a code and back, as `has_code` and
`has_public_id` do it in Ruby and `Codes` in Rust (without the prefix).
-/

namespace Gfc64.Codes

/-! ## FF1 -/

/-- The sizes of FF1's two halves for this format. -/
def U (f : Format) : Nat := f.base ^ (f.length / 2)
def V (f : Format) : Nat := f.base ^ (f.length - f.length / 2)

/-- An id's code. `F` is FF1's round function, whatever the key and tweak. -/
def encode (f : Format) (F : Nat → Nat → Nat) (id : Nat) : Option (List Char) :=
  if id > f.max then none
  else (walk (FF1.encrypt (U f) (V f) F) f.max (U f * V f) id).bind f.encode

/-- The id a typed code was made from. -/
def decode (f : Format) (F : Nat → Nat → Nat) (code : List Char) : Option Nat :=
  (f.decode code).bind (walk (FF1.decrypt (U f) (V f) F) f.max (U f * V f))

theorem size (f : Format) : U f * V f = f.base ^ f.length := by
  unfold U V; rw [← Nat.pow_add]; congr 1; omega

/-- Every id the format has room for has a code, and the code reads back as that id. -/
theorem decode_encode {o : Options} {f : Format} (hf : build o = some f)
    (hsep : ∀ c ∈ o.separator, c ∉ o.chars) (F : Nat → Nat → Nat) (id : Nat) (hid : id ≤ f.max) :
    ∃ code, encode f F id = some code ∧ decode f F code = some id := by
  have S := build_sound hf
  obtain ⟨y, hy, hfit, hback⟩ := walk_complete
    (f := FF1.encrypt (U f) (V f) F) (g := FF1.decrypt (U f) (V f) F)
    (fun x hx => FF1.encrypt_lt F hx) (fun x hx => FF1.decrypt_encrypt F hx)
    (by rw [size]; exact S.max) id hid
  obtain ⟨code, hc, hd⟩ := Format.decode_encode S (build_separator hf hsep) y hfit
  refine ⟨code, ?_, ?_⟩
  · unfold encode; rw [ite_eq_right (by omega), hy]; exact hc
  · unfold decode; rw [hd]; exact hback

/-- No two ids share a code. -/
theorem encode_injective {o : Options} {f : Format} (hf : build o = some f)
    (hsep : ∀ c ∈ o.separator, c ∉ o.chars) (F : Nat → Nat → Nat) (a b : Nat) (ha : a ≤ f.max)
    (hb : b ≤ f.max) (h : encode f F a = encode f F b) : a = b := by
  obtain ⟨c, hc, hdc⟩ := decode_encode hf hsep F a ha
  obtain ⟨d, hd, hdd⟩ := decode_encode hf hsep F b hb
  have hcd : c = d := by rw [hc, hd] at h; exact Option.some.inj h
  subst hcd
  exact Option.some.inj (hdc.symm.trans hdd)

/-! ## The Feistel cipher -/

def encodeFeistel (f : Format) (h : Nat) (fs : List (Nat → Nat)) (id : Nat) : Option (List Char) :=
  if id ≥ 2 ^ (2 * h) then none else f.encode (Feistel.encrypt h fs id)

def decodeFeistel (f : Format) (h : Nat) (fs : List (Nat → Nat)) (code : List Char) : Option Nat :=
  (f.decode code).bind (fun n => if n ≥ 2 ^ (2 * h) then none else some (Feistel.decrypt h fs n))

/-- The same for the Feistel cipher, in a format with room for all its numbers. -/
theorem decodeFeistel_encodeFeistel {o : Options} {f : Format} (hf : build o = some f)
    (hsep : ∀ c ∈ o.separator, c ∉ o.chars) (h : Nat) (hroom : 2 ^ (2 * h) ≤ f.max + 1)
    (fs : List (Nat → Nat)) (id : Nat) (hid : id < 2 ^ (2 * h)) :
    ∃ code, encodeFeistel f h fs id = some code ∧ decodeFeistel f h fs code = some id := by
  have hlt := Feistel.encrypt_lt h fs id hid
  obtain ⟨code, hc, hd⟩ := Format.decode_encode (build_sound hf) (build_separator hf hsep)
    (Feistel.encrypt h fs id) (by omega)
  refine ⟨code, ?_, ?_⟩
  · unfold encodeFeistel; rw [ite_eq_right (by omega)]; exact hc
  · unfold decodeFeistel
    rw [hd]
    show (if _ then _ else _) = _
    rw [ite_eq_right (by omega), Feistel.decrypt_encrypt h fs id hid]

end Gfc64.Codes
