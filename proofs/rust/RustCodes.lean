import RustPrefix
import Gfc64.Codes

/-!
The whole way from an id to a code and back (`write_id` and `read_id` in the
crate): encrypted, walked until the format can write it, and written after
the prefix.
-/

open Aeneas Aeneas.Std Result

namespace RustProofs

/-! ## One pass of the Feistel cipher -/

/-- The Feistel cipher's numbers fit: every number below `2 ^ (2 * half)` has an answer. -/
theorem feistel_pass_steps {F : Type _} (inst : gfc64.proved.RoundFunction F) (p : gfc64.proved.FeistelPass F)
    (g : Nat → Nat → Nat) (hg : Answers inst p.f g) (hh : p.half_bits.val ≤ 32) :
    Steps (gfc64.proved.FeistelPass.Insts.Gfc64ProvedStepNever inst) p (2 ^ (2 * p.half_bits.val))
      (if p.back then Gfc64.Feistel.decrypt p.half_bits.val (fns g p.rounds.val)
        else Gfc64.Feistel.encrypt p.half_bits.val (fns g p.rounds.val)) := by
  intro x hx
  have h64 : 2 ^ (2 * p.half_bits.val) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  show gfc64.proved.FeistelPass.Insts.Gfc64ProvedStepNever.step inst p x ⦃ _ ⦄
  unfold gfc64.proved.FeistelPass.Insts.Gfc64ProvedStepNever.step
  step as ⟨n, hn⟩
  have hn' : n.val = x.val := by
    rw [hn, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le hx h64
  cases hb : p.back with
  | true =>
    simp only [ite_true]
    step with feistel_decrypt_spec inst p.f g hg p.rounds p.half_bits n hh (by rw [hn']; exact hx) as ⟨r, hr⟩
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by rw [← hn', ← hr]; simp [hw]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    step with feistel_encrypt_spec inst p.f g hg p.rounds p.half_bits n hh (by rw [hn']; exact hx) as ⟨r, hr⟩
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by rw [← hn', ← hr]; simp [hw]⟩

/-! ## Ids -/

theorem convert_eq {S E : Type _} (inst : gfc64.proved.Step S E) (cipher : S) (max x y : U128) (hx : x.val ≤ max.val)
    (h : gfc64.proved.walk inst cipher max x = ok (.Ok y)) :
    gfc64.proved.convert inst cipher max x = ok (.Ok (some y)) := by
  unfold gfc64.proved.convert
  rw [ite_eq_right (by scalar_tac), h]
  simp [core.result.Result.Insts.CoreOpsTry.branch]

/-- Every id up to `max` has a code, and the code reads back as that id: for any cipher that is one-to-one on
numbers below `N`, with `d` its way back, and any format with room for `max`. -/
theorem id_round_trip {S T E V L : Type _} {instS : gfc64.proved.Step S E} {instT : gfc64.proved.Step T E}
    {forward : S} {back : T} {N : Nat} {c d : Nat → Nat} (hs : Steps instS forward N c) (ht : Steps instT back N d)
    (hc : ∀ x < N, c x < N) (hd : ∀ x < N, d x < N) (hdc : ∀ x < N, d (c x) = x)
    {inst : gfc64.proved.Values V} {format : gfc64.proved.Format V} {f : Gfc64.Format} (Sf : f.Sound)
    (M : Matches inst format f) (hsep : ∀ c ∈ f.separator, f.ignore.contains c = true)
    {instL : gfc64.proved.Letters L} (p : gfc64.proved.Prefix L) {space : Char → Bool} {same : Char → Char → Bool}
    (H : Hears instL p.letters space same) (C : (modelPrefix p space same).Clean f)
    (hroom : p.text.val.length + (f.length + 1) * (f.separator.length + 1) ≤ Usize.max)
    (max id : U128) (hmax : max.val < N) (hfits : max.val ≤ f.max) (hid : id.val ≤ max.val) :
    ∃ code, gfc64.proved.write_id instS forward max format p id = ok (.Ok (some code))
      ∧ gfc64.proved.read_id instT instL inst back max format p (alloc.vec.Vec.deref code) = ok (some id) := by
  obtain ⟨y, hy, h1, h2⟩ := walk_round_trip instS instT forward back N c d hs ht hc hd hdc max id hmax hid
  obtain ⟨code, hw, hr⟩ := prefixed_round_trip Sf M hsep p H C hroom y (by omega)
  refine ⟨code, ?_, ?_⟩
  · unfold gfc64.proved.write_id
    rw [convert_eq instS forward max id y hid h1]
    simp [core.result.Result.Insts.CoreOpsTry.branch, hw]
  · unfold gfc64.proved.read_id
    rw [hr]
    simp [convert_eq instT back max y id hy h2]

/-- A prefix that doesn't start with white space, and an alphabet without any, are all it takes for codes in a
format the crate built to read back after the prefix. -/
theorem built_prefix {V L : Type _} {inst : gfc64.proved.Values V} {options : gfc64.proved.Options}
    {fold : Char → String} {format : gfc64.proved.Format V} {m : Gfc64.Format}
    (hm : Gfc64.build (modelOptions options fold format) = some m) (M : Matches inst format m) (hlen : 0 < m.length)
    (hzero : 0 ∉ m.groups) (p : gfc64.proved.Prefix L)
    (hroom : p.text.val.length + options.ignore.val.length + 129 * (options.separator.val.length + 1) ≤ Usize.max)
    {space : Char → Bool} {same : Char → Char → Bool} (hsame : ∀ c, same c c = true)
    (hfirst : ∀ c, p.text.val.head? = some c → space c = false) (hspace : ∀ c ∈ options.chars.val, space c = false)
    (hshort : m.length ≤ 128) :
    (modelPrefix p space same).Clean m
      ∧ p.text.val.length + (m.length + 1) * (m.separator.length + 1) ≤ Usize.max := by
  have hparts : m.chars = options.chars.val ∧ m.separator = options.separator.val := by
    unfold Gfc64.build at hm
    split at hm
    · cases hm
    split at hm
    · cases hm
    split at hm
    · cases hm
    simp only at hm
    split at hm
    · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hm; exact ⟨rfl, rfl⟩
    · injection hm with hm; subst hm; exact ⟨rfl, rfl⟩
  refine ⟨⟨hsame, hfirst, by rw [hparts.1]; exact hspace, hlen, hzero⟩, ?_⟩
  have := Nat.mul_le_mul_right (options.separator.val.length + 1) (show m.length + 1 ≤ 129 by omega)
  rw [hparts.2]; omega

/-- The Feistel cipher, in a format the crate built with room for all its numbers: every id has a code that reads
back, and no two ids share one. Nothing is assumed of the round function (AES) but that it answers. -/
theorem feistel_ids {V F L : Type _} {inst : gfc64.proved.Values V} {fold : Char → String}
    {table : V → String → Option Nat} (K : Keeps inst fold table) (options : gfc64.proved.Options) (values : V)
    (hempty : ∀ s, table values s = none)
    (p : gfc64.proved.Prefix L) (hroom : p.text.val.length + options.ignore.val.length
      + 129 * (options.separator.val.length + 1) ≤ Usize.max)
    {instL : gfc64.proved.Letters L} {space : Char → Bool} {same : Char → Char → Bool}
    (H : Hears instL p.letters space same) (hsame : ∀ c, same c c = true)
    (hfirst : ∀ c, p.text.val.head? = some c → space c = false) (hspace : ∀ c ∈ options.chars.val, space c = false)
    (hsep : ∀ c ∈ options.separator.val, c ∉ options.chars.val) (format : gfc64.proved.Format V)
    (hF : gfc64.proved.build inst options values = ok (.Ok format))
    (instF : gfc64.proved.RoundFunction F) (f : F) (g : Nat → Nat → Nat) (hg : Answers instF f g) (rounds : Usize)
    (half : U32) (hh : half.val ≤ 32) (max : U128) (hmax : max.val + 1 = 2 ^ (2 * half.val))
    (hfits : max.val ≤ format.max.val) (id : U128) (hid : id.val ≤ max.val) :
    ∃ code, gfc64.proved.write_id (gfc64.proved.FeistelPass.Insts.Gfc64ProvedStepNever instF)
        ⟨f, rounds, half, false⟩ max format p id = ok (.Ok (some code))
      ∧ gfc64.proved.read_id (gfc64.proved.FeistelPass.Insts.Gfc64ProvedStepNever instF) instL inst
        ⟨f, rounds, half, true⟩ max format p (alloc.vec.Vec.deref code) = ok (some id) := by
  have h := build_spec K options values hempty (by omega)
  rw [hF] at h
  obtain ⟨hsized, m, hm, M, hlen, hzero⟩ := (WP.spec_ok _).1 h format rfl
  obtain ⟨C, hroom'⟩ := built_prefix hm M hlen hzero p hroom hsame hfirst hspace (by rw [← M.length]; exact hsized.short)
  exact id_round_trip (feistel_pass_steps instF ⟨f, rounds, half, false⟩ g hg hh)
    (feistel_pass_steps instF ⟨f, rounds, half, true⟩ g hg hh)
    (fun x hx => Gfc64.Feistel.encrypt_lt _ _ x hx) (fun x hx => Gfc64.Feistel.decrypt_lt _ _ x hx)
    (fun x hx => Gfc64.Feistel.decrypt_encrypt _ _ x hx) (Gfc64.build_sound hm) M (Gfc64.build_separator hm hsep)
    p H C hroom'
    max id (show max.val < 2 ^ (2 * half.val) by omega) (by rw [← M.max]; exact hfits) hid

/-- FF1, walked into a format the crate built: the same, taking one pass of FF1 each way to be what the model's is. -/
theorem ff1_ids {S T E V L : Type _} {inst : gfc64.proved.Values V} {fold : Char → String}
    {table : V → String → Option Nat} (K : Keeps inst fold table) (options : gfc64.proved.Options) (values : V)
    (hempty : ∀ s, table values s = none)
    (p : gfc64.proved.Prefix L) (hroom : p.text.val.length + options.ignore.val.length
      + 129 * (options.separator.val.length + 1) ≤ Usize.max)
    {instL : gfc64.proved.Letters L} {space : Char → Bool} {same : Char → Char → Bool}
    (H : Hears instL p.letters space same) (hsame : ∀ c, same c c = true)
    (hfirst : ∀ c, p.text.val.head? = some c → space c = false) (hspace : ∀ c ∈ options.chars.val, space c = false)
    (hsep : ∀ c ∈ options.separator.val, c ∉ options.chars.val) (format : gfc64.proved.Format V)
    (hF : gfc64.proved.build inst options values = ok (.Ok format))
    (instS : gfc64.proved.Step S E) (instT : gfc64.proved.Step T E) (forward : S) (back : T)
    (R : Nat → Nat → Nat) (U W : Nat) (hUW : U * W = format.base.val ^ format.length.val)
    (hs : Steps instS forward (U * W) (Gfc64.FF1.encrypt U W R))
    (ht : Steps instT back (U * W) (Gfc64.FF1.decrypt U W R)) (id : U128) (hid : id.val ≤ format.max.val) :
    ∃ code, gfc64.proved.write_id instS forward format.max format p id = ok (.Ok (some code))
      ∧ gfc64.proved.read_id instT instL inst back format.max format p (alloc.vec.Vec.deref code) = ok (some id) := by
  have h := build_spec K options values hempty (by omega)
  rw [hF] at h
  obtain ⟨hsized, m, hm, M, hlen, hzero⟩ := (WP.spec_ok _).1 h format rfl
  obtain ⟨C, hroom'⟩ := built_prefix hm M hlen hzero p hroom hsame hfirst hspace (by rw [← M.length]; exact hsized.short)
  have Sf := Gfc64.build_sound hm
  exact id_round_trip hs ht (fun x hx => Gfc64.FF1.encrypt_lt R hx) (fun x hx => Gfc64.FF1.decrypt_lt R hx)
    (fun x hx => Gfc64.FF1.decrypt_encrypt R hx) Sf M (Gfc64.build_separator hm hsep)
    p H C hroom'
    format.max id (by rw [hUW, M.max, M.base, M.length]; exact Sf.max) (le_of_eq M.max) hid

/-- Codes that read back are never shared: two ids with the same code are the same id. -/
theorem ids_distinct {S T E V L : Type _} {instS : gfc64.proved.Step S E} {instT : gfc64.proved.Step T E}
    {inst : gfc64.proved.Values V} {instL : gfc64.proved.Letters L} {p : gfc64.proved.Prefix L} {forward : S} {back : T} {max : U128} {format : gfc64.proved.Format V}
    (round_trip : ∀ id : U128, id.val ≤ max.val →
      ∃ code, gfc64.proved.write_id instS forward max format p id = ok (.Ok (some code))
        ∧ gfc64.proved.read_id instT instL inst back max format p (alloc.vec.Vec.deref code) = ok (some id))
    (a b : U128) (ha : a.val ≤ max.val) (hb : b.val ≤ max.val)
    (h : gfc64.proved.write_id instS forward max format p a = gfc64.proved.write_id instS forward max format p b) :
    a = b := by
  obtain ⟨x, hx, hxa⟩ := round_trip a ha
  obtain ⟨y, hy, hyb⟩ := round_trip b hb
  rw [hx, hy] at h
  simp only [ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
  subst h
  rw [hxa] at hyb
  simpa using hyb

#audit built_prefix feistel_pass_steps id_round_trip feistel_ids ff1_ids ids_distinct

end RustProofs
