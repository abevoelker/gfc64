import RustFormat

/-!
Building a format: what the crate's `build` makes from its options is a
format the model builds too, so `Matches` in `RustFormat.lean` holds for it.

What is assumed is that the table of characters (a `HashMap`) keeps what it
is given, under what each character folds to: `Keeps` below.
-/

open Aeneas Aeneas.Std Result
open Gfc64 (charValues addAliases)

namespace RustProofs

/-! ## Sizes -/

theorem least_length_spec (base : U32) (max : U128) (hb : 2 ≤ base.val) :
    gfc64.proved.least_length base max ⦃ r =>
      max.val < base.val ^ r.val ∧ r.val ≤ 128 ∧ (r.val = 1 ∨ base.val ^ (r.val - 1) ≤ max.val) ⦄ := by
  have hmax : max.val < 2 ^ 128 := by have := max.hBounds; simpa using this
  have hpos : 0 < base.val := by omega
  unfold gfc64.proved.least_length
  step as ⟨b, hbv⟩
  have hbv' : b.val = base.val := by simp [hbv]
  step as ⟨rest, hrest⟩
  unfold gfc64.proved.least_length_loop
  apply loop.spec_decr_nat (fun p : Usize × U128 => p.2.val)
    (fun p => p.2.val = max.val / base.val ^ p.1.val ∧ 1 ≤ p.1.val ∧ p.1.val ≤ 128
      ∧ (p.1.val = 1 ∨ base.val ^ (p.1.val - 1) ≤ max.val))
  · rintro ⟨length, rest⟩ ⟨hr, h1, h2, h3⟩
    simp only at hr h1 h2 h3
    show gfc64.proved.least_length_loop.body base length rest ⦃ _ ⦄
    unfold gfc64.proved.least_length_loop.body
    by_cases hgt : rest > 0#u128
    · rw [ite_eq_left hgt]
      have hrpos : 0 < rest.val := by clear hr h3; scalar_tac
      have hle : base.val ^ length.val ≤ max.val := by
        by_contra hlt
        rw [hr, Nat.div_eq_of_lt (by omega)] at hrpos
        omega
      have hlen : length.val < 128 := by
        have : 2 ^ length.val < 2 ^ 128 := lt_of_le_of_lt (le_trans (Nat.pow_le_pow_left hb _) hle) hmax
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      step as ⟨b2, hb2⟩
      have hb2' : b2.val = base.val := by simp [hb2]
      step as ⟨rest', hrest'⟩
      step as ⟨length', hlength'⟩
      refine ⟨?_, by omega, by omega, Or.inr (by rw [hlength', Nat.add_sub_cancel]; exact hle), ?_⟩
      · rw [hrest', hb2', hr, hlength', Nat.div_div_eq_div_mul, Nat.pow_succ]
      · rw [hrest', hb2']; exact Nat.div_lt_self hrpos hb
    · rw [ite_eq_right hgt]
      have h0 : rest.val = 0 := by clear hr h3; scalar_tac
      rw [h0] at hr
      simp only [WP.spec_ok]
      exact ⟨by
        rcases Nat.div_eq_zero_iff.1 hr.symm with h | h
        · exact absurd h (Nat.pos_iff_ne_zero.1 (Nat.pow_pos hpos))
        · exact h, h2, h3⟩
  · refine ⟨?_, by simp, by simp, Or.inl rfl⟩
    rw [hrest, hbv']; simp

theorem largest_spec (base : U32) (length : Usize) (hb : 2 ≤ base.val) :
    gfc64.proved.largest base length ⦃ r => ∀ m, r = some m → m.val + 1 = base.val ^ length.val ⦄ := by
  unfold gfc64.proved.largest gfc64.proved.largest_loop
  apply loop.spec_decr_nat (fun p : U128 × Usize => length.val - p.2.val)
    (fun p => p.2.val ≤ length.val ∧ p.1.val + 1 = base.val ^ p.2.val)
  · rintro ⟨max, i⟩ ⟨hi, h⟩
    simp only at hi h
    show gfc64.proved.largest_loop.body base length max i ⦃ _ ⦄
    unfold gfc64.proved.largest_loop.body
    by_cases hlt : i < length
    · rw [ite_eq_left hlt]
      step as ⟨b, hbv⟩
      have hbv' : b.val = base.val := by simp [hbv]
      have hmul := U128.checked_mul_bv_spec max b
      simp only [lift]
      cases hm : U128.checked_mul max b with
      | none => simp
      | some p =>
        simp only [hm, hbv'] at hmul
        obtain ⟨-, hp, -⟩ := hmul
        step as ⟨d, hd⟩
        have hadd := U128.checked_add_bv_spec p (UScalar.cast .U128 d)
        have hdv : (UScalar.cast .U128 d).val = d.val := by simp
        cases ha : U128.checked_add p (UScalar.cast .U128 d) with
        | none => simp
        | some q =>
          simp only [ha, hdv] at hadd
          obtain ⟨-, hq, -⟩ := hadd
          step as ⟨i', hi'⟩
          refine ⟨by clear h; scalar_tac, ?_, by clear h; scalar_tac⟩
          rw [hq, hp, hi', Nat.pow_succ, ← h, Nat.succ_mul]
          clear h; omega
    · rw [ite_eq_right hlt]
      have : i.val = length.val := by clear h; scalar_tac
      rw [this] at h
      simpa using h
  · simp

/-- What `size` answers fits the width or the length it was asked for. -/
structure Sized (base : Nat) (bits : Option U32) (length : Option Usize) (max : Nat) (len : Nat) : Prop where
  fits : max < base ^ len
  long : 1 ≤ len
  short : len ≤ 128
  /-- From a width: every number of that width, in the fewest characters. -/
  bits : ∀ b, bits = some b → max = 2 ^ b.val - 1 ∧ (len = 1 ∨ base ^ (len - 1) ≤ max)
  /-- From a length: every number that long. -/
  length : ∀ l, length = some l → len = l.val ∧ max + 1 = base ^ len

theorem size_spec (base : U32) (bits : Option U32) (length : Option Usize) (hb : 2 ≤ base.val) :
    gfc64.proved.size base bits length ⦃ r => ∀ m l, r = .Ok (m, l) → Sized base.val bits length m.val l.val ⦄ := by
  unfold gfc64.proved.size
  cases bits with
  | none =>
    cases length with
    | none => simp
    | some length =>
      simp only
      by_cases h0 : length = 0#usize
      · rw [ite_eq_left h0]; simp
      · rw [ite_eq_right h0]
        step with largest_spec as ⟨o, ho⟩
        cases o with
        | none => simp
        | some max =>
          have h := ho max rfl
          simp only [WP.spec_ok]
          intro m l he
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨by omega, Nat.pos_of_ne_zero (fun h => h0 (UScalar.eq_of_val_eq h)), ?_, (by intro b hb; cases hb), (by intro l hl; cases hl; exact ⟨rfl, h⟩)⟩
          have hm : max.val + 1 ≤ 2 ^ 128 := by have := max.hBounds; simpa using this
          have : 2 ^ length.val ≤ 2 ^ 128 := le_trans (Nat.pow_le_pow_left hb _) (h ▸ hm)
          exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  | some bits =>
    cases length with
    | some _ => simp
    | none =>
      simp only
      by_cases h0 : bits = 0#u32
      · rw [ite_eq_left h0]; simp
      · rw [ite_eq_right h0]
        by_cases hbig : bits > 128#u32
        · rw [ite_eq_left hbig]; simp
        · rw [ite_eq_right hbig]
          step as ⟨i, hi⟩
          have hile : i.val < 128 := by scalar_tac
          step as ⟨max, hmax⟩
          step with least_length_spec as ⟨len, h1, h2, h3⟩
          intro m l he
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨h1, ?_, h2, ?_, by intro l hl; cases hl⟩
          · rcases Nat.eq_zero_or_pos len.val with hz | hz
            · rcases h3 with h3 | h3
              · omega
              · rw [hz] at h1 h3; exact absurd h1 (Nat.not_lt.2 h3)
            · exact hz
          intro b hb'
          cases hb'
          refine ⟨?_, h3⟩
          have hib : i.val + bits.val = 128 := by scalar_tac
          have hM : U128.rMax = 2 ^ 128 - 1 := by simp [U128.rMax]
          rw [hmax, hM, Nat.shiftRight_eq_div_pow, ← hib, Nat.pow_add]
          have hp := Nat.two_pow_pos i.val
          have hq := Nat.two_pow_pos bits.val
          rw [show 2 ^ i.val * 2 ^ bits.val - 1 = (2 ^ i.val - 1) + 2 ^ i.val * (2 ^ bits.val - 1) by
            rw [Nat.mul_sub, Nat.mul_one]
            have := Nat.le_mul_of_pos_right (2 ^ i.val) hq
            omega]
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-! ## The table of characters -/

/-- The table keeps what it is given, under what each character folds to, and answers without panicking. `table`
is what it holds. -/
structure Keeps {V : Type _} (inst : gfc64.proved.Values V) (fold : Char → String)
    (table : V → String → Option Nat) : Prop where
  value : ∀ t c, inst.value t c ⦃ r => r.map (·.val) = table t (fold c) ⦄
  set : ∀ t c (v : U32), inst.set t c v ⦃ t' => ∀ s, table t' s = if s = fold c then some v.val else table t s ⦄

/-- There is such a table, so nothing proved from `Keeps` is empty talk: a function from strings. -/
example (fold : Char → String) : Keeps (V := String → Option U32)
    { value := fun t c => ok (t (fold c)), set := fun t c v => ok (fun s => if s = fold c then some v else t s) }
    fold (fun t s => (t s).map (·.val)) where
  value t c := by simp
  set t c v := by
    simp only [WP.spec_ok]
    intro s
    split <;> simp

/-- The character in place `j` folds to `s`. -/
def At (fold : Char → String) (cs : List Char) (j : Nat) (s : String) : Prop := (cs[j]?).map fold = some s

theorem charValues_of {fold : Char → String} (cs : List Char) (i : Nat)
    (h : ∀ j k s, At fold cs j s → At fold cs k s → j = k) :
    ∃ vs, charValues fold i cs = some vs ∧ ∀ s v, vs.lookup s = some v ↔ ∃ j, v = i + j ∧ At fold cs j s := by
  induction cs generalizing i with
  | nil => exact ⟨[], rfl, fun s v => by simp [At]⟩
  | cons c cs ih =>
    obtain ⟨rest, hrest, hl⟩ := ih (i + 1) (fun j k s hj hk => by
      have := h (j + 1) (k + 1) s (by simpa [At] using hj) (by simpa [At] using hk)
      omega)
    have hnew : rest.lookup (fold c) = none := by
      cases hc : rest.lookup (fold c) with
      | none => rfl
      | some v =>
        obtain ⟨j, -, hj⟩ := (hl _ _).1 hc
        have := h 0 (j + 1) (fold c) (by simp [At]) (by simpa [At] using hj)
        omega
    refine ⟨(fold c, i) :: rest, by simp [charValues, hrest, hnew], fun s v => ?_⟩
    by_cases hs : s = fold c
    · subst hs
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨0, rfl, by simp [At]⟩
      · rintro ⟨j, rfl, hj⟩
        have := h 0 j (fold c) (by simp [At]) hj
        omega
    · have : (s == fold c) = false := by simpa using hs
      simp only [List.lookup, this, hl]
      constructor
      · rintro ⟨j, rfl, hj⟩; exact ⟨j + 1, by omega, by simpa [At] using hj⟩
      · rintro ⟨j, rfl, hj⟩
        cases j with
        | zero => simp only [At, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj; exact absurd hj.symm hs
        | succ j => exact ⟨j, by omega, by simpa [At] using hj⟩

theorem set_values_spec {V : Type _} {inst : gfc64.proved.Values V} {fold : Char → String}
    {table : V → String → Option Nat} (K : Keeps inst fold table) (values : V) (hempty : ∀ s, table values s = none)
    (chars : Slice Char) (hsize : chars.val.length < 2 ^ 32) :
    gfc64.proved.set_values inst values chars ⦃ r => r.1 = .Ok () →
      ∃ vs, charValues fold 0 chars.val = some vs ∧ ∀ s, table r.2 s = vs.lookup s ⦄ := by
  have hv := K.value
  have hset := K.set
  unfold gfc64.proved.set_values gfc64.proved.set_values_loop
  apply loop.spec_decr_nat (fun p : V × Usize => chars.val.length - p.2.val)
    (fun p => p.2.val ≤ chars.val.length
      ∧ ∀ s v, table p.1 s = some v ↔ v < p.2.val ∧ At fold chars.val v s)
  · rintro ⟨t, i⟩ ⟨hi, h⟩
    simp only at hi h
    show gfc64.proved.set_values_loop.body inst chars t i ⦃ _ ⦄
    unfold gfc64.proved.set_values_loop.body
    by_cases hlt : i < Slice.len chars
    · simp only [hlt, ite_true]
      have hin : i.val < chars.val.length := by clear h; scalar_tac
      step as ⟨c, hc⟩
      step with hv as ⟨o, ho⟩
      have hati : At fold chars.val i.val (fold c) := by simp [At, hc, List.getElem?_eq_getElem hin]
      cases o with
      | some v => simp
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        step as ⟨w, hw⟩
        have hw' : w.val = i.val := by
          rw [hw, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
          exact lt_trans hin hsize
        step with hset as ⟨t', ht'⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, fun s v => ?_, by omega⟩
        rw [ht', hi', hw']
        by_cases hs : s = fold c
        · subst hs
          rw [ite_eq_left rfl, Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨by omega, hati⟩
          · rintro ⟨hlt, hat⟩
            by_contra hne
            have := (h (fold c) v).2 ⟨by omega, hat⟩
            rw [← ho] at this; cases this
        · rw [ite_eq_right hs, h]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_contra hne
            have : v = i.val := by omega
            subst this
            unfold At at h2 hati
            rw [hati] at h2
            exact hs (Option.some.inj h2).symm
    · simp only [hlt, ite_false, WP.spec_ok]
      intro _
      have hend : i.val = chars.val.length := by clear h; scalar_tac
      have below : ∀ j s, At fold chars.val j s → j < i.val := by
        intro j s hj
        by_contra hge
        rw [At, List.getElem?_eq_none (by omega)] at hj
        cases hj
      obtain ⟨vs, hvs, hl⟩ := charValues_of (fold := fold) chars.val 0 (fun j k s hj hk => by
        have h1 := (h s j).2 ⟨below j s hj, hj⟩
        have h2 := (h s k).2 ⟨below k s hk, hk⟩
        rw [h1] at h2; exact Option.some.inj h2)
      refine ⟨vs, hvs, fun s => ?_⟩
      apply Option.ext
      intro v
      rw [h, hl]
      constructor
      · rintro ⟨-, hat⟩; exact ⟨v, by omega, hat⟩
      · rintro ⟨j, rfl, hat⟩; rw [Nat.zero_add]; exact ⟨below j s hat, hat⟩
  · exact ⟨by simp, fun s v => by simp [hempty]⟩

theorem set_aliases_spec {V : Type _} {inst : gfc64.proved.Values V} {fold : Char → String}
    {table : V → String → Option Nat} (K : Keeps inst fold table) (values : V) (vs : List (String × Nat))
    (hvs : ∀ s, table values s = vs.lookup s) (aliases : Slice (Char × Char)) :
    gfc64.proved.set_aliases inst values aliases ⦃ r => r.1 = .Ok () →
      ∃ ws, addAliases fold vs aliases.val = some ws ∧ ∀ s, table r.2 s = ws.lookup s ⦄ := by
  have hv := K.value
  have hset := K.set
  unfold gfc64.proved.set_aliases gfc64.proved.set_aliases_loop
  apply loop.spec_decr_nat (fun p : V × Usize => aliases.val.length - p.2.val)
    (fun p => p.2.val ≤ aliases.val.length ∧ ∃ ws, (∀ s, table p.1 s = ws.lookup s)
      ∧ addAliases fold ws (aliases.val.drop p.2.val) = addAliases fold vs aliases.val)
  · rintro ⟨t, i⟩ ⟨hi, ws, hws, h⟩
    simp only at hi hws h
    show gfc64.proved.set_aliases_loop.body inst aliases t i ⦃ _ ⦄
    unfold gfc64.proved.set_aliases_loop.body
    by_cases hlt : i < Slice.len aliases
    · simp only [hlt, ite_true]
      have hin : i.val < aliases.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hin] at h
      step as ⟨p, hp⟩
      rw [← hp] at h
      obtain ⟨other, target⟩ := p
      simp only [addAliases] at h ⊢
      step with hv as ⟨o, ho⟩
      rw [hws] at ho
      cases o with
      | none => simp
      | some v =>
        rw [Option.map_some] at ho
        simp only
        step with hv as ⟨o1, ho1⟩
        rw [hws] at ho1
        rw [← ho, ← ho1] at h
        cases o1 with
        | none =>
          simp only [Option.map_none] at h ⊢
          step with hset as ⟨t', ht'⟩
          step as ⟨i', hi'⟩
          refine ⟨by omega, ⟨_, fun s => ?_, by rw [hi']; exact h⟩, by omega⟩
          rw [ht', hws]
          by_cases hs : s = fold other
          · simp [hs, List.lookup]
          · have : (s == fold other) = false := by simpa using hs
            simp [hs, List.lookup, this]
        | some w =>
          simp only [Option.map_some] at h ⊢
          by_cases he : w = v
          · subst he
            simp only [ite_true] at h
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
            step as ⟨i', hi'⟩
            exact ⟨by omega, ⟨ws, hws, by rw [hi']; exact h⟩, by omega⟩
          · simp [he]
    · simp only [hlt, ite_false, WP.spec_ok]
      intro _
      have : aliases.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le this] at h
      exact ⟨ws, h.symm, hws⟩
  · exact ⟨by simp, vs, hvs, by simp⟩

/-! ## The other steps -/

theorem repeats_ends (chars : Slice Char) (place : Usize) (h : place.val < chars.val.length) :
    gfc64.proved.repeats chars place ⦃ _ => True ⦄ := by
  unfold gfc64.proved.repeats gfc64.proved.repeats_loop
  apply loop.spec_decr_nat (fun i : Usize => place.val - i.val) (fun i => i.val ≤ place.val)
  · intro i hi
    unfold gfc64.proved.repeats_loop.body
    by_cases hlt : i < place
    · simp only [hlt, ite_true]
      step as ⟨c, hc⟩
      step as ⟨d, hd⟩
      by_cases he : c = d
      · simp [he]
      · simp only [he, ite_false]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, by scalar_tac⟩
    · simp [hlt]
  · simp

theorem distinct_ends (chars : Slice Char) : gfc64.proved.distinct chars ⦃ _ => True ⦄ := by
  unfold gfc64.proved.distinct gfc64.proved.distinct_loop
  apply loop.spec_decr_nat (fun i : Usize => chars.val.length - i.val) (fun i => i.val ≤ chars.val.length)
  · intro i hi
    unfold gfc64.proved.distinct_loop.body
    by_cases hlt : i < Slice.len chars
    · simp only [hlt, ite_true]
      step with repeats_ends as ⟨b⟩
      cases b with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, by scalar_tac⟩
    · simp [hlt]
  · simp

theorem has_zero_spec (sizes : Slice Usize) :
    gfc64.proved.has_zero sizes ⦃ b => b = false → 0 ∉ nums sizes.val ⦄ := by
  unfold gfc64.proved.has_zero gfc64.proved.has_zero_loop
  apply loop.spec_decr_nat (fun i : Usize => sizes.val.length - i.val)
    (fun i => i.val ≤ sizes.val.length ∧ 0 ∉ nums (sizes.val.take i.val))
  · rintro i ⟨hi, h⟩
    unfold gfc64.proved.has_zero_loop.body
    by_cases hlt : i < Slice.len sizes
    · simp only [hlt, ite_true]
      have hin : i.val < sizes.val.length := by clear h; scalar_tac
      step as ⟨c, hc⟩
      by_cases he : c = 0#usize
      · simp [he]
      · simp only [he, ite_false]
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi', nums, take_succ_map _ _ _ hin, List.mem_append, List.mem_singleton, ← hc]
        rintro (h0 | h0)
        · exact h h0
        · exact he (UScalar.eq_of_val_eq h0.symm)
    · simp only [hlt, ite_false, WP.spec_ok]
      intro _
      have : sizes.val.length ≤ i.val := by clear h; scalar_tac
      rwa [List.take_of_length_le this] at h
  · simp [nums]

theorem push_unused_spec (out : alloc.vec.Vec Char) (alphabet chars : Slice Char)
    (hroom : out.val.length + chars.val.length ≤ Usize.max) :
    gfc64.proved.push_unused out alphabet chars
      ⦃ r => r.val = out.val ++ chars.val.filter (fun c => !alphabet.val.contains c) ⦄ := by
  unfold gfc64.proved.push_unused gfc64.proved.push_unused_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec Char × Usize => chars.val.length - p.2.val)
    (fun p => p.2.val ≤ chars.val.length ∧ p.1.val.length ≤ out.val.length + p.2.val
      ∧ p.1.val ++ (chars.val.drop p.2.val).filter (fun c => !alphabet.val.contains c)
        = out.val ++ chars.val.filter (fun c => !alphabet.val.contains c))
  · rintro ⟨o, i⟩ ⟨hi, hk, h⟩
    simp only at hi hk h
    show gfc64.proved.push_unused_loop.body alphabet chars o i ⦃ _ ⦄
    unfold gfc64.proved.push_unused_loop.body
    by_cases hlt : i < Slice.len chars
    · simp only [hlt, ite_true]
      have hin : i.val < chars.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hin, List.filter_cons] at h
      step as ⟨c, hc⟩
      step with contains_spec as ⟨b, hb⟩
      rw [← hc, ← hb] at h
      cases b with
      | true =>
        simp only [ite_true]
        step as ⟨i', hi'⟩
        exact ⟨by omega, by omega, by rw [hi']; simpa using h, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step with alloc.vec.Vec.push_spec as ⟨o', ho⟩
        step as ⟨i', hi'⟩
        exact ⟨by omega, by rw [ho, List.length_append]; simp; omega,
          by rw [hi', ho, List.append_assoc]; simpa using h, by omega⟩
    · simp only [hlt, ite_false]
      have : chars.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le this] at h
      simpa using h
  · simp

theorem alphabet_size_spec (chars : Slice Char) :
    gfc64.proved.alphabet_size chars ⦃ r => ∀ b, r = .Ok b → b.val = chars.val.length ∧ 2 ≤ b.val ⦄ := by
  unfold gfc64.proved.alphabet_size
  by_cases h2 : Slice.len chars < 2#usize
  · simp [h2]
  · simp only [h2, ite_false]
    step as ⟨n, hn⟩
    step as ⟨m, hm⟩
    by_cases hbig : n > m
    · simp [hbig]
    · simp only [hbig, ite_false]
      step with distinct_ends as ⟨d⟩
      cases d with
      | false => simp
      | true =>
        simp only [ite_true]
        step as ⟨b, hb⟩
        have hn' : n.val = chars.val.length := by
          rw [hn, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
          · simp
          · refine lt_of_lt_of_le (Slice.len chars).hBounds (Nat.pow_le_pow_right (by norm_num) ?_)
            show System.Platform.numBits ≤ 64
            rcases System.Platform.numBits_eq with h | h <;> omega
        have hm' : m.val = 2 ^ 32 - 1 := by simp [hm, core.num.U32.MAX, U32.rMax]
        have hb' : b.val = chars.val.length := by
          rw [hb, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
          · simp
          · simp only [Slice.len_val, UScalarTy.U32_numBits_eq]; scalar_tac
        intro b' he
        cases he
        exact ⟨hb', by rw [hb']; scalar_tac⟩

theorem group_sizes_spec (groups : Option (alloc.vec.Vec Usize)) :
    gfc64.proved.group_sizes groups
      ⦃ r => ∀ g, r = .Ok g → nums g.val = (groups.map (nums ·.val)).getD [] ∧ 0 ∉ nums g.val ⦄ := by
  unfold gfc64.proved.group_sizes
  cases groups with
  | none => simp [nums]
  | some sizes =>
    simp only [alloc.vec.Vec.is_empty]
    refine WP.spec_bind (Pₘ := fun _ => True) (by simp) ?_
    intro b _
    cases b with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step with has_zero_spec as ⟨z, hz⟩
      cases z with
      | true => simp
      | false =>
        have := hz rfl
        rw [deref_val] at this
        simpa using this

theorem check_polynomial_spec (base : U32) (check : Bool) :
    gfc64.proved.check_polynomial base check ⦃ r => ∀ p, r = .Ok p →
      if check then ∃ q, Gfc64.Check.polynomial base.val = some q ∧ p.map (·.val) = some q else p = none ⦄ := by
  unfold gfc64.proved.check_polynomial
  cases check with
  | false => simp
  | true =>
    simp only [ite_true]
    step with polynomial_spec as ⟨o, ho⟩
    cases o with
    | none => simp
    | some p => rw [← ho]; simp

/-! ## The format -/

/-- What the model builds, step by step. -/
theorem model_build (o : Gfc64.Options) {vs ws : List (String × Nat)}
    (hsize : ¬ (o.chars.length < 2 ∨ o.max ≥ o.chars.length ^ o.length)) (hvs : charValues o.fold 0 o.chars = some vs)
    (hws : addAliases o.fold vs o.aliases = some ws) (check : Option Nat)
    (hcheck : if o.check then ∃ q, Gfc64.Check.polynomial o.chars.length = some q ∧ check = some q else check = none) :
    Gfc64.build o = some {
      chars := o.chars, max := o.max, length := o.length, fold := o.fold, values := ws, groups := o.groups
      separator := o.separator, ignore := (o.ignore ++ o.separator).filter (fun c => !o.chars.contains c), check } := by
  unfold Gfc64.build
  rw [ite_eq_right hsize, hvs]
  simp only
  rw [hws]
  simp only
  cases hc : o.check with
  | false => rw [hc] at hcheck; simp only [Bool.false_eq_true, ite_false] at hcheck ⊢; rw [hcheck]
  | true =>
    rw [hc] at hcheck
    simp only [ite_true] at hcheck ⊢
    obtain ⟨q, hq, rfl⟩ := hcheck
    rw [hq]; rfl

/-- The model's options for what the crate built. -/
def modelOptions {V : Type _} (options : gfc64.proved.Options) (fold : Char → String) (F : gfc64.proved.Format V) :
    Gfc64.Options where
  chars := options.chars.val
  max := F.max.val
  length := F.length.val
  fold := fold
  aliases := options.aliases.val
  groups := (options.groups.map (nums ·.val)).getD []
  separator := options.separator.val
  ignore := options.ignore.val
  check := options.check

/-- The Rust `build`, when it makes a format, makes the one the model builds from the same options, with the size
that was asked for. -/
theorem build_spec {V : Type _} {inst : gfc64.proved.Values V} {fold : Char → String}
    {table : V → String → Option Nat} (K : Keeps inst fold table) (options : gfc64.proved.Options) (values : V)
    (hempty : ∀ s, table values s = none)
    (hroom : options.ignore.val.length + 129 * (options.separator.val.length + 1) ≤ Usize.max) :
    gfc64.proved.build inst options values ⦃ r => ∀ F, r = .Ok F →
      Sized options.chars.val.length options.bits options.length F.max.val F.length.val
      ∧ ∃ f, Gfc64.build (modelOptions options fold F) = some f ∧ Matches inst F f ∧ 0 < f.length ∧ 0 ∉ f.groups ⦄ := by
  unfold gfc64.proved.build
  step with alphabet_size_spec as ⟨r, hbase⟩
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok base =>
  obtain ⟨hbase, hb⟩ := hbase base rfl
  rw [deref_val] at hbase
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  step with size_spec as ⟨r, hsize⟩
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok q =>
  obtain ⟨max, length⟩ := q
  have hsized := hsize max length rfl
  simp only
  step with group_sizes_spec as ⟨r, hgroups⟩
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok groups =>
  obtain ⟨hgroups, hzero⟩ := hgroups groups rfl
  simp only
  step with check_polynomial_spec as ⟨r, hcheck⟩
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok check =>
  have hcheck := hcheck check rfl
  simp only
  have h32 : (alloc.vec.Vec.deref options.chars).val.length < 2 ^ 32 := by
    rw [deref_val, ← hbase]; have := base.hBounds; simpa using this
  step with set_values_spec K values hempty (alloc.vec.Vec.deref options.chars) h32 as ⟨r, t1, ht1⟩
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
  obtain ⟨vs, hvs, hlook⟩ := ht1 rfl
  rw [deref_val] at hvs
  simp only
  step with set_aliases_spec K t1 vs hlook (alloc.vec.Vec.deref options.aliases) as ⟨r, t2, ht2⟩
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
  obtain ⟨ws, hws, hlook2⟩ := ht2 rfl
  rw [deref_val] at hws
  simp only
  step with push_unused_spec as ⟨d1, hd1⟩
  rw [deref_val, deref_val, show (alloc.vec.Vec.new Char).val = [] from rfl, List.nil_append] at hd1
  have hlen : d1.val.length ≤ options.ignore.val.length := by rw [hd1]; exact List.length_filter_le _ _
  step with push_unused_spec d1 (alloc.vec.Vec.deref options.chars) (alloc.vec.Vec.deref options.separator)
    (by rw [deref_val]; omega) as ⟨d2, hd2⟩
  rw [deref_val, deref_val, hd1, ← List.filter_append] at hd2
  intro F he
  simp only [core.result.Result.Ok.injEq] at he
  subst he
  rw [hbase] at hsized hcheck hb
  have hsound : ¬ (options.chars.val.length < 2 ∨ max.val ≥ options.chars.val.length ^ length.val) := by
    have := hsized.fits; omega
  refine ⟨hsized, ?_⟩
  -- The format, as the model has it.
  let f : Gfc64.Format := {
    chars := options.chars.val, max := max.val, length := length.val, fold, values := ws, groups := nums groups.val
    separator := options.separator.val, ignore := d2.val, check := check.map (·.val) }
  refine ⟨f, ?_, ?_, ?_, hzero⟩
  rotate_left 2
  · show 0 < length.val
    exact hsized.long
  · refine (model_build (modelOptions options fold ⟨options.chars, base, max, length, t2, groups, options.separator, d2, check⟩) hsound hvs hws (check.map (·.val)) ?_).trans ?_
    · show if options.check then _ else _
      cases hc : options.check with
      | false => rw [hc] at hcheck; simp only [Bool.false_eq_true, ite_false] at hcheck ⊢; rw [hcheck]; rfl
      | true =>
        rw [hc] at hcheck
        simp only [ite_true] at hcheck ⊢
        obtain ⟨q, hq, hp⟩ := hcheck
        exact ⟨q, hq, hp⟩
    · simp only [f, hgroups, hd2]; rfl
  · refine ⟨rfl, hbase, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro c
      have hv := K.value t2 c
      rw [hlook2] at hv
      exact hv
    · exact le_trans (Nat.mul_le_mul_right _ (by have := hsized.short; show length.val + 1 ≤ 129; omega))
        (le_trans (Nat.le_add_left _ _) hroom)

/-- Rust reads back every code it writes, in every format it builds. -/
theorem built_round_trip {V : Type _} {inst : gfc64.proved.Values V} {fold : Char → String}
    {table : V → String → Option Nat} (K : Keeps inst fold table) (options : gfc64.proved.Options) (values : V)
    (hempty : ∀ s, table values s = none)
    (hroom : options.ignore.val.length + 129 * (options.separator.val.length + 1) ≤ Usize.max)
    (hsep : ∀ c ∈ options.separator.val, c ∉ options.chars.val) (F : gfc64.proved.Format V)
    (hF : gfc64.proved.build inst options values = ok (.Ok F)) (number : U128) (hn : number.val ≤ F.max.val) :
    ∃ code, gfc64.proved.write_code F number = ok (some code)
      ∧ gfc64.proved.read_code inst F (alloc.vec.Vec.deref code) = ok (.Ok number) := by
  have h := build_spec K options values hempty hroom
  rw [hF] at h
  obtain ⟨-, f, hf, M, -, -⟩ := (WP.spec_ok _).1 h F rfl
  exact code_round_trip (Gfc64.build_sound hf) M (Gfc64.build_separator hf hsep) number (by rw [← M.max]; exact hn)

#audit least_length_spec size_spec set_values_spec set_aliases_spec build_spec built_round_trip

end RustProofs
