import RustProofs
import Gfc64.Format
import Gfc64.Audit

/-!
Formats: the crate's code for writing and reading codes (digits, the check
character, groups and ignored characters) gives what the model gives, so the
model's theorems about codes hold for it.

What is assumed about the code around it is written as `Looks` (looking up a
character's digit) and `Matches` (the settings handed over are a format's).
-/

open Aeneas Aeneas.Std Result
open Gfc64 (toDigits ofDigits)

namespace RustProofs

/-- Rust's numbers as the model's. -/
def nums {ty : UScalarTy} (ds : List (UScalar ty)) : List Nat := ds.map (·.val)

theorem nums_cons {ty : UScalarTy} (d : UScalar ty) (ds : List (UScalar ty)) : nums (d :: ds) = d.val :: nums ds := rfl

theorem take_succ_map {α β : Type _} (f : α → β) (l : List α) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).map f = (l.take i).map f ++ [f l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append]; rfl

/-! ## The check character -/

theorem polynomial_spec (base : U32) :
    gfc64.proved.polynomial base ⦃ p => p.map (·.val) = Gfc64.Check.polynomial base.val ⦄ := by
  by_cases h4 : base = 4#u32
  · subst h4; simp [show gfc64.proved.polynomial 4#u32 = ok (some 7#u32) from rfl, Gfc64.Check.polynomial]
  by_cases h8 : base = 8#u32
  · subst h8; simp [show gfc64.proved.polynomial 8#u32 = ok (some 11#u32) from rfl, Gfc64.Check.polynomial]
  by_cases h16 : base = 16#u32
  · subst h16; simp [show gfc64.proved.polynomial 16#u32 = ok (some 19#u32) from rfl, Gfc64.Check.polynomial]
  by_cases h32 : base = 32#u32
  · subst h32; simp [show gfc64.proved.polynomial 32#u32 = ok (some 37#u32) from rfl, Gfc64.Check.polynomial]
  by_cases h64 : base = 64#u32
  · subst h64; simp [show gfc64.proved.polynomial 64#u32 = ok (some 67#u32) from rfl, Gfc64.Check.polynomial]
  by_cases h128 : base = 128#u32
  · subst h128; simp [show gfc64.proved.polynomial 128#u32 = ok (some 131#u32) from rfl, Gfc64.Check.polynomial]
  by_cases h256 : base = 256#u32
  · subst h256; simp [show gfc64.proved.polynomial 256#u32 = ok (some 283#u32) from rfl, Gfc64.Check.polynomial]
  have hr : gfc64.proved.polynomial base = ok none := by
    unfold gfc64.proved.polynomial; split <;> first | rfl | contradiction
  have hm : Gfc64.Check.polynomial base.val = none := by
    unfold Gfc64.Check.polynomial
    split <;> first | rfl | (exfalso; scalar_tac)
  simp [hr, hm]

theorem base_le {base : U32} {poly : Nat} (F : Gfc64.Check.Field base.val poly) : base.val ≤ 2147483648 := by
  obtain ⟨k, hk⟩ := F.power
  have hlt : base.val < 2 ^ 32 := by scalar_tac
  have : k < 32 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hk ▸ hlt)
  calc base.val = 2 ^ k := hk
    _ ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = _ := by norm_num

theorem double_spec (base poly x : U32) (F : Gfc64.Check.Field base.val poly.val) (hx : x.val < base.val) :
    gfc64.proved.double base poly x ⦃ r => r.val = Gfc64.Check.double base.val poly.val x.val ⦄ := by
  have hb := base_le F
  unfold gfc64.proved.double
  step as ⟨d, hd⟩
  have hd' : d.val = 2 * x.val := by
    rw [hd, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> scalar_tac
  unfold Gfc64.Check.double
  by_cases h : d ≥ base
  · rw [ite_eq_left h, ite_eq_left (by scalar_tac)]; simp [hd']
  · rw [ite_eq_right h, ite_eq_right (by scalar_tac)]; simp [hd']

theorem damm_spec (base poly : U32) (digits : Slice U32) (length : Usize) (F : Gfc64.Check.Field base.val poly.val)
    (hl : length.val ≤ digits.length) (hd : ∀ d ∈ nums digits.val, d < base.val) :
    gfc64.proved.damm base poly digits length
      ⦃ r => r.val = Gfc64.Check.damm base.val poly.val (nums (digits.val.take length.val)) ∧ r.val < base.val ⦄ := by
  have h0 : 0 < base.val := by obtain ⟨k, hk⟩ := F.power; rw [hk]; exact Nat.two_pow_pos _
  unfold gfc64.proved.damm gfc64.proved.damm_loop
  apply loop.spec_decr_nat (fun p => length.val - p.2.val) (fun p => p.2.val ≤ length.val
    ∧ p.1.val = Gfc64.Check.damm base.val poly.val (nums (digits.val.take p.2.val)) ∧ p.1.val < base.val)
  · rintro ⟨sum, i⟩ ⟨hi, hs, hsum⟩
    simp only at hi hs hsum
    show gfc64.proved.damm_loop.body base poly digits length sum i ⦃ _ ⦄
    unfold gfc64.proved.damm_loop.body
    by_cases hlt : i < length
    · rw [ite_eq_left hlt]
      have hin : i.val < digits.val.length := by scalar_tac
      step with double_spec base poly sum F hsum as ⟨x, hx⟩
      step as ⟨d, hd'⟩
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      have hdl : d.val < base.val := hd _ (by rw [hd']; exact List.mem_map_of_mem (List.getElem_mem hin))
      have hy' : y.val = Gfc64.Check.step base.val poly.val sum.val d.val := by
        simp [hy, Gfc64.Check.step, hx]
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hi', nums, take_succ_map _ _ _ hin, hy', hs, hd']
        simp [Gfc64.Check.damm, nums, List.foldl_append]
      · rw [hy']; exact Gfc64.Check.step_lt F hsum hdl
    · rw [ite_eq_right hlt]
      have : i.val = length.val := by scalar_tac
      simpa [this] using ⟨this ▸ hs, hsum⟩
  · exact ⟨by simp, by simp [nums, Gfc64.Check.damm], by simpa using h0⟩

/-! ## Digits -/

theorem write_digits_spec (base : U32) (number : U128) (digits : Slice U32) (length : Usize) (hb : 0 < base.val)
    (hl : length.val ≤ digits.length) :
    gfc64.proved.write_digits base number digits length
      ⦃ r => nums r.val = toDigits base.val length.val number.val ++ (nums digits.val).drop length.val ⦄ := by
  have hb32 : base.val < 2 ^ UScalarTy.U32.numBits := by have := base.hBounds; scalar_tac
  unfold gfc64.proved.write_digits gfc64.proved.write_digits_loop
  apply loop.spec_decr_nat (fun p => p.2.2.val) (fun p => p.2.2.val ≤ p.1.length
    ∧ toDigits base.val p.2.2.val p.2.1.val ++ (nums p.1.val).drop p.2.2.val
      = toDigits base.val length.val number.val ++ (nums digits.val).drop length.val)
  · rintro ⟨ds, rest, i⟩ ⟨hi, h⟩
    simp only at hi h
    show gfc64.proved.write_digits_loop.body base ds rest i ⦃ _ ⦄
    unfold gfc64.proved.write_digits_loop.body
    by_cases hpos : i > 0#usize
    · rw [ite_eq_left hpos]
      have hds : i.val ≤ ds.val.length := by scalar_tac
      step as ⟨i', hi'⟩
      have hii : i.val = i'.val + 1 := by clear h; scalar_tac
      step as ⟨b, hbv⟩
      have hbv' : b.val = base.val := by simp [hbv]
      step as ⟨m, hm⟩
      step as ⟨c, hc⟩
      have hc' : c.val = rest.val % base.val := by
        have : rest.val % base.val < base.val := Nat.mod_lt _ hb
        rw [hc, UScalar.cast_val_eq, Nat.mod_eq_of_lt, hm, hbv']
        rw [hm, hbv']; exact lt_trans this hb32
      step as ⟨s, hs⟩
      step as ⟨b', hb'⟩
      have hb'' : b'.val = base.val := by simp [hb']
      step as ⟨rest', hrest⟩
      refine ⟨by simp only [hs, Slice.length, Slice.set_val_eq, List.length_set]; omega, ?_, by omega⟩
      rw [← h, hii, toDigits, hrest, hb'', List.append_assoc]
      congr 1
      have hin : i'.val < (nums ds.val).length := by rw [nums, List.length_map]; omega
      rw [hs, Slice.set_val_eq, nums, List.map_set, List.drop_set, ite_eq_right (by omega), Nat.sub_self]
      change ((nums ds.val).drop i'.val).set 0 _ = _
      rw [List.drop_eq_getElem_cons hin, List.set_cons_zero, hc']
      rfl
    · rw [ite_eq_right hpos]
      have : i.val = 0 := by scalar_tac
      rw [this] at h
      simpa [toDigits] using h
  · exact ⟨hl, rfl⟩

theorem ofDigits_append_le (base : Nat) (hb : 0 < base) (xs ys : List Nat) :
    ofDigits base xs ≤ ofDigits base (xs ++ ys) := by
  unfold ofDigits
  rw [List.foldl_append]
  generalize List.foldl _ 0 xs = s
  induction ys generalizing s with
  | nil => exact le_refl _
  | cons y ys ih =>
    refine le_trans ?_ (ih (s * base + y))
    exact le_trans (Nat.le_mul_of_pos_right s hb) (Nat.le_add_right _ _)

theorem read_digits_spec (base : U32) (max : U128) (digits : Slice U32) (length : Usize) (hb : 0 < base.val)
    (hl : length.val ≤ digits.length) :
    gfc64.proved.read_digits base max digits length
      ⦃ r => r.map (·.val) =
        let n := ofDigits base.val (nums (digits.val.take length.val))
        if n ≤ max.val then some n else none ⦄ := by
  unfold gfc64.proved.read_digits gfc64.proved.read_digits_loop
  apply loop.spec_decr_nat (fun p => length.val - p.2.val) (fun p => p.2.val ≤ length.val
    ∧ p.1.val = ofDigits base.val (nums (digits.val.take p.2.val)))
  · rintro ⟨n, i⟩ ⟨hi, hn⟩
    simp only at hi hn
    show gfc64.proved.read_digits_loop.body base max digits length n i ⦃ _ ⦄
    unfold gfc64.proved.read_digits_loop.body
    by_cases hlt : i < length
    · rw [ite_eq_left hlt]
      have hin : i.val < digits.val.length := by scalar_tac
      have hnext : ofDigits base.val (nums (digits.val.take (i.val + 1))) = n.val * base.val + digits.val[i.val].val := by
        rw [nums, take_succ_map _ _ _ hin, hn]; simp [ofDigits, nums, List.foldl_append]
      have hlast : ofDigits base.val (nums (digits.val.take (i.val + 1)))
          ≤ ofDigits base.val (nums (digits.val.take length.val)) := by
        have : digits.val.take length.val
            = digits.val.take (i.val + 1) ++ (digits.val.take length.val).drop (i.val + 1) := by
          conv_lhs => rw [← List.take_append_drop (i.val + 1) (digits.val.take length.val)]
          rw [List.take_take, Nat.min_eq_left (by scalar_tac)]
        rw [this, nums, nums, List.map_append]
        exact ofDigits_append_le _ hb _ _
      step as ⟨b, hbv⟩
      have hbv' : b.val = base.val := by simp [hbv]
      have hmul := U128.checked_mul_bv_spec n b
      simp only [lift]
      cases hm : U128.checked_mul n b with
      | none =>
        simp only [hm, hbv'] at hmul
        have : ¬ ofDigits base.val (nums (digits.val.take length.val)) ≤ max.val := by scalar_tac
        simp [this]
      | some p =>
        simp only [hm, hbv'] at hmul
        obtain ⟨-, hp, -⟩ := hmul
        step as ⟨d, hd⟩
        have hadd := U128.checked_add_bv_spec p (UScalar.cast .U128 d)
        have hdv : (UScalar.cast .U128 d).val = d.val := by simp
        cases ha : U128.checked_add p (UScalar.cast .U128 d) with
        | none =>
          simp only [ha, hdv] at hadd; rw [hd] at hadd
          have : ¬ ofDigits base.val (nums (digits.val.take length.val)) ≤ max.val := by scalar_tac
          simp [this]
        | some q =>
          simp only [ha, hdv] at hadd
          obtain ⟨-, hq, -⟩ := hadd; rw [hd] at hq
          simp only
          step as ⟨i', hi'⟩
          exact ⟨by scalar_tac, by rw [hi', hnext, hq, hp], by scalar_tac⟩
    · rw [ite_eq_right hlt]
      have : i.val = length.val := by scalar_tac
      rw [this] at hn
      by_cases hle : n ≤ max
      · have : n.val ≤ max.val := by scalar_tac
        rw [ite_eq_left hle]; simp [← hn, this]
      · have : ¬ n.val ≤ max.val := by scalar_tac
        rw [ite_eq_right hle]; simp [← hn, this]
  · exact ⟨by simp, by simp [nums, ofDigits]⟩

/-! ## Characters -/

theorem contains_spec (chars : Slice Char) (c : Char) :
    gfc64.proved.contains chars c ⦃ b => b = chars.val.contains c ⦄ := by
  unfold gfc64.proved.contains gfc64.proved.contains_loop
  apply loop.spec_decr_nat (fun i : Usize => chars.val.length - i.val)
    (fun i => i.val ≤ chars.val.length ∧ (chars.val.drop i.val).contains c = chars.val.contains c)
  · rintro i ⟨hi, h⟩
    unfold gfc64.proved.contains_loop.body
    by_cases hlt : i < Slice.len chars
    · simp only [hlt, ite_true]
      have hin : i.val < chars.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hin, List.contains_cons] at h
      step as ⟨d, hd⟩
      by_cases hdc : d = c
      · rw [ite_eq_left hdc]
        rw [← hd, hdc, beq_self_eq_true, Bool.true_or] at h
        simp only [WP.spec_ok]; exact h
      · rw [ite_eq_right hdc]
        step as ⟨i', hi'⟩
        have : (c == chars.val[i.val]) = false := by rw [← hd]; simpa using fun e => hdc e.symm
        rw [this, Bool.false_or] at h
        exact ⟨by omega, by rw [hi']; exact h, by omega⟩
    · simp only [hlt, ite_false]
      have : chars.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le this] at h
      simp only [WP.spec_ok]; exact h
  · simp

theorem keep_spec (ignore code : Slice Char) :
    gfc64.proved.keep ignore code ⦃ r => r.val = code.val.filter (fun c => !ignore.val.contains c) ⦄ := by
  unfold gfc64.proved.keep gfc64.proved.keep_loop
  have hmax : code.val.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec Char × Usize => code.val.length - p.2.val)
    (fun p => p.2.val ≤ code.val.length ∧ p.1.val.length ≤ p.2.val
      ∧ p.1.val ++ (code.val.drop p.2.val).filter (fun c => !ignore.val.contains c)
        = code.val.filter (fun c => !ignore.val.contains c))
  · rintro ⟨kept, i⟩ ⟨hi, hk, h⟩
    simp only at hi hk h
    show gfc64.proved.keep_loop.body ignore code kept i ⦃ _ ⦄
    unfold gfc64.proved.keep_loop.body
    by_cases hlt : i < Slice.len code
    · simp only [hlt, ite_true]
      have hin : i.val < code.val.length := by scalar_tac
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
        step with alloc.vec.Vec.push_spec as ⟨kept', hkept⟩
        step as ⟨i', hi'⟩
        exact ⟨by omega, by rw [hkept, List.length_append]; simp; omega,
          by rw [hi', hkept, List.append_assoc]; simpa using h, by omega⟩
    · simp only [hlt, ite_false]
      have : code.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le this] at h
      simpa using h
  · simp

theorem push_all_spec (out : alloc.vec.Vec Char) (chars : Slice Char)
    (hroom : out.val.length + chars.val.length ≤ Usize.max) :
    gfc64.proved.push_all out chars ⦃ r => r.val = out.val ++ chars.val ⦄ := by
  unfold gfc64.proved.push_all gfc64.proved.push_all_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec Char × Usize => chars.val.length - p.2.val)
    (fun p => p.2.val ≤ chars.val.length ∧ p.1.val ++ chars.val.drop p.2.val = out.val ++ chars.val)
  · rintro ⟨o, i⟩ ⟨hi, h⟩
    simp only at hi h
    show gfc64.proved.push_all_loop.body chars o i ⦃ _ ⦄
    unfold gfc64.proved.push_all_loop.body
    by_cases hlt : i < Slice.len chars
    · simp only [hlt, ite_true]
      have hin : i.val < chars.val.length := by scalar_tac
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_drop] at hlen
      rw [List.drop_eq_getElem_cons hin] at h
      step as ⟨c, hc⟩
      step with alloc.vec.Vec.push_spec as ⟨o', ho⟩
      step as ⟨i', hi'⟩
      exact ⟨by omega, by rw [hi', ho, hc, List.append_assoc]; exact h, by omega⟩
    · simp only [hlt, ite_false]
      have : chars.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le this] at h
      simpa using h
  · simp

/-- The lookup of a character's digit answers (never panics), with the model's `value`. -/
def Looks {V : Type _} (inst : gfc64.proved.Values V) (values : V) (value : Char → Option Nat) : Prop :=
  ∀ c, inst.value values c ⦃ r => r.map (·.val) = value c ⦄

theorem read_values_spec {V : Type _} (inst : gfc64.proved.Values V) (values : V) (value : Char → Option Nat)
    (hv : Looks inst values value) (chars : Slice Char) :
    gfc64.proved.read_values inst values chars ⦃ r =>
      match r with
      | .Ok ds => chars.val.mapM value = some (nums ds.val)
      | .Err c => chars.val.mapM value = none ∧ c ∈ chars.val ∧ value c = none ⦄ := by
  unfold Looks at hv
  unfold gfc64.proved.read_values gfc64.proved.read_values_loop
  have hmax : chars.val.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => chars.val.length - p.2.val)
    (fun p => p.2.val ≤ chars.val.length ∧ p.1.val.length = p.2.val
      ∧ chars.val.mapM value = ((chars.val.drop p.2.val).mapM value).map (nums p.1.val ++ ·))
  · rintro ⟨ds, i⟩ ⟨hi, hl, h⟩
    simp only at hi hl h
    show gfc64.proved.read_values_loop.body inst values chars ds i ⦃ _ ⦄
    unfold gfc64.proved.read_values_loop.body
    by_cases hlt : i < Slice.len chars
    · simp only [hlt, ite_true]
      have hin : i.val < chars.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hin, List.mapM_cons] at h
      step as ⟨c, hc⟩
      step with hv as ⟨o, ho⟩
      rw [← hc, ← ho] at h
      cases o with
      | none =>
        simp only [WP.spec_ok]
        exact ⟨by rw [h]; rfl, by rw [hc]; exact List.getElem_mem hin, by rw [← ho]; rfl⟩
      | some d =>
        simp only
        step with alloc.vec.Vec.push_spec as ⟨ds', hds⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, by rw [hds, List.length_append]; simp; omega, ?_, by omega⟩
        rw [h, hi', hds]
        cases (chars.val.drop (i.val + 1)).mapM value <;> simp [nums]
    · simp only [hlt, ite_false]
      have : chars.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le this] at h
      simpa using h
  · simp [nums]

theorem write_groups_spec (chars : Slice Char) (groups : Slice Usize) (separator : Slice Char) (digits : Slice U32)
    (hd : ∀ d ∈ nums digits.val, d < chars.val.length)
    (hroom : digits.val.length * (separator.val.length + 1) ≤ Usize.max) :
    gfc64.proved.write_groups chars groups separator digits ⦃ r => r.val =
      Gfc64.Format.group separator.val (nums groups.val).head? (nums groups.val).tail 0
        ((nums digits.val).filterMap (chars.val[·]?)) ⦄ := by
  unfold gfc64.proved.write_groups gfc64.proved.write_groups_loop
  generalize hsep : separator.val.length = k at hroom
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec Char × Usize × Usize × Usize => digits.val.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ digits.val.length ∧ p.2.2.1.val ≤ p.2.2.2.val
      ∧ p.1.val.length ≤ p.2.2.2.val * (k + 1)
      ∧ p.1.val ++ Gfc64.Format.group separator.val (nums groups.val)[p.2.1.val]? ((nums groups.val).drop (p.2.1.val + 1))
          p.2.2.1.val ((nums (digits.val.drop p.2.2.2.val)).filterMap (chars.val[·]?))
        = Gfc64.Format.group separator.val (nums groups.val).head? (nums groups.val).tail 0
          ((nums digits.val).filterMap (chars.val[·]?)))
  · rintro ⟨out, g, filled, i⟩ ⟨hi, hf, hl, h⟩
    simp only at hi hf hl h
    show gfc64.proved.write_groups_loop.body chars groups separator digits out g filled i ⦃ _ ⦄
    unfold gfc64.proved.write_groups_loop.body
    by_cases hlt : i < Slice.len digits
    · simp only [hlt, ite_true]
      have hin : i.val < digits.val.length := by scalar_tac
      have hmax : digits.val.length ≤ Usize.max := by scalar_tac
      have hlen : (i.val + 1) * (k + 1) ≤ Usize.max := le_trans (Nat.mul_le_mul_right _ hin) hroom
      rw [Nat.succ_mul] at hlen
      have hdi : digits.val[i.val].val < chars.val.length := hd _ (List.mem_map_of_mem (List.getElem_mem hin))
      rw [List.drop_eq_getElem_cons hin, nums_cons, List.filterMap_cons, List.getElem?_eq_getElem hdi] at h
      simp only at h
      rw [Gfc64.Format.group] at h
      -- The separator, when a group is full.
      refine WP.spec_bind (Pₘ := fun q : alloc.vec.Vec Char × Usize × Usize => q.2.2.val ≤ i.val
        ∧ q.1.val.length ≤ i.val * (k + 1) + k
        ∧ q.1.val ++ chars.val[digits.val[i.val].val] :: Gfc64.Format.group separator.val (nums groups.val)[q.2.1.val]?
            ((nums groups.val).drop (q.2.1.val + 1)) (q.2.2.val + 1)
            ((nums (digits.val.drop (i.val + 1))).filterMap (chars.val[·]?))
          = Gfc64.Format.group separator.val (nums groups.val).head? (nums groups.val).tail 0
            ((nums digits.val).filterMap (chars.val[·]?))) ?_ ?_
      · by_cases hg : g < Slice.len groups
        · simp only [hg, ite_true]
          have hgn : g.val < groups.val.length := by scalar_tac
          have hgv : (nums groups.val)[g.val]? = some groups.val[g.val].val := by
            rw [nums, List.getElem?_map, List.getElem?_eq_getElem hgn]; rfl
          step as ⟨size, hsize⟩
          by_cases hfull : filled = size
          · rw [ite_eq_left hfull]
            rw [hgv, ← hsize, ← hfull, ite_eq_left rfl] at h
            step with push_all_spec as ⟨out', hout⟩
            step as ⟨g', hg'⟩
            have hlo : out'.val.length ≤ i.val * (k + 1) + k := by
              rw [hout, List.length_append, hsep]; omega
            by_cases hmore : g' < Slice.len groups
            · rw [ite_eq_left hmore]
              refine WP.spec_bind (Pₘ := fun x => x = g') (by simp) ?_
              rintro x hx; subst x
              have hmn : g.val + 1 < (nums groups.val).length := by rw [nums, List.length_map]; scalar_tac
              simp only [WP.spec_ok]
              refine ⟨by simp, hlo, ?_⟩
              rw [List.drop_eq_getElem_cons hmn] at h
              simp only [hout, hg', List.append_assoc, List.getElem?_eq_getElem hmn, show (0#usize).val = 0 from rfl, Nat.zero_add]
              exact h
            · rw [ite_eq_right hmore]
              refine WP.spec_bind (Pₘ := fun x => x = g) (by simp) ?_
              rintro x hx; subst x
              have hmn : (nums groups.val).length ≤ g.val + 1 := by rw [nums, List.length_map]; scalar_tac
              simp only [WP.spec_ok]
              refine ⟨by simp, hlo, ?_⟩
              rw [List.drop_eq_nil_of_le hmn] at h
              simp only [hout, List.append_assoc, List.drop_eq_nil_of_le hmn, hgv, ← hsize, ← hfull]
              simpa using h
          · rw [ite_eq_right hfull]
            have : ¬ (nums groups.val)[g.val]? = some filled.val := by
              rw [hgv, ← hsize]; intro e; injection e with e; exact hfull (UScalar.eq_of_val_eq e.symm)
            rw [ite_eq_right this] at h
            simp only [WP.spec_ok]
            exact ⟨hf, by omega, h⟩
        · simp only [hg, ite_false]
          have hgn : groups.val.length ≤ g.val := by scalar_tac
          have : (nums groups.val)[g.val]? = none := by rw [nums, List.getElem?_map, List.getElem?_eq_none hgn]; rfl
          rw [this, ite_eq_right (by simp), ← this] at h
          simp only [WP.spec_ok]
          exact ⟨hf, by omega, h⟩
      · rintro ⟨out', g', filled'⟩ ⟨hf', hl', h'⟩
        simp only at hf' hl' h'
        show (_ : Result _) ⦃ _ ⦄
        step as ⟨d, hdv⟩
        step as ⟨j, hj⟩
        have hj' : j.val = d.val := by
          rw [hj, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
          have := d.hBounds; scalar_tac
        step as ⟨c, hc⟩
        step with alloc.vec.Vec.push_spec as ⟨out'', hout⟩
        step as ⟨filled'', hfilled⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hout, hi', Nat.succ_mul, List.length_append]; simp; omega
        · rw [← h', hout, hi', hfilled, List.append_assoc]
          simp [hc, hj', hdv]
    · simp only [hlt, ite_false]
      have : digits.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le this] at h
      simpa [nums, Gfc64.Format.group] using h
  · simp [List.head?_eq_getElem?]

/-! ## Whole codes -/

theorem deref_val {α : Type _} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- The crate's `Format` describes the model's format `f`. -/
structure Matches {V : Type _} (inst : gfc64.proved.Values V) (format : gfc64.proved.Format V) (f : Gfc64.Format) :
    Prop where
  chars : format.chars.val = f.chars
  base : format.base.val = f.base
  max : format.max.val = f.max
  length : format.length.val = f.length
  groups : nums format.groups.val = f.groups
  separator : format.separator.val = f.separator
  ignore : format.ignore.val = f.ignore
  check : format.check.map (·.val) = f.check
  values : Looks inst format.values f.value
  /-- The longest code there could be fits in memory. -/
  room : (f.length + 1) * (f.separator.length + 1) ≤ Usize.max

variable {V : Type _} {inst : gfc64.proved.Values V} {format : gfc64.proved.Format V} {f : Gfc64.Format}

/-- The Rust `write_code` gives the model's code. -/
theorem write_code_spec (S : f.Sound) (M : Matches inst format f) (number : U128) :
    gfc64.proved.write_code format number ⦃ r => r.map (·.val) = f.encode number.val ⦄ := by
  have hb : 0 < format.base.val := by rw [M.base]; have := S.base; omega
  have hroom := M.room
  have hlen : f.length + 1 ≤ Usize.max := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hroom
  have hlt := Gfc64.Format.digits_lt S number.val
  unfold gfc64.proved.write_code Gfc64.Format.encode
  by_cases hbig : number > format.max
  · have : number.val > f.max := by rw [← M.max]; scalar_tac
    rw [ite_eq_left hbig, ite_eq_left this]; simp
  · have : ¬ number.val > f.max := by rw [← M.max]; scalar_tac
    rw [ite_eq_right hbig, ite_eq_right this]
    step with alloc.vec.from_elem_global_spec as ⟨zeros, hzeros, hzl⟩
    have hsl : zeros.slice.val = zeros.val := rfl
    have hzn : (nums zeros.val).length = f.length := by rw [nums, List.length_map, hzeros, List.length_replicate, M.length]
    simp only [lift]
    refine WP.spec_bind (Pₘ := fun q => q = alloc.vec.Vec.deref_mut zeros) (by simp) ?_
    rintro ⟨s0, back⟩ hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    step with write_digits_spec format.base number zeros.slice format.length hb
      (by rw [Slice.length, hsl, ← List.length_map (f := fun x : U32 => x.val)]; exact le_of_eq (by rw [M.length]; exact hzn.symm))
      as ⟨ds, hds⟩
    rw [hsl, M.length, List.drop_eq_nil_of_le (le_of_eq hzn), List.append_nil, M.base] at hds
    have hdl : ds.val.length = f.length := by
      rw [← List.length_map (f := fun x : U32 => x.val), ← nums, hds, Gfc64.length_toDigits]
    have hback : alloc.vec.Vec.deref ⟨ds⟩ = ds := Slice.ext _ _ (deref_val _)
    rw [hback]
    unfold Gfc64.Format.digits at hlt ⊢
    have hck := M.check
    cases hc : format.check with
    | none =>
      rw [hc] at hck
      simp only [← hck, Option.map_none] at hlt ⊢
      have hdv : (alloc.vec.Vec.deref ⟨ds⟩ : Slice U32).val = ds.val := deref_val _
      step with write_groups_spec (alloc.vec.Vec.deref format.chars) (alloc.vec.Vec.deref format.groups)
        (alloc.vec.Vec.deref format.separator) (alloc.vec.Vec.deref ⟨ds⟩)
        (by rw [hdv, hds, deref_val, M.chars]; exact hlt)
        (by rw [hdv, hdl, deref_val, M.separator]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hroom) as ⟨v, hv⟩
      simp only [Option.map_some, hv, hdv, hds, deref_val, M.chars, M.groups, M.separator]
    | some p =>
      rw [hc] at hck
      simp only [← hck, Option.map_some] at hlt ⊢
      have F : Gfc64.Check.Field format.base.val p.val := by rw [M.base]; exact S.field _ hck.symm
      have htake : ds.val.take format.length.val = ds.val := List.take_of_length_le (by rw [hdl, M.length])
      step with damm_spec format.base p ds format.length F (by rw [Slice.length, hdl, M.length])
        (by rw [hds, M.base]; intro d hd; exact hlt d (List.mem_append_left _ hd)) as ⟨sum, hsum, hsl⟩
      step with double_spec format.base p sum F hsl as ⟨x, hx⟩
      rw [htake, hds, M.base] at hsum
      rw [hsum, M.base] at hx
      step with alloc.vec.Vec.push_spec ⟨ds⟩ x (show ds.val.length < _ by omega) as ⟨all, hall⟩
      have hnums : nums all.val = toDigits f.base f.length number.val
          ++ [Gfc64.Check.double f.base p.val (Gfc64.Check.damm f.base p.val (toDigits f.base f.length number.val))] := by
        rw [hall, nums, List.map_append, ← nums, ← hx]; exact congrArg (· ++ _) hds
      have hal : all.val.length = f.length + 1 := by rw [hall, List.length_append]; exact congrArg (· + 1) hdl
      step with write_groups_spec (alloc.vec.Vec.deref format.chars) (alloc.vec.Vec.deref format.groups)
        (alloc.vec.Vec.deref format.separator) (alloc.vec.Vec.deref all)
        (by rw [deref_val, deref_val, hnums, M.chars]; exact hlt)
        (by rw [deref_val, deref_val, hal, M.separator]; exact hroom) as ⟨v, hv⟩
      have hv' := hv.trans (by rw [deref_val, deref_val, deref_val, deref_val, hnums, M.chars, M.groups, M.separator])
      simp only [Option.map_some, hv']

theorem mapM_length {g : Char → Option Nat} {cs : List Char} {ds} (h : cs.mapM g = some ds) :
    ds.length = cs.length := by
  induction cs generalizing ds with
  | nil => simp at h; simp [h]
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, -, rest, hrest, rfl⟩ := h
    simp [ih hrest]

/-- What `read_code` answered, as the model says it: the number, or none. -/
def answer {E : Type _} : core.result.Result U128 E → Option Nat
  | .Ok n => some n.val
  | .Err _ => none

theorem read_digits_answer (S : f.Sound) (M : Matches inst format f) (digits : Slice U32)
    (hl : f.length ≤ digits.val.length) :
    gfc64.proved.read_digits format.base format.max digits format.length ⦃ r => r.map (·.val) =
      if ofDigits f.base ((nums digits.val).take f.length) ≤ f.max
        then some (ofDigits f.base ((nums digits.val).take f.length)) else none ⦄ := by
  have h := read_digits_spec format.base format.max digits format.length (by rw [M.base]; have := S.base; omega)
    (by rw [Slice.length, M.length]; exact hl)
  simp only [nums, List.map_take] at h ⊢
  rw [M.length, M.max, M.base] at h
  exact h

/-- The Rust `read_code` gives a number just when the model does, and the same one. -/
theorem read_code_spec (S : f.Sound) (M : Matches inst format f) (code : Slice Char) :
    gfc64.proved.read_code inst format code ⦃ r => answer r = f.decode code.val ⦄ := by
  have hroom := M.room
  have hlen : f.length + 1 ≤ Usize.max := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hroom
  have hb : 0 < f.base := by have := S.base; omega
  have hll := M.length
  unfold gfc64.proved.read_code
  step with keep_spec as ⟨kept, hkept⟩
  have hkept' : kept.val = f.kept code.val := by rw [hkept, deref_val, M.ignore]; rfl
  have hck := M.check
  unfold Gfc64.Format.decode
  simp only [← hkept']
  cases hc : format.check with
  | none =>
    rw [hc] at hck
    simp only [← hck, Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero]
    refine WP.spec_bind (Pₘ := fun q => q = (none, format.length)) (by simp) ?_
    rintro ⟨check, expected⟩ hq
    obtain ⟨rfl, hexp⟩ := Prod.mk.inj hq
    by_cases hl : kept.val.length = f.length
    · have hl' : alloc.vec.Vec.len kept = expected := UScalar.eq_of_val_eq (by rw [hexp, hll, ← hl]; simp)
      simp only [hl', hl, ne_eq, not_true_eq_false, ite_false]
      refine (congrArg (fun x => x ⦃ _ ⦄) (ite_eq_right (by simp))).mpr ?_
      step with read_values_spec inst format.values f.value M.values (alloc.vec.Vec.deref kept) as ⟨r, hr⟩
      cases r with
      | Err c =>
        have hr1 : kept.val.mapM f.value = none := by rw [← deref_val kept]; exact hr.1
        simp [hr1, answer]
      | Ok ds =>
        have hr1 : kept.val.mapM f.value = some (nums ds.val) := by rw [← deref_val kept]; exact hr
        have hdl : (nums ds.val).length = f.length := by rw [← hl]; exact mapM_length hr1
        step with read_digits_answer S M (alloc.vec.Vec.deref ds)
          (by rw [deref_val, ← hdl, nums, List.length_map]) as ⟨o, ho⟩
        rw [deref_val] at ho
        rw [List.take_of_length_le (le_of_eq hdl)] at ho
        simp only [hr1, Option.bind_some, Gfc64.Format.read, Gfc64.Format.passes, ← hck, Option.map_none,
          Option.isSome_none, Bool.false_eq_true, ite_false, true_and]
        rw [← ho]
        cases o <;> simp [answer]
    · have hl' : alloc.vec.Vec.len kept ≠ expected := fun e => hl (by rw [← hll, ← hexp, ← e]; simp)
      simp [hexp, hll, hl, answer]
  | some p =>
    rw [hc] at hck
    simp only [← hck, Option.map_some, Option.isSome_some, ite_true]
    have F : Gfc64.Check.Field format.base.val p.val := by rw [M.base]; exact S.field _ hck.symm
    step as ⟨expected, hexp⟩
    rw [hll] at hexp
    by_cases hl : kept.val.length = f.length + 1
    · have hl' : alloc.vec.Vec.len kept = expected := UScalar.eq_of_val_eq (by rw [hexp, ← hl]; simp)
      simp only [hl', hl, bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false]
      step with read_values_spec inst format.values f.value M.values (alloc.vec.Vec.deref kept) as ⟨r, hr⟩
      cases r with
      | Err c =>
        have hr1 : kept.val.mapM f.value = none := by rw [← deref_val kept]; exact hr.1
        simp [hr1, answer]
      | Ok ds =>
        have hr1 : kept.val.mapM f.value = some (nums ds.val) := by rw [← deref_val kept]; exact hr
        have hdl : (nums ds.val).length = f.length + 1 := by rw [← hl]; exact mapM_length hr1
        have hdl' : ds.val.length = f.length + 1 := by rw [← hdl, nums, List.length_map]
        have hlt : ∀ d ∈ nums ds.val, d < format.base.val := by rw [M.base]; exact Gfc64.Format.mapM_lt S hr1
        step with damm_spec format.base p (alloc.vec.Vec.deref ds) expected F
          (by rw [Slice.length, deref_val, hexp, hdl']) (by rw [deref_val]; exact hlt) as ⟨sum, hsum, _⟩
        rw [deref_val, List.take_of_length_le (by rw [hexp, hdl']), M.base] at hsum
        simp only [hr1, Option.bind_some, Gfc64.Format.read, Gfc64.Format.passes, ← hck, Option.map_some,
          Option.isSome_some, ite_true, ← hsum]
        by_cases hz : sum = 0#u32
        · rw [hz]
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
          step with read_digits_answer S M (alloc.vec.Vec.deref ds)
            (by rw [deref_val]; omega) as ⟨o, ho⟩
          rw [deref_val] at ho
          rw [List.dropLast_eq_take, hdl, Nat.add_sub_cancel]
          simp only [show (0#u32).val = 0 from rfl, beq_self_eq_true, true_and]
          rw [← ho]
          cases o <;> simp [answer]
        · have hz' : ¬ sum.val = 0 := fun e => hz (UScalar.eq_of_val_eq e)
          simp [hz, hz', answer]
    · have hl' : alloc.vec.Vec.len kept ≠ expected := fun e => hl (by rw [← hexp, ← e]; simp)
      simp [hl', hl, answer]

/-- Rust reads back every code it writes. -/
theorem code_round_trip (S : f.Sound) (M : Matches inst format f)
    (hsep : ∀ c ∈ f.separator, f.ignore.contains c = true) (number : U128) (hn : number.val ≤ f.max) :
    ∃ code, gfc64.proved.write_code format number = ok (some code)
      ∧ gfc64.proved.read_code inst format (alloc.vec.Vec.deref code) = ok (.Ok number) := by
  obtain ⟨text, henc, hdec⟩ := Gfc64.Format.decode_encode S hsep number.val hn
  obtain ⟨o, ho, hw⟩ := answer_of (write_code_spec S M number)
  rw [henc] at hw
  cases o with
  | none => cases hw
  | some code =>
    simp only [Option.map_some, Option.some.injEq] at hw
    obtain ⟨r, hr, ha⟩ := answer_of (read_code_spec S M (alloc.vec.Vec.deref code))
    rw [deref_val, hw, hdec] at ha
    cases r with
    | Err e => cases ha
    | Ok n =>
      simp only [answer, Option.some.injEq] at ha
      exact ⟨code, ho, by rw [hr, UScalar.eq_of_val_eq ha]⟩

theorem refused (S : f.Sound) (M : Matches inst format f) (typo : Slice Char) (h : f.decode typo.val = none) :
    ∃ e, gfc64.proved.read_code inst format typo = ok (.Err e) := by
  obtain ⟨r, hr, ha⟩ := answer_of (read_code_spec S M typo)
  rw [h] at ha
  cases r with
  | Ok n => cases ha
  | Err e => exact ⟨e, hr⟩

theorem accepted (S : f.Sound) (M : Matches inst format f) (code : Slice Char) (n : U128)
    (h : gfc64.proved.read_code inst format code = ok (.Ok n)) : f.decode code.val = some n.val := by
  have := read_code_spec S M code
  simp only [h, WP.spec_ok, answer] at this
  exact this.symm

/-- With a check character, Rust refuses a valid code with any one character that counts read as another. -/
theorem code_single (S : f.Sound) (M : Matches inst format f) {p : Nat} (hp : f.check = some p)
    (code typo : Slice Char) (xs ys : List Char) (a b : Char) (ha : f.kept code.val = xs ++ a :: ys)
    (hb : f.kept typo.val = xs ++ b :: ys) (hab : f.value a ≠ f.value b) (n : U128)
    (h : gfc64.proved.read_code inst format code = ok (.Ok n)) :
    ∃ e, gfc64.proved.read_code inst format typo = ok (.Err e) :=
  refused S M typo (Gfc64.Format.decode_single S hp _ _ xs ys a b ha hb hab (accepted S M code n h))

/-- And with two different neighbours swapped. -/
theorem code_swap (S : f.Sound) (M : Matches inst format f) {p : Nat} (hp : f.check = some p)
    (code typo : Slice Char) (xs ys : List Char) (a b : Char) (ha : f.kept code.val = xs ++ a :: b :: ys)
    (hb : f.kept typo.val = xs ++ b :: a :: ys) (hab : f.value a ≠ f.value b) (n : U128)
    (h : gfc64.proved.read_code inst format code = ok (.Ok n)) :
    ∃ e, gfc64.proved.read_code inst format typo = ok (.Err e) :=
  refused S M typo (Gfc64.Format.decode_swap S hp _ _ xs ys a b ha hb hab (accepted S M code n h))

/-- And with two different characters swapped that are further apart, with fewer than `reach - 1` others between them. -/
theorem code_apart (S : f.Sound) (M : Matches inst format f) {p : Nat} (hp : f.check = some p)
    (code typo : Slice Char) (xs mid ys : List Char) (a b : Char) (ha : f.kept code.val = xs ++ a :: (mid ++ b :: ys))
    (hb : f.kept typo.val = xs ++ b :: (mid ++ a :: ys)) (hfar : mid.length + 1 < Gfc64.Check.reach f.base)
    (hab : f.value a ≠ f.value b) (n : U128) (h : gfc64.proved.read_code inst format code = ok (.Ok n)) :
    ∃ e, gfc64.proved.read_code inst format typo = ok (.Err e) :=
  refused S M typo (Gfc64.Format.decode_apart S hp _ _ xs mid ys a b ha hb hfar hab (accepted S M code n h))

/-- And with the same character in two places mistyped as another one in both. -/
theorem code_twin (S : f.Sound) (M : Matches inst format f) {p : Nat} (hp : f.check = some p)
    (code typo : Slice Char) (xs mid ys : List Char) (a b : Char) (ha : f.kept code.val = xs ++ a :: (mid ++ a :: ys))
    (hb : f.kept typo.val = xs ++ b :: (mid ++ b :: ys)) (hfar : mid.length + 1 < Gfc64.Check.reach f.base)
    (hab : f.value a ≠ f.value b) (n : U128) (h : gfc64.proved.read_code inst format code = ok (.Ok n)) :
    ∃ e, gfc64.proved.read_code inst format typo = ok (.Err e) :=
  refused S M typo (Gfc64.Format.decode_twin S hp _ _ xs mid ys a b ha hb hfar hab (accepted S M code n h))

#audit polynomial_spec damm_spec write_digits_spec read_digits_spec write_code_spec read_code_spec code_round_trip code_single code_swap
  code_apart code_twin

end RustProofs
