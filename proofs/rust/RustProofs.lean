import Translated
import Gfc64.Feistel
import Gfc64.Walk
import Gfc64.Audit

/-!
`Translated.lean` is the crate's `src/proved.rs`, put into Lean by Aeneas. It
gives what the model gives, so the model's theorems hold for it. What is
assumed about the code around it is written as `Answers` and `Steps` below.

"Gives" (`f x ⦃ r => ... ⦄`) also means that it finishes, and that no
arithmetic overflows and nothing panics on the way.
-/

open Aeneas Aeneas.Std Result
open Gfc64.Feistel (rounds unrounds round unround cut split join Fits)

namespace RustProofs

/-! ## The Feistel cipher -/

/-- The round function answers (never panics), with `g round half`. -/
def Answers {F : Type _} (inst : gfc64.proved.RoundFunction F) (f : F) (g : Nat → Nat → Nat) : Prop :=
  ∀ (i : Usize) (x : U32), inst.value f i x ⦃ v => v.val = g i.val x.val ⦄

/-- The model's list of round functions. -/
def fns (g : Nat → Nat → Nat) (count : Nat) : List (Nat → Nat) := (List.range count).map g

theorem and_mask (x h : Nat) : x &&& (2 ^ h - 1) = x % 2 ^ h := Nat.and_two_pow_sub_one_eq_mod x h

theorem shift_or (a b h : Nat) (hb : b < 2 ^ h) : a <<< h ||| b = a * 2 ^ h + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

theorem rounds_succ (g : Nat → Nat → Nat) (h i : Nat) (s : Nat × Nat) :
    rounds ((fns g (i + 1)).map (cut h)) s = round (cut h (g i)) (rounds ((fns g i).map (cut h)) s) := by
  simp [fns, rounds, List.range_succ, List.foldl_append]

/-- What is left to undo from round `i` up. -/
def undone (g : Nat → Nat → Nat) (h i count : Nat) (s : Nat × Nat) : Nat × Nat :=
  unrounds (((List.range' i (count - i)).map g).map (cut h)) s

theorem undone_pred (g : Nat → Nat → Nat) (h i count : Nat) (hi : i < count) (s : Nat × Nat) :
    undone g h i count s = unround (cut h (g i)) (undone g h (i + 1) count s) := by
  unfold undone
  rw [show count - i = (count - (i + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem pow_le_32 {h : Nat} (hh : h ≤ 32) : 2 ^ h ≤ 4294967296 := by
  calc 2 ^ h ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hh
    _ = 4294967296 := by norm_num

theorem encrypt_loop_spec {F : Type _} (inst : gfc64.proved.RoundFunction F) (f : F) (g : Nat → Nat → Nat)
    (hg : Answers inst f g) (count : Usize) (h : Nat) (hh : h ≤ 32) (mask l r : U64)
    (hm : mask.val = 2 ^ h - 1) (s : Nat × Nat) (hs : (l.val, r.val) = s) (hf : Fits h s) :
    gfc64.proved.feistel_encrypt_loop inst f count mask l r 0#usize
      ⦃ p => (p.1.val, p.2.val) = rounds ((fns g count.val).map (cut h)) s ⦄ := by
  have hp := pow_le_32 hh
  unfold Answers at hg
  unfold gfc64.proved.feistel_encrypt_loop
  apply loop.spec_decr_nat (fun p => count.val - p.2.2.val)
    (fun p => p.2.2.val ≤ count.val ∧ (p.1.val, p.2.1.val) = rounds ((fns g p.2.2.val).map (cut h)) s)
  · rintro ⟨l, r, i⟩ ⟨hi, hlr⟩
    have hfit := Gfc64.Feistel.fits_rounds h (fns g i.val) s hf
    rw [← hlr] at hfit
    obtain ⟨hl, hr⟩ := hfit
    simp only at hi hlr hl hr
    show gfc64.proved.feistel_encrypt_loop.body inst f count mask l r i ⦃ _ ⦄
    unfold gfc64.proved.feistel_encrypt_loop.body
    by_cases hlt : i < count
    · rw [ite_eq_left hlt]
      step as ⟨x, hx⟩
      have hc : x.val = r.val := by
        simp [hx, UScalar.cast_val_eq]; omega
      step with hg as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨m, hm'⟩
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi', rounds_succ, ← hlr]
      simp only [round, cut, Prod.mk.injEq, true_and]
      simp [hy, hm', hw, hv, hm, hc]
    · rw [ite_eq_right hlt]
      have : i.val = count.val := by scalar_tac
      simpa [this] using hlr
  · exact ⟨by simp, by simpa [fns, rounds] using hs⟩

theorem decrypt_loop_spec {F : Type _} (inst : gfc64.proved.RoundFunction F) (f : F) (g : Nat → Nat → Nat)
    (hg : Answers inst f g) (count : Usize) (h : Nat) (hh : h ≤ 32) (mask l r : U64)
    (hm : mask.val = 2 ^ h - 1) (s : Nat × Nat) (hs : (l.val, r.val) = s) (hf : Fits h s) :
    gfc64.proved.feistel_decrypt_loop inst f mask l r count
      ⦃ p => (p.1.val, p.2.val) = unrounds ((fns g count.val).map (cut h)) s ⦄ := by
  have hp := pow_le_32 hh
  unfold Answers at hg
  unfold gfc64.proved.feistel_decrypt_loop
  apply loop.spec_decr_nat (fun p => p.2.2.val)
    (fun p => p.2.2.val ≤ count.val ∧ (p.1.val, p.2.1.val) = undone g h p.2.2.val count.val s)
  · rintro ⟨l, r, i⟩ ⟨hi, hlr⟩
    have hfit : Fits h (undone g h i.val count.val s) := Gfc64.Feistel.fits_unrounds h _ s hf
    simp only at hlr hi
    rw [← hlr] at hfit
    obtain ⟨hl, hr⟩ := hfit
    simp only at hl hr
    show gfc64.proved.feistel_decrypt_loop.body inst f mask l r i ⦃ _ ⦄
    unfold gfc64.proved.feistel_decrypt_loop.body
    by_cases hpos : i > 0#usize
    · rw [ite_eq_left hpos]
      step as ⟨i', hi'⟩
      step as ⟨x, hx⟩
      have hc : x.val = l.val := by
        simp [hx, UScalar.cast_val_eq]; omega
      step with hg as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨m, hm'⟩
      step as ⟨y, hy⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [undone_pred g h i'.val count.val (by scalar_tac), show i'.val + 1 = i.val by scalar_tac, ← hlr]
      simp only [unround, cut, Prod.mk.injEq, and_true]
      simp [hy, hm', hw, hv, hm, hc]
    · rw [ite_eq_right hpos]
      have h0 : i.val = 0 := by scalar_tac
      rw [h0] at hlr
      simpa [undone, fns, List.range_eq_range'] using hlr
  · exact ⟨le_refl _, by simpa [undone, unrounds] using hs⟩

/-- The Rust `feistel_encrypt` gives the model's `encrypt`, for any round function. -/
theorem feistel_encrypt_spec {F : Type _} (inst : gfc64.proved.RoundFunction F) (f : F) (g : Nat → Nat → Nat)
    (hg : Answers inst f g) (count : Usize) (half : U32) (number : U64) (hh : half.val ≤ 32)
    (hn : number.val < 2 ^ (2 * half.val)) :
    gfc64.proved.feistel_encrypt inst f count half number
      ⦃ c => c.val = Gfc64.Feistel.encrypt half.val (fns g count.val) number.val ⦄ := by
  have hp := pow_le_32 hh
  have hpos : 0 < 2 ^ half.val := Nat.two_pow_pos _
  unfold gfc64.proved.feistel_encrypt
  step as ⟨i, hi⟩
  have hi' : i.val = 2 ^ half.val := by
    rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; scalar_tac
  step as ⟨mask, hm⟩
  step as ⟨l, hl⟩
  simp only [lift]
  have hr : (number &&& mask).val = number.val % 2 ^ half.val := by
    simp [hm, hi']
  have hl' : l.val = number.val / 2 ^ half.val := by rw [hl, Nat.shiftRight_eq_div_pow]
  have hfit := Gfc64.Feistel.fits_split half.val number.val hn
  have hloop := encrypt_loop_spec inst f g hg count half.val hh mask l (number &&& mask)
    (by rw [hm, hi']) (split half.val number.val) (by simp [split, hl', hr]) hfit
  step with hloop as ⟨a, b, hab⟩
  have hout := Gfc64.Feistel.fits_rounds half.val (fns g count.val) _ hfit
  rw [← hab] at hout
  obtain ⟨ha, hb⟩ := hout
  simp only at ha hb
  step as ⟨j, hj⟩
  have hj' : j.val = a.val <<< half.val := by
    rw [hj, Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]
    calc a.val * 2 ^ half.val < 2 ^ half.val * 2 ^ half.val := Nat.mul_lt_mul_of_pos_right ha hpos
      _ ≤ 4294967296 * 4294967296 := Nat.mul_le_mul hp hp
      _ = U64.size := by simp [U64.size_eq]
  simp only [Gfc64.Feistel.encrypt, ← hab, join]
  simp [hj', shift_or _ _ _ hb]

/-- The Rust `feistel_decrypt` gives the model's `decrypt`, for any round function. -/
theorem feistel_decrypt_spec {F : Type _} (inst : gfc64.proved.RoundFunction F) (f : F) (g : Nat → Nat → Nat)
    (hg : Answers inst f g) (count : Usize) (half : U32) (number : U64) (hh : half.val ≤ 32)
    (hn : number.val < 2 ^ (2 * half.val)) :
    gfc64.proved.feistel_decrypt inst f count half number
      ⦃ c => c.val = Gfc64.Feistel.decrypt half.val (fns g count.val) number.val ⦄ := by
  have hp := pow_le_32 hh
  have hpos : 0 < 2 ^ half.val := Nat.two_pow_pos _
  unfold gfc64.proved.feistel_decrypt
  step as ⟨i, hi⟩
  have hi' : i.val = 2 ^ half.val := by
    rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; scalar_tac
  step as ⟨mask, hm⟩
  step as ⟨l, hl⟩
  simp only [lift]
  have hr : (number &&& mask).val = number.val % 2 ^ half.val := by
    simp [hm, hi']
  have hl' : l.val = number.val / 2 ^ half.val := by rw [hl, Nat.shiftRight_eq_div_pow]
  have hfit := Gfc64.Feistel.fits_split half.val number.val hn
  have hloop := decrypt_loop_spec inst f g hg count half.val hh mask l (number &&& mask)
    (by rw [hm, hi']) (split half.val number.val) (by simp [split, hl', hr]) hfit
  step with hloop as ⟨a, b, hab⟩
  have hout := Gfc64.Feistel.fits_unrounds half.val (fns g count.val) _ hfit
  rw [← hab] at hout
  obtain ⟨ha, hb⟩ := hout
  simp only at ha hb
  step as ⟨j, hj⟩
  have hj' : j.val = a.val <<< half.val := by
    rw [hj, Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]
    calc a.val * 2 ^ half.val < 2 ^ half.val * 2 ^ half.val := Nat.mul_lt_mul_of_pos_right ha hpos
      _ ≤ 4294967296 * 4294967296 := Nat.mul_le_mul hp hp
      _ = U64.size := by simp [U64.size_eq]
  simp only [Gfc64.Feistel.decrypt, ← hab, join]
  simp [hj', shift_or _ _ _ hb]

/-- Rust's `feistel_decrypt` undoes its `feistel_encrypt`. -/
theorem feistel_round_trip {F : Type _} (inst : gfc64.proved.RoundFunction F) (f : F) (g : Nat → Nat → Nat)
    (hg : Answers inst f g) (count : Usize) (half : U32) (number : U64) (hh : half.val ≤ 32)
    (hn : number.val < 2 ^ (2 * half.val)) :
    (do let c ← gfc64.proved.feistel_encrypt inst f count half number
        gfc64.proved.feistel_decrypt inst f count half c) ⦃ n => n = number ⦄ := by
  step with feistel_encrypt_spec inst f g hg as ⟨c, hc⟩
  have hlt := Gfc64.Feistel.encrypt_lt half.val (fns g count.val) number.val hn
  step with feistel_decrypt_spec inst f g hg as ⟨n, hn'⟩
  apply UScalar.eq_of_val_eq
  rw [hn', hc, Gfc64.Feistel.decrypt_encrypt _ _ _ hn]

/-! ## Cycle walking -/

theorem answer_of {α : Type _} {x : Result α} {p : α → Prop} (h : x ⦃ p ⦄) : ∃ v, x = ok v ∧ p v := by
  cases x <;> simp_all

/-- One pass of the cipher answers `c x` for numbers below `N`, without an error. -/
def Steps {S E : Type _} (inst : gfc64.proved.Step S E) (cipher : S) (N : Nat) (c : Nat → Nat) : Prop :=
  ∀ x : U128, x.val < N → inst.step cipher x ⦃ r => ∃ v, r = core.result.Result.Ok v ∧ v.val = c x.val ⦄

theorem walk_loop_spec {S E : Type _} (inst : gfc64.proved.Step S E) (cipher : S) (N : Nat) (c : Nat → Nat)
    (hs : Steps inst cipher N c) (hc : ∀ x < N, c x < N) (max : U128) (y fuel : Nat) (v : U128) (hv : v.val < N)
    (h : (if v.val ≤ max.val then some v.val else Gfc64.walk c max.val fuel v.val) = some y) :
    gfc64.proved.walk_loop inst cipher max v ⦃ r => ∃ w, r = core.result.Result.Ok w ∧ w.val = y ⦄ := by
  -- A number that fits ends the loop.
  have stop : ∀ v : U128, v.val ≤ max.val → v.val = y →
      gfc64.proved.walk_loop inst cipher max v ⦃ r => ∃ w, r = core.result.Result.Ok w ∧ w.val = y ⦄ := by
    intro v hle hy
    have hngt : ¬ v > max := by scalar_tac
    unfold gfc64.proved.walk_loop
    unfold loop
    simp only [gfc64.proved.walk_loop.body, hngt, ite_false]
    simp [hy]
  induction fuel generalizing v with
  | zero =>
    by_cases hle : v.val ≤ max.val
    · rw [ite_eq_left hle, Option.some.injEq] at h
      exact stop v hle h
    · rw [ite_eq_right hle] at h; simp [Gfc64.walk] at h
  | succ fuel ih =>
    by_cases hle : v.val ≤ max.val
    · rw [ite_eq_left hle, Option.some.injEq] at h
      exact stop v hle h
    · rw [ite_eq_right hle] at h
      have hgt : v > max := by scalar_tac
      unfold gfc64.proved.walk_loop
      unfold loop
      refine WP.spec_bind (Pₘ := fun r => ∃ w : U128, r = ControlFlow.cont w ∧ w.val = c v.val) ?_ ?_
      · simp only [gfc64.proved.walk_loop.body, hgt, ite_true]
        refine WP.spec_bind (hs v hv) ?_
        rintro r ⟨w, rfl, hw⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch, hw]
      · rintro r ⟨w, rfl, hw⟩
        exact ih w (by rw [hw]; exact hc _ hv) (by rw [hw]; simpa [Gfc64.walk] using h)

/-- The Rust `walk` ends, with the number the model's walk gives. -/
theorem walk_spec {S E : Type _} (inst : gfc64.proved.Step S E) (cipher : S) (N : Nat) (c : Nat → Nat)
    (hs : Steps inst cipher N c) (hc : ∀ x < N, c x < N) (max x : U128) (hx : x.val < N) (y fuel : Nat)
    (h : Gfc64.walk c max.val fuel x.val = some y) :
    gfc64.proved.walk inst cipher max x ⦃ r => ∃ w, r = core.result.Result.Ok w ∧ w.val = y ⦄ := by
  cases fuel with
  | zero => simp [Gfc64.walk] at h
  | succ fuel =>
    unfold gfc64.proved.walk
    refine WP.spec_bind (hs x hx) ?_
    rintro r ⟨w, rfl, hw⟩
    have := walk_loop_spec inst cipher N c hs hc max y fuel w (by rw [hw]; exact hc _ hx)
      (by rw [hw]; simpa [Gfc64.walk] using h)
    simpa [core.result.Result.Insts.CoreOpsTry.branch] using this

/-- Rust's walk always ends at a number that fits, and walking back with the inverse cipher ends where it started. -/
theorem walk_round_trip {S T E : Type _} (instS : gfc64.proved.Step S E) (instT : gfc64.proved.Step T E)
    (forward : S) (back : T) (N : Nat) (c d : Nat → Nat) (hs : Steps instS forward N c) (ht : Steps instT back N d)
    (hc : ∀ x < N, c x < N) (hd : ∀ x < N, d x < N) (hdc : ∀ x < N, d (c x) = x)
    (max x : U128) (hmax : max.val < N) (hx : x.val ≤ max.val) :
    ∃ y : U128, y.val ≤ max.val
      ∧ gfc64.proved.walk instS forward max x = ok (.Ok y) ∧ gfc64.proved.walk instT back max y = ok (.Ok x) := by
  obtain ⟨y, hy, hfit, hback⟩ := Gfc64.walk_complete hc hdc hmax x.val hx
  have h1 := walk_spec instS forward N c hs hc max x (by omega) y N hy
  obtain ⟨r, hr, w, rfl, hw⟩ := answer_of h1
  have h2 := walk_spec instT back N d ht hd max w (by omega) x.val N (by rw [hw]; exact hback)
  obtain ⟨r, hr', z, rfl, hz⟩ := answer_of h2
  refine ⟨w, by omega, hr, ?_⟩
  rw [hr', UScalar.eq_of_val_eq hz]

#audit feistel_encrypt_spec feistel_decrypt_spec feistel_round_trip walk_spec walk_round_trip

end RustProofs
