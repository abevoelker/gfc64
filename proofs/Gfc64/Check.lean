/-!
The check character: Damm's algorithm over GF(2^k), with `x * y = 2x + y`.

The facts about each field are checked by Lean's kernel for every pair of
digits; the theorems about codes of any length follow from them.
-/

namespace Gfc64.Check

/-- The irreducible polynomial for an alphabet of this size. -/
def polynomial : Nat → Option Nat
  | 4 => some 0b111
  | 8 => some 0b1011
  | 16 => some 0b10011
  | 32 => some 0b100101
  | 64 => some 0b1000011
  | 128 => some 0b10000011
  | 256 => some 0b100011011
  | _ => none

/-- Doubling in the field. -/
def double (base poly x : Nat) : Nat := if 2 * x ≥ base then (2 * x) ^^^ poly else 2 * x

def step (base poly sum d : Nat) : Nat := double base poly sum ^^^ d

def damm (base poly : Nat) (ds : List Nat) : Nat := ds.foldl (step base poly) 0

/-- What the theorems need of a field. -/
structure Field (base poly : Nat) : Prop where
  power : ∃ k, base = 2 ^ k
  lt : ∀ x < base, double base poly x < base
  linear : ∀ x < base, ∀ y < base, double base poly (x ^^^ y) = double base poly x ^^^ double base poly y
  inj : ∀ x < base, double base poly x = 0 → x = 0
  fixed : ∀ x < base, double base poly x = x → x = 0

theorem field {base poly : Nat} (h : polynomial base = some poly) : Field base poly := by
  unfold polynomial at h
  split at h <;> first
    | (injection h with h; subst h
       exact ⟨by first
                | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
                | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩,
              by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
    | cases h

variable {base poly : Nat}

theorem xor_lt (F : Field base poly) {x y : Nat} (hx : x < base) (hy : y < base) : x ^^^ y < base := by
  obtain ⟨k, rfl⟩ := F.power; exact Nat.xor_lt_two_pow hx hy

theorem xor_eq_zero {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  have : x ^^^ y ^^^ y = 0 ^^^ y := by rw [h]
  simpa [Nat.xor_assoc] using this

theorem step_lt (F : Field base poly) {s d : Nat} (hs : s < base) (hd : d < base) : step base poly s d < base :=
  xor_lt F (F.lt s hs) hd

theorem fold_lt (F : Field base poly) (ds : List Nat) (hds : ∀ d ∈ ds, d < base) (s) (hs : s < base) :
    ds.foldl (step base poly) s < base := by
  induction ds generalizing s with
  | nil => exact hs
  | cons d ds ih =>
    exact ih (fun x hx => hds x (by simp [hx])) _ (step_lt F hs (hds d (by simp)))

theorem double_inj (F : Field base poly) {x y : Nat} (hx : x < base) (hy : y < base)
    (h : double base poly x = double base poly y) : x = y := by
  refine xor_eq_zero (F.inj _ (xor_lt F hx hy) ?_)
  rw [F.linear x hx y hy, h, Nat.xor_self]

theorem xor_cancel {x y d : Nat} (h : x ^^^ d = y ^^^ d) : x = y := by
  have : x ^^^ d ^^^ d = y ^^^ d ^^^ d := by rw [h]
  simpa [Nat.xor_assoc] using this

/-- Two running values that differ keep differing as the same digits follow. -/
theorem fold_inj (F : Field base poly) (ds : List Nat) (hds : ∀ d ∈ ds, d < base) (s t)
    (hs : s < base) (ht : t < base) (h : ds.foldl (step base poly) s = ds.foldl (step base poly) t) : s = t := by
  induction ds generalizing s t with
  | nil => exact h
  | cons d ds ih =>
    have hd := hds d (by simp)
    exact double_inj F hs ht (xor_cancel
      (ih (fun x hx => hds x (by simp [hx])) _ _ (step_lt F hs hd) (step_lt F ht hd) h))

/-- With its check digit at the end, a code's value is zero. -/
theorem damm_check (ds : List Nat) :
    damm base poly (ds ++ [double base poly (damm base poly ds)]) = 0 := by
  simp [damm, step, List.foldl_append]

/-- One wrong digit, anywhere, changes the value. -/
theorem damm_single (F : Field base poly) (xs ys : List Nat) (a b : Nat) (hx : ∀ d ∈ xs, d < base)
    (hy : ∀ d ∈ ys, d < base) (ha : a < base) (hb : b < base)
    (h : damm base poly (xs ++ a :: ys) = damm base poly (xs ++ b :: ys)) : a = b := by
  simp only [damm, List.foldl_append, List.foldl_cons] at h
  have h0 : 0 < base := by omega
  have hs := fold_lt F xs hx 0 h0
  have := fold_inj F ys hy _ _ (step_lt F hs ha) (step_lt F hs hb) h
  unfold step at this
  rw [Nat.xor_comm _ a, Nat.xor_comm _ b] at this
  exact xor_cancel this

/-- Swapping two neighbours, anywhere, changes the value (unless they are the same). -/
theorem damm_swap (F : Field base poly) (xs ys : List Nat) (a b : Nat) (hx : ∀ d ∈ xs, d < base)
    (hy : ∀ d ∈ ys, d < base) (ha : a < base) (hb : b < base)
    (h : damm base poly (xs ++ a :: b :: ys) = damm base poly (xs ++ b :: a :: ys)) : a = b := by
  simp only [damm, List.foldl_append, List.foldl_cons] at h
  have h0 : 0 < base := by omega
  have hs := fold_lt F xs hx 0 h0
  have h1 := fold_inj F ys hy _ _ (step_lt F (step_lt F hs ha) hb) (step_lt F (step_lt F hs hb) ha) h
  generalize ds : xs.foldl (step base poly) 0 = s at hs h1
  simp only [step] at h1
  have hd := F.lt _ hs
  rw [F.linear _ hd _ ha, F.linear _ hd _ hb, Nat.xor_assoc, Nat.xor_assoc,
    Nat.xor_comm (double base poly (double base poly s)), Nat.xor_comm (double base poly (double base poly s))] at h1
  have h2 := xor_cancel h1
  refine xor_eq_zero (F.fixed _ (xor_lt F ha hb) ?_)
  rw [F.linear a ha b hb]
  generalize double base poly a = da at h2 ⊢
  generalize double base poly b = db at h2 ⊢
  calc da ^^^ db = (da ^^^ b) ^^^ (b ^^^ db) := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc b b, Nat.xor_self, Nat.zero_xor]
    _ = (db ^^^ a) ^^^ (b ^^^ db) := by rw [h2]
    _ = a ^^^ b := by
        rw [Nat.xor_comm db a, Nat.xor_comm b db, Nat.xor_assoc, ← Nat.xor_assoc db db, Nat.xor_self, Nat.zero_xor]

end Gfc64.Check
