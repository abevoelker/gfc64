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

/-- `x` doubled `m` times. -/
def doubled (base poly : Nat) : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => double base poly (doubled base poly m x)

/-- How many doublings bring every digit back to itself. The check character catches a swap of two
characters that are fewer places apart than this. -/
def reach : Nat → Nat
  | 4 => 3
  | 8 => 7
  | 16 => 15
  | 32 => 31
  | 64 => 63
  | 128 => 127
  | 256 => 51
  | _ => 0

/-- `y`, doubled 1 to `m` times, is never `x`. -/
def avoids (base poly x : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, y => double base poly y != x && avoids base poly x m (double base poly y)

/-- What the theorems need of a field. -/
structure Field (base poly : Nat) : Prop where
  power : ∃ k, base = 2 ^ k
  lt : ∀ x < base, double base poly x < base
  linear : ∀ x < base, ∀ y < base, double base poly (x ^^^ y) = double base poly x ^^^ double base poly y
  inj : ∀ x < base, double base poly x = 0 → x = 0
  fixed : ∀ x < base, double base poly x = x → x = 0
  far : ∀ x < base, x ≠ 0 → avoids base poly x (reach base - 1) x = true

theorem field {base poly : Nat} (h : polynomial base = some poly) : Field base poly := by
  unfold polynomial at h
  split at h <;> first
    | (injection h with h; subst h
       exact ⟨by first
                | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
                | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩,
              by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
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

/-! ## Characters further apart -/

theorem doubled_succ' (m x : Nat) : doubled base poly (m + 1) x = doubled base poly m (double base poly x) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (double base poly) ih

theorem doubled_lt (F : Field base poly) (m : Nat) {x : Nat} (hx : x < base) : doubled base poly m x < base := by
  induction m with
  | zero => exact hx
  | succ m ih => exact F.lt _ ih

theorem doubled_xor (F : Field base poly) (m : Nat) {x y : Nat} (hx : x < base) (hy : y < base) :
    doubled base poly m (x ^^^ y) = doubled base poly m x ^^^ doubled base poly m y := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [doubled, ih]; exact F.linear _ (doubled_lt F m hx) _ (doubled_lt F m hy)

theorem avoids_doubled {x : Nat} (k y : Nat) (h : avoids base poly x k y = true) (m : Nat) (hm : m < k) :
    doubled base poly (m + 1) y ≠ x := by
  induction k generalizing y m with
  | zero => omega
  | succ k ih =>
    simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    cases m with
    | zero => exact h.1
    | succ m => rw [doubled_succ']; exact ih _ h.2 m (by omega)

/-- Doubled up to `reach - 1` times, no digit but zero is itself again. -/
theorem doubled_fixed (F : Field base poly) {m x : Nat} (hm : m + 1 < reach base) (hx : x < base)
    (h : doubled base poly (m + 1) x = x) : x = 0 :=
  Decidable.byContradiction fun h0 => avoids_doubled _ _ (F.far x hx h0) m (by omega) h

/-- A change in the running value, after more digits, is the change doubled once for each. -/
theorem fold_xor (F : Field base poly) (ds : List Nat) (hds : ∀ d ∈ ds, d < base) (s e : Nat) (hs : s < base)
    (he : e < base) :
    ds.foldl (step base poly) (s ^^^ e) = ds.foldl (step base poly) s ^^^ doubled base poly ds.length e := by
  induction ds generalizing s e with
  | nil => rfl
  | cons d ds ih =>
    have hd := hds d (by simp)
    have h1 : step base poly (s ^^^ e) d = step base poly s d ^^^ double base poly e := by
      simp only [step, F.linear s hs e he]
      rw [Nat.xor_assoc, Nat.xor_comm (double base poly e), ← Nat.xor_assoc]
    simp only [List.foldl_cons, List.length_cons, h1]
    rw [ih (fun x hx => hds x (by simp [hx])) _ _ (step_lt F hs hd) (F.lt e he), doubled_succ']

/-- Two changes, `a` for `b` and further on `c` for `d`, go unnoticed only when they cancel out. -/
theorem damm_two (F : Field base poly) (xs mid ys : List Nat) (a b c d : Nat) (hx : ∀ d ∈ xs, d < base)
    (hm : ∀ d ∈ mid, d < base) (hy : ∀ d ∈ ys, d < base) (ha : a < base) (hb : b < base) (hc : c < base)
    (hd : d < base)
    (h : damm base poly (xs ++ a :: (mid ++ c :: ys)) = damm base poly (xs ++ b :: (mid ++ d :: ys))) :
    doubled base poly (mid.length + 1) (a ^^^ b) = c ^^^ d := by
  simp only [damm, List.foldl_append, List.foldl_cons] at h
  have hs := F.lt _ (fold_lt F xs hx 0 (by omega))
  have h1 := fold_inj F ys hy _ _ (step_lt F (fold_lt F mid hm _ (step_lt F (fold_lt F xs hx 0 (by omega)) ha)) hc)
    (step_lt F (fold_lt F mid hm _ (step_lt F (fold_lt F xs hx 0 (by omega)) hb)) hd) h
  generalize xs.foldl (step base poly) 0 = s at hs h1
  have hmid := fold_lt F mid hm _ hs
  unfold step at h1
  change double base poly (mid.foldl (step base poly) _) ^^^ c = double base poly (mid.foldl (step base poly) _) ^^^ d at h1
  rw [fold_xor F mid hm _ a hs ha, fold_xor F mid hm _ b hs hb, F.linear _ hmid _ (doubled_lt F _ ha),
    F.linear _ hmid _ (doubled_lt F _ hb)] at h1
  rw [doubled_xor F _ ha hb]
  simp only [doubled]
  generalize double base poly (doubled base poly mid.length a) = p at h1 ⊢
  generalize double base poly (doubled base poly mid.length b) = q at h1 ⊢
  generalize double base poly (mid.foldl (step base poly) _) = r at h1
  have h2 : p ^^^ c = q ^^^ d := by
    rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm r, Nat.xor_comm r] at h1; exact xor_cancel h1
  calc p ^^^ q = (p ^^^ c) ^^^ (c ^^^ q) := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc c c, Nat.xor_self, Nat.zero_xor]
    _ = (q ^^^ d) ^^^ (c ^^^ q) := by rw [h2]
    _ = c ^^^ d := by
        rw [Nat.xor_comm q d, Nat.xor_comm c q, Nat.xor_assoc, ← Nat.xor_assoc q q, Nat.xor_self, Nat.zero_xor,
          Nat.xor_comm]

/-- Swapping two digits, with fewer than `reach - 1` others between them, changes the value (unless they are the same). -/
theorem damm_apart (F : Field base poly) (xs mid ys : List Nat) (a b : Nat) (hx : ∀ d ∈ xs, d < base)
    (hm : ∀ d ∈ mid, d < base) (hy : ∀ d ∈ ys, d < base) (ha : a < base) (hb : b < base)
    (hfar : mid.length + 1 < reach base)
    (h : damm base poly (xs ++ a :: (mid ++ b :: ys)) = damm base poly (xs ++ b :: (mid ++ a :: ys))) : a = b :=
  xor_eq_zero (doubled_fixed F hfar (xor_lt F ha hb)
    ((damm_two F xs mid ys a b b a hx hm hy ha hb hb ha h).trans (Nat.xor_comm b a)))

/-- The same digit twice, mistyped as another one twice, changes the value, next to each other or as far apart. -/
theorem damm_twin (F : Field base poly) (xs mid ys : List Nat) (a b : Nat) (hx : ∀ d ∈ xs, d < base)
    (hm : ∀ d ∈ mid, d < base) (hy : ∀ d ∈ ys, d < base) (ha : a < base) (hb : b < base)
    (hfar : mid.length + 1 < reach base)
    (h : damm base poly (xs ++ a :: (mid ++ a :: ys)) = damm base poly (xs ++ b :: (mid ++ b :: ys))) : a = b :=
  xor_eq_zero (doubled_fixed F hfar (xor_lt F ha hb) (damm_two F xs mid ys a b a b hx hm hy ha hb ha hb h))

end Gfc64.Check
