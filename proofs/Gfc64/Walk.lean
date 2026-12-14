/-!
Cycle walking (Black and Rogaway): when a format can't write every number
the cipher gives, a number above `max` is encrypted again until one fits.
-/

namespace Gfc64

/-- The walk, with a limit on the steps so that it is plainly finite.
`walk_complete` shows that the size of the cipher's range is always enough. -/
def walk (f : Nat → Nat) (max : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, x => if f x ≤ max then some (f x) else walk f max fuel (f x)

/-- `f` applied `k` times. -/
def times (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => times f k (f x)

theorem times_succ' (f k x) : times f (k + 1) x = f (times f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem times_add (f i j x) : times f (i + j) x = times f i (times f j x) := by
  induction i with
  | zero => simp [times]
  | succ i ih => rw [Nat.succ_add, times_succ', ih, times_succ']

/-- What the walk answers: the first of `f x`, `f (f x)`, ... that fits. -/
theorem walk_eq_some (f : Nat → Nat) (max k fuel x : Nat) (hk : k < fuel)
    (hfit : times f (k + 1) x ≤ max) (hfirst : ∀ j < k, max < times f (j + 1) x) :
    walk f max fuel x = some (times f (k + 1) x) := by
  induction k generalizing fuel x with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    simp only [times] at hfit
    simp [walk, times, hfit]
  | succ k ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have h0 : ¬ f x ≤ max := by have := hfirst 0 (by omega); simp only [times] at this; omega
    rw [walk, ite_eq_right h0]
    exact ih fuel (f x) (by omega) hfit (fun j hj => hfirst (j + 1) (by omega))

/-- `n + 1` numbers below `n` include the same one twice. -/
theorem pigeonhole (n : Nat) (f : Nat → Nat) (h : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => exact absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases hc : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · obtain ⟨i, hi, he⟩ := hc
      exact ⟨i, n + 1, by omega, Nat.le_refl _, he⟩
    · have hne : ∀ i ≤ n, f i ≠ f (n + 1) := fun i hi he => hc ⟨i, hi, he⟩
      obtain ⟨i, j, hij, hj, he⟩ := ih (fun i => if f i = n then f (n + 1) else f i) (by
        intro i hi
        have h1 := h i (by omega)
        have h2 := h (n + 1) (Nat.le_refl _)
        have h3 := hne i hi
        show (if f i = n then f (n + 1) else f i) < n
        split <;> omega)
      have h1 := hne i (by omega)
      have h2 := hne j hj
      refine ⟨i, j, hij, by omega, ?_⟩
      split at he <;> split at he <;> omega

/-- The least number with a property, when some number has it. -/
theorem least (P : Nat → Prop) [DecidablePred P] (k : Nat) (hk : P k) :
    ∃ m ≤ k, P m ∧ ∀ j < m, ¬ P j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      obtain ⟨m, hm, h⟩ := ih j hj hp
      exact ⟨m, by omega, h⟩
    · exact ⟨k, Nat.le_refl k, hk, fun j hj hp => h ⟨j, hj, hp⟩⟩

section
variable {N : Nat} {f g : Nat → Nat}

theorem times_lt (hf : ∀ x < N, f x < N) (k x) (hx : x < N) : times f k x < N := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih _ (hf x hx)

theorem times_back (hf : ∀ x < N, f x < N) (hgf : ∀ x < N, g (f x) = x) (k x) (hx : x < N) :
    times g k (times f k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [times_succ' g]
    show g (times g k (times f k (f x))) = x
    rw [ih _ (hf x hx), hgf x hx]

/-- A one-to-one cipher, applied again and again, comes back to where it started. -/
theorem returns (hf : ∀ x < N, f x < N) (hgf : ∀ x < N, g (f x) = x) (x) (hx : x < N) :
    ∃ k < N, times f (k + 1) x = x := by
  obtain ⟨i, j, hij, hj, he⟩ := pigeonhole N (fun i => times f i x) (fun i _ => times_lt hf i x hx)
  refine ⟨j - i - 1, by omega, ?_⟩
  have h1 := times_back hf hgf i x hx
  have h2 := times_back hf hgf i (times f (j - i) x) (times_lt hf _ x hx)
  rw [← times_add, show i + (j - i) = j by omega, ← he, h1] at h2
  rw [show j - i - 1 + 1 = j - i by omega]
  exact h2.symm

/-- The walk always ends, at a number that fits, and walking back gives the number it started from. -/
theorem walk_complete (hf : ∀ x < N, f x < N) (hgf : ∀ x < N, g (f x) = x) {max : Nat}
    (hmax : max < N) (x : Nat) (hx : x ≤ max) :
    ∃ y, walk f max N x = some y ∧ y ≤ max ∧ walk g max N y = some x := by
  have hxN : x < N := by omega
  obtain ⟨k, hk, hret⟩ := returns hf hgf x hxN
  obtain ⟨m, hm, hfit, hfirst⟩ := least (fun k => times f (k + 1) x ≤ max) k (by simp only [hret]; exact hx)
  refine ⟨times f (m + 1) x, walk_eq_some f max m N x (by omega) hfit
    (fun j hj => Nat.lt_of_not_le (hfirst j hj)), hfit, ?_⟩
  -- After `j` steps back, the walk is where it was after `m + 1 - j` steps.
  have back : ∀ j ≤ m + 1, times g j (times f (m + 1) x) = times f (m + 1 - j) x := by
    intro j hj
    have h := times_back hf hgf j (times f (m + 1 - j) x) (times_lt hf _ x hxN)
    rwa [← times_add, show j + (m + 1 - j) = m + 1 by omega] at h
  have hend : times g (m + 1) (times f (m + 1) x) = x := by
    rw [back _ (Nat.le_refl _), Nat.sub_self]; rfl
  have := walk_eq_some g max m N (times f (m + 1) x) (by omega) (by rw [hend]; exact hx) (by
    intro j hj
    rw [back _ (by omega), show m + 1 - (j + 1) = (m - j - 1) + 1 by omega]
    exact Nat.lt_of_not_le (hfirst _ (by omega)))
  rw [this, hend]

/-- A higher limit on the steps changes nothing, so a walk without a limit gives the same answer. -/
theorem walk_mono (f : Nat → Nat) (max fuel x y : Nat) (h : walk f max fuel x = some y) (more : Nat) :
    walk f max (fuel + more) x = some y := by
  induction fuel generalizing x with
  | zero => simp [walk] at h
  | succ fuel ih =>
    rw [Nat.succ_add, walk]
    rw [walk] at h
    split
    · rwa [ite_eq_left (by assumption)] at h
    · rw [ite_eq_right (by assumption)] at h; exact ih _ h

end
end Gfc64
