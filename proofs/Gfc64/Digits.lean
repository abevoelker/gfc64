/-! Numbers as a fixed count of digits, most significant first. -/

namespace Gfc64

def toDigits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, n => toDigits base len (n / base) ++ [n % base]

def ofDigits (base : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun sum d => sum * base + d) 0

theorem length_toDigits (base len n : Nat) : (toDigits base len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [toDigits, ih]

theorem toDigits_lt {base : Nat} (hb : 0 < base) (len n : Nat) :
    ∀ d ∈ toDigits base len n, d < base := by
  induction len generalizing n with
  | zero => simp [toDigits]
  | succ len ih =>
    intro d hd
    simp only [toDigits, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact ih _ d hd
    · subst hd; exact Nat.mod_lt _ hb

/-- Writing a number as digits and reading them gives the number, when it fits. -/
theorem ofDigits_toDigits (base len n : Nat) (h : n < base ^ len) :
    ofDigits base (toDigits base len n) = n := by
  induction len generalizing n with
  | zero => simp [toDigits, ofDigits]; simp at h; omega
  | succ len ih =>
    have h' : n / base < base ^ len :=
      Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)
    have := ih (n / base) h'
    simp only [ofDigits] at this
    simp only [toDigits, ofDigits, List.foldl_append, List.foldl_cons, List.foldl_nil, this]
    exact Nat.div_add_mod' n base

end Gfc64
