/-!
The generalized Feistel cipher (`GFC64` in Ruby, `Gfc64` in Rust) on numbers
of `2 * h` bits.

The round functions are a parameter: the theorems hold whatever they are, so
for every key, tweak and number of rounds.
-/

namespace Gfc64.Feistel

/-- One round: `(left, right)` becomes `(right, left xor f right)`. -/
def round (f : Nat → Nat) (s : Nat × Nat) : Nat × Nat := (s.2, s.1 ^^^ f s.2)

/-- One round back. -/
def unround (f : Nat → Nat) (s : Nat × Nat) : Nat × Nat := (s.2 ^^^ f s.1, s.1)

def rounds (fs : List (Nat → Nat)) (s : Nat × Nat) : Nat × Nat :=
  fs.foldl (fun s f => round f s) s

/-- The rounds back, last one first. -/
def unrounds (fs : List (Nat → Nat)) (s : Nat × Nat) : Nat × Nat :=
  fs.foldr unround s

def split (h n : Nat) : Nat × Nat := (n / 2 ^ h, n % 2 ^ h)
def join (h : Nat) (s : Nat × Nat) : Nat := s.1 * 2 ^ h + s.2

/-- A round function's result cut to a half's width, as the cipher does with AES's. -/
def cut (h : Nat) (f : Nat → Nat) (x : Nat) : Nat := f x % 2 ^ h

def encrypt (h : Nat) (fs : List (Nat → Nat)) (n : Nat) : Nat :=
  join h (rounds (fs.map (cut h)) (split h n))

def decrypt (h : Nat) (fs : List (Nat → Nat)) (n : Nat) : Nat :=
  join h (unrounds (fs.map (cut h)) (split h n))

theorem unround_round (f s) : unround f (round f s) = s := by
  simp [round, unround, Nat.xor_assoc]

theorem round_unround (f s) : round f (unround f s) = s := by
  simp [round, unround, Nat.xor_assoc]

theorem unrounds_rounds (fs s) : unrounds fs (rounds fs s) = s := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    have := ih (round f s)
    simp only [rounds, unrounds, List.foldl_cons, List.foldr_cons] at *
    rw [this, unround_round]

theorem rounds_unrounds (fs s) : rounds fs (unrounds fs s) = s := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    have := ih s
    simp only [rounds, unrounds, List.foldl_cons, List.foldr_cons] at *
    rw [round_unround, this]

/-- Both halves are `h` bits wide. -/
def Fits (h : Nat) (s : Nat × Nat) : Prop := s.1 < 2 ^ h ∧ s.2 < 2 ^ h

theorem cut_lt (h f x) : cut h f x < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)

theorem fits_rounds (h : Nat) (fs : List (Nat → Nat)) (s) (hs : Fits h s) :
    Fits h (rounds (fs.map (cut h)) s) := by
  induction fs generalizing s with
  | nil => exact hs
  | cons f fs ih => exact ih _ ⟨hs.2, Nat.xor_lt_two_pow hs.1 (cut_lt ..)⟩

theorem fits_unrounds (h : Nat) (fs : List (Nat → Nat)) (s) (hs : Fits h s) :
    Fits h (unrounds (fs.map (cut h)) s) := by
  induction fs with
  | nil => exact hs
  | cons f fs ih => exact ⟨Nat.xor_lt_two_pow ih.2 (cut_lt ..), ih.1⟩

theorem split_join (h s) (hs : Fits h s) : split h (join h s) = s := by
  have hp := Nat.two_pow_pos h
  obtain ⟨a, b⟩ := s
  simp only [split, join, Prod.mk.injEq]
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hs.2, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs.2]

theorem join_split (h n) : join h (split h n) = n := Nat.div_add_mod' n (2 ^ h)

theorem fits_split (h n) (hn : n < 2 ^ (2 * h)) : Fits h (split h n) :=
  ⟨Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, ← Nat.two_mul]; exact hn),
   Nat.mod_lt _ (Nat.two_pow_pos h)⟩

theorem join_lt (h s) (hs : Fits h s) : join h s < 2 ^ (2 * h) := by
  have h1 : s.1 * 2 ^ h + 2 ^ h ≤ 2 ^ h * 2 ^ h := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs.1
  have h2 := hs.2
  rw [Nat.two_mul, Nat.pow_add]; unfold join; omega

/-- An encrypted number is no wider than the original. -/
theorem encrypt_lt (h fs n) (hn : n < 2 ^ (2 * h)) : encrypt h fs n < 2 ^ (2 * h) :=
  join_lt _ _ (fits_rounds _ _ _ (fits_split _ _ hn))

theorem decrypt_lt (h fs n) (hn : n < 2 ^ (2 * h)) : decrypt h fs n < 2 ^ (2 * h) :=
  join_lt _ _ (fits_unrounds _ _ _ (fits_split _ _ hn))

/-- Decrypting undoes encrypting. -/
theorem decrypt_encrypt (h fs n) (hn : n < 2 ^ (2 * h)) : decrypt h fs (encrypt h fs n) = n := by
  unfold decrypt encrypt
  rw [split_join _ _ (fits_rounds _ _ _ (fits_split _ _ hn)), unrounds_rounds, join_split]

/-- Encrypting undoes decrypting, so every number is some number's encryption. -/
theorem encrypt_decrypt (h fs n) (hn : n < 2 ^ (2 * h)) : encrypt h fs (decrypt h fs n) = n := by
  unfold decrypt encrypt
  rw [split_join _ _ (fits_unrounds _ _ _ (fits_split _ _ hn)), rounds_unrounds, join_split]

/-- No two numbers encrypt to the same one. -/
theorem encrypt_injective (h fs m n) (hm : m < 2 ^ (2 * h)) (hn : n < 2 ^ (2 * h))
    (heq : encrypt h fs m = encrypt h fs n) : m = n := by
  rw [← decrypt_encrypt h fs m hm, heq, decrypt_encrypt h fs n hn]

end Gfc64.Feistel
