/-!
FF1 (NIST SP 800-38G), as a Feistel cipher on whole numbers.

A number below `U * V` is split into `a < U` and `b < V`; for `n` digits in
base `r`, `U = r ^ (n / 2)` and `V = r ^ (n - n / 2)`. The round function `F`
(AES-CBC-MAC of the tweak, the round and a half) is a parameter: the theorems
hold whatever it is, so for every key and tweak.
-/

namespace Gfc64.FF1

/-- The size of the half that round `i` replaces. -/
def span (U V i : Nat) : Nat := if i % 2 = 0 then U else V

def encRounds (U V : Nat) (F : Nat → Nat → Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | i + 1, s =>
    let (a, b) := encRounds U V F i s
    (b, (a + F i b) % span U V i)

/-- The rounds back. The span is added first so that the subtraction can't go below zero. -/
def decRounds (U V : Nat) (F : Nat → Nat → Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | i + 1, (a, b) =>
    let m := span U V i
    decRounds U V F i ((b + m - F i a % m) % m, a)

def encrypt (U V : Nat) (F : Nat → Nat → Nat) (n : Nat) : Nat :=
  let (a, b) := encRounds U V F 10 (n / V, n % V)
  a * V + b

def decrypt (U V : Nat) (F : Nat → Nat → Nat) (n : Nat) : Nat :=
  let (a, b) := decRounds U V F 10 (n / V, n % V)
  a * V + b

/-- What holds before round `i`: each half is below its size. -/
def Fits (U V i : Nat) (s : Nat × Nat) : Prop := s.1 < span U V i ∧ s.2 < span U V (i + 1)

theorem span_pos {U V : Nat} (hU : 0 < U) (hV : 0 < V) (i : Nat) : 0 < span U V i := by
  unfold span; split <;> assumption

theorem span_add_two (U V i : Nat) : span U V (i + 2) = span U V i := by simp [span]

theorem fits_enc {U V : Nat} (hU : 0 < U) (hV : 0 < V) (F) (i s) (hs : Fits U V 0 s) :
    Fits U V i (encRounds U V F i s) := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    rw [span_add_two]
    exact Nat.mod_lt _ (span_pos hU hV i)

theorem fits_dec {U V : Nat} (hU : 0 < U) (hV : 0 < V) (F) (i s) (hs : Fits U V i s) :
    Fits U V 0 (decRounds U V F i s) := by
  induction i generalizing s with
  | zero => exact hs
  | succ i ih => exact ih _ ⟨Nat.mod_lt _ (span_pos hU hV i), hs.1⟩

/-- A sum of two numbers below `m`, modulo `m`. -/
theorem add_mod_cases {a r m : Nat} (ha : a < m) (hr : r < m) :
    (a + r) % m = if a + r < m then a + r else a + r - m := by
  split
  · rw [Nat.mod_eq_of_lt (by assumption)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Taking away what was added, modulo `m`. -/
theorem sub_add_mod {a m : Nat} (y : Nat) (ha : a < m) : ((a + y) % m + m - y % m) % m = a := by
  have hr := Nat.mod_lt y (show 0 < m by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  generalize y % m = r at *
  rw [add_mod_cases ha hr]
  split
  · rw [show a + r + m - r = a + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [show a + r - m + m - r = a by omega, Nat.mod_eq_of_lt ha]

/-- Adding what was taken away, modulo `m`. -/
theorem add_sub_mod {b m : Nat} (y : Nat) (hb : b < m) : ((b + m - y % m) % m + y) % m = b := by
  have hr := Nat.mod_lt y (show 0 < m by omega)
  rw [Nat.add_mod, Nat.mod_mod]
  generalize y % m = r at *
  rw [Nat.mod_add_mod, show b + m - r + r = b + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem dec_enc {U V : Nat} (hU : 0 < U) (hV : 0 < V) (F) (i s) (hs : Fits U V 0 s) :
    decRounds U V F i (encRounds U V F i s) = s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hf := fits_enc hU hV F i s hs
    simp only [encRounds, decRounds]
    rw [sub_add_mod _ hf.1]
    exact ih

theorem enc_dec {U V : Nat} (hU : 0 < U) (hV : 0 < V) (F) (i s) (hs : Fits U V i s) :
    encRounds U V F i (decRounds U V F i s) = s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    have hb : s.2 < span U V i := by rw [← span_add_two]; exact hs.2
    simp only [encRounds, decRounds]
    rw [ih _ ⟨Nat.mod_lt _ (span_pos hU hV i), hs.1⟩]
    simp only [add_sub_mod _ hb]

theorem split_fits {U V n : Nat} (hn : n < U * V) : Fits U V 0 (n / V, n % V) := by
  have hV : 0 < V := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn), Nat.mod_lt _ hV⟩

theorem join_lt {U V : Nat} {s : Nat × Nat} (h1 : s.1 < U) (h2 : s.2 < V) : s.1 * V + s.2 < U * V := by
  have : s.1 * V + V ≤ U * V := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

theorem split_join {V : Nat} {s : Nat × Nat} (h2 : s.2 < V) :
    ((s.1 * V + s.2) / V, (s.1 * V + s.2) % V) = s := by
  have hV : 0 < V := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hV, Nat.div_eq_of_lt h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h2,
    Nat.add_zero]

theorem pos_of_lt_mul {U V n : Nat} (hn : n < U * V) : 0 < U ∧ 0 < V :=
  ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn), Nat.pos_of_ne_zero (by rintro rfl; simp at hn)⟩

/-- An encrypted number stays in the same range. -/
theorem encrypt_lt {U V n : Nat} (F) (hn : n < U * V) : encrypt U V F n < U * V := by
  obtain ⟨hU, hV⟩ := pos_of_lt_mul hn
  have h := fits_enc hU hV F 10 _ (split_fits hn)
  exact join_lt h.1 h.2

theorem decrypt_lt {U V n : Nat} (F) (hn : n < U * V) : decrypt U V F n < U * V := by
  obtain ⟨hU, hV⟩ := pos_of_lt_mul hn
  have h := fits_dec hU hV F 10 _ (split_fits hn)
  exact join_lt h.1 h.2

/-- Decrypting undoes encrypting. -/
theorem decrypt_encrypt {U V n : Nat} (F) (hn : n < U * V) : decrypt U V F (encrypt U V F n) = n := by
  obtain ⟨hU, hV⟩ := pos_of_lt_mul hn
  have h := fits_enc hU hV F 10 _ (split_fits hn)
  simp only [decrypt, encrypt]
  rw [split_join (V := V) h.2, dec_enc hU hV F 10 _ (split_fits hn)]
  exact Nat.div_add_mod' n V

/-- Encrypting undoes decrypting, so every number is some number's encryption. -/
theorem encrypt_decrypt {U V n : Nat} (F) (hn : n < U * V) : encrypt U V F (decrypt U V F n) = n := by
  obtain ⟨hU, hV⟩ := pos_of_lt_mul hn
  have h := fits_dec hU hV F 10 _ (split_fits hn)
  simp only [decrypt, encrypt]
  rw [split_join (V := V) h.2, enc_dec hU hV F 10 _ (split_fits hn)]
  exact Nat.div_add_mod' n V

/-- No two numbers encrypt to the same one. -/
theorem encrypt_injective {U V m n : Nat} (F) (hm : m < U * V) (hn : n < U * V)
    (heq : encrypt U V F m = encrypt U V F n) : m = n := by
  rw [← decrypt_encrypt F hm, heq, decrypt_encrypt F hn]

end Gfc64.FF1
