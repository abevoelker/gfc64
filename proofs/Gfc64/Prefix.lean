import Gfc64.Format

/-!
Prefixes (`INV-`), and codes as they are typed: with white space around them,
and with the prefix, only its letters and digits (the `core`), or neither.

What counts as white space (`space`) and which characters will do for one of
the prefix (`same`: either case, say) are parameters.
-/

namespace Gfc64

/-- The text without what `space` says at its end. -/
def dropEnd (space : Char → Bool) (text : List Char) : List Char := (text.reverse.dropWhile space).reverse

def strip (space : Char → Bool) (text : List Char) : List Char := dropEnd space (text.dropWhile space)

/-- The text after a prefix, when it starts with it. -/
def without (same : Char → Char → Bool) : List Char → List Char → Option (List Char)
  | text, [] => some text
  | [], _ :: _ => none
  | c :: text, p :: pre => if same c p then without same text pre else none

/-- A prefix, and how text is taken. -/
structure Prefix where
  text : List Char
  core : List Char
  space : Char → Bool
  same : Char → Char → Bool

namespace Prefix
variable (p : Prefix) (f : Format)

def write (n : Nat) : Option (List Char) := (f.encode n).map (p.text ++ ·)

/-- What a typed code may be, in the order they are tried. -/
def readings (typed : List Char) : List (List Char) :=
  let text := strip p.space typed
  (without p.same text p.text).toList ++ (without p.same text p.core).toList ++ [text]

/-- The number of the first reading that is a code. -/
def read (typed : List Char) : Option Nat := (p.readings typed).findSome? f.decode

end Prefix

/-! ## A typed code has one reading -/

theorem without_suffix {same : Char → Char → Bool} {text pre rest : List Char}
    (h : without same text pre = some rest) : rest <:+ text := by
  induction pre generalizing text with
  | nil => simp only [without, Option.some.injEq] at h; subst h; exact List.suffix_refl _
  | cons q pre ih =>
    cases text with
    | nil => simp [without] at h
    | cons c text =>
      simp only [without] at h
      split at h
      · exact (ih h).trans (List.suffix_cons _ _)
      · cases h

theorem Format.decode_length {f : Format} {code n} (h : f.decode code = some n) :
    (f.kept code).length = f.length + (if f.check.isSome then 1 else 0) := by
  unfold decode at h
  by_cases hl : (f.kept code).length ≠ f.length + (if f.check.isSome then 1 else 0)
  · rw [ite_eq_left hl] at h; cases h
  · omega

/-- Two ends of one text that are both codes are codes for the same number: codes have a fixed length, so what
one has more than the other is all ignored. -/
theorem Format.decode_suffix {f : Format} {text a b : List Char} (ha : a <:+ text) (hb : b <:+ text) {m n}
    (hm : f.decode a = some m) (hn : f.decode b = some n) : m = n := by
  have hlen := (decode_length hm).trans (decode_length hn).symm
  have h : f.kept a = f.kept b := by
    rcases Nat.le_total a.length b.length with hle | hle
    · exact ((List.suffix_of_suffix_length_le ha hb hle).filter _).eq_of_length hlen
    · exact (((List.suffix_of_suffix_length_le hb ha hle).filter _).eq_of_length hlen.symm).symm
  rw [decode_kept _ _ h, hn] at hm
  exact (Option.some.inj hm).symm

namespace Prefix
variable {p : Prefix} {f : Format}

theorem readings_suffix {typed r : List Char} (h : r ∈ p.readings typed) : r <:+ strip p.space typed := by
  simp only [readings, List.mem_append, Option.mem_toList, List.mem_singleton] at h
  rcases h with (h | h) | h
  · exact without_suffix h
  · exact without_suffix h
  · subst h; exact List.suffix_refl _

/-- However many readings of a typed code are codes, they are all for the same number. -/
theorem one_reading {typed a b : List Char} (ha : a ∈ p.readings typed) (hb : b ∈ p.readings typed) {m n}
    (hm : f.decode a = some m) (hn : f.decode b = some n) : m = n :=
  Format.decode_suffix (readings_suffix ha) (readings_suffix hb) hm hn

/-- So if any reading is a code, its number is the answer, whatever order they are tried in. -/
theorem read_of {typed r : List Char} (h : r ∈ p.readings typed) {n} (hn : f.decode r = some n) :
    p.read f typed = some n := by
  unfold read
  cases hf : (p.readings typed).findSome? f.decode with
  | none => rw [List.findSome?_eq_none_iff] at hf; rw [hf r h] at hn; cases hn
  | some m =>
    obtain ⟨a, ha, hm⟩ := List.exists_of_findSome?_eq_some hf
    rw [one_reading ha h hm hn]

/-! ## Codes read back -/

theorem without_append (hsame : ∀ c, p.same c c = true) (pre rest : List Char) :
    without p.same (pre ++ rest) pre = some rest := by
  induction pre with
  | nil => cases rest <;> rfl
  | cons c pre ih => simp only [List.cons_append, without, hsame, ite_true, ih]

/-- With its prefix, the code for a number reads back. -/
theorem read_prefixed (hsame : ∀ c, p.same c c = true) {typed code : List Char}
    (h : strip p.space typed = p.text ++ code) {n} (hn : f.decode code = some n) : p.read f typed = some n :=
  read_of (by simp [readings, h, without_append hsame]) hn

/-- And with only the prefix's letters and digits. -/
theorem read_core (hsame : ∀ c, p.same c c = true) {typed code : List Char}
    (h : strip p.space typed = p.core ++ code) {n} (hn : f.decode code = some n) : p.read f typed = some n :=
  read_of (by simp [readings, h, without_append hsame]) hn

/-- And without the prefix, even when the code starts with the same letters. -/
theorem read_bare {typed code : List Char} (h : strip p.space typed = code) {n} (hn : f.decode code = some n) :
    p.read f typed = some n :=
  read_of (by simp [readings, h]) hn

end Prefix

/-! ## White space -/

theorem dropWhile_head {space : Char → Bool} {text : List Char} (h : ∀ c, text.head? = some c → space c = false) :
    text.dropWhile space = text := by
  cases text with
  | nil => rfl
  | cons c text => simp [h c rfl]

theorem strip_clean {space : Char → Bool} {text : List Char} (hfirst : ∀ c, text.head? = some c → space c = false)
    (hlast : ∀ c, text.getLast? = some c → space c = false) : strip space text = text := by
  unfold strip dropEnd
  rw [dropWhile_head hfirst, dropWhile_head (by rw [List.head?_reverse]; exact hlast), List.reverse_reverse]

namespace Format

theorem group_head (separator : List Char) (size more filled c cs) (h : size ≠ some filled) :
    (group separator size more filled (c :: cs)).head? = some c := by
  unfold group; rw [ite_eq_right h]; rfl

theorem group_last (separator : List Char) (size more filled) (cs : List Char) (hcs : cs ≠ []) :
    ∃ c ∈ cs, (group separator size more filled cs).getLast? = some c := by
  induction cs generalizing size more filled with
  | nil => exact absurd rfl hcs
  | cons c cs ih =>
    have tail : ∀ size more filled, ∃ d ∈ c :: cs, (c :: group separator size more filled cs).getLast? = some d := by
      intro size more filled
      cases cs with
      | nil => exact ⟨c, by simp, by simp [group]⟩
      | cons e es =>
        obtain ⟨d, hd, hl⟩ := ih size more filled (by simp)
        exact ⟨d, List.mem_cons_of_mem _ hd, by rw [List.getLast?_cons, hl]; rfl⟩
    unfold group
    split
    · obtain ⟨d, hd, hl⟩ := tail (more.head? <|> size) more.tail 1
      exact ⟨d, hd, by rw [List.getLast?_append, hl]; rfl⟩
    · exact tail _ _ _

theorem group_length (separator : List Char) (size more filled) (cs : List Char) :
    (group separator size more filled cs).length ≤ cs.length * (separator.length + 1) := by
  induction cs generalizing size more filled with
  | nil => simp [group]
  | cons c cs ih =>
    rw [List.length_cons, Nat.succ_mul]
    unfold group
    split
    · have := ih (more.head? <|> size) more.tail 1
      simp only [List.length_append, List.length_cons]; omega
    · have := ih size more (filled + 1)
      simp only [List.length_cons]; omega

theorem encode_length {f : Format} (S : f.Sound) {n code} (h : f.encode n = some code) :
    code.length ≤ (f.length + 1) * (f.separator.length + 1) := by
  unfold encode at h
  split at h
  · cases h
  injection h with h
  subst h
  refine Nat.le_trans (group_length _ _ _ _ _) (Nat.mul_le_mul_right _ ?_)
  rw [(chars_read S (f.digits n) (digits_lt S n)).2.1]
  unfold digits
  split <;> simp [length_toDigits]

/-- A code starts and ends with a character of the alphabet. -/
theorem encode_ends {f : Format} (S : f.Sound) (hlen : 0 < f.length) (hgroups : 0 ∉ f.groups) {n code}
    (h : f.encode n = some code) :
    (∃ c ∈ f.chars, code.head? = some c) ∧ ∃ c ∈ f.chars, code.getLast? = some c := by
  unfold encode at h
  split at h
  · cases h
  injection h with h
  have hmem : ∀ c ∈ (f.digits n).filterMap (f.chars[·]?), c ∈ f.chars := by
    intro c hc
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hc
    exact List.mem_of_getElem? hi
  have hne : (f.digits n).filterMap (f.chars[·]?) ≠ [] := by
    intro he
    have h2 := (chars_read S (f.digits n) (digits_lt S n)).2.1
    rw [he] at h2
    unfold digits at h2
    split at h2 <;> simp [length_toDigits] at h2
    omega
  subst h
  constructor
  · cases hcs : (f.digits n).filterMap (f.chars[·]?) with
    | nil => exact absurd hcs hne
    | cons c cs =>
      refine ⟨c, hmem c (by rw [hcs]; simp), group_head _ _ _ _ _ _ ?_⟩
      intro h0
      exact hgroups (List.mem_of_mem_head? h0)
  · obtain ⟨c, hc, hl⟩ := group_last f.separator f.groups.head? f.groups.tail 0 _ hne
    exact ⟨c, hmem c hc, hl⟩

end Format

/-- What it takes for white space around a code never to be part of it. -/
structure Prefix.Clean (p : Prefix) (f : Format) : Prop where
  same : ∀ c, p.same c c = true
  /-- The prefix doesn't start with white space, and the alphabet has none. -/
  first : ∀ c, p.text.head? = some c → p.space c = false
  chars : ∀ c ∈ f.chars, p.space c = false
  length : 0 < f.length
  groups : 0 ∉ f.groups

namespace Prefix
variable {p : Prefix} {f : Format}

theorem strip_write (S : f.Sound) (C : p.Clean f) {n text} (h : p.write f n = some text) :
    strip p.space text = text := by
  obtain ⟨code, hcode, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨⟨a, ha, hfirst⟩, ⟨z, hz, hlast⟩⟩ := Format.encode_ends S C.length C.groups hcode
  apply strip_clean
  · intro c hc
    cases hp : p.text with
    | nil => rw [hp, List.nil_append, hfirst] at hc; cases hc; exact C.chars _ ha
    | cons q pre => rw [hp] at hc; exact C.first c (by rw [hp]; exact hc)
  · intro c hc
    rw [List.getLast?_append, hlast] at hc
    cases hc; exact C.chars _ hz

/-- Every number's code, with its prefix, reads back as that number. -/
theorem read_write (S : f.Sound) (hsep : ∀ c ∈ f.separator, f.ignore.contains c = true) (C : p.Clean f) (n : Nat)
    (hn : n ≤ f.max) : ∃ text, p.write f n = some text ∧ p.read f text = some n := by
  obtain ⟨code, henc, hdec⟩ := Format.decode_encode S hsep n hn
  have hw : p.write f n = some (p.text ++ code) := by simp [write, henc]
  exact ⟨_, hw, read_prefixed C.same (strip_write S C hw) hdec⟩

end Prefix

/-! ## Strict reading -/

/-- Reading that only takes what writing gives. -/
def strict {α β : Type _} [DecidableEq β] (write : α → Option β) (read : β → Option α) (text : β) : Option α :=
  (read text).filter (fun a => write a = some text)

/-- When everything written reads back, strict reading takes exactly what is written. -/
theorem strict_iff {α β : Type _} [DecidableEq β] {write : α → Option β} {read : β → Option α}
    (round_trip : ∀ a text, write a = some text → read text = some a) (a : α) (text : β) :
    strict write read text = some a ↔ write a = some text := by
  unfold strict
  rw [Option.filter_eq_some_iff]
  constructor
  · rintro ⟨-, h⟩; simpa using h
  · intro h; exact ⟨round_trip a text h, by simpa using h⟩

/-- Strict reading of prefixed codes takes exactly the codes as they are written. -/
theorem Prefix.strict_write {p : Prefix} {f : Format} (S : f.Sound)
    (hsep : ∀ c ∈ f.separator, f.ignore.contains c = true) (C : p.Clean f) (n : Nat) (text : List Char) :
    strict (p.write f) (p.read f) text = some n ↔ p.write f n = some text := by
  refine strict_iff (fun m t h => ?_) n text
  have hm : m ≤ f.max := by
    by_cases hm : m > f.max
    · simp [write, Format.encode, hm] at h
    · omega
  obtain ⟨u, hu, hr⟩ := read_write S hsep C m hm
  rw [h] at hu; cases hu; exact hr

end Gfc64
