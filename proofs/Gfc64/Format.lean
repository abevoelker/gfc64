import Gfc64.Digits
import Gfc64.Check

/-!
Fixed-length codes over any alphabet, with forgiving reading: ignored
characters, upper and lower case, look-alikes (aliases), groups and a check
character.

How a character's case is folded is a parameter (`fold`), so the theorems
hold for any folding, Unicode's included.
-/

namespace Gfc64

structure Options where
  chars : List Char
  /-- The largest number. -/
  max : Nat
  /-- How many characters carry the number. -/
  length : Nat
  fold : Char → String
  aliases : List (Char × Char) := []
  groups : List Nat := []
  separator : List Char := ['-']
  ignore : List Char := [' ', '-']
  check : Bool := false

structure Format where
  chars : List Char
  max : Nat
  length : Nat
  fold : Char → String
  values : List (String × Nat)
  groups : List Nat
  separator : List Char
  ignore : List Char
  check : Option Nat

/-! ## Building a format -/

/-- What each character is worth. Refused when two fold to the same thing. -/
def charValues (fold : Char → String) : Nat → List Char → Option (List (String × Nat))
  | _, [] => some []
  | i, c :: cs =>
    match charValues fold (i + 1) cs with
    | none => none
    | some rest => if (rest.lookup (fold c)).isSome then none else some ((fold c, i) :: rest)

/-- The aliases' values added. Refused when one would change how a character already in use reads. -/
def addAliases (fold : Char → String) : List (String × Nat) → List (Char × Char) → Option (List (String × Nat))
  | values, [] => some values
  | values, (alias, target) :: more =>
    match values.lookup (fold target), values.lookup (fold alias) with
    | none, _ => none
    | some v, some w => if w = v then addAliases fold values more else none
    | some v, none => addAliases fold ((fold alias, v) :: values) more

def build (o : Options) : Option Format :=
  if o.chars.length < 2 ∨ o.max ≥ o.chars.length ^ o.length then none else
  match charValues o.fold 0 o.chars with
  | none => none
  | some values =>
    match addAliases o.fold values o.aliases with
    | none => none
    | some values =>
      let made (check : Option Nat) : Format := {
        chars := o.chars, max := o.max, length := o.length, fold := o.fold, values, groups := o.groups
        separator := o.separator
        ignore := (o.ignore ++ o.separator).filter (fun c => !o.chars.contains c)
        check }
      if o.check then (Check.polynomial o.chars.length).map (fun p => made (some p)) else some (made none)

/-- The fewest characters that can write every number up to `max`, trying from `k` on. -/
def leastLength (base max : Nat) : Nat → Nat → Nat
  | 0, k => k
  | tries + 1, k => if max < base ^ k then k else leastLength base max tries (k + 1)

/-! ## Writing and reading -/

namespace Format
variable (f : Format)

def base : Nat := f.chars.length

/-- Puts the separator after each group; the last size repeats. -/
def group (separator : List Char) : Option Nat → List Nat → Nat → List Char → List Char
  | _, _, _, [] => []
  | size, more, filled, c :: cs =>
    if size = some filled then
      separator ++ c :: group separator (more.head? <|> size) more.tail 1 cs
    else c :: group separator size more (filled + 1) cs

def digits (n : Nat) : List Nat :=
  let ds := toDigits f.base f.length n
  match f.check with
  | none => ds
  | some p => ds ++ [Check.double f.base p (Check.damm f.base p ds)]

def encode (n : Nat) : Option (List Char) :=
  if n > f.max then none
  else some (group f.separator f.groups.head? f.groups.tail 0 ((f.digits n).filterMap (f.chars[·]?)))

/-- The characters of a typed code that count. -/
def kept (code : List Char) : List Char := code.filter (fun c => !f.ignore.contains c)

def value (c : Char) : Option Nat := f.values.lookup (f.fold c)

/-- Whether the check digit, when there is one, matches. -/
def passes (ds : List Nat) : Bool :=
  match f.check with
  | none => true
  | some p => Check.damm f.base p ds == 0

/-- The number some digits stand for, when they are a code's. -/
def read (ds : List Nat) : Option Nat :=
  let n := ofDigits f.base (if f.check.isSome then ds.dropLast else ds)
  if f.passes ds ∧ n ≤ f.max then some n else none

def decode (code : List Char) : Option Nat :=
  let kept := f.kept code
  if kept.length ≠ f.length + (if f.check.isSome then 1 else 0) then none
  else (kept.mapM f.value).bind f.read

end Format

/-! ## What building a format makes sure of -/

/-- What a format needs for its codes to read back. -/
structure Format.Sound (f : Format) : Prop where
  base : 2 ≤ f.base
  max : f.max < f.base ^ f.length
  value : ∀ i (h : i < f.chars.length), f.value f.chars[i] = some i
  value_lt : ∀ c v, f.value c = some v → v < f.base
  kept : ∀ c ∈ f.chars, f.ignore.contains c = false
  field : ∀ p, f.check = some p → Check.Field f.base p

theorem charValues_lookup {fold : Char → String} {cs : List Char} {i values}
    (h : charValues fold i cs = some values) (j : Nat) (hj : j < cs.length) :
    values.lookup (fold cs[j]) = some (i + j) := by
  induction cs generalizing i values j with
  | nil => simp at hj
  | cons c cs ih =>
    simp only [charValues] at h
    split at h
    · cases h
    · rename_i rest hrest
      split at h
      · cases h
      · rename_i hnew
        injection h with h; subst h
        cases j with
        | zero => simp [List.lookup]
        | succ j =>
          have := ih hrest j (by simpa using hj)
          have hj' : j < cs.length := by simpa using hj
          have hne : (fold cs[j] == fold c) = false := by
            apply Bool.eq_false_iff.2
            intro he
            rw [beq_iff_eq] at he
            rw [← he, this] at hnew
            simp at hnew
          simp only [List.getElem_cons_succ, List.lookup, hne, this]
          congr 1; omega

theorem addAliases_lookup {fold : Char → String} {aliases : List (Char × Char)} {values result}
    (h : addAliases fold values aliases = some result) (s : String) (v : Nat)
    (hv : values.lookup s = some v) : result.lookup s = some v := by
  induction aliases generalizing values with
  | nil => simp only [addAliases, Option.some.injEq] at h; subst h; exact hv
  | cons a more ih =>
    obtain ⟨alias, target⟩ := a
    simp only [addAliases] at h
    split at h
    · cases h
    · split at h
      · exact ih h hv
      · cases h
    · rename_i hnew
      refine ih h ?_
      have hne : (s == fold alias) = false := by
        apply Bool.eq_false_iff.2
        intro he
        rw [beq_iff_eq] at he
        rw [← he, hv] at hnew
        cases hnew
      simp only [List.lookup, hne, hv]

theorem charValues_lt {fold : Char → String} {cs : List Char} {i values}
    (h : charValues fold i cs = some values) (s : String) (v : Nat) (hv : values.lookup s = some v) :
    v < i + cs.length := by
  induction cs generalizing i values with
  | nil => simp only [charValues, Option.some.injEq] at h; subst h; simp at hv
  | cons c cs ih =>
    simp only [charValues] at h
    split at h
    · cases h
    · rename_i rest hrest
      split at h
      · cases h
      · injection h with h; subst h
        simp only [List.lookup] at hv
        simp only [List.length_cons]
        split at hv
        · injection hv with hv; omega
        · have := ih hrest hv; omega

theorem addAliases_lt {fold : Char → String} {aliases : List (Char × Char)} {values result} {n : Nat}
    (h : addAliases fold values aliases = some result) (hn : ∀ s v, values.lookup s = some v → v < n)
    (s : String) (v : Nat) (hv : result.lookup s = some v) : v < n := by
  induction aliases generalizing values with
  | nil => simp only [addAliases, Option.some.injEq] at h; subst h; exact hn s v hv
  | cons a more ih =>
    obtain ⟨alias, target⟩ := a
    simp only [addAliases] at h
    split at h
    · cases h
    · split at h
      · exact ih h hn
      · cases h
    · rename_i w hw _
      refine ih h ?_
      intro t u hu
      simp only [List.lookup] at hu
      split at hu
      · injection hu with hu; subst hu; exact hn _ _ hw
      · exact hn _ _ hu

theorem build_sound {o : Options} {f : Format} (h : build o = some f) : f.Sound := by
  unfold build at h
  split at h
  · cases h
  rename_i hsize
  split at h
  · cases h
  rename_i values hvalues
  split at h
  · cases h
  rename_i result hresult
  have hb : 2 ≤ o.chars.length := by omega
  have hm : o.max < o.chars.length ^ o.length := by omega
  have hv : ∀ i (h : i < o.chars.length), result.lookup (o.fold o.chars[i]) = some i := by
    intro i hi
    have := charValues_lookup hvalues i hi
    rw [Nat.zero_add] at this
    exact addAliases_lookup hresult _ _ this
  have hlt : ∀ c v, result.lookup (o.fold c) = some v → v < o.chars.length := by
    intro c v hcv
    refine addAliases_lt hresult (fun s w hw => ?_) _ v hcv
    have := charValues_lt hvalues s w hw
    omega
  have hk : ∀ c ∈ o.chars, ((o.ignore ++ o.separator).filter (fun c => !o.chars.contains c)).contains c = false := by
    intro c hc
    simp [hc]
  simp only at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    subst h
    refine ⟨hb, hm, hv, hlt, hk, ?_⟩
    intro q hq
    simp only [Option.some.injEq] at hq
    subst hq
    exact Check.field hp
  · injection h with h
    subst h
    exact ⟨hb, hm, hv, hlt, hk, by intro p hp; cases hp⟩

/-- Every separator character is dropped on reading, as long as the alphabet doesn't use it. -/
theorem build_separator {o : Options} {f : Format} (h : build o = some f)
    (hsep : ∀ c ∈ o.separator, c ∉ o.chars) : ∀ c ∈ f.separator, f.ignore.contains c = true := by
  unfold build at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    subst h
    intro c hc
    simp only at hc
    simp [hc, hsep c hc]
  · injection h with h
    subst h
    intro c hc
    simp only at hc
    simp [hc, hsep c hc]

/-- The length found for a width (`bits`) is always enough. -/
theorem leastLength_enough {base max : Nat} (hb : 2 ≤ base) (tries k : Nat) (h : max < 2 ^ (k + tries)) :
    max < base ^ leastLength base max tries k := by
  induction tries generalizing k with
  | zero => exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left hb _)
  | succ tries ih =>
    unfold leastLength
    split
    · assumption
    · exact ih (k + 1) (by rwa [show k + 1 + tries = k + (tries + 1) by omega])

/-! ## Codes read back -/

namespace Format
variable {f : Format}

theorem kept_group (hsep : ∀ c ∈ f.separator, f.ignore.contains c = true) (size more filled cs) :
    f.kept (group f.separator size more filled cs) = f.kept cs := by
  have hs : f.separator.filter (fun c => !f.ignore.contains c) = [] := by
    rw [List.filter_eq_nil_iff]; intro c hc; rw [hsep c hc]; decide
  induction cs generalizing size more filled with
  | nil => rfl
  | cons c cs ih =>
    simp only [kept] at ih
    unfold group
    split
    · simp only [kept, List.filter_append, hs, List.nil_append, List.filter_cons, ih]
    · simp only [kept, List.filter_cons, ih]

theorem digits_lt (S : f.Sound) (n : Nat) : ∀ d ∈ f.digits n, d < f.base := by
  have hb : 0 < f.base := by have := S.base; omega
  have h := toDigits_lt hb f.length n
  intro d hd
  unfold digits at hd
  split at hd
  · exact h d hd
  · rename_i p hp
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact h d hd
    · subst hd
      have F := S.field p hp
      exact F.lt _ (Check.fold_lt F _ h 0 hb)

/-- The characters for some digits are all kept, and read as those digits. -/
theorem chars_read (S : f.Sound) (ds : List Nat) (hds : ∀ d ∈ ds, d < f.base) :
    f.kept (ds.filterMap (f.chars[·]?)) = ds.filterMap (f.chars[·]?)
    ∧ (ds.filterMap (f.chars[·]?)).length = ds.length
    ∧ (ds.filterMap (f.chars[·]?)).mapM f.value = some ds := by
  induction ds with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hds x (by simp [hx]))
    have hd : d < f.chars.length := hds d (by simp)
    have hc : f.chars[d]? = some f.chars[d] := List.getElem?_eq_getElem hd
    have hk := S.kept f.chars[d] (List.getElem_mem hd)
    simp only [List.filterMap_cons, hc]
    refine ⟨?_, by simp [h2], ?_⟩
    · simp only [kept] at h1 ⊢
      rw [List.filter_cons, hk, h1]; rfl
    · rw [List.mapM_cons, S.value d hd, h3]; rfl

theorem read_digits (S : f.Sound) (n : Nat) (hn : n ≤ f.max) : f.read (f.digits n) = some n := by
  have h := ofDigits_toDigits f.base f.length n (Nat.lt_of_le_of_lt hn S.max)
  unfold read passes digits
  cases hc : f.check with
  | none => simp [h, hn]
  | some p => simp [h, hn, Check.damm_check]

/-- Every code reads back as its number. -/
theorem decode_encode (S : f.Sound) (hsep : ∀ c ∈ f.separator, f.ignore.contains c = true)
    (n : Nat) (hn : n ≤ f.max) : ∃ code, f.encode n = some code ∧ f.decode code = some n := by
  refine ⟨_, ite_eq_right (by omega), ?_⟩
  obtain ⟨h1, h2, h3⟩ := chars_read S (f.digits n) (digits_lt S n)
  have hl : (f.digits n).length = f.length + (if f.check.isSome then 1 else 0) := by
    unfold digits; cases f.check <;> simp [length_toDigits]
  unfold decode
  simp only [kept_group hsep, h1, h2, hl, h3]
  simpa using read_digits S n hn

/-- Only the characters that count matter: spaces and separators can be typed anywhere, or left out. -/
theorem decode_kept (a b : List Char) (h : f.kept a = f.kept b) : f.decode a = f.decode b := by
  unfold decode; rw [h]

/-- Letters in another case, and look-alikes, read the same when their values are the same. -/
theorem decode_value (a b : List Char) (h : (f.kept a).map f.value = (f.kept b).map f.value) :
    f.decode a = f.decode b := by
  have hl : (f.kept a).length = (f.kept b).length := by simpa using congrArg List.length h
  have hm : ∀ xs ys : List Char, xs.map f.value = ys.map f.value → xs.mapM f.value = ys.mapM f.value := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> simp_all
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [List.mapM_cons, List.mapM_cons, h.1, ih ys h.2]
  unfold decode
  simp only [hl, hm _ _ h]

/-! ## The check character catches typos -/

theorem read_damm {p : Nat} (hp : f.check = some p) {ds n} (h : f.read ds = some n) :
    Check.damm f.base p ds = 0 := by
  have hc : f.passes ds = true := by
    unfold read at h
    by_cases hc : f.passes ds = true
    · exact hc
    · simp [hc] at h
  simpa [passes, hp] using hc

/-- If a code is valid, the same code with any one digit changed isn't. -/
theorem read_single (S : f.Sound) {p : Nat} (hp : f.check = some p) (xs ys : List Nat) (a b : Nat)
    (hx : ∀ d ∈ xs, d < f.base) (hy : ∀ d ∈ ys, d < f.base) (ha : a < f.base) (hb : b < f.base)
    (hab : a ≠ b) {n} (h : f.read (xs ++ a :: ys) = some n) : f.read (xs ++ b :: ys) = none := by
  cases h' : f.read (xs ++ b :: ys) with
  | none => rfl
  | some m =>
    exact absurd (Check.damm_single (S.field p hp) xs ys a b hx hy ha hb
      ((read_damm hp h).trans (read_damm hp h').symm)) hab

/-- If a code is valid, the same code with two different neighbours swapped isn't. -/
theorem read_swap (S : f.Sound) {p : Nat} (hp : f.check = some p) (xs ys : List Nat) (a b : Nat)
    (hx : ∀ d ∈ xs, d < f.base) (hy : ∀ d ∈ ys, d < f.base) (ha : a < f.base) (hb : b < f.base)
    (hab : a ≠ b) {n} (h : f.read (xs ++ a :: b :: ys) = some n) : f.read (xs ++ b :: a :: ys) = none := by
  cases h' : f.read (xs ++ b :: a :: ys) with
  | none => rfl
  | some m =>
    exact absurd (Check.damm_swap (S.field p hp) xs ys a b hx hy ha hb
      ((read_damm hp h).trans (read_damm hp h').symm)) hab

/-! The same for what is typed: a wrong character, or two swapped, among the characters that count. -/

theorem mapM_lt (S : f.Sound) {cs : List Char} {ds} (h : cs.mapM f.value = some ds) : ∀ d ∈ ds, d < f.base := by
  induction cs generalizing ds with
  | nil => simp at h; subst h; simp
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, rest, hrest, rfl⟩ := h
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact S.value_lt c d hv
    · exact ih hrest d hd

theorem decode_digits (S : f.Sound) {code n} (h : f.decode code = some n) :
    ∃ ds, (f.kept code).mapM f.value = some ds ∧ (∀ d ∈ ds, d < f.base) ∧ f.read ds = some n := by
  unfold decode at h
  by_cases hl : (f.kept code).length ≠ f.length + (if f.check.isSome then 1 else 0)
  · rw [ite_eq_left hl] at h; cases h
  · rw [ite_eq_right hl] at h
    obtain ⟨ds, hds, hr⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨ds, hds, mapM_lt S hds, hr⟩

theorem mapM_split {g : Char → Option Nat} {xs ys : List Char} {c : Char} {ds}
    (h : (xs ++ c :: ys).mapM g = some ds) :
    ∃ dx d dy, ds = dx ++ d :: dy ∧ xs.mapM g = some dx ∧ g c = some d ∧ ys.mapM g = some dy := by
  simp only [List.mapM_append, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨dx, hx, _, ⟨d, hd, dy, hy, rfl⟩, rfl⟩ := h
  exact ⟨dx, d, dy, rfl, hx, hd, hy⟩

/-- If a typed code is valid, it isn't with any one character that counts read as another. -/
theorem decode_single (S : f.Sound) {p : Nat} (hp : f.check = some p) (code typo xs ys : List Char) (a b : Char)
    (ha : f.kept code = xs ++ a :: ys) (hb : f.kept typo = xs ++ b :: ys) (hab : f.value a ≠ f.value b) {n}
    (h : f.decode code = some n) : f.decode typo = none := by
  cases h' : f.decode typo with
  | none => rfl
  | some m =>
    obtain ⟨ds, hds, hlt, hr⟩ := decode_digits S h
    obtain ⟨es, hes, hlt', hr'⟩ := decode_digits S h'
    rw [ha] at hds; rw [hb] at hes
    obtain ⟨dx, d, dy, rfl, hx, hd, hy⟩ := mapM_split hds
    obtain ⟨dx', e, dy', rfl, hx', he, hy'⟩ := mapM_split hes
    rw [hx] at hx'; rw [hy] at hy'; cases hx'; cases hy'
    have := read_single S hp dx dy d e (fun x hx => hlt x (by simp [hx])) (fun x hx => hlt x (by simp [hx]))
      (hlt d (by simp)) (hlt' e (by simp)) (fun hde => hab (by rw [hd, he, hde])) hr
    rw [this] at hr'; cases hr'

/-- Two typed codes that differ in two places and are both valid: what their digits have in common. -/
theorem decode_two (S : f.Sound) {p : Nat} (hp : f.check = some p) {code typo xs mid ys : List Char} {a b c d : Char}
    (h1 : f.kept code = xs ++ a :: (mid ++ c :: ys)) (h2 : f.kept typo = xs ++ b :: (mid ++ d :: ys)) {n m}
    (hn : f.decode code = some n) (hm : f.decode typo = some m) :
    ∃ dx dm dy da db dc dd, (f.value a = some da ∧ f.value b = some db ∧ f.value c = some dc ∧ f.value d = some dd)
      ∧ (∀ x ∈ dx, x < f.base) ∧ (∀ x ∈ dm, x < f.base) ∧ (∀ x ∈ dy, x < f.base) ∧ dm.length = mid.length
      ∧ Check.damm f.base p (dx ++ da :: (dm ++ dc :: dy)) = Check.damm f.base p (dx ++ db :: (dm ++ dd :: dy)) := by
  have len : ∀ {cs : List Char} {ds}, cs.mapM f.value = some ds → ds.length = cs.length := by
    intro cs
    induction cs with
    | nil => intro ds h; simp at h; simp [h]
    | cons c cs ih =>
      intro ds h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, _, hrest, rfl⟩ := h
      simp [ih hrest]
  obtain ⟨ds, hds, -, hr⟩ := decode_digits S hn
  obtain ⟨es, hes, -, hr'⟩ := decode_digits S hm
  rw [h1] at hds; rw [h2] at hes
  obtain ⟨dx, da, r, rfl, hx, ha, hr1⟩ := mapM_split hds
  obtain ⟨dm, dc, dy, rfl, hmid, hc, hy⟩ := mapM_split hr1
  obtain ⟨dx', db, r', rfl, hx', hb, hr2⟩ := mapM_split hes
  obtain ⟨dm', dd, dy', rfl, hmid', hd, hy'⟩ := mapM_split hr2
  rw [hx] at hx'; rw [hmid] at hmid'; rw [hy] at hy'
  cases hx'; cases hmid'; cases hy'
  exact ⟨dx, dm, dy, da, db, dc, dd, ⟨ha, hb, hc, hd⟩, mapM_lt S hx, mapM_lt S hmid, mapM_lt S hy, len hmid,
    (read_damm hp hr).trans (read_damm hp hr').symm⟩

/-- If a typed code is valid, it isn't with two neighbouring characters that count swapped, unless they read the same. -/
theorem decode_swap (S : f.Sound) {p : Nat} (hp : f.check = some p) (code typo xs ys : List Char) (a b : Char)
    (ha : f.kept code = xs ++ a :: b :: ys) (hb : f.kept typo = xs ++ b :: a :: ys) (hab : f.value a ≠ f.value b) {n}
    (h : f.decode code = some n) : f.decode typo = none := by
  cases h' : f.decode typo with
  | none => rfl
  | some m =>
    obtain ⟨dx, dm, dy, da, db, _, _, ⟨h1, h2, h3, h4⟩, hx, -, hy, hl, hd⟩ := decode_two (mid := []) S hp ha hb h h'
    cases dm with
    | cons _ _ => cases hl
    | nil =>
      rw [h2] at h3; rw [h1] at h4; cases h3; cases h4
      exact absurd (Check.damm_swap (S.field p hp) dx dy da db hx hy (S.value_lt _ _ h1) (S.value_lt _ _ h2) hd)
        (fun e => hab (by rw [h1, h2, e]))

/-- The same for two characters further apart, with fewer than `Check.reach - 1` others between them. -/
theorem decode_apart (S : f.Sound) {p : Nat} (hp : f.check = some p) (code typo xs mid ys : List Char) (a b : Char)
    (ha : f.kept code = xs ++ a :: (mid ++ b :: ys)) (hb : f.kept typo = xs ++ b :: (mid ++ a :: ys))
    (hfar : mid.length + 1 < Check.reach f.base) (hab : f.value a ≠ f.value b) {n}
    (h : f.decode code = some n) : f.decode typo = none := by
  cases h' : f.decode typo with
  | none => rfl
  | some m =>
    obtain ⟨dx, dm, dy, da, db, _, _, ⟨h1, h2, h3, h4⟩, hx, hm, hy, hl, hd⟩ := decode_two S hp ha hb h h'
    rw [h2] at h3; rw [h1] at h4; cases h3; cases h4
    exact absurd (Check.damm_apart (S.field p hp) dx dm dy da db hx hm hy (S.value_lt _ _ h1) (S.value_lt _ _ h2)
      (by rw [hl]; exact hfar) hd) (fun e => hab (by rw [h1, h2, e]))

/-- If a typed code is valid, it isn't with the same character in two places mistyped as another one in both. -/
theorem decode_twin (S : f.Sound) {p : Nat} (hp : f.check = some p) (code typo xs mid ys : List Char) (a b : Char)
    (ha : f.kept code = xs ++ a :: (mid ++ a :: ys)) (hb : f.kept typo = xs ++ b :: (mid ++ b :: ys))
    (hfar : mid.length + 1 < Check.reach f.base) (hab : f.value a ≠ f.value b) {n}
    (h : f.decode code = some n) : f.decode typo = none := by
  cases h' : f.decode typo with
  | none => rfl
  | some m =>
    obtain ⟨dx, dm, dy, da, db, _, _, ⟨h1, h2, h3, h4⟩, hx, hm, hy, hl, hd⟩ := decode_two S hp ha hb h h'
    rw [h1] at h3; rw [h2] at h4; cases h3; cases h4
    exact absurd (Check.damm_twin (S.field p hp) dx dm dy da db hx hm hy (S.value_lt _ _ h1) (S.value_lt _ _ h2)
      (by rw [hl]; exact hfar) hd) (fun e => hab (by rw [h1, h2, e]))

end Format
end Gfc64
