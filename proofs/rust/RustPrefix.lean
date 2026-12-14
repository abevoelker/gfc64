import RustBuild
import Gfc64.Prefix

/-!
Codes as they are typed: the crate takes white space and prefixes off as the
model does, so a typed code has at most one reading.

What counts as white space, and as the same letter, is a parameter: `Hears`
says only that the crate's answers don't panic.
-/

open Aeneas Aeneas.Std Result

namespace RustProofs

/-- What the crate answers about characters, without panicking. -/
structure Hears {L : Type _} (inst : gfc64.proved.Letters L) (letters : L) (space : Char → Bool)
    (same : Char → Char → Bool) : Prop where
  space : ∀ c, inst.is_space letters c ⦃ r => r = space c ⦄
  same : ∀ a b, inst.same letters a b ⦃ r => r = same a b ⦄

theorem part_spec (text : Slice Char) (i j : Usize) (hij : i.val ≤ j.val) (hj : j.val ≤ text.val.length) :
    gfc64.proved.part text i j ⦃ r => r.val = (text.val.take j.val).drop i.val ⦄ := by
  unfold gfc64.proved.part gfc64.proved.part_loop
  have hmax : text.val.length ≤ Usize.max := by scalar_tac
  have hlen : (text.val.take j.val).length = j.val := by rw [List.length_take]; omega
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec Char × Usize => j.val - p.2.val)
    (fun p => p.2.val ≤ j.val ∧ p.1.val.length ≤ p.2.val
      ∧ p.1.val ++ (text.val.take j.val).drop p.2.val = (text.val.take j.val).drop i.val)
  · rintro ⟨out, k⟩ ⟨hk, ho, h⟩
    simp only at hk ho h
    show gfc64.proved.part_loop.body text j out k ⦃ _ ⦄
    unfold gfc64.proved.part_loop.body
    by_cases hlt : k < j
    · simp only [hlt, ite_true]
      have hkj : k.val < j.val := by scalar_tac
      rw [List.drop_eq_getElem_cons (by omega), List.getElem_take] at h
      step as ⟨c, hc⟩
      step with alloc.vec.Vec.push_spec as ⟨out', hout⟩
      step as ⟨k', hk'⟩
      exact ⟨by omega, by rw [hout, List.length_append]; simp; omega,
        by rw [hout, hk', hc, List.append_assoc]; exact h, by omega⟩
    · simp only [hlt, ite_false]
      have : j.val ≤ k.val := by scalar_tac
      rw [List.drop_eq_nil_of_le (by omega)] at h
      simpa using h
  · exact ⟨hij, by simp, by simp⟩

theorem dropEnd_concat (space : Char → Bool) (text : List Char) (c : Char) :
    Gfc64.dropEnd space (text ++ [c]) = if space c then Gfc64.dropEnd space text else text ++ [c] := by
  unfold Gfc64.dropEnd
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  split <;> simp

theorem strip_spec {L : Type _} {inst : gfc64.proved.Letters L} {letters : L} {space : Char → Bool}
    {same : Char → Char → Bool} (H : Hears inst letters space same) (text : Slice Char) :
    gfc64.proved.strip inst letters text ⦃ r => r.val = Gfc64.strip space text.val ⦄ := by
  have hsp := H.space
  have first : gfc64.proved.strip_loop0 inst letters text 0#usize
      ⦃ i => i.val ≤ text.val.length ∧ text.val.dropWhile space = text.val.drop i.val ⦄ := by
    unfold gfc64.proved.strip_loop0
    apply loop.spec_decr_nat (fun i : Usize => text.val.length - i.val)
      (fun i => i.val ≤ text.val.length ∧ text.val.dropWhile space = (text.val.drop i.val).dropWhile space)
    · rintro i ⟨hi, h⟩
      unfold gfc64.proved.strip_loop0.body
      by_cases hlt : i < Slice.len text
      · simp only [hlt, ite_true]
        have hin : i.val < text.val.length := by clear h; scalar_tac
        have hdrop := List.drop_eq_getElem_cons hin
        step as ⟨c, hc⟩
        step with hsp as ⟨b, hb⟩
        rw [hdrop, List.dropWhile_cons, ← hc, ← hb] at h
        cases b with
        | true =>
          simp only [ite_true] at h ⊢
          step as ⟨i', hi'⟩
          exact ⟨by omega, by rw [hi']; exact h, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h ⊢
          simp only [WP.spec_ok]
          exact ⟨hi, by rw [h, hdrop, ← hc]⟩
      · simp only [hlt, ite_false, WP.spec_ok]
        have : text.val.length ≤ i.val := by clear h; scalar_tac
        rw [List.drop_eq_nil_of_le this] at h ⊢
        exact ⟨hi, h⟩
    · simp
  unfold gfc64.proved.strip
  step with first as ⟨i, hi, hd⟩
  have last : gfc64.proved.strip_loop1 inst letters text i (Slice.len text)
      ⦃ j => i.val ≤ j.val ∧ j.val ≤ text.val.length
        ∧ Gfc64.dropEnd space (text.val.drop i.val) = (text.val.take j.val).drop i.val ⦄ := by
    unfold gfc64.proved.strip_loop1
    apply loop.spec_decr_nat (fun j : Usize => j.val)
      (fun j => i.val ≤ j.val ∧ j.val ≤ text.val.length
        ∧ Gfc64.dropEnd space (text.val.drop i.val) = Gfc64.dropEnd space ((text.val.take j.val).drop i.val))
    · rintro j ⟨hij, hj, h⟩
      unfold gfc64.proved.strip_loop1.body
      by_cases hgt : j > i
      · simp only [hgt, ite_true]
        have hlt : i.val < j.val := by clear h; scalar_tac
        step as ⟨k, hk⟩
        have hjk : j.val = k.val + 1 := by clear h; omega
        have hkn : k.val < text.val.length := by clear h; omega
        step as ⟨c, hc⟩
        step with hsp as ⟨b, hb⟩
        have hsplit : (text.val.take j.val).drop i.val = (text.val.take k.val).drop i.val ++ [c] := by
          rw [hjk, List.take_add_one, List.getElem?_eq_getElem hkn, ← hc,
            List.drop_append_of_le_length (by rw [List.length_take]; omega)]
          rfl
        rw [hsplit, dropEnd_concat, ← hb] at h
        cases b with
        | true =>
          simp only [ite_true] at h ⊢
          simp only [WP.spec_ok]
          exact ⟨by omega, by omega, h, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h ⊢
          simp only [WP.spec_ok]
          exact ⟨hij, hj, by rw [h, hsplit]⟩
      · simp only [hgt, ite_false, WP.spec_ok]
        have he : j.val = i.val := by clear h; scalar_tac
        refine ⟨hij, hj, h.trans ?_⟩
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; rfl
    · exact ⟨by simpa using hi, by simp, by simp⟩
  step with last as ⟨j, hij, hj, he⟩
  step with part_spec as ⟨r, hr⟩
  rw [hr, Gfc64.strip, hd, he]

theorem without_short (same : Char → Char → Bool) (text pre : List Char) (h : text.length < pre.length) :
    Gfc64.without same text pre = none := by
  induction pre generalizing text with
  | nil => simp at h
  | cons p pre ih =>
    cases text with
    | nil => rfl
    | cons c text => simp only [Gfc64.without, ih text (by simpa using h), ite_self]

theorem without_spec {L : Type _} {inst : gfc64.proved.Letters L} {letters : L} {space : Char → Bool}
    {same : Char → Char → Bool} (H : Hears inst letters space same) (text pre : Slice Char) :
    gfc64.proved.without inst letters text pre ⦃ r => r.map (·.val) = Gfc64.without same text.val pre.val ⦄ := by
  have hsame := H.same
  unfold gfc64.proved.without
  by_cases hshort : Slice.len text < Slice.len pre
  · simp only [hshort, ite_true, WP.spec_ok, Option.map_none]
    rw [without_short _ _ _ (by scalar_tac)]
  · simp only [hshort, ite_false]
    have hle : pre.val.length ≤ text.val.length := by scalar_tac
    unfold gfc64.proved.without_loop
    apply loop.spec_decr_nat (fun i : Usize => pre.val.length - i.val)
      (fun i => i.val ≤ pre.val.length
        ∧ Gfc64.without same (text.val.drop i.val) (pre.val.drop i.val) = Gfc64.without same text.val pre.val)
    · rintro i ⟨hi, h⟩
      unfold gfc64.proved.without_loop.body
      by_cases hlt : i < Slice.len pre
      · simp only [hlt, ite_true]
        have hin : i.val < pre.val.length := by clear h; scalar_tac
        have hit : i.val < text.val.length := by omega
        rw [List.drop_eq_getElem_cons hin, List.drop_eq_getElem_cons hit, Gfc64.without] at h
        step as ⟨c, hc⟩
        step as ⟨d, hd⟩
        step with hsame as ⟨b, hb⟩
        rw [← hc, ← hd, ← hb] at h
        cases b with
        | true =>
          simp only [ite_true] at h ⊢
          step as ⟨i', hi'⟩
          exact ⟨by omega, by rw [hi']; exact h, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h ⊢
          simp only [WP.spec_ok, Option.map_none]
          exact h
      · simp only [hlt, ite_false]
        have he : pre.val.length = i.val := by clear h; scalar_tac
        step with part_spec as ⟨r, hr⟩
        rw [List.drop_eq_nil_of_le (le_of_eq he), Gfc64.without] at h
        simp only [Option.map_some]
        rw [← h, hr]
        simp [he]
    · simp

/-! ## Typed codes -/

variable {V L : Type _} {inst : gfc64.proved.Values V} {instL : gfc64.proved.Letters L}
  {format : gfc64.proved.Format V} {f : Gfc64.Format}

/-- The crate's prefix, as the model has it. -/
def modelPrefix (p : gfc64.proved.Prefix L) (space : Char → Bool) (same : Char → Char → Bool) : Gfc64.Prefix where
  text := p.text.val
  core := p.core.val
  space := space
  same := same

theorem read_number_spec (S : f.Sound) (M : Matches inst format f) (code : Slice Char) :
    gfc64.proved.read_number inst format code ⦃ r => r.map (·.val) = f.decode code.val ⦄ := by
  unfold gfc64.proved.read_number
  step with read_code_spec S M as ⟨r, hr⟩
  cases r <;> simpa [answer] using hr

theorem read_without_spec (S : f.Sound) (M : Matches inst format f) {letters : L} {space : Char → Bool}
    {same : Char → Char → Bool} (H : Hears instL letters space same) (pre text : Slice Char) :
    gfc64.proved.read_without instL inst letters format pre text
      ⦃ r => r.map (·.val) = (Gfc64.without same text.val pre.val).bind f.decode ⦄ := by
  unfold gfc64.proved.read_without
  step with without_spec H as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some code =>
    simp only [Option.map_some, Option.bind_some]
    have h := read_number_spec S M (alloc.vec.Vec.deref code)
    rw [deref_val] at h
    exact h

theorem model_read (p : Gfc64.Prefix) (f : Gfc64.Format) (typed : List Char) :
    p.read f typed =
      (((Gfc64.without p.same (Gfc64.strip p.space typed) p.text).bind f.decode).or
        (((Gfc64.without p.same (Gfc64.strip p.space typed) p.core).bind f.decode).or
          (f.decode (Gfc64.strip p.space typed)))) := by
  unfold Gfc64.Prefix.read Gfc64.Prefix.readings
  simp only [List.findSome?_append]
  cases Gfc64.without p.same (Gfc64.strip p.space typed) p.text <;>
    cases Gfc64.without p.same (Gfc64.strip p.space typed) p.core <;>
      simp [List.findSome?, Option.or_assoc] <;> (repeat' split) <;> simp_all

/-- The Rust `read_typed` gives the number the model reads, and none when the model has none. -/
theorem read_typed_spec (S : f.Sound) (M : Matches inst format f) (p : gfc64.proved.Prefix L) {space : Char → Bool}
    {same : Char → Char → Bool} (H : Hears instL p.letters space same) (typed : Slice Char) :
    gfc64.proved.read_typed instL inst format p typed
      ⦃ r => r.map (·.val) = (modelPrefix p space same).read f typed.val ⦄ := by
  rw [model_read]
  simp only [modelPrefix]
  unfold gfc64.proved.read_typed
  step with strip_spec H as ⟨text, htext⟩
  rw [← htext]
  step with read_without_spec S M H as ⟨o1, h1⟩
  rw [deref_val, deref_val] at h1
  rw [← h1]
  cases o1 with
  | some n => simp
  | none =>
    simp only [Option.map_none, Option.none_or]
    step with read_without_spec S M H as ⟨o2, h2⟩
    rw [deref_val, deref_val] at h2
    rw [← h2]
    cases o2 with
    | some n => simp
    | none =>
      simp only [Option.map_none, Option.none_or]
      have h := read_number_spec S M (alloc.vec.Vec.deref text)
      rw [deref_val] at h
      exact h

/-- The Rust `write_prefixed` gives the model's code with its prefix. -/
theorem write_prefixed_spec (S : f.Sound) (M : Matches inst format f) (p : gfc64.proved.Prefix L)
    (space : Char → Bool) (same : Char → Char → Bool)
    (hroom : p.text.val.length + (f.length + 1) * (f.separator.length + 1) ≤ Usize.max) (number : U128) :
    gfc64.proved.write_prefixed format p number
      ⦃ r => r.map (·.val) = (modelPrefix p space same).write f number.val ⦄ := by
  unfold gfc64.proved.write_prefixed Gfc64.Prefix.write
  step with write_code_spec S M as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some code =>
    have hlen : code.val.length ≤ _ := Gfc64.Format.encode_length S ho.symm
    simp only [modelPrefix]
    step with push_all_spec (alloc.vec.Vec.new Char) (alloc.vec.Vec.deref p.text) (by rw [deref_val]; simp) as ⟨a, ha⟩
    have ha' : a.val = p.text.val := by rw [ha, deref_val]; rfl
    step with push_all_spec a (alloc.vec.Vec.deref code) (by rw [deref_val, ha']; omega) as ⟨b, hb⟩
    simp [hb, ha', deref_val]

/-- A code the crate writes, typed with its prefix or with only the prefix's letters and digits, in any characters
the crate takes for the same, or without it, and with white space around it, reads as its number. Any end of the
text that is a code has that number too, so what a typed code stands for is never in doubt. -/
theorem typed_reading (S : f.Sound) (M : Matches inst format f) (p : gfc64.proved.Prefix L) {space : Char → Bool}
    {same : Char → Char → Bool} (H : Hears instL p.letters space same) (typed : Slice Char) (reading : List Char)
    (h : reading ∈ (modelPrefix p space same).readings typed.val) (n : Nat) (hn : f.decode reading = some n) :
    ∃ m : U128, gfc64.proved.read_typed instL inst format p typed = ok (some m) ∧ m.val = n := by
  obtain ⟨r, hr, hv⟩ := answer_of (read_typed_spec S M p H typed)
  rw [Gfc64.Prefix.read_of h hn] at hv
  cases r with
  | none => cases hv
  | some m => exact ⟨m, hr, Option.some.inj hv⟩

/-- Every number's code, with its prefix, reads back as that number. -/
theorem prefixed_round_trip (S : f.Sound) (M : Matches inst format f)
    (hsep : ∀ c ∈ f.separator, f.ignore.contains c = true) (p : gfc64.proved.Prefix L) {space : Char → Bool}
    {same : Char → Char → Bool} (H : Hears instL p.letters space same) (C : (modelPrefix p space same).Clean f)
    (hroom : p.text.val.length + (f.length + 1) * (f.separator.length + 1) ≤ Usize.max)
    (number : U128) (hn : number.val ≤ f.max) :
    ∃ code, gfc64.proved.write_prefixed format p number = ok (some code)
      ∧ gfc64.proved.read_typed instL inst format p (alloc.vec.Vec.deref code) = ok (some number) := by
  obtain ⟨text, hw, hr⟩ := Gfc64.Prefix.read_write S hsep C number.val hn
  obtain ⟨o, ho, hv⟩ := answer_of (write_prefixed_spec S M p space same hroom number)
  rw [hw] at hv
  cases o with
  | none => cases hv
  | some code =>
    have hcode : code.val = text := Option.some.inj hv
    obtain ⟨r, hr', hv'⟩ := answer_of (read_typed_spec S M p H (alloc.vec.Vec.deref code))
    rw [deref_val, hcode, hr] at hv'
    cases r with
    | none => cases hv'
    | some m => exact ⟨code, ho, by rw [hr', UScalar.eq_of_val_eq (Option.some.inj hv')]⟩

#audit strip_spec without_spec read_typed_spec write_prefixed_spec typed_reading prefixed_round_trip

end RustProofs
