import Lean.Data.Json
import Gfc64

/-!
Runs the model the theorems are about against the answers the Ruby gem wrote
for the Rust version's tests (`rust/tests/vectors/*.json`).
-/

open Lean Gfc64

abbrev Check := StateRefT (Nat × Nat) IO

def expect [BEq α] [ToString α] (about : String) (got want : α) : Check Unit := do
  let (passed, failed) ← get
  if got == want then set (passed + 1, failed)
  else
    set (passed, failed + 1)
    if failed < 20 then IO.eprintln s!"{about}: got {got}, the gem says {want}"

def fail {α} (message : String) : Check α := throw (IO.userError message)
def field (j : Json) (key : String) : Json := j.getObjValD key
def str (j : Json) : Check String := match j.getStr? with | .ok s => pure s | .error e => fail e
def num (j : Json) : Check Nat := match j.getNat? with | .ok n => pure n | .error e => fail e
def list (j : Json) : Check (List Json) := match j.getArr? with | .ok a => pure a.toList | .error e => fail e
def flag (j : Json) : Check Bool := match j.getBool? with | .ok b => pure b | .error e => fail e
def big (j : Json) : Check Nat := do
  match (← str j).toNat? with | some n => pure n | none => fail s!"not a number: {j}"
def nibble (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
def unhex (s : String) : Array UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: more => (nibble a * 16 + nibble b).toUInt8 :: go more
    | _ => []
  (go s.toList).toArray
def hex (j : Json) : Check (Array UInt8) := return unhex (← str j)

def load (dir name : String) : Check Json := do
  match Json.parse (← IO.FS.readFile s!"{dir}/{name}.json") with
  | .ok j => pure j
  | .error e => fail s!"{name}: {e}"

def feistel (dir : String) : Check Unit := do
  for case in ← list (field (← load dir "feistel") "cases") do
    let tweak ← if (field case "tweak").isNull then pure none else some <$> hex (field case "tweak")
    let bits ← num (field case "bits")
    let fs := Feistel.keyed (← hex (field case "key")) bits (← num (field case "effective_rounds")) tweak
    for pair in ← list (field case "pairs") do
      let [plain, cipher] ← (← list pair).mapM big | fail "a pair"
      expect s!"feistel {bits} encrypt" (Feistel.encrypt (bits / 2) fs plain) cipher
      expect s!"feistel {bits} decrypt" (Feistel.decrypt (bits / 2) fs cipher) plain

def ff1 (dir : String) : Check Unit := do
  let file ← load dir "ff1"
  let tweakOf (case : Json) : Check (List UInt8) := do
    let j := if (field case "call_tweak").isNull then field case "tweak" else field case "call_tweak"
    return (← hex j).toList
  let both (about : String) (key : Array UInt8) (radix len : Nat) (tweak : List UInt8) (plain cipher : Nat) : Check Unit := do
    let F := FF1.keyed key radix len tweak
    let U := radix ^ (len / 2)
    let V := radix ^ (len - len / 2)
    expect s!"{about} encrypt" (FF1.encrypt U V F plain) cipher
    expect s!"{about} decrypt" (FF1.decrypt U V F cipher) plain
  for case in ← list (field file "digits") do
    let radix ← num (field case "radix")
    let plain ← (← list (field case "plain")).mapM num
    let cipher ← (← list (field case "cipher")).mapM num
    both s!"ff1 radix {radix} length {plain.length}" (← hex (field case "key")) radix plain.length (← tweakOf case)
      (ofDigits radix plain) (ofDigits radix cipher)
  for case in ← list (field file "numbers") do
    let radix ← num (field case "radix")
    both s!"ff1 number, radix {radix}" (← hex (field case "key")) radix (← num (field case "length")) (← tweakOf case)
      (← big (field case "plain")) (← big (field case "cipher"))
  for case in ← list (field file "nist") do
    let radix ← num (field case "radix")
    let read := fun (s : String) => ofDigits radix (s.toList.map nibbleOrLetter)
    let plain ← str (field case "plain")
    both "nist" (← hex (field case "key")) radix plain.length (text (← str (field case "tweak"))).toList
      (read plain) (read (← str (field case "cipher")))
where nibbleOrLetter (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Upper case as Ruby and Rust have it, for the characters in the vectors (Lean's own knows only A to Z). -/
def upper (c : Char) : String :=
  match c with
  | 'ı' => "I" | 'ſ' => "S" | 'ß' => "SS"
  | c => if 'α' ≤ c ∧ c ≤ 'θ' then (Char.ofNat (c.toNat - 32)).toString else c.toUpper.toString

def options (j : Json) : Check Gfc64.Options := do
  let chars := (← str (field j "alphabet")).toList
  let (max, length) ← if (field j "bits").isNull then do
      let length ← num (field j "length")
      pure (chars.length ^ length - 1, length)
    else do
      let bits ← num (field j "bits")
      pure (2 ^ bits - 1, leastLength chars.length (2 ^ bits - 1) (bits - 1) 1)
  let groups ← match field j "group" with
    | .null => pure []
    | .arr sizes => sizes.toList.mapM num
    | one => do pure [← num one]
  let aliases ← if (field j "aliases").isNull then pure [] else
    (← list (field j "aliases")).mapM fun pair => do
      let [a, b] ← (← list pair).mapM str | fail "an alias"
      pure (a.front, b.front)
  let sensitive ← if (field j "case_sensitive").isNull then pure true else flag (field j "case_sensitive")
  let text := fun (key : String) (default : String) => do
    if (field j key).isNull then pure default.toList else return (← str (field j key)).toList
  return { chars, max, length, aliases, groups
           fold := if sensitive then Char.toString else upper
           separator := ← text "separator" "-", ignore := ← text "ignore" " -", check := ← flag (field j "check") }

def formats (dir : String) : Check Unit := do
  let file ← load dir "format"
  for case in ← list (field file "cases") do
    let some f := build (← options (field case "options")) | fail s!"the model refuses {field case "options"}"
    expect "length" f.length (← num (field case "length"))
    expect "max" f.max (← big (field case "max"))
    for pair in ← list (field case "encodes") do
      let [n, code] ← list pair | fail "a pair"
      expect s!"encode in {field case "options"}" ((f.encode (← big n)).map String.ofList) (some (← str code))
    for row in ← list (field case "typed") do
      let (typed :: want :: _) ← list row | fail "a row"
      let typed ← str typed
      let want ← str want
      -- The gem's refusals start with `!`; the model only says that a code isn't one.
      expect s!"decode {typed} in {field case "options"}" (f.decode typed.toList) (if want.startsWith "!" then none else want.toNat?)
  -- Alphabets that would read codes back as other numbers are refused.
  for case in ← list (field file "refused") do
    let error ← str (field case "error")
    if error ∈ ["ambiguous_case", "alias_shadows", "alias_target", "check_unsupported"] then
      expect s!"refuses {field case "options"}" (build (← options (field case "options"))).isNone true

def codes (dir : String) : Check Unit := do
  for case in ← list (field (← load dir "codes") "cases") do
    let some f := build (← options (field case "format")) | fail "the model refuses a format"
    let prefix_ ← if (field case "prefix").isNull then pure "" else str (field case "prefix")
    let tweak ← if (field case "tweak").isNull then pure "" else str (field case "tweak")
    let keyHex ← str (field case "key")
    let isFF1 := (← str (field case "cipher")) == "ff1"
    let F := FF1.keyed (unhex keyHex) f.base f.length (text tweak).toList
    let bits ← if (field case "bits").isNull then pure (Nat.log2 (f.max + 1)) else num (field case "bits")
    let fs := Feistel.keyed (text keyHex) bits (if bits == 64 then 3 else 10)
      (if (field case "tweak").isNull then none else some (text tweak))
    for pair in ← list (field case "ids") do
      let (id :: code :: _) ← list pair | fail "a pair"
      let id ← big id
      let code := ((← str code).toList.drop prefix_.length)
      let made := if isFF1 then Codes.encode f F id else Codes.encodeFeistel f (bits / 2) fs id
      let read := if isFF1 then Codes.decode f F code else Codes.decodeFeistel f (bits / 2) fs code
      expect s!"code for {id}" (made.map String.ofList) (some (String.ofList code))
      expect s!"id of {String.ofList code}" read (some id)

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "../rust/tests/vectors"
  let mut bad := false
  for (name, check) in [("feistel", feistel), ("ff1", ff1), ("formats", formats), ("codes", codes)] do
    let ((), passed, failed) ← (check dir).run (0, 0)
    IO.println s!"{name}: {passed} match, {failed} don't"
    if failed > 0 || passed == 0 then bad := true
  return if bad then 1 else 0
