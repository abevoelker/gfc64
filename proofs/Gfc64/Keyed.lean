import Gfc64.Primitives
import Gfc64.Codes

/-!
The round functions for a real key and tweak, so that the model the theorems
are about can be run and compared with the Ruby and Rust versions.
-/

namespace Gfc64

def fromBytes (bytes : List UInt8) : Nat := bytes.foldl (fun n b => n * 256 + b.toNat) 0

def text (s : String) : Array UInt8 := s.toUTF8.toList.toArray

namespace Feistel

/-- The round functions of a cipher of `bits` bits. At 64 bits without a tweak, round numbers are little-endian. -/
def keyed (key : Array UInt8) (bits count : Nat) (tweak : Option (Array UInt8)) : List (Nat → Nat) :=
  (List.range count).map fun round =>
    let number := bigEndian 4 round
    let label := text s!"\x00gfc64\x00bits={bits}\x00"
    let material := match tweak with
      | some t => key ++ label ++ text "tweak=" ++ (bigEndian 4 t.size).toArray ++ t ++ number.toArray
      | none => if bits = 64 then key ++ number.reverse.toArray else key ++ label ++ number.toArray
    let schedule := aesSchedule ((sha256 material).take 16).toArray
    fun half => fromBytes ((aesBlock schedule (bigEndian 4 half ++ List.replicate 12 12)).take 4)

end Feistel

namespace FF1

def xorBlock (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

def bytesFor (n : Nat) : Nat := ((Nat.log2 n + 1) + 7) / 8

/-- FF1's round function: AES-CBC-MAC of the parameters, the tweak, the round and a half (steps 3 to 6 of the standard). -/
def keyed (key : Array UInt8) (radix n : Nat) (tweak : List UInt8) : Nat → Nat → Nat :=
  let schedule := aesSchedule key
  let aes := aesBlock schedule
  let u := n / 2
  let halfBytes := bytesFor (radix ^ (n - u) - 1)
  let wide := 4 * ((halfBytes + 3) / 4) + 4
  let p := [1, 2, 1] ++ bigEndian 3 radix ++ [10, u.toUInt8] ++ bigEndian 4 n ++ bigEndian 4 tweak.length
  let zeros := (16 - (tweak.length + halfBytes + 1) % 16) % 16
  let fixed := p ++ tweak ++ List.replicate zeros 0
  fun round half =>
    let data := fixed ++ [round.toUInt8] ++ bigEndian halfBytes half
    let r := (List.range (data.length / 16)).foldl
      (fun (s : List UInt8 × List UInt8) _ => (aes (xorBlock s.1 (s.2.take 16)), s.2.drop 16))
      (List.replicate 16 0, data) |>.1
    let more := (List.range ((wide + 15) / 16 - 1)).flatMap (fun j => aes (xorBlock r (bigEndian 16 (j + 1))))
    fromBytes ((r ++ more).take wide)

end FF1
end Gfc64
