/-!
AES encryption and SHA-256, to run the model on real keys. Nothing is proved
about them, and no theorem depends on them; the vectors check them.
-/

namespace Gfc64

/-! ## SHA-256 -/

def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def shaH : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def bigEndian (bytes : Nat) (n : Nat) : List UInt8 :=
  (List.range bytes).map (fun i => (n >>> (8 * (bytes - 1 - i))).toUInt8)

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def sha256 (message : Array UInt8) : List UInt8 := Id.run do
  let mut data := message.push 0x80
  while data.size % 64 != 56 do data := data.push 0
  data := data ++ (bigEndian 8 (message.size * 8)).toArray
  let mut h := shaH
  for block in [0:data.size / 64] do
    let mut w : Array UInt32 := #[]
    for i in [0:16] do
      let at_ := fun j => (data[block * 64 + i * 4 + j]!).toUInt32
      w := w.push ((at_ 0 <<< 24) ||| (at_ 1 <<< 16) ||| (at_ 2 <<< 8) ||| at_ 3)
    for i in [16:64] do
      let a := w[i - 15]!
      let b := w[i - 2]!
      let s0 := rotr a 7 ^^^ rotr a 18 ^^^ (a >>> 3)
      let s1 := rotr b 17 ^^^ rotr b 19 ^^^ (b >>> 10)
      w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut v := h
    for i in [0:64] do
      let e := v[4]!
      let a := v[0]!
      let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& v[5]!) ^^^ ((~~~e) &&& v[6]!)
      let t1 := v[7]! + s1 + ch + shaK[i]! + w[i]!
      let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& v[1]!) ^^^ (a &&& v[2]!) ^^^ (v[1]! &&& v[2]!)
      v := #[t1 + s0 + maj, a, v[1]!, v[2]!, v[3]! + t1, e, v[5]!, v[6]!]
    h := Array.zipWith (· + ·) h v
  return h.toList.flatMap (fun x => bigEndian 4 x.toNat)

/-! ## AES (encryption of one block) -/

def xtime (x : UInt8) : UInt8 := (x <<< 1) ^^^ (if x >= 0x80 then 0x1b else 0)

/-- The S-box, from its definition: the inverse in GF(2^8), then an affine map. 3 generates the field. -/
def sbox : Array UInt8 := Id.run do
  let mut powers : Array UInt8 := #[]
  let mut x : UInt8 := 1
  for _ in [0:255] do
    powers := powers.push x
    x := x ^^^ xtime x
  let mut box := Array.replicate 256 (0x63 : UInt8)
  for i in [0:255] do
    let inv := powers[(255 - i) % 255]!
    let rotl := fun (n : UInt8) => (inv <<< n) ||| (inv >>> (8 - n))
    box := box.set! (powers[i]!).toNat (inv ^^^ rotl 1 ^^^ rotl 2 ^^^ rotl 3 ^^^ rotl 4 ^^^ 0x63)
  return box

/-- The round keys, as one run of bytes. -/
def aesSchedule (key : Array UInt8) : Array UInt8 := Id.run do
  let nk := key.size / 4
  let rounds := nk + 6
  let mut w := key
  let mut rcon : UInt8 := 1
  for i in [nk:4 * (rounds + 1)] do
    let mut t := #[w[4 * i - 4]!, w[4 * i - 3]!, w[4 * i - 2]!, w[4 * i - 1]!]
    if i % nk == 0 then
      t := #[sbox[t[1]!.toNat]! ^^^ rcon, sbox[t[2]!.toNat]!, sbox[t[3]!.toNat]!, sbox[t[0]!.toNat]!]
      rcon := xtime rcon
    else if nk > 6 && i % nk == 4 then
      t := t.map (fun b => sbox[b.toNat]!)
    for j in [0:4] do w := w.push (w[4 * (i - nk) + j]! ^^^ t[j]!)
  return w

def aesBlock (schedule : Array UInt8) (block : List UInt8) : List UInt8 := Id.run do
  let rounds := schedule.size / 16 - 1
  let addKey := fun (r : Nat) (s : Array UInt8) => s.mapIdx (fun i b => b ^^^ schedule[16 * r + i]!)
  let mut s := addKey 0 block.toArray
  for r in [1:rounds + 1] do
    let before := s
    -- SubBytes and ShiftRows: row `i % 4` of column `i / 4` comes from that many columns on.
    s := (Array.range 16).map (fun i => sbox[(before[(i + 4 * (i % 4)) % 16]!).toNat]!)
    if r != rounds then
      let t := s
      s := (Array.range 16).map (fun i =>
        let at_ := fun j => t[i / 4 * 4 + (i + j) % 4]!
        xtime (at_ 0) ^^^ (xtime (at_ 1) ^^^ at_ 1) ^^^ at_ 2 ^^^ at_ 3)
    s := addKey r s
  return s.toList

end Gfc64
