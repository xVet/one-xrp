import OneXRP.Codec

/-!
# SHA-512 and SHA-256

Plain FIPS 180-4, written over `Nat` so the Lean kernel can run it inside a proof.
The XRP Ledger names a transaction by SHA-512Half (the first 32 bytes of SHA-512)
and puts SHA-256 inside its address checksum. Both are checked against the
standard test vectors at the bottom of this file.
-/

namespace OneXRP

/-- Bytes from a hex string. -/
def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else 0

def hexBytes : List Char → List Nat
  | a :: b :: r => (hexVal a * 16 + hexVal b) :: hexBytes r
  | _ => []

def hex (s : String) : List Nat := hexBytes s.toList

/-- Split a list into pieces of `n`. `fuel` bounds the number of pieces. -/
def chunk (n : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | fuel + 1, l => if l.isEmpty then [] else l.take n :: chunk n fuel (l.drop n)

namespace SHA2

/-- One member of the SHA-2 family. -/
structure Params where
  /-- word size in bits -/
  w : Nat
  K : List Nat
  H : List Nat
  bigS0 : Nat × Nat × Nat
  bigS1 : Nat × Nat × Nat
  /-- two rotations then a shift -/
  smallS0 : Nat × Nat × Nat
  smallS1 : Nat × Nat × Nat

namespace Params

variable (p : Params)

def mask (x : Nat) : Nat := x % 2 ^ p.w
def rotr (x n : Nat) : Nat := p.mask ((x >>> n) ||| (x <<< (p.w - n)))
def bigSig (r : Nat × Nat × Nat) (x : Nat) : Nat := p.rotr x r.1 ^^^ p.rotr x r.2.1 ^^^ p.rotr x r.2.2
def smallSig (r : Nat × Nat × Nat) (x : Nat) : Nat := p.rotr x r.1 ^^^ p.rotr x r.2.1 ^^^ (x >>> r.2.2)
def ch (e f g : Nat) : Nat := (e &&& f) ^^^ ((e ^^^ (2 ^ p.w - 1)) &&& g)
def maj (a b c : Nat) : Nat := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

def wordBytes : Nat := p.w / 8
def blockBytes : Nat := 16 * p.wordBytes

/-- Append `0x80`, zeros, and the bit length. -/
def pad (msg : List Nat) : List Nat :=
  let lenBytes := 2 * p.wordBytes
  let k := (p.blockBytes - (msg.length + 1 + lenBytes) % p.blockBytes) % p.blockBytes
  msg ++ [0x80] ++ List.replicate k 0 ++ toBE lenBytes (8 * msg.length)

/-- The message schedule. Built newest-first, so `W[t-k]` is `acc[k-1]`. -/
def schedule (block : List Nat) : List Nat :=
  let rev := (List.range (p.K.length - 16)).foldl
    (fun acc _ =>
      p.mask (p.smallSig p.smallS1 (acc.getD 1 0) + acc.getD 6 0
        + p.smallSig p.smallS0 (acc.getD 14 0) + acc.getD 15 0) :: acc)
    block.reverse
  rev.reverse

def round (st : List Nat) (kw : Nat × Nat) : List Nat :=
  match st with
  | [a, b, c, d, e, f, g, h] =>
    let t1 := h + p.bigSig p.bigS1 e + p.ch e f g + kw.1 + kw.2
    let t2 := p.bigSig p.bigS0 a + maj a b c
    [p.mask (t1 + t2), a, b, c, p.mask (d + t1), e, f, g]
  | _ => st

def compress (st : List Nat) (block : List Nat) : List Nat :=
  let out := (p.K.zip (p.schedule block)).foldl p.round st
  List.zipWith (fun x y => p.mask (x + y)) st out

def hash (msg : List Nat) : List Nat :=
  let padded := p.pad msg
  let blocks := (chunk p.blockBytes padded.length padded).map
    (fun b => (chunk p.wordBytes 16 b).map fromBE)
  (blocks.foldl p.compress p.H).flatMap (toBE p.wordBytes)

end Params

end SHA2

def K512 : List Nat := [
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0xfc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x6ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x6f067aa72176fba, 0xa637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

def H512 : List Nat := [
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

def sha512Params : SHA2.Params :=
  { w := 64, K := K512, H := H512,
    bigS0 := (28, 34, 39), bigS1 := (14, 18, 41),
    smallS0 := (1, 8, 7), smallS1 := (19, 61, 6) }

/-- SHA-256 constants are the top 32 bits of the SHA-512 ones. -/
def sha256Params : SHA2.Params :=
  { w := 32, K := (K512.take 64).map (· / 2 ^ 32), H := H512.map (· / 2 ^ 32),
    bigS0 := (2, 13, 22), bigS1 := (6, 11, 25),
    smallS0 := (7, 18, 3), smallS1 := (17, 19, 10) }

def sha512 (msg : List Nat) : List Nat := sha512Params.hash msg
def sha256 (msg : List Nat) : List Nat := sha256Params.hash msg

/-- The XRP Ledger's hash: the first half of SHA-512. -/
def sha512Half (msg : List Nat) : List Nat := (sha512 msg).take 32

/-! ## Standard test vectors (FIPS 180-4, message "abc") -/

theorem sha256_abc : fromBE (sha256 [0x61, 0x62, 0x63]) =
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad := by
  decide +kernel

theorem sha512_abc : fromBE (sha512 [0x61, 0x62, 0x63]) =
    0xddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f := by
  decide +kernel

/-- The empty message, and a message long enough to need two blocks. -/
theorem sha256_empty : fromBE (sha256 []) =
    0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 := by
  decide +kernel

theorem sha512_two_blocks : fromBE (sha512 (hex "61626364656667686263646566676869636465666768696a6465666768696a6b65666768696a6b6c666768696a6b6c6d6768696a6b6c6d6e68696a6b6c6d6e6f696a6b6c6d6e6f706a6b6c6d6e6f70716b6c6d6e6f7071726c6d6e6f707172736d6e6f70717273746e6f707172737475")) =
    0x8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909 := by
  decide +kernel

end OneXRP
