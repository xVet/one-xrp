import OneXRP.Drops

/-!
# The XRP amount wire format

In the XRP Ledger binary format an XRP amount is 8 bytes, big-endian:

* bit 63 = 0  - native XRP, not an issued token
* bit 62 = 1  - positive
* bit 61 = 0  - not an MPT amount
* bits 0-60   - the drop count

So `encode d = 2^62 + d`. We prove encode and decode are exact inverses for every
amount that can exist, and that one XRP is the 8 bytes `40 00 00 00 00 0F 42 40`.
-/

namespace OneXRP

/-- `n` bytes, big-endian. -/
def toBE : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => toBE n (x / 256) ++ [x % 256]

/-- Read big-endian bytes back into a number. -/
def fromBE (l : List Nat) : Nat := l.foldl (fun acc b => acc * 256 + b) 0

theorem fromBE_append (l : List Nat) (b : Nat) : fromBE (l ++ [b]) = fromBE l * 256 + b := by
  simp [fromBE, List.foldl_append]

theorem toBE_length (n x : Nat) : (toBE n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [toBE, ih]

/-- Big-endian round trip, for every number that fits. -/
theorem fromBE_toBE (n x : Nat) (h : x < 256 ^ n) : fromBE (toBE n x) = x := by
  induction n generalizing x with
  | zero => simp [Nat.pow_zero] at h; subst h; rfl
  | succ n ih =>
    have hx : x / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.pow_succ] at h
    simp only [toBE, fromBE_append, ih _ hx]
    omega

/-- Encode a drop count as the 64-bit XRP amount field. -/
def encodeXRP (d : Drops) : Nat := 2 ^ 62 + d.val

/-- Decode a 64-bit amount field. Fails unless the top three bits are `010`. -/
def decodeXRP (v : Nat) : Option Drops :=
  if v / 2 ^ 61 = 2 then some ⟨v % 2 ^ 61⟩ else none

/-- Every real XRP amount fits in 61 bits. -/
theorem maxDrops_lt : maxDrops < 2 ^ 61 := by decide

/-- Decoding undoes encoding, for every amount up to 2^61 drops. -/
theorem decode_encode (d : Drops) (h : d.val < 2 ^ 61) : decodeXRP (encodeXRP d) = some d := by
  have h62 : (2 : Nat) ^ 62 = 2 ^ 61 * 2 := by decide
  have hdiv : (2 ^ 62 + d.val) / 2 ^ 61 = 2 := by
    rw [h62, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt h]
  have hmod : (2 ^ 62 + d.val) % 2 ^ 61 = d.val := by
    rw [h62, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  simp [decodeXRP, encodeXRP, hdiv, hmod]

/-- Every amount that can exist on the ledger round-trips. -/
theorem decode_encode_valid (d : Drops) (h : d.val ≤ maxDrops) :
    decodeXRP (encodeXRP d) = some d :=
  decode_encode d (Nat.lt_of_le_of_lt h maxDrops_lt)

/-- Two amounts with the same encoding are the same amount. -/
theorem encode_injective {a b : Drops} (h : encodeXRP a = encodeXRP b) : a = b := by
  simp [encodeXRP] at h
  exact fungible a b h

/-- The encoded field always fits in 8 bytes. -/
theorem encode_fits (d : Drops) (h : d.val < 2 ^ 61) : encodeXRP d < 256 ^ 8 := by
  simp [encodeXRP]; omega

/-- One XRP on the wire. -/
theorem one_xrp_wire : encodeXRP oneXRP = 0x40000000000F4240 := rfl

theorem one_xrp_bytes : toBE 8 (encodeXRP oneXRP) = [0x40, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x42, 0x40] := by
  decide

/-- Those 8 bytes mean one XRP and nothing else. -/
theorem one_xrp_bytes_decode :
    decodeXRP (fromBE [0x40, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x42, 0x40]) = some oneXRP := by
  decide

end OneXRP
