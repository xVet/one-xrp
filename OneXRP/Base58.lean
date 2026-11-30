import OneXRP.SHA2

/-!
# Classic addresses

An XRP Ledger address (`r...`) is base58 over the XRP Ledger alphabet of
`0x00 ++ accountID ++ checksum`, where the checksum is the first 4 bytes of
SHA-256(SHA-256(0x00 ++ accountID)).
-/

namespace OneXRP

def alphabet : List Char := "rpshnaf39wBUDNEGHJKLM4PQRST7VWXYZ2bcdeCg65jkm8oFqi1tuvAxyz".toList

/-- Base-58 digits of `n`, least significant first. -/
def digits58 : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else n % 58 :: digits58 fuel (n / 58)

def base58 (bytes : List Nat) : String :=
  let zeros := (bytes.takeWhile (· == 0)).length
  let ds := (digits58 (2 * bytes.length) (fromBE bytes)).reverse
  String.ofList (List.replicate zeros 'r' ++ ds.map (alphabet.getD · '?'))

/-- The `r...` address of a 20-byte account ID. -/
def classicAddress (accountID : List Nat) : String :=
  let payload := 0 :: accountID
  base58 (payload ++ (sha256 (sha256 payload)).take 4)

/-- The account of all zeros is the well-known black hole address `rrrrrrrrrrrrrrrrrrrrrhoLvTp`. -/
theorem account_zero : classicAddress (List.replicate 20 0) = "rrrrrrrrrrrrrrrrrrrrrhoLvTp" := by
  decide +kernel

/-- The account of the genesis key, the first account on the ledger. -/
theorem genesis_account :
    classicAddress (hex "B5F762798A53D543A014CAF8B297CFF8F2F937E8") = "rHb9CJAWyB4rj91VRWn96DkukG4bwdtyTh" := by
  decide +kernel

end OneXRP
