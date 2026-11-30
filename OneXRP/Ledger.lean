import OneXRP.STObject

/-!
# One XRP on the XRP Ledger mainnet

A real transaction, as raw bytes from a validated mainnet ledger:

* Transaction ID `F6A60E705F628325E302D67813938AFD410C5BC94419A03C05B096FD3D8F9601`
* Ledger 108679202, 30 November 2026
* A Payment of 1 XRP from `r3iMKCiKqu522oRGQcAdyvwoRUaTn7s8fi`
  to `r9K3guHXNoyKgSohphLvSDEhzdnxKezWmy`

Everything below is checked by the Lean kernel straight from these bytes:
the transaction ID, the parse, the amount, the addresses, and every balance
the payment touched. Nothing is taken on trust from an explorer.
-/

namespace OneXRP.Mainnet

/-- `tx_blob`: the signed transaction exactly as it sits in the ledger. -/
def txBlob : List Nat := hex "12000022000000002405FAD517201B067A50356140000000000F424068400000000000000C7321EDA5111FA5991112BB78C5AFA4F0EF78316D1592F46D6339D4F452743B69E9C5C9744032AE8FF1EE09D71C171E5564CD5135D84F9937708AC00CF32C3B5CD5A97D6DDE0CB6AEC21B9D327893A2997FD807D37C0F359499D73752962F56350E9F5635068114561E39FA605779B829BB5974E82B40AF173D6AF383145B2EE9421E1B00C5907AC7D68AC14B12DAC7CEDA"

/-- `meta`: what the transaction did to the ledger. -/
def metaBlob : List Nat := hex "201C0000001CF8E311006156A8319075ABB7068C801DB71F5BEEA53EB2864EB28570944F34F0C4D59F99C887E824067A50226240000000000F424081145B2EE9421E1B00C5907AC7D68AC14B12DAC7CEDAE1E1E511006125067A501D5594E2080E2431E42A6743C6202D3BBB1FBD4905B8959241DF965C2347923E5A0856CA2CD76DDBF64D4A8C4FD3F8586B0057EF77BE7EB8320240DC04C49AE4700138E62405FAD5176240000000269F7C3CE1E722008000002405FAD5182D0000004E6240000000269039F08114561E39FA605779B829BB5974E82B40AF173D6AF3E1E1F1031000"

/-! ## The transaction is the one on the ledger -/

/-- A transaction ID is SHA-512Half of `"TXN\0"` followed by the signed bytes. -/
def txID : Nat := fromBE (sha512Half ([0x54, 0x58, 0x4E, 0x00] ++ txBlob))

theorem tx_id : txID = 0xF6A60E705F628325E302D67813938AFD410C5BC94419A03C05B096FD3D8F9601 := by
  decide +kernel

/-! ## What the transaction says -/

def tx : SFields := (parse txBlob).getD []
def txMeta : SFields := (parse metaBlob).getD []

theorem tx_parses : (parse txBlob).isSome = true := by decide +kernel
theorem meta_parses : (parse metaBlob).isSome = true := by decide +kernel

/-- TransactionType 0 is Payment. -/
theorem is_payment : uintField tx 1 2 = some 0 := by decide +kernel

/-- The Amount field is one XRP. -/
theorem amount_is_one_xrp : xrpField tx 1 = some oneXRP := by decide +kernel

/-- The fee is 12 drops. -/
theorem fee_is_12_drops : xrpField tx 8 = some ⟨12⟩ := by decide +kernel

theorem sender : accountField tx 1 = some "r3iMKCiKqu522oRGQcAdyvwoRUaTn7s8fi" := by decide +kernel
theorem receiver : accountField tx 3 = some "r9K3guHXNoyKgSohphLvSDEhzdnxKezWmy" := by decide +kernel

/-- TransactionResult 0 is `tesSUCCESS`. -/
theorem succeeded : uintField txMeta 16 3 = some 0 := by decide +kernel

/-! ## What the transaction did

Every ledger entry the payment touched is in `AffectedNodes`. For each
AccountRoot we read the XRP balance before and after.
-/

def affected : SFields := ((field txMeta 15 8) >>= SValue.arr?).getD []

/-- `(account, balance before, balance after)` for one affected node. -/
def balanceChange : Nat × Nat × SValue → Option (List Nat × Nat × Nat)
  | (14, kind, .obj node) =>
    if uintField node 1 1 != some 0x61 then none else   -- AccountRoot only
    let sub (f : Nat) := ((field node 14 f) >>= SValue.obj?).getD []
    let bal (fs : SFields) := (xrpField fs 2).map (·.val)
    match kind with
    | 3 => -- CreatedNode: did not exist before
      match accountBytes (sub 8) 1, bal (sub 8) with
      | some a, some after => some (a, 0, after)
      | _, _ => none
    | 5 => -- ModifiedNode: PreviousFields holds the old balance if it changed
      match accountBytes (sub 7) 1, bal (sub 7) with
      | some a, some after => some (a, (bal (sub 6)).getD after, after)
      | _, _ => none
    | 4 => -- DeletedNode: gone afterwards
      match accountBytes (sub 7) 1, bal (sub 7) with
      | some a, some before => some (a, (bal (sub 6)).getD before, 0)
      | _, _ => none
    | _ => none
  | _ => none

def changes : List (List Nat × Nat × Nat) := affected.filterMap balanceChange

/-- The payment touched exactly two entries, both accounts. -/
theorem two_nodes : affected.length = 2 ∧ changes.length = 2 := by decide +kernel

theorem balance_changes :
    changes.map (fun (a, b, c) => (classicAddress a, b, c)) =
      [("r9K3guHXNoyKgSohphLvSDEhzdnxKezWmy", 0, 1000000),
       ("r3iMKCiKqu522oRGQcAdyvwoRUaTn7s8fi", 647986236, 646986224)] := by
  decide +kernel

/-- How much an account's balance went up, and how much it went down. -/
def gained (acct : Option (List Nat)) : Nat :=
  ((changes.filter (some ·.1 == acct)).map (fun (_, b, c) => c - b)).sum
def lost (acct : Option (List Nat)) : Nat :=
  ((changes.filter (some ·.1 == acct)).map (fun (_, b, c) => b - c)).sum

def sent : Nat := ((xrpField tx 1).map (·.val)).getD 0
def fee : Nat := ((xrpField tx 8).map (·.val)).getD 0

/-- The receiver got exactly what was sent. -/
theorem receiver_got_amount : gained (accountBytes tx 3) = sent := by decide +kernel

/-- The sender paid exactly what was sent, plus the fee. -/
theorem sender_paid_amount_plus_fee : lost (accountBytes tx 1) = sent + fee := by decide +kernel

/-- No XRP appeared and none went missing: the only XRP that left the books is the fee,
which the ledger destroys. -/
theorem conserved :
    (changes.map (·.2.1)).sum = (changes.map (·.2.2)).sum + fee := by decide +kernel

/-! ## One XRP is one XRP -/

/-- The bytes say one XRP was sent, one XRP arrived, and one XRP (plus the fee)
left the sender, in the transaction whose ID is `F6A60E70...3D8F9601`. -/
theorem one_xrp_is_one_xrp_on_mainnet :
    txID = 0xF6A60E705F628325E302D67813938AFD410C5BC94419A03C05B096FD3D8F9601 ∧
    uintField txMeta 16 3 = some 0 ∧
    xrpField tx 1 = some oneXRP ∧
    gained (accountBytes tx 3) = oneXRP.val ∧
    lost (accountBytes tx 1) = oneXRP.val + fee ∧
    (changes.map (·.2.1)).sum = (changes.map (·.2.2)).sum + fee :=
  ⟨tx_id, succeeded, amount_is_one_xrp,
   receiver_got_amount.trans (by decide +kernel),
   sender_paid_amount_plus_fee.trans (by decide +kernel),
   conserved⟩

end OneXRP.Mainnet
