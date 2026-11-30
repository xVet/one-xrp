/-!
# Drops

On the XRP Ledger every XRP amount is a whole number of drops.
One XRP is 1,000,000 drops. There is no smaller unit and no rounding.
-/

namespace OneXRP

/-- An XRP amount, counted in drops. -/
structure Drops where
  val : Nat
deriving DecidableEq, Repr

instance : Add Drops := ⟨fun a b => ⟨a.val + b.val⟩⟩

/-- Drops in one XRP. -/
def dropsPerXRP : Nat := 1000000

/-- `n` whole XRP. -/
def xrp (n : Nat) : Drops := ⟨n * dropsPerXRP⟩

def oneXRP : Drops := xrp 1

/-- All XRP that will ever exist: 100 billion XRP. -/
def maxDrops : Nat := 100000000000 * dropsPerXRP

/-- One XRP is one XRP. -/
theorem one_xrp_is_one_xrp : oneXRP = oneXRP := rfl

/-- One XRP is exactly 1,000,000 drops. -/
theorem one_xrp_eq_million_drops : oneXRP = ⟨1000000⟩ := rfl

/-- An XRP amount is nothing more than its drop count: equal counts are equal XRP.
There is no "which XRP" - every drop is interchangeable with every other drop. -/
theorem fungible (a b : Drops) (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Different whole-XRP counts never collide. -/
theorem xrp_injective {a b : Nat} (h : xrp a = xrp b) : a = b := by
  simp [xrp, dropsPerXRP] at h
  omega

/-- Adding XRP is exact. -/
theorem xrp_add (a b : Nat) : xrp a + xrp b = xrp (a + b) := by
  show (⟨a * dropsPerXRP + b * dropsPerXRP⟩ : Drops) = ⟨(a + b) * dropsPerXRP⟩
  rw [Nat.add_mul]

/-- A million XRP is a million times one XRP, not one drop more or less. -/
theorem million_ones : xrp 1000000 = ⟨1000000 * oneXRP.val⟩ := rfl

/-- The whole supply is 10^17 drops. -/
theorem max_drops_value : maxDrops = 10 ^ 17 := by decide

end OneXRP
