import OneXRP.Base58

/-!
# The XRP Ledger binary format

Transactions and their metadata are serialized as a list of fields. Each field
starts with a header holding its type code and field code, then its value.
Objects end with byte `0xE1`, arrays with `0xF1`.
-/

namespace OneXRP

/-- A parsed value: raw bytes, a nested object, or an array. -/
inductive SValue where
  | raw (bytes : List Nat)
  | obj (fields : List (Nat × Nat × SValue))
  | arr (items : List (Nat × Nat × SValue))
deriving Inhabited

abbrev SFields := List (Nat × Nat × SValue)

/-- Field header: type code and field code, each 1 to 2 bytes. -/
def header : List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | b :: rest =>
    match b / 16, b % 16, rest with
    | 0, 0, t :: f :: r => some (t, f, r)
    | 0, f, t :: r => some (t, f, r)
    | t, 0, f :: r => some (t, f, r)
    | t, f, r => some (t, f, r)

/-- Variable-length prefix. -/
def vlLength : List Nat → Option (Nat × List Nat)
  | b1 :: r =>
    if b1 ≤ 192 then some (b1, r)
    else if b1 ≤ 240 then
      match r with
      | b2 :: r => some (193 + (b1 - 193) * 256 + b2, r)
      | [] => none
    else if b1 ≤ 254 then
      match r with
      | b2 :: b3 :: r => some (12481 + (b1 - 241) * 65536 + b2 * 256 + b3, r)
      | _ => none
    else none
  | [] => none

/-- Length of a value of type `t`, and where it starts. -/
def valueLen (t : Nat) (bs : List Nat) : Option (Nat × List Nat) :=
  match t with
  | 1 => some (2, bs)    -- UInt16
  | 2 => some (4, bs)    -- UInt32
  | 3 => some (8, bs)    -- UInt64
  | 4 => some (16, bs)   -- Hash128
  | 5 => some (32, bs)   -- Hash256
  | 6 =>                 -- Amount: 8 bytes XRP, 33 bytes MPT, 48 bytes issued token
    match bs with
    | b :: _ => some (if b ≥ 128 then 48 else if b &&& 0x20 != 0 then 33 else 8, bs)
    | [] => none
  | 7 => vlLength bs     -- Blob
  | 8 => vlLength bs     -- AccountID
  | 16 => some (1, bs)   -- UInt8
  | 17 => some (20, bs)  -- Hash160
  | 19 => vlLength bs    -- Vector256
  | _ => none

/-- Parse fields until `stop` (or the end of input when `stop = none`). -/
def parseSeq : Nat → List Nat → Option Nat → Option (SFields × List Nat)
  | 0, _, _ => none
  | fuel + 1, bs, stop =>
    match bs with
    | [] => if stop.isNone then some ([], []) else none
    | b :: rest =>
      if some b = stop then some ([], rest) else
      match header bs with
      | none => none
      | some (t, f, r) =>
        if t = 14 ∨ t = 15 then
          match parseSeq fuel r (some (if t = 14 then 0xE1 else 0xF1)) with
          | none => none
          | some (inner, r') =>
            match parseSeq fuel r' stop with
            | none => none
            | some (more, r'') =>
              some ((t, f, if t = 14 then .obj inner else .arr inner) :: more, r'')
        else
          match valueLen t r with
          | none => none
          | some (n, r') =>
            if r'.length < n then none else
            match parseSeq fuel (r'.drop n) stop with
            | none => none
            | some (more, r'') => some ((t, f, .raw (r'.take n)) :: more, r'')

/-- Parse a whole serialized object. Fails if any byte is left over. -/
def parse (bs : List Nat) : Option SFields :=
  match parseSeq (bs.length + 1) bs none with
  | some (fs, []) => some fs
  | _ => none

/-- Look up a field by type code and field code. -/
def field (fs : SFields) (t f : Nat) : Option SValue :=
  (fs.find? (fun x => x.1 == t && x.2.1 == f)).map (·.2.2)

def SValue.raw? : SValue → Option (List Nat)
  | .raw b => some b
  | _ => none

def SValue.obj? : SValue → Option SFields
  | .obj fs => some fs
  | _ => none

def SValue.arr? : SValue → Option SFields
  | .arr fs => some fs
  | _ => none

def uintField (fs : SFields) (t f : Nat) : Option Nat :=
  (field fs t f >>= SValue.raw?).map fromBE

/-- An XRP amount field, decoded with the wire rules from `Codec`. -/
def xrpField (fs : SFields) (f : Nat) : Option Drops :=
  uintField fs 6 f >>= decodeXRP

def accountBytes (fs : SFields) (f : Nat) : Option (List Nat) :=
  field fs 8 f >>= SValue.raw?

def accountField (fs : SFields) (f : Nat) : Option String :=
  (field fs 8 f >>= SValue.raw?).map classicAddress

end OneXRP
