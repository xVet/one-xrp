# One XRP is one XRP

A Lean 4 proof, checked against a real transaction on the XRP Ledger mainnet.

## What is proved

**In general** (`OneXRP/Drops.lean`, `OneXRP/Codec.lean`)

- One XRP is exactly 1,000,000 drops. An XRP amount is nothing but its drop count, so any two equal amounts are the same XRP.
- The ledger's 8-byte XRP amount encoding and decoding are exact inverses for every amount that can exist (up to the 100 billion XRP supply). No rounding, no collisions.
- One XRP on the wire is `40 00 00 00 00 0F 42 40`, and those bytes mean one XRP and nothing else.

**On mainnet** (`OneXRP/Ledger.lean`)

Transaction `F6A60E705F628325E302D67813938AFD410C5BC94419A03C05B096FD3D8F9601`, ledger 108679202. Starting from the raw transaction and metadata bytes, the Lean kernel checks:

- the bytes hash (SHA-512Half) to that transaction ID
- it is a Payment, it succeeded (`tesSUCCESS`), and the Amount is one XRP
- sender `r3iMKCiKqu522oRGQcAdyvwoRUaTn7s8fi`, receiver `r9K3guHXNoyKgSohphLvSDEhzdnxKezWmy` (base58 with the double SHA-256 checksum)
- the receiver gained exactly one XRP
- the sender lost exactly one XRP plus the 12 drop fee
- nothing else changed: total balances before = total after + fee

The main result is `OneXRP.Mainnet.one_xrp_is_one_xrp_on_mainnet`.

SHA-256, SHA-512 and the binary format parser are written from scratch in plain Lean and checked against the FIPS 180-4 test vectors and two known addresses. No Mathlib, no `sorry`, no `native_decide`: every proof is checked by the kernel and depends only on Lean's standard axioms.

## Check it yourself

Install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
lake build
```

The mainnet file takes about two minutes. To confirm the bytes match the ledger, ask any XRP Ledger node for the transaction in binary and compare `tx_blob` and `meta` with `OneXRP/Ledger.lean`:

```bash
curl -s https://s1.ripple.com:51234/ -H 'Content-Type: application/json' \
  -d '{"method":"tx","params":[{"transaction":"F6A60E705F628325E302D67813938AFD410C5BC94419A03C05B096FD3D8F9601","binary":true}]}'
```

## Scope

- The transaction bytes are tied to the ledger by their hash. The metadata is checked as a node returns it; this proof does not walk the ledger's hash tree up to the ledger header.
- The signature is not verified here. The ledger only includes transactions with valid signatures.

## Files

| File | What it does |
| --- | --- |
| `OneXRP/Drops.lean` | Drops, one XRP, fungibility |
| `OneXRP/Codec.lean` | XRP amount wire format and round-trip proofs |
| `OneXRP/SHA2.lean` | SHA-256, SHA-512, SHA-512Half |
| `OneXRP/Base58.lean` | Classic `r...` addresses |
| `OneXRP/STObject.lean` | Binary format parser |
| `OneXRP/Ledger.lean` | The mainnet transaction and the main theorem |
