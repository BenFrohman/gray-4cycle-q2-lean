# Truth Gate

This file is the first instruction for anyone checking the claims of this repository.

## The vacuity trap

A paper states its theorem in English. Lean can compare that statement with the formal development only after the English is transcribed into a Lean proposition, `paper_claim`.

If `paper_claim` is defined to be `formal_claim`, or unfolds to it, then `intended_correspondence : formal_claim ↔ paper_claim` is `Iff.rfl`. That theorem proves nothing. It is rejected.

## The rule

- `formal_claim` is the conjunction of the five theorems proved in `Gray4Cycle/`.
- `paper_claim` is an independent transcription of Theorem 2.1 (Main Theorem) in `paper/main.tex`, Section 2. Its doc comment carries the verbatim English quote, the path `paper/main.tex`, the SHA-256 of that file, and the section.
- `paper_claim` is written from the quote. It does not refer to `formal_claim`.
- `theorem intended_correspondence : formal_claim ↔ paper_claim` is proved by translating the five clauses. It is not `Iff.rfl` and not `rfl`.
- The public theorem `main_theorem_locked` is `intended_correspondence.mp formal_claim_proved`.
- Only the axioms `propext`, `Classical.choice` and `Quot.sound` are accepted. `sorry`, `admit` and `native_decide` are rejected.

## How to check

```bash
lake build
lake env lean VerifyAxioms.lean
bash scripts/verify-lock.sh
```

`truth-gate.lock.json` records the paper hash, the hashes of the two claims, the toolchain, and the lock status `locked`.

The kernel certifies that the proofs inhabit the locked propositions. Whether the transcription matches the English is checked by reading the quotation in the doc comment of `paper_claim` against `paper/main.tex`.
