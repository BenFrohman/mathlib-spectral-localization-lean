# Truth Gate

This repository enforces a machine-checked semantics lock (`SpectralLoc/Semantics.lean` and `truth-gate.lock.json`).

## Rules
1. `paper_claim` is an independent, literal Lean 4 transcription of the 24-conjunct verbatim claim in Section 2 of `paper/main.tex` (SHA-256: `7ccd233e736cd8b191b1387507f9592b132e62d6270ab39c0a5a35ecb746c96c`), expressed directly in Mathlib primitives without referencing or aliasing `formal_claim`.
2. `theorem intended_correspondence : formal_claim ↔ paper_claim` is proved by explicit componentwise structural reasoning (never `Iff.rfl` or `rfl`).
3. Every Lean module compiles with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, depending only on `propext`, `Classical.choice`, and `Quot.sound`, independently replayed with `lean4checker`.
4. `scripts/verify-lock.sh` verifies the lock hashes, paper SHA-256, zero-hit wording gate, full `lake build`, and `SpectralLoc/VerifyAxioms.lean` axiom log.
