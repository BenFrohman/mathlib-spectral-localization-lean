# mathlib-spectral-localization-lean

[![Lean CI](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/truth-gate.yml)
[![Python CI](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/python-ci.yml/badge.svg)](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/python-ci.yml)
[![Citation Check](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/mathlib-spectral-localization-lean/actions/workflows/citation-check.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25694035.svg)](https://doi.org/10.5281/zenodo.25694035)

**Machine-Checked Spectral Localization and Perturbation Theory in Lean 4: Gershgorin, Brauer, Ostrowski, Bauer–Fike, and Normal Residual Enclosures**

A Mathlib-grade Lean 4 (`leanprover/lean4:v4.26.0`, Mathlib `v4.26.0`) formalization of five foundational classical theorems in matrix spectral localization and perturbation theory over arbitrary finite-dimensional complex matrices `Matrix n n ℂ`, paired with a 27-conjunct semantics lock (`SpectralLoc/Semantics.lean`), `lean4checker` kernel replay, and a zero-dependency Python numerical verification suite.

## Proved Mathematical Scope

| Module | Theorems Proved |
|---|---|
| `SpectralLoc/Defs.lean` | Deleted row/column radii (`rowRadius`, `colRadius`), induced `ℓ^∞` vector and matrix norms (`vecInfNorm`, `matInfNorm`), submultiplicativity (`vecInfNorm_mulVec_le`, `matInfNorm_mul_le`), unit normalization (`matInfNorm_one`), and eigenpair–determinant equivalence |
| `SpectralLoc/Gershgorin.lean` | Gershgorin row and column disc theorems (1931), combined determinant form, Levy–Desplanques strict diagonal dominance nonsingularity (row and column, kernel and determinant forms), and `ℓ^∞` spectral radius bound |
| `SpectralLoc/Brauer.lean` | Brauer's Ovals of Cassini (1947) for `Fintype.card n ≥ 2`, inclusion inside the Gershgorin union, constructive `2 × 2` strict sharpness witness `[[0, 1], [2, 10]]` at `z = 1`, and Brauer nonsingularity criterion |
| `SpectralLoc/Ostrowski.lean` | Ostrowski's `α`-interpolated row–column localization theorem (1951) for all `α ∈ [0, 1]` via Hölder's inequality (eigenpair and determinant forms), and Ostrowski nonsingularity criterion |
| `SpectralLoc/BauerFike.lean` | Bauer–Fike `ℓ^∞` eigenvalue perturbation theorem (1960), unitary `ℓ^2` isometry, and Krylov–Bogoliubov / Weinstein normal residual enclosure (squared and square-root ratio forms) |
| `SpectralLoc/Semantics.lean` | 27-conjunct semantics lock (`formal_claim ↔ paper_claim`) with explicit componentwise proof |
| `SpectralLoc/VerifyAxioms.lean` | Standard-axiom audit across all 46 public theorems (`propext`, `Classical.choice`, `Quot.sound` only) |

## Repository Layout

```text
.
├── SpectralLoc.lean
├── SpectralLoc/
│   ├── Defs.lean
│   ├── Gershgorin.lean
│   ├── Brauer.lean
│   ├── Ostrowski.lean
│   ├── BauerFike.lean
│   ├── Semantics.lean
│   └── VerifyAxioms.lean
├── python/
│   ├── spectral_loc.py
│   └── test_spectral_loc.py
├── paper/
│   ├── main.tex
│   ├── main.pdf
│   └── references.bib
├── scripts/
│   ├── verify-lock.sh
│   ├── verify_truth_gate.py
│   └── citation_check.py
├── examples/
│   └── run_benchmark.sh
├── skill/
│   └── SKILL.md
├── TRUTH_GATE.md
├── truth-gate.lock.json
├── CITATION.cff
├── AUTHORS.md
├── SECURITY.md
├── LICENSE
└── NOTICE
```

## Quick Start

```bash
# 1. Fetch Mathlib v4.26.0 cache and build all Lean 4 modules
lake exe cache get
lake build

# 2. Verify Truth Gate lock, zero-hit wording gate, and standard axioms
./scripts/verify-lock.sh

# 3. Replay all 8 modules with lean4checker
lake build lean4checker
for mod in SpectralLoc SpectralLoc.Defs SpectralLoc.Gershgorin SpectralLoc.Brauer SpectralLoc.Ostrowski SpectralLoc.BauerFike SpectralLoc.Semantics SpectralLoc.VerifyAxioms; do
  lake env .lake/packages/lean4checker/.lake/build/bin/lean4checker "$mod"
done

# 4. Run Python numerical verification suite (stdlib only + pytest)
python3 python/spectral_loc.py --json
PYTHONPATH=python pytest -v python/test_spectral_loc.py
```

## Citation

Please cite this work using `CITATION.cff` or the BibTeX entry below.

- **Zenodo DOI:** [10.5281/zenodo.25694035](https://doi.org/10.5281/zenodo.25694035) (version 1.0.0, December 27, 2026; record [https://zenodo.org/records/25694035](https://zenodo.org/records/25694035)). Concept DOI: [10.5281/zenodo.25694034](https://doi.org/10.5281/zenodo.25694034).

```bibtex
@software{frohman2026spectralloc,
  author  = {Frohman, Benjamin Stanley},
  title   = {Machine-Checked Spectral Localization and Perturbation Theory in Lean 4: Gershgorin, Brauer, Ostrowski, Bauer--Fike, and Normal Residual Enclosures},
  version = {1.0.0},
  year    = {2026},
  url     = {https://github.com/BenFrohman/mathlib-spectral-localization-lean},
  license = {Apache-2.0},
  doi          = {10.5281/zenodo.25694035},
  note         = {ORCID: 0009-0006-7068-3718; Concept DOI: 10.5281/zenodo.25694034}
}
```

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
