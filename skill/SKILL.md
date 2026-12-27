---
name: mathlib-spectral-localization-lean
description: Build, audit, and numerically verify the Lean 4 + Mathlib v4.26.0 spectral localization and perturbation theory library (Gershgorin, Brauer, Ostrowski, Bauer-Fike, and normal residual enclosures).
---

# Mathlib Spectral Localization & Perturbation Theory

## Quick Verification
1. Fetch Mathlib cache and build all Lean 4 modules:
   ```bash
   lake exe cache get && lake build
   ```
2. Run the full Truth Gate lock and standard-axiom audit:
   ```bash
   ./scripts/verify-lock.sh
   ```
3. Replay every compiled module independently with `lean4checker`:
   ```bash
   lake build lean4checker
   for mod in SpectralLoc SpectralLoc.Defs SpectralLoc.Gershgorin SpectralLoc.Brauer SpectralLoc.Ostrowski SpectralLoc.BauerFike SpectralLoc.Semantics SpectralLoc.VerifyAxioms; do
     lake env .lake/packages/lean4checker/.lake/build/bin/lean4checker "$mod"
   done
   ```
4. Run the zero-dependency Python verification suite:
   ```bash
   python3 python/spectral_loc.py --json
   PYTHONPATH=python pytest -v python/test_spectral_loc.py
   ```
