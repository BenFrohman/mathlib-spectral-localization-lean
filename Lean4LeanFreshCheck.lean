/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

-- Independent kernel (lean4lean) stage: imports the library root and the axiom audit so one
-- --fresh replay covers every project module, including the root module SpectralLoc, whose name
-- is a prefix of its submodules and which no other module imports.
import SpectralLoc
import SpectralLoc.VerifyAxioms

/-!
# Fresh-replay check module for the independent kernel (lean4lean) stage

This module declares nothing. It only imports the project modules so that one lean4lean --fresh replay covers every project module.
-/
