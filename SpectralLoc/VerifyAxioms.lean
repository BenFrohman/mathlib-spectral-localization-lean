import SpectralLoc.Semantics

/-!
# Standard-Axiom Audit for SpectralLoc

Prints the exact axiom dependencies of every public theorem across all modules.
Every theorem must depend solely on `propext`, `Classical.choice`, and `Quot.sound`.
-/

-- SpectralLoc.Defs
#print axioms SpectralLoc.rowRadius_nonneg
#print axioms SpectralLoc.colRadius_nonneg
#print axioms SpectralLoc.colRadius_eq_rowRadius_transpose
#print axioms SpectralLoc.rowRadius_transpose
#print axioms SpectralLoc.norm_le_vecInfNorm
#print axioms SpectralLoc.vecInfNorm_nonneg
#print axioms SpectralLoc.exists_eq_vecInfNorm
#print axioms SpectralLoc.vecInfNorm_pos_of_ne_zero
#print axioms SpectralLoc.vecInfNorm_eq_zero_iff
#print axioms SpectralLoc.vecInfNorm_smul
#print axioms SpectralLoc.vecInfNorm_add_le
#print axioms SpectralLoc.rowSum_le_matInfNorm
#print axioms SpectralLoc.matInfNorm_nonneg
#print axioms SpectralLoc.matInfNorm_smul
#print axioms SpectralLoc.matInfNorm_add_le
#print axioms SpectralLoc.matInfNorm_one
#print axioms SpectralLoc.vecInfNorm_mulVec_le
#print axioms SpectralLoc.matInfNorm_mul_le
#print axioms SpectralLoc.mulVec_sub_smul_eq_zero_of_isEigenpair
#print axioms SpectralLoc.det_sub_smul_eq_zero_of_isEigenpair
#print axioms SpectralLoc.exists_isEigenpair_of_det_sub_smul_eq_zero
#print axioms SpectralLoc.eigenpair_row_eq

-- SpectralLoc.Gershgorin
#print axioms SpectralLoc.gershgorin_row
#print axioms SpectralLoc.gershgorin_col
#print axioms SpectralLoc.gershgorin_det_row_and_col
#print axioms SpectralLoc.levy_desplanques_row_ker
#print axioms SpectralLoc.levy_desplanques_row_det
#print axioms SpectralLoc.levy_desplanques_col_ker
#print axioms SpectralLoc.levy_desplanques_col_det
#print axioms SpectralLoc.spectral_radius_le_matInfNorm

-- SpectralLoc.Brauer
#print axioms SpectralLoc.brauer_oval
#print axioms SpectralLoc.brauer_subset_gershgorin
#print axioms SpectralLoc.brauer_nonsingular_ker
#print axioms SpectralLoc.brauer_nonsingular_det
#print axioms SpectralLoc.brauer_strict_sharpness_witness

-- SpectralLoc.Ostrowski
#print axioms SpectralLoc.ostrowski_eigenpair
#print axioms SpectralLoc.ostrowski_det
#print axioms SpectralLoc.ostrowski_nonsingular_ker
#print axioms SpectralLoc.ostrowski_nonsingular_det

-- SpectralLoc.BauerFike
#print axioms SpectralLoc.bauer_fike
#print axioms SpectralLoc.unitary_l2_sq_eq
#print axioms SpectralLoc.normal_residual_enclosure_sq
#print axioms SpectralLoc.normal_residual_enclosure

-- SpectralLoc.Semantics
#print axioms SpectralLoc.intended_correspondence
#print axioms SpectralLoc.formal_claim_holds
#print axioms SpectralLoc.paper_claim_holds
