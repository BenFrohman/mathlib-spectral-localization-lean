import SpectralLoc.Defs

/-!
# Gershgorin Circle Theorem (1931) and Levy–Desplanques Nonsingularity

Formalizes Gershgorin's row and column disc theorems, their combined determinant form,
the Levy–Desplanques strict diagonal dominance nonsingularity criterion, and the
`ℓ^∞` spectral radius bound.
-/

namespace SpectralLoc

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Gershgorin Row Disc Theorem (1931):** Every eigenvalue `μ` of `A` lies in at least
one closed Gershgorin row disc `{z : ℂ | ‖z - A i i‖ ≤ rowRadius A i}`. -/
theorem gershgorin_row {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (h : IsEigenpair A μ v) :
    ∃ i : n, ‖μ - A i i‖ ≤ rowRadius A i := by
  have hne : Nonempty n := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact h.1 (funext fun i => IsEmpty.elim ‹IsEmpty n› i)
  obtain ⟨i, hi⟩ := exists_eq_vecInfNorm v
  have hvi_pos : 0 < ‖v i‖ := by
    rw [hi]
    exact vecInfNorm_pos_of_ne_zero h.1
  have hbound : ‖μ - A i i‖ * ‖v i‖ ≤ rowRadius A i * ‖v i‖ := by
    calc ‖μ - A i i‖ * ‖v i‖
        = ‖(μ - A i i) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [eigenpair_row_eq h i]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ :=
          Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : ‖v j‖ ≤ ‖v i‖ := by rw [hi]; exact norm_le_vecInfNorm v j
          exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)
      _ = rowRadius A i * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  exact ⟨i, le_of_mul_le_mul_right hbound hvi_pos⟩

/-- **Gershgorin Column Disc Theorem (1931):** Any eigenpair of `Aᵀ` places `μ` inside
at least one closed Gershgorin column disc of `A`. -/
theorem gershgorin_col {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (h : IsEigenpair Aᵀ μ v) :
    ∃ i : n, ‖μ - A i i‖ ≤ colRadius A i := by
  obtain ⟨i, hi⟩ := gershgorin_row h
  exact ⟨i, by simpa [colRadius_eq_rowRadius_transpose] using hi⟩

/-- **Combined Gershgorin Theorem via Determinant:** If `det (A - μ • 1) = 0`, then `μ`
lies in both the union of row discs and the union of column discs of `A`. -/
theorem gershgorin_det_row_and_col {A : Matrix n n ℂ} {μ : ℂ}
    (hdet : (A - μ • (1 : Matrix n n ℂ)).det = 0) :
    (∃ i : n, ‖μ - A i i‖ ≤ rowRadius A i) ∧ (∃ j : n, ‖μ - A j j‖ ≤ colRadius A j) := by
  have hrow : ∃ i : n, ‖μ - A i i‖ ≤ rowRadius A i := by
    obtain ⟨v, hv⟩ := exists_isEigenpair_of_det_sub_smul_eq_zero hdet
    exact gershgorin_row hv
  have hdetT : (Aᵀ - μ • (1 : Matrix n n ℂ)).det = 0 := by
    have hT : Aᵀ - μ • (1 : Matrix n n ℂ) = (A - μ • (1 : Matrix n n ℂ))ᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hT, Matrix.det_transpose, hdet]
  have hcol : ∃ j : n, ‖μ - A j j‖ ≤ colRadius A j := by
    obtain ⟨w, hw⟩ := exists_isEigenpair_of_det_sub_smul_eq_zero hdetT
    exact gershgorin_col hw
  exact ⟨hrow, hcol⟩

/-- **Levy–Desplanques Theorem (Row Strict Diagonal Dominance, Kernel Form):**
If `rowRadius A i < ‖A i i‖` for every `i`, then `A` has trivial kernel. -/
theorem levy_desplanques_row_ker {A : Matrix n n ℂ} (hdom : ∀ i : n, rowRadius A i < ‖A i i‖) :
    ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0 := by
  intro v hv0 hmul
  have heig : IsEigenpair A 0 v := ⟨hv0, by simpa using hmul⟩
  obtain ⟨i, hi⟩ := gershgorin_row heig
  simp only [zero_sub, norm_neg] at hi
  exact not_lt_of_ge hi (hdom i)

/-- **Levy–Desplanques Theorem (Row Strict Diagonal Dominance, Determinant Form):**
If `rowRadius A i < ‖A i i‖` for every `i`, then `A.det` is a unit (so `A` is invertible). -/
theorem levy_desplanques_row_det {A : Matrix n n ℂ} (hdom : ∀ i : n, rowRadius A i < ‖A i i‖) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact levy_desplanques_row_ker hdom v hv0 hmul

/-- **Levy–Desplanques Theorem (Column Strict Diagonal Dominance, Kernel Form):**
If `colRadius A i < ‖A i i‖` for every `i`, then `A` has trivial kernel. -/
theorem levy_desplanques_col_ker {A : Matrix n n ℂ} (hdom : ∀ i : n, colRadius A i < ‖A i i‖) :
    ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0 := by
  intro v hv0 hmul
  have hdet : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hmul⟩
  have hdetT : Aᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  have hdomT : ∀ i : n, rowRadius Aᵀ i < ‖Aᵀ i i‖ := by
    intro i; simpa [rowRadius_transpose] using hdom i
  exact (isUnit_iff_ne_zero.mp (levy_desplanques_row_det hdomT)) hdetT

/-- **Levy–Desplanques Theorem (Column Strict Diagonal Dominance, Determinant Form):**
If `colRadius A i < ‖A i i‖` for every `i`, then `A.det` is a unit. -/
theorem levy_desplanques_col_det {A : Matrix n n ℂ} (hdom : ∀ i : n, colRadius A i < ‖A i i‖) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact levy_desplanques_col_ker hdom v hv0 hmul

omit [DecidableEq n] in
/-- **Spectral Radius Bound:** Every eigenvalue satisfies `‖μ‖ ≤ matInfNorm A`. -/
theorem spectral_radius_le_matInfNorm [Nonempty n] {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ}
    (h : IsEigenpair A μ v) : ‖μ‖ ≤ matInfNorm A := by
  have hpos : 0 < vecInfNorm v := vecInfNorm_pos_of_ne_zero h.1
  have hmul : ‖μ‖ * vecInfNorm v ≤ matInfNorm A * vecInfNorm v := by
    calc ‖μ‖ * vecInfNorm v
        = vecInfNorm (μ • v) := (vecInfNorm_smul μ v).symm
      _ = vecInfNorm (A.mulVec v) := by rw [h.2]
      _ ≤ matInfNorm A * vecInfNorm v := vecInfNorm_mulVec_le A v
  exact le_of_mul_le_mul_right hmul hpos

end SpectralLoc
