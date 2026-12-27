import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectral Localization: Core Definitions and Induced Operator Norms

Defines deleted row and column radii, the induced `ℓ^∞` vector and matrix operator norms,
and the eigenpair predicate over finite-dimensional complex matrices `Matrix n n ℂ`.
-/

namespace SpectralLoc

open Matrix Finset

section Radii

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Deleted row sum (Gershgorin row radius) of row `i` of `A`. -/
noncomputable def rowRadius (A : Matrix n n ℂ) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- Deleted column sum (Gershgorin column radius) of column `i` of `A`. -/
noncomputable def colRadius (A : Matrix n n ℂ) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A j i‖

theorem rowRadius_nonneg (A : Matrix n n ℂ) (i : n) : 0 ≤ rowRadius A i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem colRadius_nonneg (A : Matrix n n ℂ) (i : n) : 0 ≤ colRadius A i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem colRadius_eq_rowRadius_transpose (A : Matrix n n ℂ) (i : n) :
    colRadius A i = rowRadius Aᵀ i := rfl

theorem rowRadius_transpose (A : Matrix n n ℂ) (i : n) :
    rowRadius Aᵀ i = colRadius A i := rfl

end Radii

section InfNorm

variable {n : Type*} [Fintype n] [Nonempty n]

/-- The `ℓ^∞` norm of a finite complex vector `v : n → ℂ`. -/
noncomputable def vecInfNorm (v : n → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)

/-- The induced `ℓ^∞` matrix operator norm (maximum absolute row sum). -/
noncomputable def matInfNorm (A : Matrix n n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : n, ‖A i j‖)

theorem norm_le_vecInfNorm (v : n → ℂ) (i : n) : ‖v i‖ ≤ vecInfNorm v :=
  Finset.le_sup' (fun k => ‖v k‖) (Finset.mem_univ i)

theorem vecInfNorm_nonneg (v : n → ℂ) : 0 ≤ vecInfNorm v := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact le_trans (norm_nonneg (v i)) (norm_le_vecInfNorm v i)

theorem exists_eq_vecInfNorm (v : n → ℂ) : ∃ i : n, ‖v i‖ = vecInfNorm v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => ‖v k‖)
  exact ⟨i, hi.symm⟩

theorem vecInfNorm_pos_of_ne_zero {v : n → ℂ} (hv : v ≠ 0) : 0 < vecInfNorm v := by
  by_contra h
  push_neg at h
  apply hv
  funext i
  have h1 : ‖v i‖ ≤ 0 := le_trans (norm_le_vecInfNorm v i) h
  exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))

theorem vecInfNorm_eq_zero_iff (v : n → ℂ) : vecInfNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact ne_of_gt (vecInfNorm_pos_of_ne_zero hv) h
  · intro h
    subst h
    apply le_antisymm _ (vecInfNorm_nonneg 0)
    exact Finset.sup'_le _ _ fun i _ => by simp

theorem vecInfNorm_smul (c : ℂ) (v : n → ℂ) :
    vecInfNorm (c • v) = ‖c‖ * vecInfNorm v := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_vecInfNorm v i) (norm_nonneg c)
  · obtain ⟨i, hi⟩ := exists_eq_vecInfNorm v
    rw [← hi, ← norm_mul]
    have : ‖c * v i‖ = ‖(c • v) i‖ := rfl
    rw [this]
    exact norm_le_vecInfNorm (c • v) i

theorem vecInfNorm_add_le (u v : n → ℂ) :
    vecInfNorm (u + v) ≤ vecInfNorm u + vecInfNorm v := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  calc ‖(u + v) i‖ = ‖u i + v i‖ := rfl
    _ ≤ ‖u i‖ + ‖v i‖ := norm_add_le _ _
    _ ≤ vecInfNorm u + vecInfNorm v := add_le_add (norm_le_vecInfNorm u i) (norm_le_vecInfNorm v i)

theorem rowSum_le_matInfNorm (A : Matrix n n ℂ) (i : n) :
    (∑ j : n, ‖A i j‖) ≤ matInfNorm A :=
  Finset.le_sup' (fun k => ∑ j : n, ‖A k j‖) (Finset.mem_univ i)

theorem matInfNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ matInfNorm A := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (rowSum_le_matInfNorm A i)

theorem matInfNorm_smul (c : ℂ) (A : Matrix n n ℂ) :
    matInfNorm (c • A) = ‖c‖ * matInfNorm A := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    calc ∑ j : n, ‖(c • A) i j‖
        = ∑ j : n, ‖c‖ * ‖A i j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
      _ = ‖c‖ * ∑ j : n, ‖A i j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖c‖ * matInfNorm A := mul_le_mul_of_nonneg_left (rowSum_le_matInfNorm A i) (norm_nonneg c)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => ∑ j : n, ‖A k j‖)
    change ‖c‖ * (Finset.univ.sup' Finset.univ_nonempty (fun k => ∑ j : n, ‖A k j‖)) ≤ _
    rw [hi]
    calc ‖c‖ * ∑ j : n, ‖A i j‖
        = ∑ j : n, ‖c‖ * ‖A i j‖ := Finset.mul_sum _ _ _
      _ = ∑ j : n, ‖(c • A) i j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
      _ ≤ matInfNorm (c • A) := rowSum_le_matInfNorm (c • A) i

theorem matInfNorm_add_le (A B : Matrix n n ℂ) :
    matInfNorm (A + B) ≤ matInfNorm A + matInfNorm B := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  calc ∑ j : n, ‖(A + B) i j‖
      ≤ ∑ j : n, (‖A i j‖ + ‖B i j‖) :=
        Finset.sum_le_sum fun j _ => norm_add_le (A i j) (B i j)
    _ = (∑ j : n, ‖A i j‖) + ∑ j : n, ‖B i j‖ := Finset.sum_add_distrib
    _ ≤ matInfNorm A + matInfNorm B :=
        add_le_add (rowSum_le_matInfNorm A i) (rowSum_le_matInfNorm B i)

theorem matInfNorm_one [DecidableEq n] : matInfNorm (1 : Matrix n n ℂ) = 1 := by
  have hrow : ∀ i : n, (∑ j : n, ‖(1 : Matrix n n ℂ) i j‖) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply_eq]
    · intro j _ hji
      simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    rw [hrow i]
  · obtain ⟨i⟩ := ‹Nonempty n›
    rw [← hrow i]
    exact rowSum_le_matInfNorm 1 i

theorem vecInfNorm_mulVec_le (A : Matrix n n ℂ) (v : n → ℂ) :
    vecInfNorm (A.mulVec v) ≤ matInfNorm A * vecInfNorm v := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  calc ‖(A.mulVec v) i‖
      = ‖∑ j : n, A i j * v j‖ := rfl
    _ ≤ ∑ j : n, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : n, ‖A i j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ ∑ j : n, ‖A i j‖ * vecInfNorm v :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (norm_le_vecInfNorm v j) (norm_nonneg _)
    _ = (∑ j : n, ‖A i j‖) * vecInfNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ matInfNorm A * vecInfNorm v :=
        mul_le_mul_of_nonneg_right (rowSum_le_matInfNorm A i) (vecInfNorm_nonneg v)

theorem matInfNorm_mul_le (A B : Matrix n n ℂ) :
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  calc ∑ k : n, ‖(A * B) i k‖
      = ∑ k : n, ‖∑ j : n, A i j * B j k‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]
    _ ≤ ∑ k : n, ∑ j : n, ‖A i j * B j k‖ :=
        Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ = ∑ k : n, ∑ j : n, ‖A i j‖ * ‖B j k‖ :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ = ∑ j : n, ∑ k : n, ‖A i j‖ * ‖B j k‖ := Finset.sum_comm
    _ = ∑ j : n, ‖A i j‖ * ∑ k : n, ‖B j k‖ :=
        Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : n, ‖A i j‖ * matInfNorm B :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (rowSum_le_matInfNorm B j) (norm_nonneg _)
    _ = (∑ j : n, ‖A i j‖) * matInfNorm B := (Finset.sum_mul _ _ _).symm
    _ ≤ matInfNorm A * matInfNorm B :=
        mul_le_mul_of_nonneg_right (rowSum_le_matInfNorm A i) (matInfNorm_nonneg B)

end InfNorm

section Eigenpair

variable {n : Type*} [Fintype n]

/-- `(μ, v)` is an eigenpair of `A` when `v ≠ 0` and `A *ᵥ v = μ • v`. -/
def IsEigenpair (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ) : Prop :=
  v ≠ 0 ∧ A.mulVec v = μ • v

theorem mulVec_sub_smul_eq_zero_of_isEigenpair [DecidableEq n]
    {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (h : IsEigenpair A μ v) :
    (A - μ • (1 : Matrix n n ℂ)).mulVec v = 0 := by
  rw [Matrix.sub_mulVec, h.2, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

theorem det_sub_smul_eq_zero_of_isEigenpair [DecidableEq n]
    {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (h : IsEigenpair A μ v) :
    (A - μ • (1 : Matrix n n ℂ)).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, h.1, mulVec_sub_smul_eq_zero_of_isEigenpair h⟩

theorem exists_isEigenpair_of_det_sub_smul_eq_zero [DecidableEq n]
    {A : Matrix n n ℂ} {μ : ℂ} (h : (A - μ • (1 : Matrix n n ℂ)).det = 0) :
    ∃ v : n → ℂ, IsEigenpair A μ v := by
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨v, hv0, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
  exact hmul

theorem eigenpair_row_eq [DecidableEq n]
    {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (h : IsEigenpair A μ v) (i : n) :
    (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
  have hi : (A.mulVec v) i = (μ • v) i := congrFun h.2 i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [← Finset.add_sum_erase Finset.univ (fun j => A i j * v j) (Finset.mem_univ i)] at hi
  linear_combination -hi

end Eigenpair

end SpectralLoc
