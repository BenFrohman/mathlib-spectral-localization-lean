import SpectralLoc.Defs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bauer–Fike Perturbation Theorem (1960) and Normal Residual Enclosure

Formalizes the Bauer–Fike `ℓ^∞` eigenvalue perturbation bound for diagonalizable matrices
and the Krylov–Bogoliubov / Weinstein `ℓ^2` residual enclosure bound for unitarily
diagonalizable (normal) matrices.
-/

namespace SpectralLoc

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Bauer–Fike Theorem (1960):** If `A = V * diagonal d * Vinv` with `V * Vinv = 1`
and `Vinv * V = 1`, and `IsEigenpair (A + E) μ v`, then
`∃ i, ‖μ - d i‖ ≤ matInfNorm V * matInfNorm Vinv * matInfNorm E`. -/
theorem bauer_fike [Nonempty n]
    {A V Vinv E : Matrix n n ℂ} {d : n → ℂ} {μ : ℂ} {v : n → ℂ}
    (hA : A = V * Matrix.diagonal d * Vinv)
    (hVV : V * Vinv = 1) (hVinvV : Vinv * V = 1)
    (heig : IsEigenpair (A + E) μ v) :
    ∃ i : n, ‖μ - d i‖ ≤ matInfNorm V * matInfNorm Vinv * matInfNorm E := by
  let w : n → ℂ := Vinv.mulVec v
  have hVw : V.mulVec w = v := by
    simp [w, Matrix.mulVec_mulVec, hVV]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply heig.1
    rw [← hVw, hw0, Matrix.mulVec_zero]
  have hw_pos : 0 < vecInfNorm w := vecInfNorm_pos_of_ne_zero hw_ne
  -- Key identity: Vinv *ᵥ (E *ᵥ v) = (μ • 1 - diagonal d) *ᵥ w
  have hkey : Vinv.mulVec (E.mulVec v) = (μ • (1 : Matrix n n ℂ) - Matrix.diagonal d).mulVec w := by
    have hEv : E.mulVec v = μ • v - A.mulVec v := by
      have h1 := heig.2
      rw [Matrix.add_mulVec] at h1
      exact eq_sub_of_add_eq' h1
    rw [hEv, Matrix.mulVec_sub, Matrix.mulVec_smul, hA]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hVinvV, Matrix.one_mul]
  obtain ⟨k, hk⟩ := exists_eq_vecInfNorm w
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : n => ‖μ - d j‖)
  refine ⟨i₀, ?_⟩
  have hmin : ‖μ - d i₀‖ ≤ ‖μ - d k‖ := by
    rw [← hi₀]
    exact Finset.inf'_le (fun j : n => ‖μ - d j‖) (Finset.mem_univ k)
  have hcoord : ((μ • (1 : Matrix n n ℂ) - Matrix.diagonal d).mulVec w) k = (μ - d k) * w k := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, sub_mul]
  have hbound : ‖μ - d i₀‖ * vecInfNorm w ≤
      (matInfNorm V * matInfNorm Vinv * matInfNorm E) * vecInfNorm w := by
    calc ‖μ - d i₀‖ * vecInfNorm w
        = ‖μ - d i₀‖ * ‖w k‖ := by rw [hk]
      _ ≤ ‖μ - d k‖ * ‖w k‖ := mul_le_mul_of_nonneg_right hmin (norm_nonneg _)
      _ = ‖(μ - d k) * w k‖ := (norm_mul _ _).symm
      _ = ‖(Vinv.mulVec (E.mulVec v)) k‖ := by rw [hkey, hcoord]
      _ ≤ vecInfNorm (Vinv.mulVec (E.mulVec v)) := norm_le_vecInfNorm _ k
      _ = vecInfNorm (Vinv.mulVec (E.mulVec (V.mulVec w))) := by rw [hVw]
      _ ≤ matInfNorm Vinv * vecInfNorm (E.mulVec (V.mulVec w)) := vecInfNorm_mulVec_le _ _
      _ ≤ matInfNorm Vinv * (matInfNorm E * vecInfNorm (V.mulVec w)) :=
          mul_le_mul_of_nonneg_left (vecInfNorm_mulVec_le _ _) (matInfNorm_nonneg _)
      _ ≤ matInfNorm Vinv * (matInfNorm E * (matInfNorm V * vecInfNorm w)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (vecInfNorm_mulVec_le _ _) (matInfNorm_nonneg _))
            (matInfNorm_nonneg _)
      _ = (matInfNorm V * matInfNorm Vinv * matInfNorm E) * vecInfNorm w := by ring
  exact le_of_mul_le_mul_right hbound hw_pos

/-- Unitary matrices preserve the squared Euclidean `ℓ^2` norm. -/
theorem unitary_l2_sq_eq {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (y : n → ℂ) :
    ∑ j : n, ‖(U.mulVec y) j‖ ^ 2 = ∑ j : n, ‖y j‖ ^ 2 := by
  have hcomplex :
      (∑ j : n, ((‖(U.mulVec y) j‖ ^ 2 : ℝ) : ℂ)) = ∑ j : n, ((‖y j‖ ^ 2 : ℝ) : ℂ) := by
    have hstar : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      push_cast
      rw [Complex.star_def, Complex.conj_mul']
    simp_rw [hstar]
    change dotProduct (star (U.mulVec y)) (U.mulVec y) = dotProduct (star y) y
    have hvecMul : star (U.mulVec y) = vecMul (star y) Uᴴ := by
      funext i
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        star_sum, StarMul.star_mul, Matrix.conjTranspose_apply]
    rw [hvecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  exact_mod_cast hcomplex

/-- **Normal / Hermitian Residual Enclosure (Krylov–Bogoliubov / Weinstein Bound, Squared Form):**
For a unitarily diagonalizable matrix `A = U * diagonal d * Uᴴ` with `Uᴴ * U = 1`, any
vector `x : n → ℂ`, and any shift `μ : ℂ`,
`∃ i, ‖μ - d i‖ ^ 2 * (∑ j, ‖x j‖ ^ 2) ≤ ∑ j, ‖((A - μ • 1).mulVec x) j‖ ^ 2`. -/
theorem normal_residual_enclosure_sq [Nonempty n]
    {A U : Matrix n n ℂ} {d : n → ℂ}
    (hU : Uᴴ * U = 1) (hA : A = U * Matrix.diagonal d * Uᴴ)
    (x : n → ℂ) (μ : ℂ) :
    ∃ i : n, ‖μ - d i‖ ^ 2 * (∑ j : n, ‖x j‖ ^ 2) ≤
      ∑ j : n, ‖((A - μ • (1 : Matrix n n ℂ)).mulVec x) j‖ ^ 2 := by
  have hU_right : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
  have hUH : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hU_right
  let y : n → ℂ := Uᴴ.mulVec x
  have hy_norm : ∑ j : n, ‖y j‖ ^ 2 = ∑ j : n, ‖x j‖ ^ 2 := unitary_l2_sq_eq hUH x
  have hres_eq :
      (A - μ • (1 : Matrix n n ℂ)).mulVec x =
        U.mulVec ((Matrix.diagonal (fun j => d j - μ)).mulVec y) := by
    have hmat : A - μ • (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun j => d j - μ) * Uᴴ := by
      have hdiag : Matrix.diagonal (fun j => d j - μ) =
          Matrix.diagonal d - μ • (1 : Matrix n n ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hA, hdiag, Matrix.mul_sub, Matrix.sub_mul]
      simp [hU_right]
    rw [hmat]
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hres_sq :
      ∑ j : n, ‖((A - μ • (1 : Matrix n n ℂ)).mulVec x) j‖ ^ 2 =
        ∑ j : n, ‖μ - d j‖ ^ 2 * ‖y j‖ ^ 2 := by
    rw [hres_eq, unitary_l2_sq_eq hU]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, norm_sub_rev]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : n => ‖μ - d j‖ ^ 2)
  refine ⟨i₀, ?_⟩
  rw [hres_sq, ← hy_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : ‖μ - d i₀‖ ^ 2 ≤ ‖μ - d j‖ ^ 2 := by
    rw [← hi₀]
    exact Finset.inf'_le (fun k : n => ‖μ - d k‖ ^ 2) (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- **Normal / Hermitian Residual Enclosure (Square-Root Ratio Form):**
If `x ≠ 0`, then `∃ i, ‖μ - d i‖ ≤ ‖(A - μ • 1) *ᵥ x‖₂ / ‖x‖₂`. -/
theorem normal_residual_enclosure [Nonempty n]
    {A U : Matrix n n ℂ} {d : n → ℂ}
    (hU : Uᴴ * U = 1) (hA : A = U * Matrix.diagonal d * Uᴴ)
    {x : n → ℂ} (hx : x ≠ 0) (μ : ℂ) :
    ∃ i : n, ‖μ - d i‖ ≤
      Real.sqrt (∑ j : n, ‖((A - μ • (1 : Matrix n n ℂ)).mulVec x) j‖ ^ 2) /
        Real.sqrt (∑ j : n, ‖x j‖ ^ 2) := by
  obtain ⟨i, hi⟩ := normal_residual_enclosure_sq hU hA x μ
  refine ⟨i, ?_⟩
  have hx_sq_pos : 0 < ∑ j : n, ‖x j‖ ^ 2 := by
    have hex : ∃ j : n, x j ≠ 0 := by
      by_contra hall; push_neg at hall; exact hx (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
  have hsqrt_pos : 0 < Real.sqrt (∑ j : n, ‖x j‖ ^ 2) := Real.sqrt_pos.mpr hx_sq_pos
  rw [le_div_iff₀ hsqrt_pos]
  have hsq := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
  exact hsq

end SpectralLoc
