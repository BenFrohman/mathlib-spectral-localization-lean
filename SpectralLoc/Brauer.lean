import SpectralLoc.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Brauer's Ovals of Cassini (1947)

Formalizes Brauer's theorem localizing every eigenvalue into a union of Ovals of Cassini,
its inclusion inside the Gershgorin union of discs, a constructive `2 × 2` strict sharpness
witness proving strict inclusion, and Brauer's nonsingularity criterion.
-/

namespace SpectralLoc

open Matrix Finset

section Brauer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Brauer's Theorem (1947) — Ovals of Cassini:** For `Fintype.card n ≥ 2`, every eigenvalue
`μ` of `A` lies in at least one Oval of Cassini determined by distinct indices `i ≠ j`:
`‖μ - A i i‖ * ‖μ - A j j‖ ≤ rowRadius A i * rowRadius A j`. -/
theorem brauer_oval (hcard : 2 ≤ Fintype.card n) {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ}
    (h : IsEigenpair A μ v) :
    ∃ i j : n, i ≠ j ∧ ‖μ - A i i‖ * ‖μ - A j j‖ ≤ rowRadius A i * rowRadius A j := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, hi⟩ := exists_eq_vecInfNorm v
  have hvi_pos : 0 < ‖v i‖ := by
    rw [hi]
    exact vecInfNorm_pos_of_ne_zero h.1
  have herase_ne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.univ.erase i) (fun k => ‖v k‖) herase_ne
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj_mem).symm
  refine ⟨i, j, hij, ?_⟩
  by_cases hvj0 : ‖v j‖ = 0
  · have hvk0 : ∀ k ∈ Finset.univ.erase i, v k = 0 := by
      intro k hk
      have hle : ‖v k‖ ≤ 0 := by rw [← hvj0]; exact hj_max k hk
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hrowi : (μ - A i i) * v i = 0 := by
      rw [eigenpair_row_eq h i]
      exact Finset.sum_eq_zero fun k hk => by simp [hvk0 k hk]
    have hmu : μ - A i i = 0 := (mul_eq_zero.mp hrowi).resolve_right (norm_ne_zero_iff.mp (ne_of_gt hvi_pos))
    rw [hmu, norm_zero, zero_mul]
    exact mul_nonneg (rowRadius_nonneg A i) (rowRadius_nonneg A j)
  · have hvj_pos : 0 < ‖v j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvj0)
    have hbi : ‖μ - A i i‖ * ‖v i‖ ≤ rowRadius A i * ‖v j‖ := by
      calc ‖μ - A i i‖ * ‖v i‖
          = ‖(μ - A i i) * v i‖ := (norm_mul _ _).symm
        _ = ‖∑ k ∈ Finset.univ.erase i, A i k * v k‖ := by rw [eigenpair_row_eq h i]
        _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k * v k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v k‖ :=
            Finset.sum_congr rfl fun k _ => norm_mul _ _
        _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v j‖ :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hj_max k hk) (norm_nonneg _)
        _ = rowRadius A i * ‖v j‖ := (Finset.sum_mul _ _ _).symm
    have hbj : ‖μ - A j j‖ * ‖v j‖ ≤ rowRadius A j * ‖v i‖ := by
      calc ‖μ - A j j‖ * ‖v j‖
          = ‖(μ - A j j) * v j‖ := (norm_mul _ _).symm
        _ = ‖∑ k ∈ Finset.univ.erase j, A j k * v k‖ := by rw [eigenpair_row_eq h j]
        _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k * v k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v k‖ :=
            Finset.sum_congr rfl fun k _ => norm_mul _ _
        _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v i‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk : ‖v k‖ ≤ ‖v i‖ := by rw [hi]; exact norm_le_vecInfNorm v k
            exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        _ = rowRadius A j * ‖v i‖ := (Finset.sum_mul _ _ _).symm
    have hprod :
        (‖μ - A i i‖ * ‖μ - A j j‖) * (‖v i‖ * ‖v j‖) ≤
          (rowRadius A i * rowRadius A j) * (‖v i‖ * ‖v j‖) := by
      calc (‖μ - A i i‖ * ‖μ - A j j‖) * (‖v i‖ * ‖v j‖)
          = (‖μ - A i i‖ * ‖v i‖) * (‖μ - A j j‖ * ‖v j‖) := by ring
        _ ≤ (rowRadius A i * ‖v j‖) * (rowRadius A j * ‖v i‖) :=
            mul_le_mul hbi hbj (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (rowRadius_nonneg A i) (norm_nonneg _))
        _ = (rowRadius A i * rowRadius A j) * (‖v i‖ * ‖v j‖) := by ring
    exact le_of_mul_le_mul_right hprod (mul_pos hvi_pos hvj_pos)

/-- **Brauer Region Lies Inside Gershgorin Union:** Every point in the Brauer oval
`O_{i,j}` lies in the union of the two Gershgorin discs `D_i ∪ D_j`. -/
theorem brauer_subset_gershgorin (A : Matrix n n ℂ) (z : ℂ) (i j : n)
    (hoval : ‖z - A i i‖ * ‖z - A j j‖ ≤ rowRadius A i * rowRadius A j) :
    ‖z - A i i‖ ≤ rowRadius A i ∨ ‖z - A j j‖ ≤ rowRadius A j := by
  by_contra hnot
  push_neg at hnot
  have hlt : rowRadius A i * rowRadius A j < ‖z - A i i‖ * ‖z - A j j‖ :=
    mul_lt_mul'' hnot.1 hnot.2 (rowRadius_nonneg A i) (rowRadius_nonneg A j)
  exact not_lt_of_ge hoval hlt

/-- **Brauer Nonsingularity Criterion (Kernel Form):** If `Fintype.card n ≥ 2` and
`rowRadius A i * rowRadius A j < ‖A i i‖ * ‖A j j‖` for all `i ≠ j`, then `A` has
trivial kernel. -/
theorem brauer_nonsingular_ker (hcard : 2 ≤ Fintype.card n) {A : Matrix n n ℂ}
    (hdom : ∀ i j : n, i ≠ j → rowRadius A i * rowRadius A j < ‖A i i‖ * ‖A j j‖) :
    ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0 := by
  intro v hv0 hmul
  have heig : IsEigenpair A 0 v := ⟨hv0, by simpa using hmul⟩
  obtain ⟨i, j, hij, hoval⟩ := brauer_oval hcard heig
  simp only [zero_sub, norm_neg] at hoval
  exact not_lt_of_ge hoval (hdom i j hij)

/-- **Brauer Nonsingularity Criterion (Determinant Form):** Under the same strict oval
dominance condition, `A.det` is a unit. -/
theorem brauer_nonsingular_det (hcard : 2 ≤ Fintype.card n) {A : Matrix n n ℂ}
    (hdom : ∀ i j : n, i ≠ j → rowRadius A i * rowRadius A j < ‖A i i‖ * ‖A j j‖) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact brauer_nonsingular_ker hcard hdom v hv0 hmul

end Brauer

section SharpnessWitness

/-- Constructive `2 × 2` witness matrix `[[0, 1], [2, 10]]` demonstrating strict
sharpness of Brauer's oval over Gershgorin's union of discs. -/
def brauerWitnessMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), (1 : ℂ); (2 : ℂ), (10 : ℂ)]

/-- **Strict Sharpness of Brauer over Gershgorin:** For `brauerWitnessMatrix` and
`z = 1`, `z` belongs to the Gershgorin union (`‖z - A 0 0‖ ≤ rowRadius A 0`), yet
`z` is strictly excluded from every Brauer oval (`rowRadius A i * rowRadius A j <
‖z - A i i‖ * ‖z - A j j‖` for all `i ≠ j`). -/
theorem brauer_strict_sharpness_witness :
    let A := brauerWitnessMatrix
    let z : ℂ := 1
    (∃ i : Fin 2, ‖z - A i i‖ ≤ rowRadius A i) ∧
      (∀ i j : Fin 2, i ≠ j → rowRadius A i * rowRadius A j < ‖z - A i i‖ * ‖z - A j j‖) := by
  dsimp only
  have hr0 : rowRadius brauerWitnessMatrix 0 = 1 := by
    unfold rowRadius brauerWitnessMatrix
    have hset : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [hset, Finset.sum_singleton]
    simp
  have hr1 : rowRadius brauerWitnessMatrix 1 = 2 := by
    unfold rowRadius brauerWitnessMatrix
    have hset : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [hset, Finset.sum_singleton]
    simp
  have hd0 : ‖(1 : ℂ) - brauerWitnessMatrix 0 0‖ = 1 := by
    simp [brauerWitnessMatrix]
  have hd1 : ‖(1 : ℂ) - brauerWitnessMatrix 1 1‖ = 9 := by
    have hsub : (1 : ℂ) - brauerWitnessMatrix 1 1 = (-9 : ℂ) := by
      simp [brauerWitnessMatrix]; norm_num
    rw [hsub, norm_neg]
    norm_num
  constructor
  · exact ⟨0, by rw [hd0, hr0]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change rowRadius brauerWitnessMatrix 0 * rowRadius brauerWitnessMatrix 1 <
        ‖(1 : ℂ) - brauerWitnessMatrix 0 0‖ * ‖(1 : ℂ) - brauerWitnessMatrix 1 1‖
      rw [hr0, hr1, hd0, hd1]; norm_num
    · change rowRadius brauerWitnessMatrix 1 * rowRadius brauerWitnessMatrix 0 <
        ‖(1 : ℂ) - brauerWitnessMatrix 1 1‖ * ‖(1 : ℂ) - brauerWitnessMatrix 0 0‖
      rw [hr1, hr0, hd1, hd0]; norm_num
    · exact absurd rfl hij

end SharpnessWitness

end SpectralLoc
