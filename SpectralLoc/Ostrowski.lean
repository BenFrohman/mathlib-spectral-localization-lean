import SpectralLoc.Gershgorin
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ostrowski's Row–Column Interpolation Theorem (1951)

Formalizes Ostrowski's theorem interpolating continuously between Gershgorin's column
discs (`α = 0`) and row discs (`α = 1`) via Hölder's inequality for `α ∈ (0, 1)`,
together with Ostrowski's nonsingularity criterion.
-/

namespace SpectralLoc

open Matrix Finset Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Ostrowski's Theorem (1951) — Eigenpair Form:** For any `α ∈ [0, 1]` and any
eigenpair `IsEigenpair A μ v`, there exists an index `i` such that
`‖μ - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α)`. -/
theorem ostrowski_eigenpair {A : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (h : IsEigenpair A μ v) :
    ∃ i : n, ‖μ - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · -- Endpoint α = 0: column discs via determinant
    have hdet := det_sub_smul_eq_zero_of_isEigenpair h
    obtain ⟨j, hj⟩ := (gershgorin_det_row_and_col hdet).2
    refine ⟨j, ?_⟩
    simpa [Real.rpow_zero, Real.rpow_one] using hj
  · rcases eq_or_lt_of_le hα.2 with rfl | hα_lt1
    · -- Endpoint α = 1: row discs
      obtain ⟨i, hi⟩ := gershgorin_row h
      refine ⟨i, ?_⟩
      simpa [Real.rpow_zero, Real.rpow_one] using hi
    · -- Interior α ∈ (0, 1): Hölder's inequality with p = 1/α, q = 1/(1-α)
      by_contra hnot
      push_neg at hnot
      have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
      set p : ℝ := 1 / α
      set q : ℝ := 1 / (1 - α)
      have hp_gt1 : 1 < p := by
        rw [one_lt_div hα_pos]; exact hα_lt1
      have hq_pos : 0 < q := one_div_pos.mpr h1mα_pos
      have hconj : Real.HolderConjugate p q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp_gt1, ?_⟩
        simp [p, q]
      -- Step 1: For every i, Hölder gives the row bound raised to power q
      have hrow_q : ∀ i : n,
          ‖μ - A i i‖ ^ q * ‖v i‖ ^ q ≤
            (rowRadius A i) ^ (α * q) * ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := by
        intro i
        have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q :=
          Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
        have hholder :
            ‖μ - A i i‖ * ‖v i‖ ≤
              (rowRadius A i) ^ α * (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q) ^ (1 - α) := by
          have hstep1 : ‖μ - A i i‖ * ‖v i‖ ≤
              ∑ j ∈ Finset.univ.erase i, (‖A i j‖ ^ α) * (‖A i j‖ ^ (1 - α) * ‖v j‖) := by
            calc ‖μ - A i i‖ * ‖v i‖
                = ‖(μ - A i i) * v i‖ := (norm_mul _ _).symm
              _ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [eigenpair_row_eq h i]
              _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
              _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ :=
                  Finset.sum_congr rfl fun j _ => norm_mul _ _
              _ = ∑ j ∈ Finset.univ.erase i, (‖A i j‖ ^ α) * (‖A i j‖ ^ (1 - α) * ‖v j‖) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← mul_assoc]
                  congr 1
                  by_cases h0 : ‖A i j‖ = 0
                  · rw [h0, Real.zero_rpow (ne_of_gt hα_pos), zero_mul]
                  · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
                    simp
          have hstep2 := Real.inner_le_Lp_mul_Lq (Finset.univ.erase i)
            (fun j => ‖A i j‖ ^ α) (fun j => ‖A i j‖ ^ (1 - α) * ‖v j‖) hconj
          have hL : (∑ j ∈ Finset.univ.erase i, |‖A i j‖ ^ α| ^ p) ^ (1 / p) =
              (rowRadius A i) ^ α := by
            have h1p : 1 / p = α := by simp [p]
            rw [h1p]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (norm_nonneg _)]
            have hαp : α * p = 1 := by simp [p, ne_of_gt hα_pos]
            rw [hαp, Real.rpow_one]
          have hR : (∑ j ∈ Finset.univ.erase i, |‖A i j‖ ^ (1 - α) * ‖v j‖| ^ q) ^ (1 / q) =
              (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q) ^ (1 - α) := by
            have h1q : 1 / q = 1 - α := by simp [q]
            rw [h1q]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
              Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _),
              ← Real.rpow_mul (norm_nonneg _)]
            have h1mαq : (1 - α) * q = 1 := by simp [q, ne_of_gt h1mα_pos]
            rw [h1mαq, Real.rpow_one]
          rw [hL, hR] at hstep2
          exact le_trans hstep1 hstep2
        have hpow := Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hholder (le_of_lt hq_pos)
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg (rowRadius_nonneg A i) _) (Real.rpow_nonneg hsum_nonneg _),
          ← Real.rpow_mul (rowRadius_nonneg A i),
          ← Real.rpow_mul hsum_nonneg] at hpow
        have h1mαq : (1 - α) * q = 1 := by simp [q, ne_of_gt h1mα_pos]
        rw [h1mαq, Real.rpow_one] at hpow
        exact hpow
      -- Step 2: For every i, colRadius A i * ‖v i‖ ^ q ≤ ∑ j ≠ i, ‖A i j‖ * ‖v j‖ ^ q,
      --         and STRICT whenever ‖v i‖ > 0.
      have hterm_le : ∀ i ∈ Finset.univ,
          colRadius A i * ‖v i‖ ^ q ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := by
        intro i _
        by_cases hvi : ‖v i‖ = 0
        · rw [hvi, Real.zero_rpow (ne_of_gt hq_pos), mul_zero]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
        · have hvi_pos : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvi)
          have hviq_pos : 0 < ‖v i‖ ^ q := Real.rpow_pos_of_pos hvi_pos q
          have hlt_i := hnot i
          have hmu_pos : 0 < ‖μ - A i i‖ := lt_of_le_of_lt
            (mul_nonneg (Real.rpow_nonneg (rowRadius_nonneg A i) _) (Real.rpow_nonneg (colRadius_nonneg A i) _))
            hlt_i
          have hr_pos : 0 < rowRadius A i := by
            by_contra hr0
            have hreq0 : rowRadius A i = 0 := le_antisymm (not_lt.mp hr0) (rowRadius_nonneg A i)
            have hzero := hrow_q i
            rw [hreq0, Real.zero_rpow (ne_of_gt (mul_pos hα_pos hq_pos)), zero_mul] at hzero
            have hpos_lhs : 0 < ‖μ - A i i‖ ^ q * ‖v i‖ ^ q :=
              mul_pos (Real.rpow_pos_of_pos hmu_pos q) hviq_pos
            exact not_lt_of_ge hzero hpos_lhs
          have hlt_q : (rowRadius A i) ^ (α * q) * colRadius A i < ‖μ - A i i‖ ^ q := by
            have hpow := Real.rpow_lt_rpow
              (mul_nonneg (Real.rpow_nonneg (rowRadius_nonneg A i) _) (Real.rpow_nonneg (colRadius_nonneg A i) _))
              hlt_i hq_pos
            rw [Real.mul_rpow (Real.rpow_nonneg (rowRadius_nonneg A i) _) (Real.rpow_nonneg (colRadius_nonneg A i) _),
              ← Real.rpow_mul (rowRadius_nonneg A i),
              ← Real.rpow_mul (colRadius_nonneg A i)] at hpow
            have h1mαq : (1 - α) * q = 1 := by simp [q, ne_of_gt h1mα_pos]
            rw [h1mαq, Real.rpow_one] at hpow
            exact hpow
          have hstrict :
              (rowRadius A i) ^ (α * q) * (colRadius A i * ‖v i‖ ^ q) <
                (rowRadius A i) ^ (α * q) * ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := by
            calc (rowRadius A i) ^ (α * q) * (colRadius A i * ‖v i‖ ^ q)
                = ((rowRadius A i) ^ (α * q) * colRadius A i) * ‖v i‖ ^ q := by ring
              _ < ‖μ - A i i‖ ^ q * ‖v i‖ ^ q := mul_lt_mul_of_pos_right hlt_q hviq_pos
              _ ≤ (rowRadius A i) ^ (α * q) * ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := hrow_q i
          exact le_of_lt (lt_of_mul_lt_mul_left hstrict (le_of_lt (Real.rpow_pos_of_pos hr_pos _)))
      -- Step 3: Pick i₀ with ‖v i₀‖ > 0 for strict inequality
      have hex_pos : ∃ i₀ : n, ‖v i₀‖ ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply h.1
        funext i
        exact norm_eq_zero.mp (hall i)
      obtain ⟨i₀, hi₀⟩ := hex_pos
      have hterm_lt :
          colRadius A i₀ * ‖v i₀‖ ^ q < ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * ‖v j‖ ^ q := by
        have hvi_pos : 0 < ‖v i₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi₀)
        have hviq_pos : 0 < ‖v i₀‖ ^ q := Real.rpow_pos_of_pos hvi_pos q
        have hlt_i := hnot i₀
        have hmu_pos : 0 < ‖μ - A i₀ i₀‖ := lt_of_le_of_lt
          (mul_nonneg (Real.rpow_nonneg (rowRadius_nonneg A i₀) _) (Real.rpow_nonneg (colRadius_nonneg A i₀) _))
          hlt_i
        have hr_pos : 0 < rowRadius A i₀ := by
          by_contra hr0
          have hreq0 : rowRadius A i₀ = 0 := le_antisymm (not_lt.mp hr0) (rowRadius_nonneg A i₀)
          have hzero := hrow_q i₀
          rw [hreq0, Real.zero_rpow (ne_of_gt (mul_pos hα_pos hq_pos)), zero_mul] at hzero
          exact not_lt_of_ge hzero (mul_pos (Real.rpow_pos_of_pos hmu_pos q) hviq_pos)
        have hlt_q : (rowRadius A i₀) ^ (α * q) * colRadius A i₀ < ‖μ - A i₀ i₀‖ ^ q := by
          have hpow := Real.rpow_lt_rpow
            (mul_nonneg (Real.rpow_nonneg (rowRadius_nonneg A i₀) _) (Real.rpow_nonneg (colRadius_nonneg A i₀) _))
            hlt_i hq_pos
          rw [Real.mul_rpow (Real.rpow_nonneg (rowRadius_nonneg A i₀) _) (Real.rpow_nonneg (colRadius_nonneg A i₀) _),
            ← Real.rpow_mul (rowRadius_nonneg A i₀),
            ← Real.rpow_mul (colRadius_nonneg A i₀)] at hpow
          have h1mαq : (1 - α) * q = 1 := by simp [q, ne_of_gt h1mα_pos]
          rw [h1mαq, Real.rpow_one] at hpow
          exact hpow
        have hstrict :
            (rowRadius A i₀) ^ (α * q) * (colRadius A i₀ * ‖v i₀‖ ^ q) <
              (rowRadius A i₀) ^ (α * q) * ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * ‖v j‖ ^ q := by
          calc (rowRadius A i₀) ^ (α * q) * (colRadius A i₀ * ‖v i₀‖ ^ q)
              = ((rowRadius A i₀) ^ (α * q) * colRadius A i₀) * ‖v i₀‖ ^ q := by ring
            _ < ‖μ - A i₀ i₀‖ ^ q * ‖v i₀‖ ^ q := mul_lt_mul_of_pos_right hlt_q hviq_pos
            _ ≤ (rowRadius A i₀) ^ (α * q) * ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * ‖v j‖ ^ q := hrow_q i₀
        exact lt_of_mul_lt_mul_left hstrict (le_of_lt (Real.rpow_pos_of_pos hr_pos _))
      -- Step 4: Sum over i and swap double sum to obtain S < S
      have hsum_lt :
          ∑ i : n, colRadius A i * ‖v i‖ ^ q <
            ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q :=
        Finset.sum_lt_sum hterm_le ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
      have hswap :
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q =
            ∑ j : n, colRadius A j * ‖v j‖ ^ q := by
        calc ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q
            = ∑ i : n, ∑ j : n, if j = i then 0 else ‖A i j‖ * ‖v j‖ ^ q := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hfilter : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by
                ext j; simp
              rw [hfilter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hji : j = i <;> simp [hji]
          _ = ∑ j : n, ∑ i : n, if j = i then 0 else ‖A i j‖ * ‖v j‖ ^ q := Finset.sum_comm
          _ = ∑ j : n, ∑ i ∈ Finset.univ.erase j, ‖A i j‖ * ‖v j‖ ^ q := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hfilter : Finset.univ.erase j = Finset.univ.filter (fun i => j ≠ i) := by
                ext i; simp [eq_comm]
              rw [hfilter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hji : j = i <;> simp [hji]
          _ = ∑ j : n, colRadius A j * ‖v j‖ ^ q := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_mul]; rfl
      rw [hswap] at hsum_lt
      exact lt_irrefl _ hsum_lt

/-- **Ostrowski's Theorem (1951) — Determinant Form:** If `det (A - μ • 1) = 0` and
`α ∈ [0, 1]`, then `∃ i, ‖μ - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α)`. -/
theorem ostrowski_det {A : Matrix n n ℂ} {μ : ℂ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hdet : (A - μ • (1 : Matrix n n ℂ)).det = 0) :
    ∃ i : n, ‖μ - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) := by
  obtain ⟨v, hv⟩ := exists_isEigenpair_of_det_sub_smul_eq_zero hdet
  exact ostrowski_eigenpair hα hv

/-- **Ostrowski Nonsingularity Criterion (Kernel Form):** If `α ∈ [0, 1]` and
`(rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) < ‖A i i‖` for every `i`, then
`A` has trivial kernel. -/
theorem ostrowski_nonsingular_ker {A : Matrix n n ℂ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ i : n, (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) < ‖A i i‖) :
    ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0 := by
  intro v hv0 hmul
  have heig : IsEigenpair A 0 v := ⟨hv0, by simpa using hmul⟩
  obtain ⟨i, hi⟩ := ostrowski_eigenpair hα heig
  simp only [zero_sub, norm_neg] at hi
  exact not_lt_of_ge hi (hdom i)

/-- **Ostrowski Nonsingularity Criterion (Determinant Form):** Under the same strict
Ostrowski dominance condition, `A.det` is a unit. -/
theorem ostrowski_nonsingular_det {A : Matrix n n ℂ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ i : n, (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) < ‖A i i‖) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact ostrowski_nonsingular_ker hα hdom v hv0 hmul

end SpectralLoc
