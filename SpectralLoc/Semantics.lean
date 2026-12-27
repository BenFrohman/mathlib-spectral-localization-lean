import SpectralLoc.Defs
import SpectralLoc.Gershgorin
import SpectralLoc.Brauer
import SpectralLoc.Ostrowski
import SpectralLoc.BauerFike

/-!
# Semantics Lock (Truth Gate) for Classical Spectral Localization & Perturbation Theory

Locks all 27 main theorems stated in Section 2 of `paper/main.tex`
(SHA-256: `36f7821c0b1e1a1584aa802a8726eaea021bc616c9eec25ced99bd68d4b09131`)
via an independent literal transcription `paper_claim` (expressed directly in Mathlib
primitives without referencing `formal_claim`) and an explicit componentwise proof of
`intended_correspondence : formal_claim ↔ paper_claim`.
-/

namespace SpectralLoc

open Matrix Finset

/-- The 27-conjunct formal theorem bundle proved in `SpectralLoc.{Defs,Gershgorin,Brauer,Ostrowski,BauerFike}`. -/
def formal_claim : Prop :=
  -- (1) ℓ^∞ matrix-vector submultiplicativity
  (∀ {n : Type} [Fintype n] [Nonempty n] (A : Matrix n n ℂ) (v : n → ℂ),
    vecInfNorm (A.mulVec v) ≤ matInfNorm A * vecInfNorm v) ∧
  -- (2) ℓ^∞ matrix-matrix submultiplicativity
  (∀ {n : Type} [Fintype n] [Nonempty n] (A B : Matrix n n ℂ),
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B) ∧
  -- (3) ℓ^∞ unit normalization of identity matrix
  (∀ {n : Type} [Fintype n] [Nonempty n] [DecidableEq n],
    matInfNorm (1 : Matrix n n ℂ) = 1) ∧
  -- (4) Gershgorin row disc theorem (1931)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    IsEigenpair A μ v → ∃ i : n, ‖μ - A i i‖ ≤ rowRadius A i) ∧
  -- (5) Gershgorin column disc theorem (1931)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    IsEigenpair Aᵀ μ v → ∃ i : n, ‖μ - A i i‖ ≤ colRadius A i) ∧
  -- (6) Combined Gershgorin determinant theorem (row & column unions)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ),
    (A - μ • (1 : Matrix n n ℂ)).det = 0 →
      (∃ i : n, ‖μ - A i i‖ ≤ rowRadius A i) ∧ (∃ j : n, ‖μ - A j j‖ ≤ colRadius A j)) ∧
  -- (7) Levy-Desplanques row strict diagonal dominance (kernel)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, rowRadius A i < ‖A i i‖) → ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (8) Levy-Desplanques row strict diagonal dominance (determinant)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, rowRadius A i < ‖A i i‖) → IsUnit A.det) ∧
  -- (9) Levy-Desplanques column strict diagonal dominance (kernel)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, colRadius A i < ‖A i i‖) → ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (10) Levy-Desplanques column strict diagonal dominance (determinant)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, colRadius A i < ‖A i i‖) → IsUnit A.det) ∧
  -- (11) Spectral radius bound by matInfNorm
  (∀ {n : Type} [Fintype n] [Nonempty n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    IsEigenpair A μ v → ‖μ‖ ≤ matInfNorm A) ∧
  -- (12) Brauer's Ovals of Cassini theorem (1947)
  (∀ {n : Type} [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
      IsEigenpair A μ v →
      ∃ i j : n, i ≠ j ∧ ‖μ - A i i‖ * ‖μ - A j j‖ ≤ rowRadius A i * rowRadius A j) ∧
  -- (13) Brauer oval lies inside union of corresponding two Gershgorin discs
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) (i j : n),
    ‖z - A i i‖ * ‖z - A j j‖ ≤ rowRadius A i * rowRadius A j →
    ‖z - A i i‖ ≤ rowRadius A i ∨ ‖z - A j j‖ ≤ rowRadius A j) ∧
  -- (14) Constructive 2x2 strict sharpness witness of Brauer over Gershgorin
  ((∃ i : Fin 2, ‖(1 : ℂ) - brauerWitnessMatrix i i‖ ≤ rowRadius brauerWitnessMatrix i) ∧
    (∀ i j : Fin 2, i ≠ j →
      rowRadius brauerWitnessMatrix i * rowRadius brauerWitnessMatrix j <
        ‖(1 : ℂ) - brauerWitnessMatrix i i‖ * ‖(1 : ℂ) - brauerWitnessMatrix j j‖)) ∧
  -- (15) Brauer nonsingularity criterion (kernel)
  (∀ {n : Type} [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (A : Matrix n n ℂ),
      (∀ i j : n, i ≠ j → rowRadius A i * rowRadius A j < ‖A i i‖ * ‖A j j‖) →
      ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (16) Brauer nonsingularity criterion (determinant)
  (∀ {n : Type} [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (A : Matrix n n ℂ),
      (∀ i j : n, i ≠ j → rowRadius A i * rowRadius A j < ‖A i i‖ * ‖A j j‖) →
      IsUnit A.det) ∧
  -- (17) Ostrowski's alpha-interpolation theorem (1951), eigenpair form
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ) (α : ℝ),
    α ∈ Set.Icc (0 : ℝ) 1 → IsEigenpair A μ v →
    ∃ i : n, ‖μ - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α)) ∧
  -- (18) Ostrowski's alpha-interpolation theorem (1951), determinant form
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (α : ℝ),
    α ∈ Set.Icc (0 : ℝ) 1 → (A - μ • (1 : Matrix n n ℂ)).det = 0 →
    ∃ i : n, ‖μ - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α)) ∧
  -- (19) Ostrowski nonsingularity criterion (kernel)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (α : ℝ),
    α ∈ Set.Icc (0 : ℝ) 1 →
    (∀ i : n, (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) < ‖A i i‖) →
    ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (20) Ostrowski nonsingularity criterion (determinant)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (α : ℝ),
    α ∈ Set.Icc (0 : ℝ) 1 →
    (∀ i : n, (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) < ‖A i i‖) →
    IsUnit A.det) ∧
  -- (21) Bauer-Fike ℓ^∞ perturbation theorem (1960)
  (∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A V Vinv E : Matrix n n ℂ) (d : n → ℂ) (μ : ℂ) (v : n → ℂ),
    A = V * Matrix.diagonal d * Vinv → V * Vinv = 1 → Vinv * V = 1 →
    IsEigenpair (A + E) μ v →
    ∃ i : n, ‖μ - d i‖ ≤ matInfNorm V * matInfNorm Vinv * matInfNorm E) ∧
  -- (22) Unitary ℓ^2 isometry
  (∀ {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (y : n → ℂ),
    Uᴴ * U = 1 → ∑ j : n, ‖(U.mulVec y) j‖ ^ 2 = ∑ j : n, ‖y j‖ ^ 2) ∧
  -- (23) Normal residual enclosure (squared form)
  (∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A U : Matrix n n ℂ) (d : n → ℂ) (x : n → ℂ) (μ : ℂ),
    Uᴴ * U = 1 → A = U * Matrix.diagonal d * Uᴴ →
    ∃ i : n, ‖μ - d i‖ ^ 2 * (∑ j : n, ‖x j‖ ^ 2) ≤
      ∑ j : n, ‖((A - μ • (1 : Matrix n n ℂ)).mulVec x) j‖ ^ 2) ∧
  -- (24) Normal residual enclosure (square-root ratio form)
  (∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A U : Matrix n n ℂ) (d : n → ℂ) (x : n → ℂ) (μ : ℂ),
    Uᴴ * U = 1 → A = U * Matrix.diagonal d * Uᴴ → x ≠ 0 →
    ∃ i : n, ‖μ - d i‖ ≤
      Real.sqrt (∑ j : n, ‖((A - μ • (1 : Matrix n n ℂ)).mulVec x) j‖ ^ 2) /
        Real.sqrt (∑ j : n, ‖x j‖ ^ 2)) ∧
  -- (25) Eigenpair row equation
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    IsEigenpair A μ v → ∀ i : n,
      (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j) ∧
  -- (26) Eigenpair implies vanishing characteristic determinant
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    IsEigenpair A μ v → (A - μ • (1 : Matrix n n ℂ)).det = 0) ∧
  -- (27) Vanishing characteristic determinant yields an eigenpair
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ),
    (A - μ • (1 : Matrix n n ℂ)).det = 0 → ∃ v : n → ℂ, IsEigenpair A μ v)

/--
Independent literal transcription of the 27-conjunct claim in Section 2 of `paper/main.tex`.

- Paper path: `paper/main.tex`
- Paper SHA-256: `36f7821c0b1e1a1584aa802a8726eaea021bc616c9eec25ced99bd68d4b09131`
- Section: Section 2 ("Locked Formal Specification")
- Verbatim English quote:
  "For every finite index type n with decidable equality and every complex matrix
  A, B, E, V, V_inv, U in C^{n x n}: (1) ||Av||_inf <= ||A||_inf ||v||_inf;
  (2) ||AB||_inf <= ||A||_inf ||B||_inf; (3) ||I||_inf = 1;
  (4) every eigenpair (mu, v) of A satisfies exists i, ||mu - A_ii|| <= R_i(A);
  (5) every eigenpair (mu, v) of A^T satisfies exists i, ||mu - A_ii|| <= C_i(A);
  (6) whenever det(A - mu I) = 0, mu lies in both the row-disc union and the column-disc union;
  (7)-(8) strict row diagonal dominance implies trivial kernel and unit determinant;
  (9)-(10) strict column diagonal dominance implies trivial kernel and unit determinant;
  (11) every eigenpair (mu, v) satisfies ||mu|| <= ||A||_inf;
  (12) for |n| >= 2, every eigenpair satisfies exists i != j, ||mu - A_ii|| ||mu - A_jj|| <= R_i(A) R_j(A);
  (13) every point in the Brauer oval O_{ij}(A) belongs to D_i(A) union D_j(A);
  (14) for M = [[0, 1], [2, 10]] and z = 1, z lies in the Gershgorin union yet is strictly excluded from every Brauer oval;
  (15)-(16) for |n| >= 2, strict Brauer oval dominance implies trivial kernel and unit determinant;
  (17)-(18) for every alpha in [0, 1], every eigenpair and every root of det(A - mu I) = 0 satisfies exists i, ||mu - A_ii|| <= R_i(A)^alpha C_i(A)^{1-alpha};
  (19)-(20) strict Ostrowski dominance implies trivial kernel and unit determinant;
  (21) if A = V diag(d) V_inv with V V_inv = V_inv V = I and (mu, v) is an eigenpair of A + E, then exists i, ||mu - d_i|| <= ||V||_inf ||V_inv||_inf ||E||_inf;
  (22) any unitary matrix U^H U = I preserves squared l^2 norm;
  (23)-(24) if U^H U = I and A = U diag(d) U^H, then for any x and mu, exists i, ||mu - d_i||^2 ||x||_2^2 <= ||(A - mu I) x||_2^2, and for x != 0, exists i, ||mu - d_i|| <= ||(A - mu I) x||_2 / ||x||_2;
  (25) for every eigenpair (mu, v) of A and every index i, (mu - A_ii) v_i = sum_{j != i} A_ij v_j;
  (26) every eigenpair (mu, v) of A satisfies det(A - mu I) = 0;
  (27) whenever det(A - mu I) = 0, there exists v such that (mu, v) is an eigenpair of A."
-/
def paper_claim : Prop :=
  -- (1)
  (∀ {n : Type} [Fintype n] [Nonempty n] (A : Matrix n n ℂ) (v : n → ℂ),
    Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(A.mulVec v) i‖) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : n, ‖A i j‖) *
        Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)) ∧
  -- (2)
  (∀ {n : Type} [Fintype n] [Nonempty n] (A B : Matrix n n ℂ),
    Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : n, ‖(A * B) i j‖) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : n, ‖A i j‖) *
        Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : n, ‖B i j‖)) ∧
  -- (3)
  (∀ {n : Type} [Fintype n] [Nonempty n] [DecidableEq n],
    Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : n, ‖(1 : Matrix n n ℂ) i j‖) = 1) ∧
  -- (4)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    v ≠ 0 → A.mulVec v = μ • v →
      ∃ i : n, ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖) ∧
  -- (5)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    v ≠ 0 → Aᵀ.mulVec v = μ • v →
      ∃ i : n, ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A j i‖) ∧
  -- (6)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ),
    (A - μ • (1 : Matrix n n ℂ)).det = 0 →
      (∃ i : n, ‖μ - A i i‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖) ∧
      (∃ j : n, ‖μ - A j j‖ ≤ ∑ k ∈ Finset.univ.erase j, ‖A k j‖)) ∧
  -- (7)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) < ‖A i i‖) →
      ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (8)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) < ‖A i i‖) → IsUnit A.det) ∧
  -- (9)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, (∑ j ∈ Finset.univ.erase i, ‖A j i‖) < ‖A i i‖) →
      ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (10)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ),
    (∀ i : n, (∑ j ∈ Finset.univ.erase i, ‖A j i‖) < ‖A i i‖) → IsUnit A.det) ∧
  -- (11)
  (∀ {n : Type} [Fintype n] [Nonempty n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    v ≠ 0 → A.mulVec v = μ • v →
      ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j : n, ‖A i j‖)) ∧
  -- (12)
  (∀ {n : Type} [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
      v ≠ 0 → A.mulVec v = μ • v →
      ∃ i j : n, i ≠ j ∧
        ‖μ - A i i‖ * ‖μ - A j j‖ ≤
          (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖)) ∧
  -- (13)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) (i j : n),
    ‖z - A i i‖ * ‖z - A j j‖ ≤
      (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖) →
    ‖z - A i i‖ ≤ (∑ k ∈ Finset.univ.erase i, ‖A i k‖) ∨
      ‖z - A j j‖ ≤ (∑ k ∈ Finset.univ.erase j, ‖A j k‖)) ∧
  -- (14)
  (let M : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), (1 : ℂ); (2 : ℂ), (10 : ℂ)]
   (∃ i : Fin 2, ‖(1 : ℂ) - M i i‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖M i k‖) ∧
   (∀ i j : Fin 2, i ≠ j →
     (∑ k ∈ Finset.univ.erase i, ‖M i k‖) * (∑ k ∈ Finset.univ.erase j, ‖M j k‖) <
       ‖(1 : ℂ) - M i i‖ * ‖(1 : ℂ) - M j j‖)) ∧
  -- (15)
  (∀ {n : Type} [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (A : Matrix n n ℂ),
      (∀ i j : n, i ≠ j →
        (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖) <
          ‖A i i‖ * ‖A j j‖) →
      ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (16)
  (∀ {n : Type} [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    ∀ (A : Matrix n n ℂ),
      (∀ i j : n, i ≠ j →
        (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖) <
          ‖A i i‖ * ‖A j j‖) →
      IsUnit A.det) ∧
  -- (17)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ) (α : ℝ),
    0 ≤ α → α ≤ 1 → v ≠ 0 → A.mulVec v = μ • v →
      ∃ i : n, ‖μ - A i i‖ ≤
        (∑ k ∈ Finset.univ.erase i, ‖A i k‖) ^ α *
          (∑ k ∈ Finset.univ.erase i, ‖A k i‖) ^ (1 - α)) ∧
  -- (18)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (α : ℝ),
    0 ≤ α → α ≤ 1 → (A - μ • (1 : Matrix n n ℂ)).det = 0 →
      ∃ i : n, ‖μ - A i i‖ ≤
        (∑ k ∈ Finset.univ.erase i, ‖A i k‖) ^ α *
          (∑ k ∈ Finset.univ.erase i, ‖A k i‖) ^ (1 - α)) ∧
  -- (19)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (α : ℝ),
    0 ≤ α → α ≤ 1 →
    (∀ i : n,
      (∑ k ∈ Finset.univ.erase i, ‖A i k‖) ^ α *
        (∑ k ∈ Finset.univ.erase i, ‖A k i‖) ^ (1 - α) < ‖A i i‖) →
    ∀ v : n → ℂ, v ≠ 0 → A.mulVec v ≠ 0) ∧
  -- (20)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (α : ℝ),
    0 ≤ α → α ≤ 1 →
    (∀ i : n,
      (∑ k ∈ Finset.univ.erase i, ‖A i k‖) ^ α *
        (∑ k ∈ Finset.univ.erase i, ‖A k i‖) ^ (1 - α) < ‖A i i‖) →
    IsUnit A.det) ∧
  -- (21)
  (∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A V Vinv E : Matrix n n ℂ) (d : n → ℂ) (μ : ℂ) (v : n → ℂ),
    A = V * Matrix.diagonal d * Vinv → V * Vinv = 1 → Vinv * V = 1 →
    v ≠ 0 → (A + E).mulVec v = μ • v →
    ∃ i : n, ‖μ - d i‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun r => ∑ j : n, ‖V r j‖) *
        Finset.univ.sup' Finset.univ_nonempty (fun r => ∑ j : n, ‖Vinv r j‖) *
        Finset.univ.sup' Finset.univ_nonempty (fun r => ∑ j : n, ‖E r j‖)) ∧
  -- (22)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (y : n → ℂ),
    Uᴴ * U = 1 → ∑ j : n, ‖(U.mulVec y) j‖ ^ 2 = ∑ j : n, ‖y j‖ ^ 2) ∧
  -- (23)
  (∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A U : Matrix n n ℂ) (d : n → ℂ) (x : n → ℂ) (μ : ℂ),
    Uᴴ * U = 1 → A = U * Matrix.diagonal d * Uᴴ →
    ∃ i : n, ‖μ - d i‖ ^ 2 * (∑ j : n, ‖x j‖ ^ 2) ≤
      ∑ j : n, ‖((A - μ • (1 : Matrix n n ℂ)).mulVec x) j‖ ^ 2) ∧
  -- (24)
  (∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A U : Matrix n n ℂ) (d : n → ℂ) (x : n → ℂ) (μ : ℂ),
    Uᴴ * U = 1 → A = U * Matrix.diagonal d * Uᴴ → x ≠ 0 →
    ∃ i : n, ‖μ - d i‖ ≤
      Real.sqrt (∑ j : n, ‖((A - μ • (1 : Matrix n n ℂ)).mulVec x) j‖ ^ 2) /
        Real.sqrt (∑ j : n, ‖x j‖ ^ 2)) ∧
  -- (25)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    v ≠ 0 → A.mulVec v = μ • v → ∀ i : n,
      (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j) ∧
  -- (26)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ) (v : n → ℂ),
    v ≠ 0 → A.mulVec v = μ • v → (A - μ • (1 : Matrix n n ℂ)).det = 0) ∧
  -- (27)
  (∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (μ : ℂ),
    (A - μ • (1 : Matrix n n ℂ)).det = 0 →
      ∃ v : n → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v)

/-- Explicit componentwise proof that `formal_claim` and `paper_claim` are logically equivalent. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
            h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n _ _ A v; exact h1 A v
    · intro n _ _ A B; exact h2 A B
    · intro n _ _ _; exact h3
    · intro n _ _ A μ v hv hmul; exact h4 A μ v ⟨hv, hmul⟩
    · intro n _ _ A μ v hv hmul; exact h5 A μ v ⟨hv, hmul⟩
    · intro n _ _ A μ hdet; exact h6 A μ hdet
    · intro n _ _ A hdom v hv; exact h7 A hdom v hv
    · intro n _ _ A hdom; exact h8 A hdom
    · intro n _ _ A hdom v hv; exact h9 A hdom v hv
    · intro n _ _ A hdom; exact h10 A hdom
    · intro n _ _ A μ v hv hmul; exact h11 A μ v ⟨hv, hmul⟩
    · intro n _ _ hc A μ v hv hmul; exact h12 hc A μ v ⟨hv, hmul⟩
    · intro n _ _ A z i j hoval; exact h13 A z i j hoval
    · exact h14
    · intro n _ _ hc A hdom v hv; exact h15 hc A hdom v hv
    · intro n _ _ hc A hdom; exact h16 hc A hdom
    · intro n _ _ A μ v α h0 h1α hv hmul; exact h17 A μ v α ⟨h0, h1α⟩ ⟨hv, hmul⟩
    · intro n _ _ A μ α h0 h1α hdet; exact h18 A μ α ⟨h0, h1α⟩ hdet
    · intro n _ _ A α h0 h1α hdom v hv; exact h19 A α ⟨h0, h1α⟩ hdom v hv
    · intro n _ _ A α h0 h1α hdom; exact h20 A α ⟨h0, h1α⟩ hdom
    · intro n _ _ _ A V Vinv E d μ v hA hVV hVV' hv hmul
      exact h21 A V Vinv E d μ v hA hVV hVV' ⟨hv, hmul⟩
    · intro n _ _ U y hU; exact h22 U y hU
    · intro n _ _ _ A U d x μ hU hA; exact h23 A U d x μ hU hA
    · intro n _ _ _ A U d x μ hU hA hx; exact h24 A U d x μ hU hA hx
    · intro n _ _ A μ v hv hmul i; exact h25 A μ v ⟨hv, hmul⟩ i
    · intro n _ _ A μ v hv hmul; exact h26 A μ v ⟨hv, hmul⟩
    · intro n _ _ A μ hdet
      obtain ⟨v, hv⟩ := h27 A μ hdet
      exact ⟨v, hv.1, hv.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
            h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n _ _ A v; exact h1 A v
    · intro n _ _ A B; exact h2 A B
    · intro n _ _ _; exact h3
    · intro n _ _ A μ v heig; exact h4 A μ v heig.1 heig.2
    · intro n _ _ A μ v heig; exact h5 A μ v heig.1 heig.2
    · intro n _ _ A μ hdet; exact h6 A μ hdet
    · intro n _ _ A hdom v hv; exact h7 A hdom v hv
    · intro n _ _ A hdom; exact h8 A hdom
    · intro n _ _ A hdom v hv; exact h9 A hdom v hv
    · intro n _ _ A hdom; exact h10 A hdom
    · intro n _ _ A μ v heig; exact h11 A μ v heig.1 heig.2
    · intro n _ _ hc A μ v heig; exact h12 hc A μ v heig.1 heig.2
    · intro n _ _ A z i j hoval; exact h13 A z i j hoval
    · exact h14
    · intro n _ _ hc A hdom v hv; exact h15 hc A hdom v hv
    · intro n _ _ hc A hdom; exact h16 hc A hdom
    · intro n _ _ A μ v α hα heig; exact h17 A μ v α hα.1 hα.2 heig.1 heig.2
    · intro n _ _ A μ α hα hdet; exact h18 A μ α hα.1 hα.2 hdet
    · intro n _ _ A α hα hdom v hv; exact h19 A α hα.1 hα.2 hdom v hv
    · intro n _ _ A α hα hdom; exact h20 A α hα.1 hα.2 hdom
    · intro n _ _ _ A V Vinv E d μ v hA hVV hVV' heig
      exact h21 A V Vinv E d μ v hA hVV hVV' heig.1 heig.2
    · intro n _ _ U y hU; exact h22 U y hU
    · intro n _ _ _ A U d x μ hU hA; exact h23 A U d x μ hU hA
    · intro n _ _ _ A U d x μ hU hA hx; exact h24 A U d x μ hU hA hx
    · intro n _ _ A μ v heig i; exact h25 A μ v heig.1 heig.2 i
    · intro n _ _ A μ v heig; exact h26 A μ v heig.1 heig.2
    · intro n _ _ A μ hdet
      obtain ⟨v, hv0, hmul⟩ := h27 A μ hdet
      exact ⟨v, hv0, hmul⟩

/-- Machine-checked proof of all 27 conjuncts in `formal_claim`. -/
theorem formal_claim_holds : formal_claim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _ A v; exact vecInfNorm_mulVec_le A v
  · intro n _ _ A B; exact matInfNorm_mul_le A B
  · intro n _ _ _; exact matInfNorm_one
  · intro n _ _ A μ v h; exact gershgorin_row h
  · intro n _ _ A μ v h; exact gershgorin_col h
  · intro n _ _ A μ h; exact gershgorin_det_row_and_col h
  · intro n _ _ A h; exact levy_desplanques_row_ker h
  · intro n _ _ A h; exact levy_desplanques_row_det h
  · intro n _ _ A h; exact levy_desplanques_col_ker h
  · intro n _ _ A h; exact levy_desplanques_col_det h
  · intro n _ _ A μ v h; exact spectral_radius_le_matInfNorm h
  · intro n _ _ hc A μ v h; exact brauer_oval hc h
  · intro n _ _ A z i j h; exact brauer_subset_gershgorin A z i j h
  · exact brauer_strict_sharpness_witness
  · intro n _ _ hc A h; exact brauer_nonsingular_ker hc h
  · intro n _ _ hc A h; exact brauer_nonsingular_det hc h
  · intro n _ _ A μ v α hα h; exact ostrowski_eigenpair hα h
  · intro n _ _ A μ α hα h; exact ostrowski_det hα h
  · intro n _ _ A α hα h; exact ostrowski_nonsingular_ker hα h
  · intro n _ _ A α hα h; exact ostrowski_nonsingular_det hα h
  · intro n _ _ _ A V Vinv E d μ v hA hVV hVV' h; exact bauer_fike hA hVV hVV' h
  · intro n _ _ U y hU; exact unitary_l2_sq_eq hU y
  · intro n _ _ _ A U d x μ hU hA; exact normal_residual_enclosure_sq hU hA x μ
  · intro n _ _ _ A U d x μ hU hA hx; exact normal_residual_enclosure hU hA hx μ
  · intro n _ _ A μ v h i; exact eigenpair_row_eq h i
  · intro n _ _ A μ v h; exact det_sub_smul_eq_zero_of_isEigenpair h
  · intro n _ _ A μ h; exact exists_isEigenpair_of_det_sub_smul_eq_zero h

/-- Certified transport of `formal_claim_holds` across `intended_correspondence`. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end SpectralLoc
