module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, Mark Carpenter, and
Jan Nordström, "A superconvergent stencil-adaptive SBP-SAT finite difference scheme",
arXiv:2307.14034 (v1), https://arxiv.org/abs/2307.14034. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14034.SBP42Stencil
public import Papers.arxiv_2307_14034.SequentialLeastSquares

/-!
# Conventional and Adaptive SBP(4,2) Stencil Optimization

Formalization of exact quadratic polynomial accuracy of the conventional SBP(4,2) stencil, its
three-stage sequential least-squares characterization, the three-stage sequential least-squares
adaptive SBP operator, quadratic recovery, a concrete non-consistency witness, and end-to-end
piecewise-adaptive multi-block SBP-SAT energy stability.

## Main declarations

- `Papers.arxiv_2307_14034`:
  - `sbp42ConventionalParams`, `sbp42ConventionalStiffness`, `sbp42ConventionalStages`,
    `sbp42ConventionalStiffness_mulVec_one`, `sbp42ConventionalStiffness_mulVec_grid`,
    `sbp42ConventionalStiffness_mulVec_gridSq`, `isConsistentSBPOperator_sbp42Conventional`,
    `sbp42ConventionalParams_mem_seqLeastSquaresSet`,
    `mem_seqLeastSquaresSet_sbp42ConventionalStages_iff`.
  - `sbp42AdaptiveStages`, `sbp42AdaptiveParams`, `sbp42AdaptiveStiffness`,
    `sbp42AdaptiveParams_mem_seqLeastSquaresSet`, `isSBPOperator_sbp42Adaptive`,
    `isDiagSBPOperator_sbp42Adaptive`, `isConsistentSBPOperator_sbp42Adaptive_of_quadratic`,
    `not_isConsistentSBPOperator_sbp42Adaptive_witness`, `reoptTime`, `reoptTime_def`,
    `reoptTime_castSucc_le_succ`, `totalDiscreteEnergy_le_of_adaptive_sbp42`,
    `totalDiscreteEnergy_le_of_adaptive_sbp42_reoptSchedule`.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2307.14034v1`):
  - **Section 2 (line 147)**: `totalDiscreteEnergy_le_of_adaptive_sbp42` (constant-`P` stability
    across possibly inconsistent adaptive stencil updates).
  - **Section 3 (lines 171–180)**: `sbp42ConventionalParams`, `sbp42ConventionalStiffness`,
    `sbp42ConventionalStiffness_mulVec_one`, `sbp42ConventionalStiffness_mulVec_grid`,
    `sbp42ConventionalStiffness_mulVec_gridSq`, `isConsistentSBPOperator_sbp42Conventional`.
  - **Section 3 (lines 185–195)**: `sbp42ConventionalStages`,
    `sbp42ConventionalParams_mem_seqLeastSquaresSet`,
    `mem_seqLeastSquaresSet_sbp42ConventionalStages_iff`.
  - **Section 3 (lines 197–207)**: `sbp42AdaptiveStages`, `sbp42AdaptiveParams`,
    `sbp42AdaptiveStiffness`, `sbp42AdaptiveParams_mem_seqLeastSquaresSet`,
    `isSBPOperator_sbp42Adaptive`, `isConsistentSBPOperator_sbp42Adaptive_of_quadratic`,
    `not_isConsistentSBPOperator_sbp42Adaptive_witness`.
  - **Section 4 (line 217)**: `reoptTime`,
    `totalDiscreteEnergy_le_of_adaptive_sbp42_reoptSchedule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14034

open NumericalAnalysis.SummationByParts
open Matrix
open scoped Matrix

/-! ### 1. Conventional SBP(4,2) Stencil and Three-Stage Quadratic Exactness -/

section ConventionalSBP42

/-- Conventional SBP(4,2) stencil parameter vector:
`(q_{0,1}, q_{0,2}, q_{1,2}, q_{0,3}, q_{1,3}, q_{2,3}) = (59/96, -1/12, 59/96, -1/32, 0, 59/96)`
on both boundaries and `(a_1, a_2) = (2/3, -1/12)` in the interior. -/
noncomputable def sbp42ConventionalParams : Fin 14 → ℝ :=
  ![59 / 96, -(1 / 12), 59 / 96, -(1 / 32), 0, 59 / 96,
    2 / 3, -(1 / 12),
    59 / 96, -(1 / 12), 59 / 96, -(1 / 32), 0, 59 / 96]

theorem sbp42ConventionalParams_def :
    sbp42ConventionalParams =
      ![59 / 96, -(1 / 12), 59 / 96, -(1 / 32), 0, 59 / 96,
        2 / 3, -(1 / 12),
        59 / 96, -(1 / 12), 59 / 96, -(1 / 32), 0, 59 / 96] := rfl

/-- Conventional SBP(4,2) stiffness matrix `Q_{SBP(4,2)} = Q(w_{SBP(4,2)})`. -/
noncomputable def sbp42ConventionalStiffness (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  sbp42StiffnessMatrix sbp42ConventionalParams

theorem sbp42ConventionalStiffness_def (N : ℕ) :
    sbp42ConventionalStiffness N = sbp42StiffnessMatrix sbp42ConventionalParams := rfl

/-- Conventional SBP(4,2) differentiates constants without error: `Q_{SBP(4,2)} 1 = 0`. -/
theorem sbp42ConventionalStiffness_mulVec_one {N : ℕ} (hN : 7 ≤ N) :
    sbp42ConventionalStiffness N *ᵥ 1 = 0 := by
  ext i
  rw [sbp42ConventionalStiffness_def, sbp42StiffnessMatrix_mulVec_apply hN]
  simp only [Pi.one_apply, Pi.zero_apply, sbp42ConventionalParams_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> norm_num

/-- Conventional SBP(4,2) differentiates linear functions without error on any uniform grid:
`Q_{SBP(4,2)} x = P 1`. -/
theorem sbp42ConventionalStiffness_mulVec_grid {N : ℕ} (hN : 7 ≤ N) (x₀ dx : ℝ) :
    sbp42ConventionalStiffness N *ᵥ uniformGrid N x₀ dx = sbp42NormMatrix N dx *ᵥ 1 := by
  ext i
  rw [sbp42ConventionalStiffness_def, sbp42StiffnessMatrix_mulVec_apply hN]
  simp only [uniformGrid_apply, sbp42NormMatrix_def, Matrix.mulVec_diagonal,
    sbp42DiagWeights_def, Pi.one_apply, mul_one, sbp42ConventionalParams_def]
  have hcast5 : ((N - 5 : ℕ) : ℝ) = (N : ℝ) - 5 := Nat.cast_sub (by omega)
  have hcast4 : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := Nat.cast_sub (by omega)
  have hcast3 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := Nat.cast_sub (by omega)
  have hcast2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega)
  have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ N by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_add, hcast5, hcast4,
    hcast3, hcast2, hcast1]
  split_ifs <;> first | omega | (
    try (have him2 : ((i.1 - 2 : ℕ) : ℝ) = (i.1 : ℝ) - 2 := Nat.cast_sub (by omega)
         have him1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
           simpa using Nat.cast_sub (show 1 ≤ i.1 by omega)
         rw [him2, him1])
    norm_num
    ring)

/-- Conventional SBP(4,2) differentiates quadratic polynomials without error on any uniform grid:
`Q_{SBP(4,2)} (x^2) = P (2 x)`. -/
theorem sbp42ConventionalStiffness_mulVec_gridSq {N : ℕ} (hN : 7 ≤ N) (x₀ dx : ℝ) :
    sbp42ConventionalStiffness N *ᵥ gridSq (uniformGrid N x₀ dx) =
      sbp42NormMatrix N dx *ᵥ ((2 : ℝ) • uniformGrid N x₀ dx) := by
  ext i
  rw [sbp42ConventionalStiffness_def, sbp42StiffnessMatrix_mulVec_apply hN]
  simp only [gridSq_apply, uniformGrid_apply, sbp42NormMatrix_def, Matrix.mulVec_diagonal,
    sbp42DiagWeights_def, Pi.smul_apply, smul_eq_mul, sbp42ConventionalParams_def]
  have hcast5 : ((N - 5 : ℕ) : ℝ) = (N : ℝ) - 5 := Nat.cast_sub (by omega)
  have hcast4 : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := Nat.cast_sub (by omega)
  have hcast3 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := Nat.cast_sub (by omega)
  have hcast2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega)
  have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ N by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_add, hcast5, hcast4,
    hcast3, hcast2, hcast1]
  split_ifs <;> first | omega | (
    try (have hi_eq : (i.1 : ℝ) = 0 := by exact_mod_cast (by omega : i.1 = 0)
         rw [hi_eq])
    try (have hi_eq : (i.1 : ℝ) = 1 := by exact_mod_cast (by omega : i.1 = 1)
         rw [hi_eq])
    try (have hi_eq : (i.1 : ℝ) = 2 := by exact_mod_cast (by omega : i.1 = 2)
         rw [hi_eq])
    try (have hi_eq : (i.1 : ℝ) = 3 := by exact_mod_cast (by omega : i.1 = 3)
         rw [hi_eq])
    try (have hi_eq : (i.1 : ℝ) = (N : ℝ) - 3 := by
           have h : (i.1 : ℝ) + 3 = (N : ℝ) := by exact_mod_cast (by omega : i.1 + 3 = N)
           linarith
         rw [hi_eq])
    try (have hi_eq : (i.1 : ℝ) = (N : ℝ) - 2 := by
           have h : (i.1 : ℝ) + 2 = (N : ℝ) := by exact_mod_cast (by omega : i.1 + 2 = N)
           linarith
         rw [hi_eq])
    try (have hi_eq : (i.1 : ℝ) = (N : ℝ) - 1 := by
           have h : (i.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : i.1 + 1 = N)
           linarith
         rw [hi_eq])
    try (have hi_eq : (i.1 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : i.1 = N)
         rw [hi_eq])
    try (have him2 : ((i.1 - 2 : ℕ) : ℝ) = (i.1 : ℝ) - 2 := Nat.cast_sub (by omega)
         have him1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
           simpa using Nat.cast_sub (show 1 ≤ i.1 by omega)
         rw [him2, him1])
    norm_num
    ring)

/-- For `7 ≤ N` and `0 < dx`, `(sbp42NormMatrix N dx, sbp42ConventionalStiffness N)` is a
consistent SBP operator on `uniformGrid N x₀ dx`. -/
theorem isConsistentSBPOperator_sbp42Conventional {N : ℕ} (hN : 7 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (x₀ : ℝ) :
    IsConsistentSBPOperator (uniformGrid N x₀ dx) (sbp42NormMatrix N dx)
      (sbp42ConventionalStiffness N) := by
  have hSBP : IsSBPOperator (sbp42NormMatrix N dx) (sbp42ConventionalStiffness N) :=
    isSBPOperator_sbp42 (by omega) hdx _
  refine ⟨hSBP, ?_, ?_⟩
  · rw [sbpDiffMatrix_def, ← Matrix.mulVec_mulVec, sbp42ConventionalStiffness_mulVec_one hN,
      Matrix.mulVec_zero]
  · rw [sbpDiffMatrix_def, ← Matrix.mulVec_mulVec, sbp42ConventionalStiffness_mulVec_grid hN,
      Matrix.mulVec_mulVec]
    have hdet : IsUnit (sbp42NormMatrix N dx).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hSBP.isUnit
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- The three-stage sequential least-squares problem defining conventional SBP(4,2):
first `A(1) w = b(1, 0)`, then `A(x) w = b(x, 1)`, then `A(x^2) w = b(x^2, 2x)`. -/
noncomputable def sbp42ConventionalStages (N : ℕ) (x₀ dx : ℝ) :
    List (Matrix (Fin (N + 1)) (Fin 14) ℝ × EuclideanSpace ℝ (Fin (N + 1))) :=
  let x := uniformGrid N x₀ dx
  [(sbp42DesignMatrix 1, WithLp.toLp 2 (sbp42RhsVec dx 1 0)),
   (sbp42DesignMatrix x, WithLp.toLp 2 (sbp42RhsVec dx x 1)),
   (sbp42DesignMatrix (gridSq x), WithLp.toLp 2 (sbp42RhsVec dx (gridSq x) ((2 : ℝ) • x)))]

theorem sbp42ConventionalStages_def (N : ℕ) (x₀ dx : ℝ) :
    sbp42ConventionalStages N x₀ dx =
      let x := uniformGrid N x₀ dx
      [(sbp42DesignMatrix 1, WithLp.toLp 2 (sbp42RhsVec dx 1 0)),
       (sbp42DesignMatrix x, WithLp.toLp 2 (sbp42RhsVec dx x 1)),
       (sbp42DesignMatrix (gridSq x), WithLp.toLp 2 (sbp42RhsVec dx (gridSq x) ((2 : ℝ) • x)))] :=
  rfl

private lemma sbp42ConventionalParams_solves_stages {N : ℕ} (hN : 7 ≤ N) (x₀ dx : ℝ) :
    ∀ s ∈ sbp42ConventionalStages N x₀ dx,
      s.1.toEuclideanLin (WithLp.toLp 2 sbp42ConventionalParams) = s.2 := by
  intro s hs
  rw [sbp42ConventionalStages_def] at hs
  dsimp only at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · rw [toEuclideanLin_toLp_eq_toLp_iff]
    have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx 1 0 sbp42ConventionalParams
    rw [← sbp42ConventionalStiffness_def, sbp42ConventionalStiffness_mulVec_one hN,
      Matrix.mulVec_zero, sub_self] at h
    exact sub_eq_zero.mp h.symm
  · rw [toEuclideanLin_toLp_eq_toLp_iff]
    have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx (uniformGrid N x₀ dx) 1
      sbp42ConventionalParams
    rw [← sbp42ConventionalStiffness_def, sbp42ConventionalStiffness_mulVec_grid hN, sub_self] at h
    exact sub_eq_zero.mp h.symm
  · rw [toEuclideanLin_toLp_eq_toLp_iff]
    have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx (gridSq (uniformGrid N x₀ dx))
      ((2 : ℝ) • uniformGrid N x₀ dx) sbp42ConventionalParams
    rw [← sbp42ConventionalStiffness_def, sbp42ConventionalStiffness_mulVec_gridSq hN,
      sub_self] at h
    exact sub_eq_zero.mp h.symm

/-- `sbp42ConventionalParams` lies in the three-stage sequential least-squares solution set
`seqLeastSquaresSet (sbp42ConventionalStages N x₀ dx)` for every `7 ≤ N` and `x₀, dx ∈ ℝ`. -/
theorem sbp42ConventionalParams_mem_seqLeastSquaresSet {N : ℕ} (hN : 7 ≤ N) (x₀ dx : ℝ) :
    WithLp.toLp 2 sbp42ConventionalParams ∈
      seqLeastSquaresSet (sbp42ConventionalStages N x₀ dx) :=
  mem_seqLeastSquaresSet_of_forall_toEuclideanLin_eq
    (sbp42ConventionalParams_solves_stages hN x₀ dx)

/-- Every solution of the conventional three-stage sequential least-squares problem differentiates
`1`, `x`, and `x^2` without error for `7 ≤ N`. -/
theorem mem_seqLeastSquaresSet_sbp42ConventionalStages_iff {N : ℕ} (hN : 7 ≤ N) (x₀ dx : ℝ)
    (w : Fin 14 → ℝ) :
    WithLp.toLp 2 w ∈ seqLeastSquaresSet (sbp42ConventionalStages N x₀ dx) ↔
      (sbp42StiffnessMatrix w : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) *ᵥ 1 = 0 ∧
      sbp42StiffnessMatrix w *ᵥ uniformGrid N x₀ dx = sbp42NormMatrix N dx *ᵥ 1 ∧
      sbp42StiffnessMatrix w *ᵥ gridSq (uniformGrid N x₀ dx) =
        sbp42NormMatrix N dx *ᵥ ((2 : ℝ) • uniformGrid N x₀ dx) := by
  have hex : ∃ w₀ : EuclideanSpace ℝ (Fin 14),
      ∀ s ∈ sbp42ConventionalStages N x₀ dx, s.1.toEuclideanLin w₀ = s.2 :=
    ⟨WithLp.toLp 2 sbp42ConventionalParams, sbp42ConventionalParams_solves_stages hN x₀ dx⟩
  rw [mem_seqLeastSquaresSet_iff_forall_toEuclideanLin_eq hex, sbp42ConventionalStages_def]
  dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    toEuclideanLin_toLp_eq_toLp_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx 1 0 w
    rw [Matrix.mulVec_zero, sub_zero] at h
    rw [← sub_eq_zero, ← h]
  · have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx (uniformGrid N x₀ dx) 1 w
    rw [← sub_eq_zero, ← h, sub_eq_zero]
  · have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx (gridSq (uniformGrid N x₀ dx))
      ((2 : ℝ) • uniformGrid N x₀ dx) w
    rw [← sub_eq_zero, ← h, sub_eq_zero]

end ConventionalSBP42

/-! ### 2. Adaptive SBP(4,2) Sequential Least-Squares Stencil and Stability -/

section AdaptiveSBP42

/-- The three-stage sequential least-squares problem defining the stencil-adaptive SBP operator
for grid function `u` and derivative approximation `v`:
1. minimize `‖Q(w) u - P v‖₂`,
2. subject to (1), minimize `‖Q(w) 1‖₂`,
3. subject to (1)–(2), minimize `‖Q(w) x - P 1‖₂`. -/
noncomputable def sbp42AdaptiveStages {N : ℕ} (x₀ dx : ℝ) (u v : Fin (N + 1) → ℝ) :
    List (Matrix (Fin (N + 1)) (Fin 14) ℝ × EuclideanSpace ℝ (Fin (N + 1))) :=
  let x := uniformGrid N x₀ dx
  [(sbp42DesignMatrix u, WithLp.toLp 2 (sbp42RhsVec dx u v)),
   (sbp42DesignMatrix 1, WithLp.toLp 2 (sbp42RhsVec dx 1 0)),
   (sbp42DesignMatrix x, WithLp.toLp 2 (sbp42RhsVec dx x 1))]

theorem sbp42AdaptiveStages_def {N : ℕ} (x₀ dx : ℝ) (u v : Fin (N + 1) → ℝ) :
    sbp42AdaptiveStages x₀ dx u v =
      let x := uniformGrid N x₀ dx
      [(sbp42DesignMatrix u, WithLp.toLp 2 (sbp42RhsVec dx u v)),
       (sbp42DesignMatrix 1, WithLp.toLp 2 (sbp42RhsVec dx 1 0)),
       (sbp42DesignMatrix x, WithLp.toLp 2 (sbp42RhsVec dx x 1))] := rfl

/-- Canonical minimum-norm parameter vector `w_{adapt}(u, v) ∈ ℝ^{14}` solving the three-stage
sequential least-squares problem `sbp42AdaptiveStages x₀ dx u v`. -/
noncomputable def sbp42AdaptiveParams {N : ℕ} (x₀ dx : ℝ) (u v : Fin (N + 1) → ℝ) :
    Fin 14 → ℝ :=
  (seqLeastSquaresMinNorm (sbp42AdaptiveStages x₀ dx u v)).ofLp

theorem sbp42AdaptiveParams_def {N : ℕ} (x₀ dx : ℝ) (u v : Fin (N + 1) → ℝ) :
    sbp42AdaptiveParams x₀ dx u v =
      (seqLeastSquaresMinNorm (sbp42AdaptiveStages x₀ dx u v)).ofLp := rfl

/-- Adaptive SBP(4,2) stiffness matrix `Q_{adapt}(u, v) = Q(w_{adapt}(u, v))`. -/
noncomputable def sbp42AdaptiveStiffness {N : ℕ} (x₀ dx : ℝ) (u v : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  sbp42StiffnessMatrix (sbp42AdaptiveParams x₀ dx u v)

theorem sbp42AdaptiveStiffness_def {N : ℕ} (x₀ dx : ℝ) (u v : Fin (N + 1) → ℝ) :
    sbp42AdaptiveStiffness x₀ dx u v =
      sbp42StiffnessMatrix (sbp42AdaptiveParams x₀ dx u v) := rfl

/-- For every `N`, `x₀`, `dx`, `u`, and `v`, `sbp42AdaptiveParams x₀ dx u v` belongs to the
three-stage sequential least-squares solution set `seqLeastSquaresSet (sbp42AdaptiveStages ...)`. -/
theorem sbp42AdaptiveParams_mem_seqLeastSquaresSet {N : ℕ} (x₀ dx : ℝ)
    (u v : Fin (N + 1) → ℝ) :
    WithLp.toLp 2 (sbp42AdaptiveParams x₀ dx u v) ∈
      seqLeastSquaresSet (sbp42AdaptiveStages x₀ dx u v) := by
  rw [sbp42AdaptiveParams_def, WithLp.toLp_ofLp]
  exact seqLeastSquaresMinNorm_mem _

/-- For every `1 ≤ N`, `0 < dx`, and arbitrary grid vectors `u, v`, the adaptive operator
`(sbp42NormMatrix N dx, sbp42AdaptiveStiffness x₀ dx u v)` satisfies the summation-by-parts
property. -/
theorem isSBPOperator_sbp42Adaptive {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (x₀ : ℝ) (u v : Fin (N + 1) → ℝ) :
    IsSBPOperator (sbp42NormMatrix N dx) (sbp42AdaptiveStiffness x₀ dx u v) :=
  isSBPOperator_sbp42 hN hdx _

/-- Diagonal-norm specialization of `isSBPOperator_sbp42Adaptive`. -/
theorem isDiagSBPOperator_sbp42Adaptive {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (x₀ : ℝ) (u v : Fin (N + 1) → ℝ) :
    IsDiagSBPOperator (sbp42DiagWeights N dx) (sbp42AdaptiveStiffness x₀ dx u v) :=
  isDiagSBPOperator_sbp42 hN hdx _

/-- Quadratic recovery: if `u` and `v` are the nodal values and exact derivative of a quadratic
polynomial `c₀ + c₁ x + c₂ x^2` on `uniformGrid N x₀ dx` (`7 ≤ N`, `0 < dx`), then the adaptive
SBP operator is consistent and differentiates `u` without error. -/
theorem isConsistentSBPOperator_sbp42Adaptive_of_quadratic {N : ℕ} (hN : 7 ≤ N) {dx : ℝ}
    (hdx : 0 < dx) (x₀ c₀ c₁ c₂ : ℝ) :
    let x := uniformGrid N x₀ dx
    let u : Fin (N + 1) → ℝ := fun i ↦ c₀ + c₁ * x i + c₂ * (x i) ^ 2
    let v : Fin (N + 1) → ℝ := fun i ↦ c₁ + 2 * c₂ * x i
    IsConsistentSBPOperator x (sbp42NormMatrix N dx) (sbp42AdaptiveStiffness x₀ dx u v) ∧
      sbpDiffMatrix (sbp42NormMatrix N dx) (sbp42AdaptiveStiffness x₀ dx u v) *ᵥ u = v := by
  intro x u v
  have hQ0 : sbp42ConventionalStiffness N *ᵥ (1 : Fin (N + 1) → ℝ) = 0 :=
    sbp42ConventionalStiffness_mulVec_one hN
  have hQx : sbp42ConventionalStiffness N *ᵥ x = sbp42NormMatrix N dx *ᵥ 1 :=
    sbp42ConventionalStiffness_mulVec_grid hN x₀ dx
  have hQx2 : sbp42ConventionalStiffness N *ᵥ gridSq x =
      sbp42NormMatrix N dx *ᵥ ((2 : ℝ) • x) :=
    sbp42ConventionalStiffness_mulVec_gridSq hN x₀ dx
  have hQu : sbp42ConventionalStiffness N *ᵥ u = sbp42NormMatrix N dx *ᵥ v := by
    have hu_decomp : u = c₀ • (1 : Fin (N + 1) → ℝ) + c₁ • x + c₂ • gridSq x := by
      ext i
      simp [u, gridSq_apply]
    have hv_decomp : v = c₁ • (1 : Fin (N + 1) → ℝ) + c₂ • ((2 : ℝ) • x) := by
      ext i
      simp [v]
      ring
    rw [hu_decomp, hv_decomp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hQ0, hQx, hQx2, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      smul_zero, zero_add]
  have hex : ∃ w₀ : EuclideanSpace ℝ (Fin 14),
      ∀ s ∈ sbp42AdaptiveStages x₀ dx u v, s.1.toEuclideanLin w₀ = s.2 := by
    refine ⟨WithLp.toLp 2 sbp42ConventionalParams, fun s hs ↦ ?_⟩
    rw [sbp42AdaptiveStages_def] at hs
    dsimp only at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · rw [toEuclideanLin_toLp_eq_toLp_iff]
      have h := sbp42StiffnessMatrix_mulVec_sub_eq dx u v sbp42ConventionalParams
      rw [← sbp42ConventionalStiffness_def, hQu, sub_self] at h
      exact sub_eq_zero.mp h.symm
    · rw [toEuclideanLin_toLp_eq_toLp_iff]
      have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx 1 0 sbp42ConventionalParams
      rw [← sbp42ConventionalStiffness_def, hQ0, Matrix.mulVec_zero, sub_self] at h
      exact sub_eq_zero.mp h.symm
    · rw [toEuclideanLin_toLp_eq_toLp_iff]
      have h := sbp42StiffnessMatrix_mulVec_sub_eq dx x 1 sbp42ConventionalParams
      rw [← sbp42ConventionalStiffness_def, hQx, sub_self] at h
      exact sub_eq_zero.mp h.symm
  have hmem := sbp42AdaptiveParams_mem_seqLeastSquaresSet x₀ dx u v
  have hall := (mem_seqLeastSquaresSet_iff_forall_toEuclideanLin_eq hex).mp hmem
  have h1 : sbp42AdaptiveStiffness x₀ dx u v *ᵥ u = sbp42NormMatrix N dx *ᵥ v := by
    have hs := hall (sbp42DesignMatrix u, WithLp.toLp 2 (sbp42RhsVec dx u v))
      (by simp [sbp42AdaptiveStages_def])
    rw [toEuclideanLin_toLp_eq_toLp_iff] at hs
    have h := sbp42StiffnessMatrix_mulVec_sub_eq dx u v (sbp42AdaptiveParams x₀ dx u v)
    rw [hs, sub_self, sub_eq_zero] at h
    exact h
  have h2 : sbp42AdaptiveStiffness x₀ dx u v *ᵥ 1 = 0 := by
    have hs := hall (sbp42DesignMatrix 1, WithLp.toLp 2 (sbp42RhsVec dx 1 0))
      (by simp [sbp42AdaptiveStages_def])
    rw [toEuclideanLin_toLp_eq_toLp_iff] at hs
    have h := sbp42StiffnessMatrix_mulVec_sub_eq (N := N) dx 1 0 (sbp42AdaptiveParams x₀ dx u v)
    rw [hs, sub_self, Matrix.mulVec_zero, sub_zero] at h
    exact h
  have h3 : sbp42AdaptiveStiffness x₀ dx u v *ᵥ x = sbp42NormMatrix N dx *ᵥ 1 := by
    have hs := hall (sbp42DesignMatrix x, WithLp.toLp 2 (sbp42RhsVec dx x 1))
      (by simp [sbp42AdaptiveStages_def, x])
    rw [toEuclideanLin_toLp_eq_toLp_iff] at hs
    have h := sbp42StiffnessMatrix_mulVec_sub_eq dx x 1 (sbp42AdaptiveParams x₀ dx u v)
    rw [hs, sub_self, sub_eq_zero] at h
    exact h
  have hSBP := isSBPOperator_sbp42Adaptive (by omega) hdx x₀ u v
  have hdet : IsUnit (sbp42NormMatrix N dx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSBP.isUnit
  refine ⟨⟨hSBP, ?_, ?_⟩, ?_⟩
  · rw [sbpDiffMatrix_def, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]
  · rw [sbpDiffMatrix_def, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [sbpDiffMatrix_def, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Concrete non-consistency witness for the adaptive SBP(4,2) operator: on `N = 7`, `x₀ = 0`,
`dx = 1` with `u = v = Pi.single 0 1`, `(sbp42NormMatrix 7 1, sbp42AdaptiveStiffness 0 1 u u)` is a
valid SBP operator that fails consistency (`D 1 ≠ 0`). -/
theorem not_isConsistentSBPOperator_sbp42Adaptive_witness :
    let u : Fin 8 → ℝ := Pi.single 0 1
    IsSBPOperator (sbp42NormMatrix 7 1) (sbp42AdaptiveStiffness 0 1 u u) ∧
      ¬ IsConsistentSBPOperator (uniformGrid 7 0 1) (sbp42NormMatrix 7 1)
        (sbp42AdaptiveStiffness 0 1 u u) := by
  intro u
  refine ⟨isSBPOperator_sbp42Adaptive (by omega) zero_lt_one 0 u u, fun hcons ↦ ?_⟩
  have hQ1 : sbp42AdaptiveStiffness 0 1 u u *ᵥ 1 = 0 := hcons.q_mulVec_one
  have hrow0 : (sbp42AdaptiveStiffness 0 1 u u *ᵥ 1) ⟨0, by omega⟩ = 0 :=
    congr_fun hQ1 ⟨0, by omega⟩
  rw [sbp42AdaptiveStiffness_def, sbp42StiffnessMatrix_mulVec_zero (by omega)] at hrow0
  simp only [Pi.one_apply, mul_one] at hrow0
  have hmem := sbp42AdaptiveParams_mem_seqLeastSquaresSet (N := 7) 0 1 u u
  rw [sbp42AdaptiveStages_def, mem_seqLeastSquaresSet_three_iff] at hmem
  have hls1 := hmem.1 (WithLp.toLp 2 0)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hls1
  rw [← norm_sbp42Residual_eq, ← norm_sbp42Residual_eq] at hsq
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply] at hsq
  have hdiff :
      ∑ i : Fin 8,
        (((sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) i -
            (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2 -
          ((sbp42StiffnessMatrix 0 *ᵥ u) i - (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2) ≤ 0 := by
    rw [Finset.sum_sub_distrib, sub_nonpos]
    exact hsq
  have hrow1 :
      (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) ⟨1, by omega⟩ -
        (sbp42NormMatrix 7 1 *ᵥ u) ⟨1, by omega⟩ = -(sbp42AdaptiveParams 0 1 u u 0) := by
    rw [sbp42StiffnessMatrix_mulVec_one_idx (by omega)]
    simp only [sbp42NormMatrix_def, Matrix.mulVec_diagonal, sbp42DiagWeights_def, u,
      Pi.single_apply, Fin.ext_iff]
    norm_num
  have hrow2 :
      (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) ⟨2, by omega⟩ -
        (sbp42NormMatrix 7 1 *ᵥ u) ⟨2, by omega⟩ = -(sbp42AdaptiveParams 0 1 u u 1) := by
    rw [sbp42StiffnessMatrix_mulVec_two (by omega)]
    simp only [sbp42NormMatrix_def, Matrix.mulVec_diagonal, sbp42DiagWeights_def, u,
      Pi.single_apply, Fin.ext_iff]
    norm_num
  have hrow3 :
      (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) ⟨3, by omega⟩ -
        (sbp42NormMatrix 7 1 *ᵥ u) ⟨3, by omega⟩ = -(sbp42AdaptiveParams 0 1 u u 3) := by
    rw [sbp42StiffnessMatrix_mulVec_three (by omega)]
    simp only [sbp42NormMatrix_def, Matrix.mulVec_diagonal, sbp42DiagWeights_def, u,
      Pi.single_apply, Fin.ext_iff]
    norm_num
  have h0eq :
      (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) ⟨0, by omega⟩ -
        (sbp42NormMatrix 7 1 *ᵥ u) ⟨0, by omega⟩ =
        (sbp42StiffnessMatrix 0 *ᵥ u) ⟨0, by omega⟩ -
          (sbp42NormMatrix 7 1 *ᵥ u) ⟨0, by omega⟩ := by
    rw [sbp42StiffnessMatrix_mulVec_zero (by omega), sbp42StiffnessMatrix_mulVec_zero (by omega)]
    simp only [u, Pi.single_apply, Fin.ext_iff]
    norm_num
  let S4 : Finset (Fin 8) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have hsum_expand :
      ∑ i : Fin 8,
        (((sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) i -
            (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2 -
          ((sbp42StiffnessMatrix 0 *ᵥ u) i - (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2) =
        (sbp42AdaptiveParams 0 1 u u 0) ^ 2 +
        (sbp42AdaptiveParams 0 1 u u 1) ^ 2 +
        (sbp42AdaptiveParams 0 1 u u 3) ^ 2 +
        ∑ i ∈ Finset.univ \ S4,
          (((sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) i -
              (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2 -
            ((sbp42StiffnessMatrix 0 *ᵥ u) i - (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2) := by
    rw [(Finset.sum_sdiff (Finset.subset_univ S4)).symm.trans (add_comm _ _)]
    congr 1
    dsimp [S4]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    have h0eq' :
        (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) 0 -
          (sbp42NormMatrix 7 1 *ᵥ u) 0 =
          (sbp42StiffnessMatrix 0 *ᵥ u) 0 - (sbp42NormMatrix 7 1 *ᵥ u) 0 := h0eq
    have hrow1' :
        (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) 1 -
          (sbp42NormMatrix 7 1 *ᵥ u) 1 = -(sbp42AdaptiveParams 0 1 u u 0) := hrow1
    have hrow2' :
        (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) 2 -
          (sbp42NormMatrix 7 1 *ᵥ u) 2 = -(sbp42AdaptiveParams 0 1 u u 1) := hrow2
    have hrow3' :
        (sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) 3 -
          (sbp42NormMatrix 7 1 *ᵥ u) 3 = -(sbp42AdaptiveParams 0 1 u u 3) := hrow3
    rw [h0eq', sub_self, zero_add, hrow1', hrow2', hrow3', neg_sq]
    have hQ0_1 : (sbp42StiffnessMatrix 0 *ᵥ u) 1 = 0 := by
      rw [show (1 : Fin 8) = ⟨1, by omega⟩ from rfl, sbp42StiffnessMatrix_mulVec_one_idx (by omega)]
      simp [u, Fin.ext_iff]
    have hQ0_2 : (sbp42StiffnessMatrix 0 *ᵥ u) 2 = 0 := by
      rw [show (2 : Fin 8) = ⟨2, by omega⟩ from rfl, sbp42StiffnessMatrix_mulVec_two (by omega)]
      simp [u, Fin.ext_iff]
    have hQ0_3 : (sbp42StiffnessMatrix 0 *ᵥ u) 3 = 0 := by
      rw [show (3 : Fin 8) = ⟨3, by omega⟩ from rfl, sbp42StiffnessMatrix_mulVec_three (by omega)]
      simp [u, Fin.ext_iff]
    have hP_1 : (sbp42NormMatrix 7 1 *ᵥ u) 1 = 0 := by
      simp [sbp42NormMatrix_def, Matrix.mulVec_diagonal, u]
    have hP_2 : (sbp42NormMatrix 7 1 *ᵥ u) 2 = 0 := by
      simp [sbp42NormMatrix_def, Matrix.mulVec_diagonal, u, Fin.ext_iff]
    have hP_3 : (sbp42NormMatrix 7 1 *ᵥ u) 3 = 0 := by
      simp [sbp42NormMatrix_def, Matrix.mulVec_diagonal, u, Fin.ext_iff]
    rw [hQ0_1, hQ0_2, hQ0_3, hP_1, hP_2, hP_3]
    ring
  have htail_nonneg :
      0 ≤ ∑ i ∈ Finset.univ \ S4,
        (((sbp42StiffnessMatrix (sbp42AdaptiveParams 0 1 u u) *ᵥ u) i -
            (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2 -
          ((sbp42StiffnessMatrix 0 *ᵥ u) i - (sbp42NormMatrix 7 1 *ᵥ u) i) ^ 2) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    simp only [S4, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff] at hi
    have hi4 : 4 ≤ i.1 := by omega
    have hi7 : i.1 ≤ 7 := Nat.lt_succ_iff.mp i.2
    have hPi : (sbp42NormMatrix 7 1 *ᵥ u) i = 0 := by
      simp only [sbp42NormMatrix_def, Matrix.mulVec_diagonal, u, Pi.single_apply, Fin.ext_iff]
      have hne : i.1 ≠ 0 := by omega
      simp [hne]
    have hQi : (sbp42StiffnessMatrix 0 *ᵥ u) i = 0 := by
      by_cases h4 : i.1 = 4
      · rw [show i = ⟨4, by omega⟩ from Fin.ext h4,
          sbp42StiffnessMatrix_mulVec_sub_three (by omega)]
        simp [u, Fin.ext_iff]
      · by_cases h5 : i.1 = 5
        · rw [show i = ⟨5, by omega⟩ from Fin.ext h5,
            sbp42StiffnessMatrix_mulVec_sub_two (by omega)]
          simp [u, Fin.ext_iff]
        · by_cases h6 : i.1 = 6
          · rw [show i = ⟨6, by omega⟩ from Fin.ext h6,
              sbp42StiffnessMatrix_mulVec_sub_one (by omega)]
            simp [u, Fin.ext_iff]
          · have h7 : i.1 = 7 := by omega
            rw [show i = ⟨7, by omega⟩ from Fin.ext h7,
              sbp42StiffnessMatrix_mulVec_last (by omega)]
            simp [u, Fin.ext_iff]
    rw [hPi, hQi, sub_zero, sub_self, sq (0 : ℝ), mul_zero, sub_zero]
    exact sq_nonneg _
  rw [hsum_expand] at hdiff
  have hcs :
      0 ≤ (sbp42AdaptiveParams 0 1 u u 0 - 1 / 6) ^ 2 +
        (sbp42AdaptiveParams 0 1 u u 1 - 1 / 6) ^ 2 +
        (sbp42AdaptiveParams 0 1 u u 3 - 1 / 6) ^ 2 := by positivity
  linarith

/-- Re-optimization time schedule `t_m = m * (1 / (2 K (N + 1)))` with step size
`Δτ = 1 / (2 K (N + 1))`. -/
noncomputable def reoptTime (K N m : ℕ) : ℝ :=
  (m : ℝ) * (1 / (2 * (K : ℝ) * ((N + 1 : ℕ) : ℝ)))

theorem reoptTime_def (K N m : ℕ) :
    reoptTime K N m = (m : ℝ) * (1 / (2 * (K : ℝ) * ((N + 1 : ℕ) : ℝ))) := rfl

/-- Monotonicity of consecutive steps in `reoptTime K N`. -/
theorem reoptTime_castSucc_le_succ (K N M : ℕ) (m : Fin M) :
    reoptTime K N m.castSucc.1 ≤ reoptTime K N m.succ.1 := by
  simp only [reoptTime_def]
  have hstep : 0 ≤ 1 / (2 * (K : ℝ) * ((N + 1 : ℕ) : ℝ)) := by positivity
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)) hstep

/-- **End-to-end piecewise-adaptive SBP-SAT stability.** Using the fixed SBP(4,2) diagonal norm
`P = sbp42NormMatrix N dx` on every block and re-optimizing the stiffness matrices via the
three-stage sequential least-squares solver `sbp42AdaptiveStiffness` at arbitrary non-decreasing
times `t 0 ≤ t 1 ≤ ⋯ ≤ t M`, the total discrete energy
`∑ k, ‖u^(k)(t)‖_P^2` is non-increasing across the entire adaptive evolution whenever `θ ≥ 0`
(in particular for the upwind choice `θ = 1`). -/
theorem totalDiscreteEnergy_le_of_adaptive_sbp42 {K N : ℕ} [NeZero K] (hN : 1 ≤ N)
    {dx θ : ℝ} (hdx : 0 < dx) (hθ : 0 ≤ θ) (M : ℕ)
    {t : Fin (M + 1) → ℝ} (ht : ∀ m : Fin M, t m.castSucc ≤ t m.succ)
    (x₀ : Fin K → ℝ) (uData vData : Fin M → Fin K → Fin (N + 1) → ℝ)
    {u : ℝ → Fin K → Fin (N + 1) → ℝ}
    (hcont : ContinuousOn u (Set.Icc (t 0) (t (Fin.last M))))
    (hode : ∀ m : Fin M, ∀ τ ∈ Set.Ioo (t m.castSucc) (t m.succ), ∀ k i,
      HasDerivAt (fun s ↦ u s k i)
        (sbpSatRHS (fun _ ↦ sbp42NormMatrix N dx)
          (fun k' ↦ sbp42AdaptiveStiffness (N := N) (x₀ k') dx (uData m k') (vData m k'))
          θ (u τ) k i) τ) :
    totalDiscreteEnergy (fun _ : Fin K ↦ sbp42NormMatrix N dx) (u (t (Fin.last M))) ≤
      totalDiscreteEnergy (fun _ : Fin K ↦ sbp42NormMatrix N dx) (u (t 0)) :=
  totalDiscreteEnergy_le_of_piecewise_sbpSat M ht hθ
    (fun m k ↦ isSBPOperator_sbp42Adaptive (N := N) hN hdx (x₀ k) (uData m k) (vData m k))
    hcont hode

/-- Specialization of `totalDiscreteEnergy_le_of_adaptive_sbp42` to the uniform re-optimization
schedule `t_m = m / (2 K (N + 1))` and upwind interface parameter `θ = 1`. -/
theorem totalDiscreteEnergy_le_of_adaptive_sbp42_reoptSchedule {K N : ℕ} [NeZero K]
    (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx) (M : ℕ)
    (x₀ : Fin K → ℝ) (uData vData : Fin M → Fin K → Fin (N + 1) → ℝ)
    {u : ℝ → Fin K → Fin (N + 1) → ℝ}
    (hcont : ContinuousOn u (Set.Icc (reoptTime K N 0) (reoptTime K N M)))
    (hode : ∀ m : Fin M,
      ∀ τ ∈ Set.Ioo (reoptTime K N m.castSucc.1) (reoptTime K N m.succ.1), ∀ k i,
      HasDerivAt (fun s ↦ u s k i)
        (sbpSatRHS (fun _ ↦ sbp42NormMatrix N dx)
          (fun k' ↦ sbp42AdaptiveStiffness (N := N) (x₀ k') dx (uData m k') (vData m k'))
          1 (u τ) k i) τ) :
    totalDiscreteEnergy (fun _ : Fin K ↦ sbp42NormMatrix N dx) (u (reoptTime K N M)) ≤
      totalDiscreteEnergy (fun _ : Fin K ↦ sbp42NormMatrix N dx) (u (reoptTime K N 0)) :=
  totalDiscreteEnergy_le_of_adaptive_sbp42 (t := fun m : Fin (M + 1) ↦ reoptTime K N m.1)
    hN hdx zero_le_one M (reoptTime_castSucc_le_succ K N M) x₀ uData vData hcont hode

end AdaptiveSBP42

end Papers.arxiv_2307_14034
