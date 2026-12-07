module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "A low-rank non-convex norm method for multiview graph clustering", arXiv:2312.11157
   (v2), https://arxiv.org/abs/2312.11157. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11157.Subproblems

import Mathlib.Tactic.FinCases

/-!
# CGL Consensus Graph Subproblem and CGMVC-NC Alternating Optimization Algorithms

Formalization of the CGL consensus graph learning subproblem (Section 3, Eq. (6)),
the Picard non-smoothness/zero-row safety and surrogate consistency remarks (Section 4.4), and
Algorithms 1 and 2 with adaptive penalty scheduling, objective descent guarantees, Stiefel
feasibility preservation, and relative stopping criterion (Section 4.5, Algorithms 1 and 2)
from Alaeddine Zahir, Khalide Jbilou, and Ahmed Ratnani, *"A low-rank non-convex norm method
for multiview graph clustering"* (`arXiv:2312.11157v2`).

## Main declarations

- **Section 3 CGL consensus graph subproblem (Eq. (6))**:
  `cglConsensusRowObjective`, `cglConsensusRowObjective_def`, `cglConsensusRowObjective_apply`,
  `cglConsensusObjective`, `cglConsensusObjective_def`, `cglConsensusObjective_apply`,
  `cglConsensusRowObjective_eq_sum_dist_add_gamma`, `cglConsensusRowObjective_isMin_of_minDist`.
- **Section 4.4 Picard zero-row safety and surrogate consistency**:
  `normalizeEmbeddingRows_zero_row_eq_zero`, `fSubproblem_picard_surrogate_eq`.
- **Section 4.5 Algorithm 1**:
  `algo1QStep`, `algo1QStep_isOrthonormalCols`, `algo1QStep_step3Objective_le`,
  `algo1RowDist`, `algo1RowMultiplier`, `algo1SStep`, `algo1SStep_nonneg`,
  `algo1SStep_row_isProbDist`, `algo1SStep_step3Objective_le`, `algo1Step_step3Objective_le`,
  `algo1UpdateLambda`, `algo1UpdateLambda_pos`, `algo1UpdateLambda_spec`.
- **Section 4.5 Algorithm 2 and stopping criterion**:
  `algo2InitH`, `algo2InitH_apply`, `algo2FStep`, `algo2FStep_isFeasibleEmbedding`,
  `algo2TStep`, `algo2TStep_cgmvcObjective_le`, `relObjError`, `relObjError_def`,
  `relObjError_apply`, `algo2Converged`, `algo2Converged_of_nonincreasing`, and concrete
  non-degenerate witness `cgmvcAlgorithm_nondegenerate_witness`.

## Source correspondence

Corresponds to Section 3 (Eq. (6), lines 137–143), Section 4.4 (lines 230–233,
246–251), and Section 4.5 (Algorithms 1 and 2, lines 281–321) of
`Main.tex` (`arXiv:2312.11157v2`):

- Section 3 Eq. (6): `cglConsensusRowObjective`, `cglConsensusObjective`,
  `cglConsensusRowObjective_eq_sum_dist_add_gamma`, `cglConsensusRowObjective_isMin_of_minDist`.
- Section 4.4 remarks: `normalizeEmbeddingRows_zero_row_eq_zero`, `fSubproblem_picard_surrogate_eq`.
- Section 4.5 Algorithm 1 & adaptive `λ` update (line 296):
  `algo1QStep`, `algo1QStep_isOrthonormalCols`, `algo1QStep_step3Objective_le`,
  `algo1SStep`, `algo1SStep_row_isProbDist`, `algo1SStep_step3Objective_le`,
  `algo1Step_step3Objective_le`, `algo1UpdateLambda`, `algo1UpdateLambda_pos`,
  `algo1UpdateLambda_spec`.
- Section 4.5 Algorithm 2 & stopping criterion (lines 318–321):
  `algo2InitH`, `algo2FStep`, `algo2FStep_isFeasibleEmbedding`, `algo2TStep`,
  `algo2TStep_cgmvcObjective_le`, `relObjError`, `algo2Converged`,
  `algo2Converged_of_nonincreasing`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_11157

/-! ### 1. Section 3: CGL Consensus Graph Learning Subproblem (Eq. (6)) -/

section CGLConsensusGraph

/-- Row-wise consensus graph learning objective:
`∑ v, ∑ j, (‖f̄_i^{(v)} - f̄_j^{(v)}‖_2^2 * s j + (γ / V) * s j)`. -/
noncomputable def cglConsensusRowObjective {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (gamma : ℝ) (i : Fin n) (s : Fin n → ℝ) : ℝ :=
  ∑ v : Fin V,
    ∑ j : Fin n,
      ((∑ r : Fin c,
        (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) * s j +
      (gamma / (V : ℝ)) * s j)

/-- Definitional equality for `cglConsensusRowObjective`. -/
theorem cglConsensusRowObjective_def {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (gamma : ℝ) (i : Fin n) (s : Fin n → ℝ) :
    cglConsensusRowObjective F gamma i s =
      ∑ v : Fin V,
        ∑ j : Fin n,
          ((∑ r : Fin c,
            (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) * s j +
          (gamma / (V : ℝ)) * s j) :=
  rfl

/-- Evaluation of `cglConsensusRowObjective`. -/
@[simp, grind =]
theorem cglConsensusRowObjective_apply {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (gamma : ℝ) (i : Fin n) (s : Fin n → ℝ) :
    cglConsensusRowObjective F gamma i s =
      ∑ v : Fin V,
        ∑ j : Fin n,
          ((∑ r : Fin c,
            (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) * s j +
          (gamma / (V : ℝ)) * s j) :=
  rfl

/-- Full CGL consensus graph objective summed over all rows `i : Fin n`. -/
noncomputable def cglConsensusObjective {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (gamma : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, cglConsensusRowObjective F gamma i (S i)

/-- Definitional equality for `cglConsensusObjective`. -/
theorem cglConsensusObjective_def {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (gamma : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    cglConsensusObjective F gamma S =
      ∑ i : Fin n, cglConsensusRowObjective F gamma i (S i) :=
  rfl

/-- Evaluation of `cglConsensusObjective`. -/
@[simp, grind =]
theorem cglConsensusObjective_apply {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (gamma : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    cglConsensusObjective F gamma S =
      ∑ i : Fin n, cglConsensusRowObjective F gamma i (S i) :=
  rfl

/-- On the probability simplex (`ProbabilityTheory.IsProbDist s`) with `V ≥ 1`, the linear penalty
`∑ v, (γ / V) * s j` collapses to a constant `γ * s j`, reducing `cglConsensusRowObjective`
to `∑ j, (∑ v, ‖f̄_i^{(v)} - f̄_j^{(v)}‖_2^2 + γ) * s j`. -/
theorem cglConsensusRowObjective_eq_sum_dist_add_gamma {n V c : ℕ} [NeZero V]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (gamma : ℝ) (i : Fin n) (s : Fin n → ℝ) :
    cglConsensusRowObjective F gamma i s =
      ∑ j : Fin n,
        ((∑ v : Fin V, ∑ r : Fin c,
          (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) + gamma) *
          s j := by
  have hV : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne V)
  rw [cglConsensusRowObjective_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_mul]
  congr 1
  field_simp

/-- On the probability simplex (`ProbabilityTheory.IsProbDist s`), any point-mass distribution
supported on a minimum-distance neighbor `j₀` globally minimizes `cglConsensusRowObjective`. -/
theorem cglConsensusRowObjective_isMin_of_minDist {n V c : ℕ} [NeZero V]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (gamma : ℝ) (i j₀ : Fin n)
    (hmin : ∀ j : Fin n,
      (∑ v : Fin V, ∑ r : Fin c,
        (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j₀ r) ^ 2) ≤
      (∑ v : Fin V, ∑ r : Fin c,
        (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2)) :
    let sStar : Fin n → ℝ := fun j ↦ if j = j₀ then 1 else 0
    ProbabilityTheory.IsProbDist sStar ∧
      ∀ s : Fin n → ℝ, ProbabilityTheory.IsProbDist s →
        cglConsensusRowObjective F gamma i sStar ≤ cglConsensusRowObjective F gamma i s := by
  intro sStar
  have hsStar : ProbabilityTheory.IsProbDist sStar := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun j ↦ by simp only [sStar]; split_ifs <;> norm_num, ?_⟩
    simp [sStar]
  refine ⟨hsStar, fun s hs ↦ ?_⟩
  rw [cglConsensusRowObjective_eq_sum_dist_add_gamma,
    cglConsensusRowObjective_eq_sum_dist_add_gamma]
  let c₀ : ℝ :=
    (∑ v : Fin V, ∑ r : Fin c,
      (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j₀ r) ^ 2) + gamma
  have hL : (∑ j : Fin n,
      ((∑ v : Fin V, ∑ r : Fin c,
        (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) + gamma) *
        sStar j) = c₀ := by
    simp [sStar, c₀]
  have hR : c₀ ≤ ∑ j : Fin n,
      ((∑ v : Fin V, ∑ r : Fin c,
        (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) + gamma) *
        s j := by
    calc c₀ = c₀ * ∑ j : Fin n, s j := by rw [(ProbabilityTheory.isProbDist_iff.mp hs).2, mul_one]
      _ = ∑ j : Fin n, c₀ * s j := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin n,
          ((∑ v : Fin V, ∑ r : Fin c,
            (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) + gamma) *
            s j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (add_le_add (hmin j) le_rfl)
            ((ProbabilityTheory.isProbDist_iff.mp hs).1 j)
  linarith

end CGLConsensusGraph

/-! ### 2. Section 4.4 Remarks: Zero-Row Normalization Safety and Picard Consistency -/

section PicardRemarks

/-- Zero-row normalization safety: when row `i` of `F` is identically zero
(`∀ j, F i j = 0`), both the inverse row-norm weight `rowNormInvDiag F i i` and the normalized
row entries `normalizeEmbeddingRows F i j` equal `0`, avoiding singularity at zero. -/
theorem normalizeEmbeddingRows_zero_row_eq_zero {n c : ℕ}
    (F : Matrix (Fin n) (Fin c) ℝ) {i : Fin n} (hrow : ∀ j : Fin c, F i j = 0) :
    rowNormInvDiag F i i = 0 ∧ ∀ j : Fin c, normalizeEmbeddingRows F i j = 0 := by
  have hsq : rowNormSq F i = 0 := (rowNormSq_eq_zero_iff F i).mpr hrow
  rw [rowNormSq_apply] at hsq
  refine ⟨?_, fun j ↦ ?_⟩
  · simp [rowNormInvDiag_apply, hsq]
  · simp [normalizeEmbeddingRows_apply, hsq]

/-- Picard surrogate consistency: evaluating the linearized quadratic trace objective
`-(Fᵀ H(F_prev) F).trace + (1 / 2) ‖T_lat‖_F^2` at `F_prev = F` recovers the exact nonlinear
subproblem objective `fSubproblemObj A_v lam T_lat F`. -/
theorem fSubproblem_picard_surrogate_eq {n c : ℕ}
    (A_v T_lat : Matrix (Fin n) (Fin n) ℝ) (F_v : Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) :
    -(F_vᵀ * picardH A_v T_lat F_v lam * F_v).trace + (1 / 2 : ℝ) * ‖T_lat‖ ^ 2 =
      fSubproblemObj A_v lam T_lat F_v :=
  (fSubproblemObj_eq_neg_trace_picardH A_v T_lat F_v lam).symm

end PicardRemarks

/-! ### 3. Section 4.5: Algorithm 1 and Adaptive `λ` Update -/

section AlgorithmOne

/-- One `Q`-update step of Algorithm 1: sets `Q` to the trailing `c` orthonormal eigenvectors of
the symmetrized graph Laplacian `(symmetrizeAffinity S).outLaplacian`. -/
noncomputable def algo1QStep {n c : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hc : c ≤ n) :
    Matrix (Fin n) (Fin c) ℝ :=
  Matrix.stiefelBottomEigenvectors (symmetrizeAffinity S).outLaplacian
    (Matrix.isHermitian_outLaplacian (isSymm_symmetrizeAffinity S)) c hc

/-- `algo1QStep` produces a matrix with orthonormal columns (`Qᵀ * Q = I_c`). -/
theorem algo1QStep_isOrthonormalCols {n c : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hc : c ≤ n) :
    (algo1QStep S hc).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_stiefelBottomEigenvectors (symmetrizeAffinity S).outLaplacian
    (Matrix.isHermitian_outLaplacian (isSymm_symmetrizeAffinity S)) c hc

/-- Monotonic descent of `step3Objective` under `algo1QStep` for any nonnegative weight matrix `S`,
`0 ≤ λ`, and any competing orthonormal frame `Q`. -/
theorem algo1QStep_step3Objective_le {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS_nn : S.IsNonnegWeightMatrix)
    (hc : c ≤ n) {Q : Matrix (Fin n) (Fin c) ℝ} (hQ : Q.IsOrthonormalCols) :
    step3Objective F lam gamma S (algo1QStep S hc) ≤ step3Objective F lam gamma S Q :=
  (step3_Q_update_isMin F hlam gamma hS_nn hc).2 Q hQ

/-- Effective row distance vector
`d_i(j) = (λ / 2) ‖q_i - q_j‖_2^2 + ∑ v, ‖f̄_i^{(v)} - f̄_j^{(v)}‖_2^2`
for the `S`-update step of Algorithm 1. -/
noncomputable def algo1RowDist {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (lam : ℝ) (Q : Matrix (Fin n) (Fin c) ℝ) (i j : Fin n) : ℝ :=
  (lam / 2 : ℝ) * ∑ r : Fin c, (Q i r - Q j r) ^ 2 +
    ∑ v : Fin V, ∑ r : Fin c,
      (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2

/-- Unique dual multiplier `η_i` for row `i` of the `S`-update step of Algorithm 1 (`0 < γ`). -/
noncomputable def algo1RowMultiplier {n V c : ℕ} [NeZero n]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) {gamma : ℝ} (hgamma : 0 < gamma)
    (Q : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) : ℝ :=
  Classical.choose
    (Optimization.BoxProjection.existsUnique_simplexWaterfill_sum_eq_one
      (algo1RowDist F lam Q i) hgamma)

/-- One `S`-update step of Algorithm 1 via closed-form row-wise simplex water-filling. -/
noncomputable def algo1SStep {n V c : ℕ} [NeZero n]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) {gamma : ℝ} (hgamma : 0 < gamma)
    (Q : Matrix (Fin n) (Fin c) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    adaptiveNeighborRow (algo1RowDist F lam Q i) gamma (algo1RowMultiplier F lam hgamma Q i) j

/-- Every row of `algo1SStep F lam hgamma Q` satisfies `ProbabilityTheory.IsProbDist`. -/
theorem algo1SStep_row_isProbDist {n V c : ℕ} [NeZero n]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) {gamma : ℝ} (hgamma : 0 < gamma)
    (Q : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) :
    ProbabilityTheory.IsProbDist (algo1SStep F lam hgamma Q i) := by
  have hsum : ∑ j : Fin n,
      Optimization.BoxProjection.simplexWaterfill (algo1RowDist F lam Q i) gamma
        (algo1RowMultiplier F lam hgamma Q i) j = 1 :=
    (Classical.choose_spec
      (Optimization.BoxProjection.existsUnique_simplexWaterfill_sum_eq_one
        (algo1RowDist F lam Q i) hgamma)).1
  have hrow : algo1SStep F lam hgamma Q i =
      adaptiveNeighborRow (algo1RowDist F lam Q i) gamma (algo1RowMultiplier F lam hgamma Q i) :=
    rfl
  rw [hrow]
  exact (isUniqueMinOn_adaptiveNeighborRow _ hgamma _ hsum).1

/-- `algo1SStep F lam hgamma Q` is entrywise nonnegative (`Matrix.IsNonnegWeightMatrix`). -/
theorem algo1SStep_nonneg {n V c : ℕ} [NeZero n]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) {gamma : ℝ} (hgamma : 0 < gamma)
    (Q : Matrix (Fin n) (Fin c) ℝ) :
    (algo1SStep F lam hgamma Q).IsNonnegWeightMatrix := fun i j ↦
  (ProbabilityTheory.isProbDist_iff.mp (algo1SStep_row_isProbDist F lam hgamma Q i)).1 j

/-- Unconditional monotonic descent of `step3Objective` under `algo1SStep` for any row-stochastic
competing matrix `S` (`∀ i, ProbabilityTheory.IsProbDist (S i)`). -/
theorem algo1SStep_step3Objective_le {n V c : ℕ} [NeZero n]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) {gamma : ℝ} (hgamma : 0 < gamma)
    (Q : Matrix (Fin n) (Fin c) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_rows : ∀ i : Fin n, ProbabilityTheory.IsProbDist (S i)) :
    step3Objective F lam gamma (algo1SStep F lam hgamma Q) Q ≤
      step3Objective F lam gamma S Q := by
  rw [step3Objective_eq_dirichlet_sum, step3Objective_eq_dirichlet_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsum : ∑ j : Fin n,
      Optimization.BoxProjection.simplexWaterfill (algo1RowDist F lam Q i) gamma
        (algo1RowMultiplier F lam hgamma Q i) j = 1 :=
    (Classical.choose_spec
      (Optimization.BoxProjection.existsUnique_simplexWaterfill_sum_eq_one
        (algo1RowDist F lam Q i) hgamma)).1
  have hmin := (isUniqueMinOn_adaptiveNeighborRow (algo1RowDist F lam Q i) hgamma
    (algo1RowMultiplier F lam hgamma Q i) hsum).2 (S i) (hS_rows i)
  have hrow_eq : algo1SStep F lam hgamma Q i =
      adaptiveNeighborRow (algo1RowDist F lam Q i) gamma (algo1RowMultiplier F lam hgamma Q i) :=
    rfl
  simpa only [hrow_eq, algo1RowDist] using hmin.1

/-- Composed one-iteration descent of Algorithm 1: updating `Q' := algo1QStep S hc` followed by
`S' := algo1SStep F lam hgamma Q'` preserves Stiefel feasibility of `Q'`, row-stochasticity and
nonnegativity of `S'`, and never increases `step3Objective`. -/
theorem algo1Step_step3Objective_le {n V c : ℕ} [NeZero n]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {gamma : ℝ} (hgamma : 0 < gamma)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS_nn : S.IsNonnegWeightMatrix)
    (hS_rows : ∀ i : Fin n, ProbabilityTheory.IsProbDist (S i))
    (hc : c ≤ n) {Q : Matrix (Fin n) (Fin c) ℝ} (hQ : Q.IsOrthonormalCols) :
    let Q' := algo1QStep S hc
    let S' := algo1SStep F lam hgamma Q'
    Q'.IsOrthonormalCols ∧
      S'.IsNonnegWeightMatrix ∧
      (∀ i : Fin n, ProbabilityTheory.IsProbDist (S' i)) ∧
      step3Objective F lam gamma S' Q' ≤ step3Objective F lam gamma S Q := by
  intro Q' S'
  refine ⟨algo1QStep_isOrthonormalCols S hc,
    algo1SStep_nonneg F lam hgamma Q',
    algo1SStep_row_isProbDist F lam hgamma Q', ?_⟩
  exact (algo1SStep_step3Objective_le F lam hgamma Q' hS_rows).trans
    (algo1QStep_step3Objective_le F hlam gamma hS_nn hc hQ)

/-- Adaptive `λ` update rule: given current `lam`, scaling factor `α > 1`, and connected-component
count `compCount` vs target clusters `c`, increases `lam` to `α * lam` when `compCount < c`,
decreases `lam` to `lam / α` when `c < compCount`, and keeps `lam` unchanged when
`compCount = c`. -/
noncomputable def algo1UpdateLambda (lam alpha : ℝ) (compCount c : ℕ) : ℝ :=
  if compCount < c then alpha * lam else if c < compCount then lam / alpha else lam

/-- Positivity preservation of `algo1UpdateLambda` when `0 < lam` and `1 < alpha`. -/
theorem algo1UpdateLambda_pos {lam alpha : ℝ} (hlam : 0 < lam) (halpha : 1 < alpha)
    (compCount c : ℕ) :
    0 < algo1UpdateLambda lam alpha compCount c := by
  rw [algo1UpdateLambda]
  split_ifs
  · exact mul_pos (by linarith) hlam
  · exact div_pos hlam (by linarith)
  · exact hlam

/-- Monotonicity specification of `algo1UpdateLambda`: increases `lam` when `compCount < c`,
decreases `lam` when `c < compCount`, and preserves `lam` when `compCount = c`. -/
theorem algo1UpdateLambda_spec {lam alpha : ℝ} (hlam : 0 < lam) (halpha : 1 < alpha)
    (compCount c : ℕ) :
    (compCount < c → lam < algo1UpdateLambda lam alpha compCount c) ∧
      (c < compCount → algo1UpdateLambda lam alpha compCount c < lam) ∧
      (compCount = c → algo1UpdateLambda lam alpha compCount c = lam) := by
  rw [algo1UpdateLambda]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, fun heq ↦ ?_⟩
  · simp only [hlt, ↓reduceIte]
    nlinarith
  · have hnot : ¬ compCount < c := by omega
    simp only [hnot, hgt, ↓reduceIte]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · subst heq
    simp

end AlgorithmOne

/-! ### 4. Section 4.5: Algorithm 2 and Stopping Criterion -/

section AlgorithmTwo

/-- Initialization `H^{(v)} = 0` for all views `v : Fin V` in Algorithm 2. -/
def algo2InitH (n V : ℕ) : Fin V → Matrix (Fin n) (Fin n) ℝ :=
  fun _ ↦ 0

/-- Entrywise evaluation of `algo2InitH`. -/
@[simp, grind =]
theorem algo2InitH_apply (n V : ℕ) (v : Fin V) :
    algo2InitH n V v = 0 :=
  rfl

/-- Viewwise Picard `F^{(v)}`-update step in Algorithm 2: for symmetric normalized affinities `A v`,
updates each `F v` to the leading `c` orthonormal eigenvectors of
`picardH (A v) (lateralSlice T v) (F v) lam`. -/
noncomputable def algo2FStep {n V c : ℕ}
    {A : Fin V → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ v : Fin V, (A v).IsSymm)
    (lam : ℝ) (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix.TProduct.Tensor3 n V n ℝ) (hc : c ≤ n) :
    Fin V → Matrix (Fin n) (Fin c) ℝ :=
  fun v ↦
    picardFUpdate (picardH (A v) (Matrix.TProduct.lateralSlice T v) (F v) lam)
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_picardH (hA v) (Matrix.TProduct.lateralSlice T v) (F v) lam)) hc

/-- Every `algo2FStep` update preserves joint orthonormal-column feasibility
`IsFeasibleEmbedding`. -/
theorem algo2FStep_isFeasibleEmbedding {n V c : ℕ}
    {A : Fin V → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ v : Fin V, (A v).IsSymm)
    (lam : ℝ) (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix.TProduct.Tensor3 n V n ℝ) (hc : c ≤ n) :
    IsFeasibleEmbedding (algo2FStep hA lam F T hc) := fun _ ↦
  isOrthonormalCols_picardFUpdate _ _ hc

/-- Exact `T`-update step in Algorithm 2 via the T-SVD proximal operator of
`embeddingTensor F`. -/
noncomputable def algo2TStep {n V c : ℕ} [NeZero n]
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) {rho gamma : ℝ}
    (hrho : 0 < rho) (hgamma : 0 < gamma) :
    Matrix.TProduct.Tensor3 n V n ℝ :=
  let hmin := tSubproblem_global_min (embeddingTensor F) hrho hgamma
  let U := Classical.choose hmin
  let hS := Classical.choose_spec (Classical.choose_spec hmin)
  let Ω := Classical.choose hS
  let V_orth := Classical.choose (Classical.choose_spec hS)
  Matrix.TProduct.tMul (Matrix.TProduct.tMul U Ω) (Matrix.TProduct.tTranspose V_orth)

/-- **Monotonic objective decrease of the `T`-update in Algorithm 2**: for `0 < ρ` and `0 < γ`,
updating `T` to `algo2TStep F hrho hgamma` never increases `cgmvcObjective A lam rho gamma F T`. -/
theorem algo2TStep_cgmvcObjective_le {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    {rho gamma : ℝ} (hrho : 0 < rho) (hgamma : 0 < gamma)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cgmvcObjective A lam rho gamma F (algo2TStep F hrho hgamma) ≤
      cgmvcObjective A lam rho gamma F T := by
  rw [cgmvcObjective_eq_tSubproblemObj, cgmvcObjective_eq_tSubproblemObj]
  have hmin := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (tSubproblem_global_min (embeddingTensor F) hrho hgamma))))).2.2.2.2.2.2
  exact add_le_add le_rfl (hmin T)

/-- Relative objective change `(Obj(t) - Obj(t - 1)) / Obj(t - 1)` used in the stopping criterion
of Algorithm 2. -/
noncomputable def relObjError (objPrev objCurr : ℝ) : ℝ :=
  (objCurr - objPrev) / objPrev

/-- Definitional equality for `relObjError`. -/
theorem relObjError_def (objPrev objCurr : ℝ) :
    relObjError objPrev objCurr = (objCurr - objPrev) / objPrev :=
  rfl

/-- Evaluation of `relObjError`. -/
@[simp, grind =]
theorem relObjError_apply (objPrev objCurr : ℝ) :
    relObjError objPrev objCurr = (objCurr - objPrev) / objPrev :=
  rfl

/-- Convergence stopping predicate `relObjError objPrev objCurr < eps` of Algorithm 2. -/
def algo2Converged (objPrev objCurr eps : ℝ) : Prop :=
  relObjError objPrev objCurr < eps

/-- Whenever `0 < objPrev` and `objCurr ≤ objPrev`, `relObjError objPrev objCurr ≤ 0`, so the
stopping predicate `algo2Converged objPrev objCurr eps` holds for every positive tolerance
`0 < eps`. -/
theorem algo2Converged_of_nonincreasing {objPrev objCurr eps : ℝ}
    (hprev : 0 < objPrev) (hle : objCurr ≤ objPrev) (heps : 0 < eps) :
    algo2Converged objPrev objCurr eps := by
  rw [algo2Converged, relObjError_apply]
  have hnonpos : (objCurr - objPrev) / objPrev ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hprev.le
  linarith

end AlgorithmTwo

/-! ### 5. Concrete Non-Degenerate Witness for Algorithms 1 & 2 -/

section Witness

/-- Concrete non-degenerate `V = 2, n = 3, c = 2` execution witness verifying:
1. Algorithm 1 composed `Q`-step + `S`-step feasibility, nonnegativity, row-stochasticity,
   objective descent (`algo1Step_step3Objective_le`), subsequent `algo1QStep` composability on the
   (in general asymmetric) updated `S'`, and adaptive `λ` update (`algo1UpdateLambda_spec`), and
2. Algorithm 2 `H`-initialization (`algo2InitH`), Stiefel feasibility of `algo2FStep`
   (`algo2FStep_isFeasibleEmbedding`), monotonic objective descent of `algo2TStep`
   (`algo2TStep_cgmvcObjective_le`) with `λ = 1 > 0`, and stopping criterion satisfaction
   (`algo2Converged`). -/
theorem cgmvcAlgorithm_nondegenerate_witness :
    let S3 := Matrix.disconnectedWeighted3
    let A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ normalizedAffinity S3
    let S_init : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (1 : ℝ) else 0
    let F0 : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
    let F_init : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ F0
    let T_init : Matrix.TProduct.Tensor3 3 2 3 ℝ := embeddingTensor F_init + 1
    let Q_init : Matrix (Fin 3) (Fin 2) ℝ := F0
    let Q1 := algo1QStep S_init (by omega : 2 ≤ 3)
    let S1 := algo1SStep F_init 1 (by norm_num : (0 : ℝ) < 2) Q1
    let Q2 := algo1QStep S1 (by omega : 2 ≤ 3)
    ∃ hA : ∀ v : Fin 2, (A v).IsSymm,
      algo2InitH 3 2 0 = 0 ∧
      IsFeasibleEmbedding (algo2FStep hA 1 F_init T_init (by omega)) ∧
      cgmvcObjective A 1 1 1 F_init (algo2TStep F_init zero_lt_one zero_lt_one) ≤
        cgmvcObjective A 1 1 1 F_init T_init ∧
      algo2Converged
        (cgmvcObjective A 0 1 1 F_init T_init)
        (cgmvcObjective A 0 1 1 F_init (algo2TStep F_init zero_lt_one zero_lt_one))
        (1e-6 : ℝ) ∧
      Q1.IsOrthonormalCols ∧
      S1.IsNonnegWeightMatrix ∧
      (∀ i : Fin 3, ProbabilityTheory.IsProbDist (S1 i)) ∧
      step3Objective F_init 1 2 S1 Q1 ≤ step3Objective F_init 1 2 S_init Q_init ∧
      Q2.IsOrthonormalCols ∧
      step3Objective F_init 1 2 S1 Q2 ≤ step3Objective F_init 1 2 S1 Q1 ∧
      algo1UpdateLambda 1 2 2 2 = 1 ∧
      1 < algo1UpdateLambda 1 2 1 2 := by
  intro S3 A S_init F0 F_init T_init Q_init Q1 S1 Q2
  obtain ⟨_, hS3_symm, _, _, _, _, _, _⟩ := Matrix.disconnectedWeighted3_properties
  have hA : ∀ v : Fin 2, (A v).IsSymm := fun _ ↦ isSymm_normalizedAffinity hS3_symm
  have hQ0 : Q_init.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_init, F0, Matrix.mul_apply, Fin.sum_univ_three]
  have hS0_nn : S_init.IsNonnegWeightMatrix := fun i j ↦ by
    dsimp only [S_init]
    rw [Matrix.of_apply]
    split_ifs <;> norm_num
  have hS0_rows : ∀ i : Fin 3, ProbabilityTheory.IsProbDist (S_init i) := by
    intro i
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun j ↦ hS0_nn i j, ?_⟩
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [S_init]
  have hT_desc1 := algo2TStep_cgmvcObjective_le A 1 zero_lt_one zero_lt_one F_init T_init
  have hT_desc0 := algo2TStep_cgmvcObjective_le A 0 zero_lt_one zero_lt_one F_init T_init
  have hobj_prev_pos : 0 < cgmvcObjective A 0 1 1 F_init T_init := by
    rw [cgmvcObjective_apply]
    have hdiff_ne : embeddingTensor F_init - T_init ≠ 0 := by
      intro h0
      have h000 := congrFun (congrFun (congrFun h0 0) 0) 0
      simp [T_init] at h000
    have hfrob_pos : 0 < Matrix.TProduct.tFrobNormSq (embeddingTensor F_init - T_init) := by
      rcases eq_or_lt_of_le (Matrix.TProduct.tFrobNormSq_nonneg (embeddingTensor F_init - T_init))
        with h0 | hpos
      · exfalso
        apply hdiff_ne
        ext i v k
        have hsq : ∑ a : Fin 3, ∑ b : Fin 2, ∑ c : Fin 3,
            ((embeddingTensor F_init - T_init) a b c) ^ 2 = 0 := h0.symm
        have ha := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq
          i (Finset.mem_univ i)
        have hb := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp ha v (Finset.mem_univ v)
        have hc := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hb
          k (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp hc
      · exact hpos
    have hgam_nn := Matrix.TProduct.tGammaNorm_nonneg T_init zero_lt_one
    linarith
  have hconv : algo2Converged
      (cgmvcObjective A 0 1 1 F_init T_init)
      (cgmvcObjective A 0 1 1 F_init (algo2TStep F_init zero_lt_one zero_lt_one))
      (1e-6 : ℝ) :=
    algo2Converged_of_nonincreasing hobj_prev_pos hT_desc0 (by norm_num)
  obtain ⟨hQ1_orth, hS1_nn, hS1_rows, hstep1_desc⟩ :=
    algo1Step_step3Objective_le F_init zero_le_one (by norm_num : (0 : ℝ) < 2)
      hS0_nn hS0_rows (by omega : 2 ≤ 3) hQ0
  have hQ2_orth : Q2.IsOrthonormalCols := algo1QStep_isOrthonormalCols S1 (by omega : 2 ≤ 3)
  have hQ2_desc : step3Objective F_init 1 2 S1 Q2 ≤ step3Objective F_init 1 2 S1 Q1 :=
    algo1QStep_step3Objective_le F_init zero_le_one 2 hS1_nn (by omega : 2 ≤ 3) hQ1_orth
  have hlam_eq : algo1UpdateLambda 1 2 2 2 = 1 :=
    (algo1UpdateLambda_spec zero_lt_one one_lt_two 2 2).2.2 rfl
  have hlam_inc : 1 < algo1UpdateLambda 1 2 1 2 :=
    (algo1UpdateLambda_spec zero_lt_one one_lt_two 1 2).1 (by omega)
  exact ⟨hA, rfl, algo2FStep_isFeasibleEmbedding hA 1 F_init T_init (by omega),
    hT_desc1, hconv, hQ1_orth, hS1_nn, hS1_rows, hstep1_desc, hQ2_orth, hQ2_desc,
    hlam_eq, hlam_inc⟩

end Witness

end Papers.arxiv_2312_11157

end
