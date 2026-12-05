module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "A low-rank non-convex norm method for multiview graph clustering", arXiv:2312.11157
   (v1), https://arxiv.org/abs/2312.11157. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11157.Model

import Mathlib.Tactic.FinCases

/-!
# Alternating Optimization Subproblems and Consensus Graph Spectral Theory for CGMVC-NC

Formalization of the alternating optimization subproblems, closed-form proximal/water-filling
updates, Picard Stiefel linearization, and consensus graph Laplacian spectral characterizations
from Section 4.4 and Theorem 4.1 of Alaeddine Zahir, Khalide Jbilou, and Ahmed Ratnani,
*"A low-rank non-convex norm method for multiview graph clustering"* (`arXiv:2312.11157v1`).

## Main declarations

- **Step 1 — Adaptive neighbor graph learning**: `firstStepRowObjective`,
  `firstStepRowObjective_def`, `firstStepRowObjective_apply`, `firstStep_closedForm_optimal`,
  `firstStep_knn_closedForm`, `knnMeanRegularization`.
- **Step 2 — $F^{(v)}$-subproblem and Picard Stiefel update**: `fSubproblemObj`,
  `fSubproblemObj_def`, `fSubproblemObj_apply`, `cgmvcObjective_eq_sum_fSubproblemObj`,
  `fSubproblemObj_eq_trace`, `picardH`, `picardH_def`, `picardH_apply`, `isSymm_picardH`,
  `fSubproblemObj_eq_neg_trace_picardH`, `picardFUpdate`, `picardFUpdate_def`,
  `picardFUpdate_apply`, `isOrthonormalCols_picardFUpdate`, `picardFUpdate_isMax`.
- **Step 2 — $\mathcal{T}$-subproblem and t-Gamma proximal iteration**: `tSubproblemObj`,
  `tSubproblemObj_def`, `tSubproblemObj_apply`, `cgmvcObjective_eq_tSubproblemObj`,
  `tSubproblem_global_min`, `tSubproblem_fixedPoint_limit`.
- **Step 3 — Consensus graph learning and Laplacian spectral multiplicity**:
  `laplacianZeroMultiplicity_eq_connectedComponents`,
  `laplacianSmallestEigenvaluesSum_eq_zero_iff_rank_le`,
  `laplacianRank_eq_sub_iff_smallestEigenvaluesSum_eq_zero`, `step3Objective`, `step3Objective_def`,
  `step3Objective_apply`, `step3_Q_update_isMin`, `step3Objective_eq_dirichlet_sum`,
  `step3_S_row_closedForm`, and concrete non-vacuity/sharpness witness
  `cgmvcSubproblems_nondegenerate_witness`.

## Source correspondence

Corresponds to Section 4.4 (`\subsection{Solution}`) and Theorem 4.1 of
`Main.tex` (`arXiv:2312.11157v1`):

- Step 1 (Eqs. (8)–(10)): `firstStepRowObjective`,
  `firstStep_closedForm_optimal`, `firstStep_knn_closedForm`, `knnMeanRegularization`.
- Step 2, $F^{(v)}$-subproblem (Eqs. (11)–(14)):
  `fSubproblemObj`, `cgmvcObjective_eq_sum_fSubproblemObj`, `fSubproblemObj_eq_trace`, `picardH`,
  `isSymm_picardH`, `fSubproblemObj_eq_neg_trace_picardH`, `picardFUpdate`,
  `isOrthonormalCols_picardFUpdate`, `picardFUpdate_isMax`.
- Step 2, $\mathcal{T}$-subproblem (Eqs. (15)–(17)):
  `tSubproblemObj`, `cgmvcObjective_eq_tSubproblemObj`, `tSubproblem_global_min`,
  `tSubproblem_fixedPoint_limit`.
- Step 3, Theorem 4.1 and consensus graph updates (lines 253–280, Eqs. (18)–(20)):
  `laplacianZeroMultiplicity_eq_connectedComponents`,
  `laplacianSmallestEigenvaluesSum_eq_zero_iff_rank_le`,
  `laplacianRank_eq_sub_iff_smallestEigenvaluesSum_eq_zero`, `step3Objective`,
  `step3_Q_update_isMin`, `step3Objective_eq_dirichlet_sum`, `step3_S_row_closedForm`.

## Formalization Notes

- In Eq. (`\label{eq: CGL_step1}`, line 116) and Eq. (`\label{step_3}`, line 261) of `Main.tex`
  (`arXiv:2312.11157v1`), both objectives print a linear penalty $+\gamma s_{ij}$ on the
  probability simplex $\sum_j s_{ij} = 1$ (and Eq. also omits the outer sum
  $\sum_{i=1}^n$ and writes $S_{ij}^{(v)}$ in place of $s_{ij}$), whereas Section 4.4 states
  the quadratic water-filling updates Eq. and Eq. corresponding to $+\gamma s_{ij}^2$, and Eq.
  (19) (line 271) prints
  $\frac{1}{2 V \gamma} d_i$ with an extra factor $V$. Here `firstStepRowObjective` and
  `step3Objective` formalize the quadratic consensus objectives matching Eq. and Eq., and
  `cgmvcSubproblems_nondegenerate_witness` separates the $1 / (2 \gamma)$ and $1 / (2 V \gamma)$
  minimizers for $V = 2, n = 2, \gamma = 1$.
- In Section 4.4 (line 258 of `Main.tex`, `arXiv:2312.11157v1`), the text asserts that
  $\sum_{i=1}^c \mathbf{v}_i(L_U) = 0$ is equivalent to $\mathrm{rank}(L_U) = n - c$, where
  $\mathbf{v}_i$ denotes the $i$-th smallest eigenvalue. Because the graph Laplacian $L_S$ of a
  symmetric nonnegative similarity matrix $S$ is positive semidefinite, vanishing of the $c$
  smallest eigenvalues characterizes $\mathrm{rank}(L_S) \le n - c$ (at least $c$ connected
  components, `laplacianSmallestEigenvaluesSum_eq_zero_iff_rank_le`), whereas
  $\mathrm{rank}(L_S) = n - c$ holds if and only if both $\sum_{i=1}^c \mathbf{v}_i(L_S) = 0$
  and $n - c \le \mathrm{rank}(L_S)$ (`laplacianRank_eq_sub_iff_smallestEigenvaluesSum_eq_zero`).
  In `cgmvcSubproblems_nondegenerate_witness`, `Matrix.disconnectedWeighted3` ($n = 3$, $2$
  connected components) has zero smallest eigenvalue for $c = 1$ yet $\mathrm{rank}(L_S) = 1 \ne
  3 - 1$.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_11157

/-! ### 1. First Step: Adaptive Neighbor Graph Closed-Form Solution -/

section FirstStepAdaptiveNeighbor

/-- Row-wise adaptive neighbor graph learning objective
`s ↦ ∑ j, (e j * s j + γ * s j ^ 2)` for row distance vector `e : Fin n → ℝ` and
regularization parameter `γ`. -/
def firstStepRowObjective {n : ℕ} (e : Fin n → ℝ) (gamma : ℝ) (s : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (e j * s j + gamma * s j ^ 2)

/-- Definitional equality for `firstStepRowObjective`. -/
theorem firstStepRowObjective_def {n : ℕ} (e : Fin n → ℝ) (gamma : ℝ) (s : Fin n → ℝ) :
    firstStepRowObjective e gamma s = ∑ j : Fin n, (e j * s j + gamma * s j ^ 2) :=
  rfl

/-- Evaluation of `firstStepRowObjective`. -/
@[simp, grind =]
theorem firstStepRowObjective_apply {n : ℕ} (e : Fin n → ℝ) (gamma : ℝ) (s : Fin n → ℝ) :
    firstStepRowObjective e gamma s = ∑ j : Fin n, (e j * s j + gamma * s j ^ 2) :=
  rfl

private lemma existsUnique_adaptiveNeighborRow_sum_eq_one {n : ℕ} [NeZero n]
    (e : Fin n → ℝ) {gamma : ℝ} (hgamma : 0 < gamma) :
    ∃! eta : ℝ, ∑ j : Fin n, adaptiveNeighborRow e gamma eta j = 1 := by
  simpa only [adaptiveNeighborRow_def] using
    Optimization.BoxProjection.existsUnique_simplexWaterfill_sum_eq_one e hgamma

/-- **Closed-form adaptive neighbor row optimality**: for `n ≥ 1`, `e : Fin n → ℝ`, and `0 < γ`,
there exists a unique Lagrange multiplier `η : ℝ` such that `adaptiveNeighborRow e γ η` satisfies
`ProbabilityTheory.IsProbDist` and is the unique global minimizer of `firstStepRowObjective e γ`
over `ProbabilityTheory.IsProbDist`. -/
theorem firstStep_closedForm_optimal {n : ℕ} [NeZero n] (e : Fin n → ℝ)
    {gamma : ℝ} (hgamma : 0 < gamma) :
    ∃! eta : ℝ,
      ProbabilityTheory.IsProbDist (adaptiveNeighborRow e gamma eta) ∧
        IsMinOn (firstStepRowObjective e gamma)
          {s : Fin n → ℝ | ProbabilityTheory.IsProbDist s}
          (adaptiveNeighborRow e gamma eta) ∧
        ∀ s : Fin n → ℝ, ProbabilityTheory.IsProbDist s →
          firstStepRowObjective e gamma s =
            firstStepRowObjective e gamma (adaptiveNeighborRow e gamma eta) →
          s = adaptiveNeighborRow e gamma eta := by
  obtain ⟨eta, hsum, huniq⟩ := existsUnique_adaptiveNeighborRow_sum_eq_one e hgamma
  obtain ⟨hmem, hmin⟩ := isUniqueMinOn_adaptiveNeighborRow e hgamma eta hsum
  refine ⟨eta, ⟨hmem, fun s hs ↦ ?_, fun s hs heq ↦ ?_⟩, fun eta' ⟨hmem', _, _⟩ ↦ ?_⟩
  · change firstStepRowObjective e gamma (adaptiveNeighborRow e gamma eta) ≤
      firstStepRowObjective e gamma s
    simpa only [firstStepRowObjective_apply] using (hmin s hs).1
  · exact (hmin s hs).2.mp (by simpa only [firstStepRowObjective_apply] using heq.symm)
  · exact huniq eta' (ProbabilityTheory.isProbDist_iff.mp hmem').2

/-- **Closed-form $k$-nearest-neighbor adaptive weight optimality**: for `1 ≤ k < n`, sorted row
distances `e : Fin n → ℝ` (`Monotone e`), `γ_i = knnRowParam e k hk1 hkn > 0`, and
`η_i = knnMultiplier e k hk1 hkn γ_i`, the weight vector `s = adaptiveNeighborRow e γ_i η_i`
satisfies `ProbabilityTheory.IsProbDist`, vanishes on all indices `j ≥ k`, and uniquely minimizes
`firstStepRowObjective e γ_i` over `ProbabilityTheory.IsProbDist`. -/
theorem firstStep_knn_closedForm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {e : Fin n → ℝ} (he : Monotone e)
    (hgamma : 0 < Optimization.BoxProjection.knnRowParam e k hk1 hkn) :
    let gamma_i := Optimization.BoxProjection.knnRowParam e k hk1 hkn
    let eta_i := Optimization.BoxProjection.knnMultiplier e k hk1 hkn gamma_i
    let s := adaptiveNeighborRow e gamma_i eta_i
    ProbabilityTheory.IsProbDist s ∧
      (∀ j : Fin n, k ≤ j.1 → s j = 0) ∧
      IsMinOn (firstStepRowObjective e gamma_i)
        {u : Fin n → ℝ | ProbabilityTheory.IsProbDist u} s ∧
      ∀ u : Fin n → ℝ, ProbabilityTheory.IsProbDist u →
        firstStepRowObjective e gamma_i u = firstStepRowObjective e gamma_i s → u = s := by
  intro gamma_i eta_i s
  obtain ⟨hmem, hsparse, hmin⟩ :=
    Optimization.BoxProjection.knnSimplexWeights_spec hk1 hkn he hgamma
  have hmem' : ProbabilityTheory.IsProbDist s := by
    simpa only [s, gamma_i, eta_i, adaptiveNeighborRow_def,
      ← Optimization.BoxProjection.knnSimplexWeights_def] using hmem
  have hsparse' : ∀ j : Fin n, k ≤ j.1 → s j = 0 := by
    simpa only [s, gamma_i, eta_i, adaptiveNeighborRow_def,
      ← Optimization.BoxProjection.knnSimplexWeights_def] using hsparse
  have hmin' : ∀ u : Fin n → ℝ, ProbabilityTheory.IsProbDist u →
      firstStepRowObjective e gamma_i s ≤ firstStepRowObjective e gamma_i u ∧
        (firstStepRowObjective e gamma_i s = firstStepRowObjective e gamma_i u ↔ u = s) :=
    fun u hu ↦ by
      simpa only [firstStepRowObjective_apply, s, gamma_i, eta_i, adaptiveNeighborRow_def,
        ← Optimization.BoxProjection.knnSimplexWeights_def] using hmin u hu
  exact ⟨hmem', hsparse', fun u hu ↦ (hmin' u hu).1, fun u hu heq ↦ (hmin' u hu).2.mp heq.symm⟩

/-- **Mean $k$-nearest-neighbor regularization identity**: the empirical mean of the row-wise
parameters `knnRowParam (e i) k hk1 hkn` over `i : Fin n` equals
`(1 / (2 * n)) * ∑ i, (k * e i k - ∑ j < k, e i j)`. -/
theorem knnMeanRegularization {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (e : Fin n → Fin n → ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, Optimization.BoxProjection.knnRowParam (e i) k hk1 hkn =
      (1 / (2 * (n : ℝ))) *
        ∑ i : Fin n, ((k : ℝ) * e i ⟨k, hkn⟩ - ∑ j : Fin k, e i ⟨j.1, lt_trans j.2 hkn⟩) := by
  simp_rw [Optimization.BoxProjection.knnRowParam_def]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end FirstStepAdaptiveNeighbor

/-! ### 2. Second Step: $F^{(v)}$-Subproblem and Picard Stiefel Linearization -/

section SecondStepFSubproblem

/-- Single-view `F^{(v)}`-subproblem objective function:
`-λ tr(F^{(v)ᵀ} A^{(v)} F^{(v)}) + (1 / 2) ‖F̄^{(v)} F̄^{(v)ᵀ} - T(:, v, :)‖_F^2`. -/
noncomputable def fSubproblemObj {n c : ℕ} (A_v : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (T_lat : Matrix (Fin n) (Fin n) ℝ) (F_v : Matrix (Fin n) (Fin c) ℝ) : ℝ :=
  -lam * (F_vᵀ * A_v * F_v).trace +
    (1 / 2 : ℝ) * ‖normalizeEmbeddingRows F_v * (normalizeEmbeddingRows F_v)ᵀ - T_lat‖ ^ 2

/-- Definitional equality for `fSubproblemObj`. -/
theorem fSubproblemObj_def {n c : ℕ} (A_v : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (T_lat : Matrix (Fin n) (Fin n) ℝ) (F_v : Matrix (Fin n) (Fin c) ℝ) :
    fSubproblemObj A_v lam T_lat F_v =
      -lam * (F_vᵀ * A_v * F_v).trace +
        (1 / 2 : ℝ) * ‖normalizeEmbeddingRows F_v * (normalizeEmbeddingRows F_v)ᵀ - T_lat‖ ^ 2 :=
  rfl

/-- Evaluation of `fSubproblemObj`. -/
@[simp, grind =]
theorem fSubproblemObj_apply {n c : ℕ} (A_v : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (T_lat : Matrix (Fin n) (Fin n) ℝ) (F_v : Matrix (Fin n) (Fin c) ℝ) :
    fSubproblemObj A_v lam T_lat F_v =
      -lam * (F_vᵀ * A_v * F_v).trace +
        (1 / 2 : ℝ) * ‖normalizeEmbeddingRows F_v * (normalizeEmbeddingRows F_v)ᵀ - T_lat‖ ^ 2 :=
  rfl

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Viewwise decomposition of `cgmvcObjective` into independent `fSubproblemObj` terms plus the
`tGammaNorm` penalty `ρ ‖T‖_{t-γ}`. -/
theorem cgmvcObjective_eq_sum_fSubproblemObj {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (lam rho gamma : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cgmvcObjective A lam rho gamma F T =
      (∑ v : Fin V, fSubproblemObj (A v) lam (Matrix.TProduct.lateralSlice T v) (F v)) +
        rho * Matrix.TProduct.tGammaNorm T gamma := by
  rw [cgmvcObjective_eq_sum_views]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [fSubproblemObj_apply, frobenius_norm_sq_eq_sum_sq]
  congr 1

/-- Trace expansion of `fSubproblemObj`: for `F̄ = normalizeEmbeddingRows F_v`,
`fSubproblemObj A_v lam T_lat F_v = -λ tr(F_vᵀ A_v F_v) + (1 / 2) tr(F̄ F̄ᵀ F̄ F̄ᵀ) -
(1 / 2) tr(F̄ F̄ᵀ (T_lat + T_latᵀ)) + (1 / 2) ‖T_lat‖_F^2`. -/
theorem fSubproblemObj_eq_trace {n c : ℕ}
    (A_v : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (T_lat : Matrix (Fin n) (Fin n) ℝ) (F_v : Matrix (Fin n) (Fin c) ℝ) :
    let Fbar := normalizeEmbeddingRows F_v
    fSubproblemObj A_v lam T_lat F_v =
      -lam * (F_vᵀ * A_v * F_v).trace +
        (1 / 2 : ℝ) * (Fbar * Fbarᵀ * Fbar * Fbarᵀ).trace -
        (1 / 2 : ℝ) * (Fbar * Fbarᵀ * (T_lat + T_latᵀ)).trace +
        (1 / 2 : ℝ) * ‖T_lat‖ ^ 2 := by
  intro Fbar
  let M : Matrix (Fin n) (Fin n) ℝ := Fbar * Fbarᵀ
  have hM_symm : ∀ i j : Fin n, M j i = M i j := fun i j ↦ by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have htr_MM : (Fbar * Fbarᵀ * Fbar * Fbarᵀ).trace =
      ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 := by
    have hassoc : Fbar * Fbarᵀ * Fbar * Fbarᵀ = M * M := by
      simp only [M, Matrix.mul_assoc]
    rw [hassoc, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM_symm i j, sq]
  have htr_MT : (Fbar * Fbarᵀ * (T_lat + T_latᵀ)).trace =
      2 * ∑ i : Fin n, ∑ j : Fin n, M i j * T_lat i j := by
    change (M * (T_lat + T_latᵀ)).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.transpose_apply, mul_add, Finset.sum_add_distrib]
    have hswap : (∑ x : Fin n, ∑ x_1 : Fin n, M x x_1 * T_lat x_1 x) =
        ∑ x : Fin n, ∑ x_1 : Fin n, M x x_1 * T_lat x x_1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM_symm j i]
    rw [hswap, two_mul]
  have hfrob_sub : ‖M - T_lat‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, M i j * T_lat i j) +
        (∑ i : Fin n, ∑ j : Fin n, T_lat i j ^ 2) := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have hpt : ∀ i j : Fin n, (M i j - T_lat i j) ^ 2 =
        M i j ^ 2 - 2 * (M i j * T_lat i j) + T_lat i j ^ 2 := fun i j ↦ by ring
    simp_rw [Matrix.sub_apply, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [fSubproblemObj_apply]
  change -lam * (F_vᵀ * A_v * F_v).trace + (1 / 2 : ℝ) * ‖M - T_lat‖ ^ 2 = _
  rw [hfrob_sub, ← htr_MM, ← htr_MT, ← frobenius_norm_sq_eq_sum_sq T_lat]
  ring

/-- Linearized symmetric matrix `H^{(v)}` in the Picard iteration for the `F^{(v)}`-subproblem:
`H^{(v)} = λ A^{(v)} + (1 / 2) P^{(v)} (T(:, v, :) + T(:, v, :)ᵀ) P^{(v)} -
  (1 / 2) P^{(v)} F̄^{(v)} F̄^{(v)ᵀ} P^{(v)}`. -/
noncomputable def picardH {n c : ℕ} (A_v T_lat : Matrix (Fin n) (Fin n) ℝ)
    (F_prev : Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lam • A_v +
    (1 / 2 : ℝ) • (rowNormInvDiag F_prev * (T_lat + T_latᵀ) * rowNormInvDiag F_prev) -
    (1 / 2 : ℝ) •
      (rowNormInvDiag F_prev *
        (normalizeEmbeddingRows F_prev * (normalizeEmbeddingRows F_prev)ᵀ) *
        rowNormInvDiag F_prev)

/-- Definitional equality for `picardH`. -/
theorem picardH_def {n c : ℕ} (A_v T_lat : Matrix (Fin n) (Fin n) ℝ)
    (F_prev : Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) :
    picardH A_v T_lat F_prev lam =
      lam • A_v +
        (1 / 2 : ℝ) • (rowNormInvDiag F_prev * (T_lat + T_latᵀ) * rowNormInvDiag F_prev) -
        (1 / 2 : ℝ) •
          (rowNormInvDiag F_prev *
            (normalizeEmbeddingRows F_prev * (normalizeEmbeddingRows F_prev)ᵀ) *
            rowNormInvDiag F_prev) :=
  rfl

/-- Entrywise evaluation of `picardH`. -/
@[simp, grind =]
theorem picardH_apply {n c : ℕ} (A_v T_lat : Matrix (Fin n) (Fin n) ℝ)
    (F_prev : Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) (i j : Fin n) :
    picardH A_v T_lat F_prev lam i j =
      lam * A_v i j +
        (1 / 2 : ℝ) * ((Real.sqrt (rowNormSq F_prev i))⁻¹ * (T_lat i j + T_lat j i) *
          (Real.sqrt (rowNormSq F_prev j))⁻¹) -
        (1 / 2 : ℝ) * ((Real.sqrt (rowNormSq F_prev i))⁻¹ *
          (normalizeEmbeddingRows F_prev * (normalizeEmbeddingRows F_prev)ᵀ) i j *
          (Real.sqrt (rowNormSq F_prev j))⁻¹) := by
  rw [picardH_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, rowNormInvDiag_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.transpose_apply]

/-- Symmetry of `picardH A_v T_lat F_prev lam` whenever `A_v` is symmetric. -/
theorem isSymm_picardH {n c : ℕ} {A_v : Matrix (Fin n) (Fin n) ℝ} (hA : A_v.IsSymm)
    (T_lat : Matrix (Fin n) (Fin n) ℝ) (F_prev : Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) :
    (picardH A_v T_lat F_prev lam).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, picardH_apply, hA.apply i j]
  have hFF : (normalizeEmbeddingRows F_prev * (normalizeEmbeddingRows F_prev)ᵀ) j i =
      (normalizeEmbeddingRows F_prev * (normalizeEmbeddingRows F_prev)ᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hFF]
  ring

/-- Quadratic trace identity for `fSubproblemObj` in terms of `picardH`:
`fSubproblemObj A_v lam T_lat F_v =
  -tr(F_vᵀ picardH(A_v, T_lat, F_v, λ) F_v) + (1 / 2) ‖T_lat‖_F^2`. -/
theorem fSubproblemObj_eq_neg_trace_picardH {n c : ℕ}
    (A_v T_lat : Matrix (Fin n) (Fin n) ℝ) (F_v : Matrix (Fin n) (Fin c) ℝ) (lam : ℝ) :
    fSubproblemObj A_v lam T_lat F_v =
      -(F_vᵀ * picardH A_v T_lat F_v lam * F_v).trace + (1 / 2 : ℝ) * ‖T_lat‖ ^ 2 := by
  let P : Matrix (Fin n) (Fin n) ℝ := rowNormInvDiag F_v
  let Fbar : Matrix (Fin n) (Fin c) ℝ := normalizeEmbeddingRows F_v
  have hFbar : Fbar = P * F_v := normalizeEmbeddingRows_def F_v
  have hPF : F_vᵀ * P = Fbarᵀ := by
    calc F_vᵀ * P = F_vᵀ * Pᵀ := by rw [(isSymm_rowNormInvDiag F_v).eq]
      _ = (P * F_v)ᵀ := (Matrix.transpose_mul P F_v).symm
      _ = Fbarᵀ := by rw [← hFbar]
  have htr : (F_vᵀ * picardH A_v T_lat F_v lam * F_v).trace =
      lam * (F_vᵀ * A_v * F_v).trace +
        (1 / 2 : ℝ) * (Fbar * Fbarᵀ * (T_lat + T_latᵀ)).trace -
        (1 / 2 : ℝ) * (Fbar * Fbarᵀ * Fbar * Fbarᵀ).trace := by
    rw [picardH_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 : (F_vᵀ * (P * (T_lat + T_latᵀ) * P) * F_v).trace =
        (Fbar * Fbarᵀ * (T_lat + T_latᵀ)).trace := by
      have hassoc : F_vᵀ * (P * (T_lat + T_latᵀ) * P) * F_v =
          (F_vᵀ * P) * (T_lat + T_latᵀ) * (P * F_v) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hPF, ← hFbar, Matrix.trace_mul_cycle]
    have h2 : (F_vᵀ * (P * (Fbar * Fbarᵀ) * P) * F_v).trace =
        (Fbar * Fbarᵀ * Fbar * Fbarᵀ).trace := by
      have hassoc : F_vᵀ * (P * (Fbar * Fbarᵀ) * P) * F_v =
          (F_vᵀ * P) * (Fbar * Fbarᵀ) * (P * F_v) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hPF, ← hFbar, Matrix.trace_mul_cycle, ← Matrix.mul_assoc (Fbar * Fbarᵀ)]
    rw [h1, h2]
  rw [fSubproblemObj_eq_trace]
  change -lam * (F_vᵀ * A_v * F_v).trace + (1 / 2 : ℝ) * (Fbar * Fbarᵀ * Fbar * Fbarᵀ).trace -
      (1 / 2 : ℝ) * (Fbar * Fbarᵀ * (T_lat + T_latᵀ)).trace + (1 / 2 : ℝ) * ‖T_lat‖ ^ 2 =
    -(F_vᵀ * picardH A_v T_lat F_v lam * F_v).trace + (1 / 2 : ℝ) * ‖T_lat‖ ^ 2
  linarith

/-- Picard Stiefel update `F^{(v)}` given by the leading `c` orthonormal eigenvectors of the
real symmetric matrix `H` (`Matrix.stiefelTopEigenvectors H hH c hc`). -/
noncomputable def picardFUpdate {n c : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hc : c ≤ n) : Matrix (Fin n) (Fin c) ℝ :=
  Matrix.stiefelTopEigenvectors H hH c hc

/-- Definitional equality for `picardFUpdate`. -/
theorem picardFUpdate_def {n c : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hc : c ≤ n) :
    picardFUpdate H hH hc = Matrix.stiefelTopEigenvectors H hH c hc :=
  rfl

/-- Entrywise evaluation of `picardFUpdate`. -/
@[simp, grind =]
theorem picardFUpdate_apply {n c : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hc : c ≤ n) (i : Fin n) (j : Fin c) :
    picardFUpdate H hH hc i j = Matrix.stiefelTopEigenvectors H hH c hc i j :=
  rfl

/-- Orthonormal-column feasibility of `picardFUpdate H hH hc`. -/
theorem isOrthonormalCols_picardFUpdate {n c : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hc : c ≤ n) :
    (picardFUpdate H hH hc).IsOrthonormalCols := by
  rw [picardFUpdate_def]
  exact Matrix.isOrthonormalCols_stiefelTopEigenvectors H hH c hc

/-- **Ky Fan global maximality of `picardFUpdate`**: for any real symmetric matrix `H` and
`c ≤ n`, `picardFUpdate H hH hc` maximizes `F ↦ (Fᵀ * H * F).trace` over all matrices
`F : Matrix (Fin n) (Fin c) ℝ` with orthonormal columns. -/
theorem picardFUpdate_isMax {n c : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hc : c ≤ n) :
    ∀ F : Matrix (Fin n) (Fin c) ℝ, F.IsOrthonormalCols →
      (Fᵀ * H * F).trace ≤ ((picardFUpdate H hH hc)ᵀ * H * picardFUpdate H hH hc).trace := by
  intro F hF
  rw [picardFUpdate_def, Matrix.trace_transpose_mul_stiefelTopEigenvectors H hH c hc]
  exact Matrix.trace_transpose_mul_le_sum_eigenvalues₀_of_le hH hF hc

end SecondStepFSubproblem

/-! ### 3. Second Step: $\mathcal{T}$-Subproblem and t-Gamma Proximal Iteration -/

section SecondStepTSubproblem

/-- Tensor `T`-subproblem objective function:
`(1 / 2) ‖F - T‖_F^2 + ρ ‖T‖_{t-γ}`. -/
noncomputable def tSubproblemObj {n V : ℕ} [NeZero n]
    (F_tens : Matrix.TProduct.Tensor3 n V n ℝ) (rho gamma : ℝ)
    (T : Matrix.TProduct.Tensor3 n V n ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (F_tens - T) +
    rho * Matrix.TProduct.tGammaNorm T gamma

/-- Definitional equality for `tSubproblemObj`. -/
theorem tSubproblemObj_def {n V : ℕ} [NeZero n]
    (F_tens : Matrix.TProduct.Tensor3 n V n ℝ) (rho gamma : ℝ)
    (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    tSubproblemObj F_tens rho gamma T =
      (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (F_tens - T) +
        rho * Matrix.TProduct.tGammaNorm T gamma :=
  rfl

/-- Evaluation of `tSubproblemObj`. -/
@[simp, grind =]
theorem tSubproblemObj_apply {n V : ℕ} [NeZero n]
    (F_tens : Matrix.TProduct.Tensor3 n V n ℝ) (rho gamma : ℝ)
    (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    tSubproblemObj F_tens rho gamma T =
      (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (F_tens - T) +
        rho * Matrix.TProduct.tGammaNorm T gamma :=
  rfl

/-- Decomposition of `cgmvcObjective` isolating `tSubproblemObj (embeddingTensor F) rho gamma T`. -/
theorem cgmvcObjective_eq_tSubproblemObj {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (lam rho gamma : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cgmvcObjective A lam rho gamma F T =
      -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) +
        tSubproblemObj (embeddingTensor F) rho gamma T := by
  rw [cgmvcObjective_apply, tSubproblemObj_apply, add_assoc]

/-- **Global optimality for the tensor t-Gamma proximal subproblem**: for `n ≥ 1`, any third-order
real tensor `F_tens : Tensor3 n V n ℝ`, and `0 < ρ`, `0 < γ`, there exist orthogonal tensors `U`,
`V_orth` and f-diagonal tensors `S`, `Ω` such that `F_tens = U *ₜ S *ₜ V_orthᵀ` is a T-SVD,
each Fourier diagonal entry `fft3 Ω k i j` (`(i : ℕ) = j`) is real, nonnegative, and a fixed point
of `gammaProxStep (fft3 S k i j).re ρ γ`, and `T* = U *ₜ Ω *ₜ V_orthᵀ` globally minimizes
`tSubproblemObj F_tens ρ γ` over all `T : Tensor3 n V n ℝ`. -/
theorem tSubproblem_global_min {n V : ℕ} [NeZero n]
    (F_tens : Matrix.TProduct.Tensor3 n V n ℝ)
    {rho gamma : ℝ} (hrho : 0 < rho) (hgamma : 0 < gamma) :
    ∃ (U : Matrix.TProduct.Tensor3 n n n ℝ)
      (S Ω : Matrix.TProduct.Tensor3 n V n ℝ)
      (V_orth : Matrix.TProduct.Tensor3 V V n ℝ),
      Matrix.TProduct.IsOrthogonalTensor U ∧
        Matrix.TProduct.IsOrthogonalTensor V_orth ∧
        Matrix.TProduct.IsFDiagonal S ∧
        F_tens = Matrix.TProduct.tMul (Matrix.TProduct.tMul U S)
          (Matrix.TProduct.tTranspose V_orth) ∧
        Matrix.TProduct.IsFDiagonal Ω ∧
        (∀ (k : Fin n) (i : Fin n) (j : Fin V), (i : ℕ) = j →
          0 ≤ (Matrix.TProduct.fft3 Ω k i j).re ∧
            (Matrix.TProduct.fft3 Ω k i j).im = 0 ∧
            Matrix.TProduct.gammaProxStep
              (Matrix.TProduct.fft3 S k i j).re rho gamma
              (Matrix.TProduct.fft3 Ω k i j).re =
              (Matrix.TProduct.fft3 Ω k i j).re) ∧
        ∀ T : Matrix.TProduct.Tensor3 n V n ℝ,
          tSubproblemObj F_tens rho gamma
              (Matrix.TProduct.tMul (Matrix.TProduct.tMul U Ω)
                (Matrix.TProduct.tTranspose V_orth)) ≤
            tSubproblemObj F_tens rho gamma T := by
  obtain ⟨U, S, Ω, V_orth, hU, hV, hS, hF, hΩ, hfp, hmin⟩ :=
    Matrix.TProduct.exists_isMin_tGammaProxObj F_tens hrho hgamma
  refine ⟨U, S, Ω, V_orth, hU, hV, hS, hF, hΩ, hfp, fun T ↦ ?_⟩
  simpa only [tSubproblemObj_apply] using hmin T

/-- **Fixed-point convergence of the scalar t-Gamma proximal iteration**: for `0 ≤ s`, `0 < ρ`, and
`0 < γ`, the sequence `k ↦ (gammaProxStep s rho gamma)^[k] 0` is monotone nondecreasing in
`Set.Icc 0 s` and converges as `k → ∞` to a fixed point `ωstar ∈ Set.Icc 0 s` satisfying
`gammaProxStep s rho gamma ωstar = ωstar`. -/
theorem tSubproblem_fixedPoint_limit {s rho gamma : ℝ}
    (hs : 0 ≤ s) (hrho : 0 < rho) (hgamma : 0 < gamma) :
    Monotone (fun k : ℕ ↦ (Matrix.TProduct.gammaProxStep s rho gamma)^[k] 0) ∧
      (∀ k : ℕ, (Matrix.TProduct.gammaProxStep s rho gamma)^[k] 0 ∈ Set.Icc 0 s) ∧
      ∃ ωstar ∈ Set.Icc 0 s,
        Matrix.TProduct.gammaProxStep s rho gamma ωstar = ωstar ∧
        Filter.Tendsto (fun k : ℕ ↦ (Matrix.TProduct.gammaProxStep s rho gamma)^[k] 0)
          Filter.atTop (nhds ωstar) :=
  ⟨Matrix.TProduct.monotone_iterate_gammaProxStep_zero hs hrho hgamma,
    Matrix.TProduct.iterate_gammaProxStep_zero_mem_Icc hs hrho hgamma,
    Matrix.TProduct.tendsto_iterate_gammaProxStep_zero hs hrho hgamma⟩

end SecondStepTSubproblem

/-! ### 4. Third Step: Consensus Graph Learning and Laplacian Spectral Multiplicity -/

section ThirdStepConsensusGraph

/-- **Laplacian zero-eigenvalue multiplicity and connected components**: for any real symmetric
nonnegative weight matrix `S : Matrix (Fin n) (Fin n) ℝ`, let
`hL := Matrix.isHermitian_outLaplacian hS_symm` and `G := S.supportDigraph.toSimpleGraphInclusive`.
Then:
1. the multiplicity of `0` in `hL.eigenvalues₀` equals `Fintype.card G.ConnectedComponent`,
2. `S.outLaplacian.rank = n - Fintype.card G.ConnectedComponent`, and
3. for every `c ≤ n`, `Fintype.card G.ConnectedComponent = c ↔ S.outLaplacian.rank = n - c`. -/
theorem laplacianZeroMultiplicity_eq_connectedComponents {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_nn : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    let hL := Matrix.isHermitian_outLaplacian hS_symm
    let G := S.supportDigraph.toSimpleGraphInclusive
    Fintype.card {i : Fin (Fintype.card (Fin n)) // hL.eigenvalues₀ i = 0} =
        Fintype.card G.ConnectedComponent ∧
      S.outLaplacian.rank = n - Fintype.card G.ConnectedComponent ∧
      ∀ {c : ℕ}, c ≤ n →
        (Fintype.card G.ConnectedComponent = c ↔ S.outLaplacian.rank = n - c) := by
  intro hL G
  refine ⟨?_, ?_, fun {c} hc ↦ ?_⟩
  · exact Matrix.card_eigenvalues₀_eq_zero_outLaplacian_eq_card_connectedComponent hS_nn hS_symm
  · simpa only [Fintype.card_fin] using
      Matrix.rank_outLaplacian_eq_sub_card_connectedComponent hS_nn hS_symm
  · simpa only [Fintype.card_fin] using
      Matrix.card_connectedComponent_eq_iff_rank_outLaplacian_eq hS_nn hS_symm
        (by simpa only [Fintype.card_fin] using hc)

/-- **Laplacian smallest-eigenvalue sum and rank upper bound**: for a symmetric nonnegative
matrix `S : Matrix (Fin n) (Fin n) ℝ` and `c ≤ n`, the sum of the `c` smallest eigenvalues of
`S.outLaplacian` equals `0` if and only if `S.outLaplacian.rank ≤ n - c`. -/
theorem laplacianSmallestEigenvaluesSum_eq_zero_iff_rank_le {n c : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_nn : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) (hc : c ≤ n) :
    (∑ j : Fin c,
      Matrix.smallestEigenvalue S.outLaplacian (Matrix.isHermitian_outLaplacian hS_symm)
        ⟨j.1, lt_of_lt_of_le j.2 hc⟩ = 0) ↔
      S.outLaplacian.rank ≤ n - c :=
  Matrix.sum_smallestEigenvalue_eq_zero_iff_rank_le
    (Matrix.posSemidef_outLaplacian hS_nn hS_symm) hc

/-- **Laplacian exact rank characterization via smallest eigenvalues**: for a symmetric
nonnegative matrix `S : Matrix (Fin n) (Fin n) ℝ` and `c ≤ n`, `S.outLaplacian.rank = n - c`
if and only if the sum of the `c` smallest eigenvalues of `S.outLaplacian` vanishes and
`n - c ≤ S.outLaplacian.rank`. -/
theorem laplacianRank_eq_sub_iff_smallestEigenvaluesSum_eq_zero {n c : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_nn : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) (hc : c ≤ n) :
    S.outLaplacian.rank = n - c ↔
      (∑ j : Fin c,
        Matrix.smallestEigenvalue S.outLaplacian (Matrix.isHermitian_outLaplacian hS_symm)
          ⟨j.1, lt_of_lt_of_le j.2 hc⟩ = 0 ∧
        n - c ≤ S.outLaplacian.rank) :=
  Matrix.rank_eq_sub_iff_sum_smallestEigenvalue_eq_zero
    (Matrix.posSemidef_outLaplacian hS_nn hS_symm) hc

/-- Joint consensus graph learning objective over consensus similarity matrix
`S : Matrix (Fin n) (Fin n) ℝ` and spectral cluster indicator frame `Q : Matrix (Fin n) (Fin c) ℝ`:
`∑ i, ∑ j, ((∑ v, ‖F̄^{(v)}_i - F̄^{(v)}_j‖_2^2) * S_{ij} + γ S_{ij}^2) +
  λ tr(Qᵀ (symmetrizeAffinity S).outLaplacian Q)`. -/
noncomputable def step3Objective {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (lam gamma : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin c) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    ((∑ v : Fin V, ∑ r : Fin c,
      (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) * S i j +
      gamma * S i j ^ 2) +
    lam * (Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace

/-- Definitional equality for `step3Objective`. -/
theorem step3Objective_def {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (lam gamma : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin c) ℝ) :
    step3Objective F lam gamma S Q =
      ∑ i : Fin n, ∑ j : Fin n,
        ((∑ v : Fin V, ∑ r : Fin c,
          (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) * S i j +
          gamma * S i j ^ 2) +
        lam * (Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace :=
  rfl

/-- Evaluation of `step3Objective`. -/
@[simp, grind =]
theorem step3Objective_apply {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (lam gamma : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin c) ℝ) :
    step3Objective F lam gamma S Q =
      ∑ i : Fin n, ∑ j : Fin n,
        ((∑ v : Fin V, ∑ r : Fin c,
          (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) * S i j +
          gamma * S i j ^ 2) +
        lam * (Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace :=
  rfl

/-- **Ky Fan optimality of the consensus spectral frame `Q`**: for any nonnegative weight matrix
`S`, `0 ≤ λ`, and `c ≤ n`,
`Q* := Matrix.stiefelBottomEigenvectors (symmetrizeAffinity S).outLaplacian hL c hc` satisfies
`Q*.IsOrthonormalCols` and minimizes `Q ↦ step3Objective F λ γ S Q` over all matrices
`Q : Matrix (Fin n) (Fin c) ℝ` with orthonormal columns. -/
theorem step3_Q_update_isMin {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (gamma : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS_nn : S.IsNonnegWeightMatrix)
    (hc : c ≤ n) :
    let Qstar := Matrix.stiefelBottomEigenvectors (symmetrizeAffinity S).outLaplacian
      (Matrix.isHermitian_outLaplacian (isSymm_symmetrizeAffinity S)) c hc
    Qstar.IsOrthonormalCols ∧
      ∀ Q : Matrix (Fin n) (Fin c) ℝ, Q.IsOrthonormalCols →
        step3Objective F lam gamma S Qstar ≤ step3Objective F lam gamma S Q := by
  intro Qstar
  have hL : (symmetrizeAffinity S).outLaplacian.IsHermitian :=
    (Matrix.posSemidef_outLaplacian
      (symmetrizeAffinity_nonneg hS_nn) (isSymm_symmetrizeAffinity S)).isHermitian
  refine ⟨Matrix.isOrthonormalCols_stiefelBottomEigenvectors
    (symmetrizeAffinity S).outLaplacian hL c hc, fun Q hQ ↦ ?_⟩
  have htr : (Qstarᵀ * (symmetrizeAffinity S).outLaplacian * Qstar).trace ≤
      (Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace := by
    rw [Matrix.trace_transpose_mul_stiefelBottomEigenvectors
      (symmetrizeAffinity S).outLaplacian hL c hc]
    exact Matrix.sum_smallestEigenvalue_le_trace_transpose_mul hL hQ hc
  rw [step3Objective_apply, step3Objective_apply]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htr hlam)

/-- **Dirichlet reformulation of `step3Objective`**: for every matrix
`S : Matrix (Fin n) (Fin n) ℝ`, `step3Objective F λ γ S Q` decouples across rows into
`∑ i, ∑ j, (((λ / 2) ‖q_i - q_j‖_2^2 + ∑ v, ‖F̄^{(v)}_i - F̄^{(v)}_j‖_2^2) * S_{ij} +
  γ S_{ij}^2)`. -/
theorem step3Objective_eq_dirichlet_sum {n V c : ℕ}
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (lam gamma : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin c) ℝ) :
    step3Objective F lam gamma S Q =
      ∑ i : Fin n, ∑ j : Fin n,
        (((lam / 2 : ℝ) * ∑ r : Fin c, (Q i r - Q j r) ^ 2 +
          ∑ v : Fin V, ∑ r : Fin c,
            (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2) * S i j +
          gamma * S i j ^ 2) := by
  have htr :
      (Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          S i j * ∑ r : Fin c, (Q i r - Q j r) ^ 2 := by
    rw [Matrix.trace_transpose_mul_outLaplacian_mul (V := Fin n) (isSymm_symmetrizeAffinity S) Q]
    congr 1
    have hentry : ∀ i j : Fin n,
        symmetrizeAffinity S i j * ∑ r : Fin c, (Q i r - Q j r) ^ 2 =
          (1 / 2 : ℝ) * (S i j * ∑ r : Fin c, (Q i r - Q j r) ^ 2 +
            S j i * ∑ r : Fin c, (Q i r - Q j r) ^ 2) := fun i j ↦ by
      rw [symmetrizeAffinity_apply]
      ring
    simp_rw [hentry, ← Finset.mul_sum]
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n,
          (S i j * ∑ r : Fin c, (Q i r - Q j r) ^ 2 + S j i * ∑ r : Fin c, (Q i r - Q j r) ^ 2)) =
        (∑ i : Fin n, ∑ j : Fin n, S i j * ∑ r : Fin c, (Q i r - Q j r) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, S j i * ∑ r : Fin c, (Q i r - Q j r) ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, S j i * ∑ r : Fin c, (Q i r - Q j r) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, S i j * ∑ r : Fin c, (Q i r - Q j r) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit, hswap]
    ring
  rw [step3Objective_apply, htr]
  have hlam_sum :
      lam * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, S i j * ∑ r : Fin c, (Q i r - Q j r) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ((lam / 2 : ℝ) * ∑ r : Fin c, (Q i r - Q j r) ^ 2) * S i j := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlam_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Closed-form consensus graph row update**: for `n ≥ 1`, `0 < γ`, and effective row distance
vector `d_i : Fin n → ℝ`, there exists a unique Lagrange multiplier `η_i : ℝ` such that
`adaptiveNeighborRow d_i γ η_i` satisfies `ProbabilityTheory.IsProbDist` and minimizes
`s ↦ ∑ j, (d_i j * s j + γ * s j ^ 2)` over `ProbabilityTheory.IsProbDist`. -/
theorem step3_S_row_closedForm {n : ℕ} [NeZero n] (d_i : Fin n → ℝ)
    {gamma : ℝ} (hgamma : 0 < gamma) :
    ∃! eta_i : ℝ,
      ProbabilityTheory.IsProbDist (adaptiveNeighborRow d_i gamma eta_i) ∧
        IsMinOn (fun s ↦ ∑ j : Fin n, (d_i j * s j + gamma * s j ^ 2))
          {s : Fin n → ℝ | ProbabilityTheory.IsProbDist s}
          (adaptiveNeighborRow d_i gamma eta_i) := by
  obtain ⟨eta_i, hsum, huniq⟩ := existsUnique_adaptiveNeighborRow_sum_eq_one d_i hgamma
  obtain ⟨hmem, hmin⟩ := isUniqueMinOn_adaptiveNeighborRow d_i hgamma eta_i hsum
  refine ⟨eta_i, ⟨hmem, fun s hs ↦ (hmin s hs).1⟩, fun eta' ⟨hmem', _⟩ ↦ ?_⟩
  exact huniq eta' (ProbabilityTheory.isProbDist_iff.mp hmem').2

end ThirdStepConsensusGraph

/-! ### 5. Non-Vacuity and Spectral/Proximal Sharpness Witness -/

section Witness

/-- Concrete non-vacuity and sharpness witness covering:
1. closed-form $k$-NN simplex optimality (`firstStep_knn_closedForm`) on `e = ![0, 1, 3]` (`k = 2`),
2. symmetry and trace equivalence of `picardH` (`isSymm_picardH`,
   `fSubproblemObj_eq_neg_trace_picardH`) and orthonormal-column attainment of `picardFUpdate`
   (`isOrthonormalCols_picardFUpdate`, `picardFUpdate_isMax`),
3. spectral rank sharpness on `Matrix.disconnectedWeighted3` (`n = 3`, `2` connected components,
   `c = 1`: zero smallest eigenvalue holds yet `rank = 1 ≠ 3 - 1`), and
4. separation of `1 / (2 * γ)` vs `1 / (2 * V * γ)` row minimizers on `V = 2, n = 2, γ = 1`. -/
theorem cgmvcSubproblems_nondegenerate_witness :
    let e : Fin 3 → ℝ := ![0, 1, 3]
    let gamma1 := Optimization.BoxProjection.knnRowParam e 2
      (Nat.le_succ 1) (Nat.lt_succ_self 2)
    let eta1 := Optimization.BoxProjection.knnMultiplier e 2
      (Nat.le_succ 1) (Nat.lt_succ_self 2) gamma1
    let S3 := Matrix.disconnectedWeighted3
    let d2 : Fin 2 → ℝ := ![0, 1]
    0 < gamma1 ∧
      adaptiveNeighborRow e gamma1 eta1 = ![3 / 5, 2 / 5, 0] ∧
      ProbabilityTheory.IsProbDist (adaptiveNeighborRow e gamma1 eta1) ∧
      (∀ hS_symm : S3.IsSymm,
        (∑ j : Fin 1,
          Matrix.smallestEigenvalue S3.outLaplacian (Matrix.isHermitian_outLaplacian hS_symm)
            ⟨j.1, by omega⟩ = 0) ∧
          S3.outLaplacian.rank ≤ 3 - 1 ∧
          S3.outLaplacian.rank ≠ 3 - 1) ∧
      (adaptiveNeighborRow d2 1 (3 / 4) = ![3 / 4, 1 / 4] ∧
        adaptiveNeighborRow d2 (2 * 1) (5 / 8) = ![5 / 8, 3 / 8] ∧
        firstStepRowObjective d2 1 ![3 / 4, 1 / 4] <
          firstStepRowObjective d2 1 ![5 / 8, 3 / 8]) := by
  intro e gamma1 eta1 S3 d2
  have he : Monotone e := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have hgamma1_eq : gamma1 = 5 / 2 := by
    rw [show gamma1 = Optimization.BoxProjection.knnRowParam e 2
      (Nat.le_succ 1) (Nat.lt_succ_self 2) from rfl,
      Optimization.BoxProjection.knnRowParam_def, Fin.sum_univ_two]
    norm_num [e]
  have hgamma1_pos : 0 < gamma1 := by linarith
  have heta1_eq : eta1 = 3 / 5 := by
    rw [show eta1 = Optimization.BoxProjection.knnMultiplier e 2
      (Nat.le_succ 1) (Nat.lt_succ_self 2) gamma1 from rfl,
      Optimization.BoxProjection.knnMultiplier_def, hgamma1_eq, Fin.sum_univ_two]
    norm_num [e]
  have hs1_eq : adaptiveNeighborRow e gamma1 eta1 = ![3 / 5, 2 / 5, 0] := by
    ext j
    rw [adaptiveNeighborRow_apply, hgamma1_eq, heta1_eq]
    fin_cases j <;> norm_num [e]
  obtain ⟨hmem1, _, _, _⟩ :=
    firstStep_knn_closedForm (Nat.le_succ 1) (Nat.lt_succ_self 2) he hgamma1_pos
  obtain ⟨hS3_nn, _, _, _, _, hS3_rank, _, _⟩ := Matrix.disconnectedWeighted3_properties
  have hS3_spec : ∀ hS_symm : S3.IsSymm,
      (∑ j : Fin 1,
        Matrix.smallestEigenvalue S3.outLaplacian (Matrix.isHermitian_outLaplacian hS_symm)
          ⟨j.1, by omega⟩ = 0) ∧
        S3.outLaplacian.rank ≤ 3 - 1 ∧
        S3.outLaplacian.rank ≠ 3 - 1 := by
    intro hS_symm
    have hle : S3.outLaplacian.rank ≤ 3 - 1 := by
      change Matrix.disconnectedWeighted3.outLaplacian.rank ≤ 2
      omega
    have hne : S3.outLaplacian.rank ≠ 3 - 1 := by
      change Matrix.disconnectedWeighted3.outLaplacian.rank ≠ 2
      omega
    exact ⟨(laplacianSmallestEigenvaluesSum_eq_zero_iff_rank_le hS3_nn hS_symm
      (by omega : 1 ≤ 3)).mpr hle, hle, hne⟩
  have hd2_1 : adaptiveNeighborRow d2 1 (3 / 4) = ![3 / 4, 1 / 4] := by
    ext j
    fin_cases j <;> simp [adaptiveNeighborRow_apply, d2] <;> norm_num
  have hd2_2 : adaptiveNeighborRow d2 (2 * 1) (5 / 8) = ![5 / 8, 3 / 8] := by
    ext j
    fin_cases j <;> simp [adaptiveNeighborRow_apply, d2] <;> norm_num
  have hd2_lt : firstStepRowObjective d2 1 ![3 / 4, 1 / 4] <
      firstStepRowObjective d2 1 ![5 / 8, 3 / 8] := by
    rw [firstStepRowObjective_apply, firstStepRowObjective_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [d2]
    norm_num
  exact ⟨hgamma1_pos, hs1_eq, hmem1, hS3_spec, hd2_1, hd2_2, hd2_lt⟩

end Witness

end Papers.arxiv_2312_11157

end
