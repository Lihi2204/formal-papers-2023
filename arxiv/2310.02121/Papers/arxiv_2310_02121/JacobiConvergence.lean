module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Crnković, Stefan Ivić, Mila Zovko,
   "Fast algorithm for centralized multi-agent maze exploration", arXiv:2310.02121 (v2),
   https://arxiv.org/abs/2310.02121, DOI: https://doi.org/10.3390/math14193613. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2310_02121.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jacobi Convergence, Discrete Maximum Principles, and Steepest-Ascent Non-Deadlock

This module establishes strict row diagonal dominance and invertibility of the discrete Neumann
HEDAC operator `hedacMatrix`, proves unconditional global convergence of the point Jacobi iteration
`hedacJacobiStep` to the unique stationary potential `hedacSolution`, and proves the discrete
positivity, reachability, and local/global maximum principles guaranteeing steepest-ascent
non-deadlock for Bojan Crnković, Stefan Ivić, and Mila Zovko, *Fast algorithm for centralized
multi-agent maze exploration* (`arXiv:2310.02121v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02121.isStrictlyRowDiagDominant_hedacMatrix`,
  `Papers.arxiv_2310_02121.isUnit_hedacMatrix`,
  `Papers.arxiv_2310_02121.hedacSolution`: strict row diagonal dominance with uniform row margin
  $\alpha > 0$, invertibility of $A$, and the unique discrete potential $\tilde{u} = A^{-1} s$.
- `Papers.arxiv_2310_02121.isMatrixSplitting_jacobi_hedacMatrix`,
  `Papers.arxiv_2310_02121.hedacJacobiStep_eq_splittingStep`,
  `Papers.arxiv_2310_02121.norm_hedacJacobiStep_sub_le`,
  `Papers.arxiv_2310_02121.linfty_opNorm_jacobiMatrix_hedacMatrix_lt_one`,
  `Papers.arxiv_2310_02121.hedacJacobiStep_tendsto_hedacSolution`,
  `Papers.arxiv_2310_02121.existsUnique_solution_and_hedacJacobiStep_tendsto`: equivalence with
  the canonical Jacobi matrix splitting, uniform $\ell_\infty$ contraction with rate
  $4 / (4 + \alpha) < 1$, and convergence from arbitrary initial values.
- `Papers.arxiv_2310_02121.hedacSolution_nonneg`,
  `Papers.arxiv_2310_02121.hedacSolution_pos_iff_exists_reachable_pos`,
  `Papers.arxiv_2310_02121.IsLocalMaxOnMaze`,
  `Papers.arxiv_2310_02121.hedacSolution_lt_avg_of_reachable`,
  `Papers.arxiv_2310_02121.exists_adj_hedacSolution_gt_of_reachable`,
  `Papers.arxiv_2310_02121.hedacSolution_localMax_not_isVisitedBy_of_reachable`,
  `Papers.arxiv_2310_02121.hedacSolution_localMax_not_isVisitedBy_of_connected`,
  `Papers.arxiv_2310_02121.hedacSolution_strictLocalMax_not_isVisitedBy`,
  `Papers.arxiv_2310_02121.hedacSolution_globalMax_not_isVisitedBy`: non-negativity, exact
  componentwise positivity characterization, strict neighbor-average inequality, and absence of
  visited local/global maxima.
- `Papers.arxiv_2310_02121.exists_lCorridor_perfectMaze_localMax_benchmark`,
  `Papers.arxiv_2310_02121.counterexample_thm_jacobi_disconnected_discovered`,
  `Papers.arxiv_2310_02121.counterexample_eq_iteration3_rhs`: L-corridor perfect-maze witness
  and concrete counterexamples documenting reachability and stencil-index boundary conditions.

## Source correspondence

- `arXiv:2310.02121v2`, Section 3.2:
  - Theorem 3.1 and proof / steepest-ascent discussion:
    - Part 1 (strict diagonal dominance, unique solution $\tilde{u}$, Jacobi convergence from
      arbitrary initial vector): `isStrictlyRowDiagDominant_hedacMatrix`,
      `hedacJacobiStep_tendsto_hedacSolution`,
      `existsUnique_solution_and_hedacJacobiStep_tendsto`.
    - Part 2 (strict neighbor-average inequality and local/global maxima at unvisited nodes; see
      `README.md` for reachability/connectivity hypotheses and the disconnected-domain
      counterexample): `hedacSolution_lt_avg_of_reachable`,
      `exists_adj_hedacSolution_gt_of_reachable`,
      `hedacSolution_localMax_not_isVisitedBy_of_reachable`,
      `hedacSolution_localMax_not_isVisitedBy_of_connected`,
      `hedacSolution_strictLocalMax_not_isVisitedBy`,
      `hedacSolution_globalMax_not_isVisitedBy`,
      `counterexample_thm_jacobi_disconnected_discovered`.
  - Equation (6) (Figure 2b; see `README.md` for right-hand-side subscript note):
    `counterexample_eq_iteration3_rhs`.
-/

public section

namespace Papers.arxiv_2310_02121

open Combinatorics.Grid
open scoped Matrix Matrix.Norms.Operator

section DiagDominanceAndSolution

/-- Off-diagonal absolute row sum of `hedacMatrix G α` at node `v` equals the Neumann stencil
degree `(neumannDegree G v : ℝ)`. -/
theorem offDiagRowSum_hedacMatrix {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) (v : V) :
    (hedacMatrix G α).offDiagRowSum v = (neumannDegree G v : ℝ) := by
  rw [Matrix.offDiagRowSum_def, ← sum_univ_neumannWeight_eq_neumannDegree, Nat.cast_sum,
    ← Finset.add_sum_erase Finset.univ (fun w : V ↦ (neumannWeight G v w.1 : ℝ))
      (Finset.mem_univ v), neumannWeight_self, Nat.cast_zero, zero_add]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [hedacMatrix_apply_of_ne G α (Finset.ne_of_mem_erase hw).symm, norm_neg,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- For positive cooling parameter `0 < α`, every row dominance margin of `hedacMatrix G α` equals
`α`. -/
theorem rowDomMargin_hedacMatrix {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ} (hα : 0 < α)
    (v : V) : (hedacMatrix G α).rowDomMargin v = α := by
  rw [Matrix.rowDomMargin_def, hedacMatrix_apply_diag, offDiagRowSum_hedacMatrix,
    Real.norm_of_nonneg (hedacDiag_pos G hα v).le]
  ring

/-- For `0 < α`, `hedacMatrix G α` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_hedacMatrix {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) : (hedacMatrix G α).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
  intro v
  rw [rowDomMargin_hedacMatrix G hα v]
  exact hα

/-- For `0 < α`, `hedacMatrix G α` is invertible (`IsUnit`). -/
theorem isUnit_hedacMatrix {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ} (hα : 0 < α) :
    IsUnit (hedacMatrix G α) :=
  (isStrictlyRowDiagDominant_hedacMatrix G hα).isUnit

/-- Stationary discrete HEDAC potential field $\tilde{u} = A^{-1} s$ solving the Neumann
finite-difference linear system `(hedacMatrix G α) *ᵥ u = s`. -/
noncomputable def hedacSolution {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (s : V → ℝ) : V → ℝ :=
  (hedacMatrix G α)⁻¹ *ᵥ s

/-- Definitional formula for `hedacSolution`. -/
theorem hedacSolution_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) (s : V → ℝ) :
    hedacSolution G α s = (hedacMatrix G α)⁻¹ *ᵥ s := by rfl

/-- For `0 < α`, `hedacSolution G α s` solves `hedacMatrix G α *ᵥ u = s`. -/
theorem hedacMatrix_mulVec_hedacSolution {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (s : V → ℝ) :
    hedacMatrix G α *ᵥ hedacSolution G α s = s := by
  rw [hedacSolution_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      ((hedacMatrix G α).isUnit_iff_isUnit_det.mp (isUnit_hedacMatrix G hα)),
    Matrix.one_mulVec]

/-- For `0 < α`, a vector `u : V → ℝ` satisfies `hedacMatrix G α *ᵥ u = s` if and only if
`u = hedacSolution G α s`. -/
theorem hedacMatrix_mulVec_eq_iff {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ} (hα : 0 < α)
    (s u : V → ℝ) :
    hedacMatrix G α *ᵥ u = s ↔ u = hedacSolution G α s := by
  constructor
  · intro hu
    apply (isStrictlyRowDiagDominant_hedacMatrix G hα).mulVec_injective
    rw [hu, hedacMatrix_mulVec_hedacSolution G hα s]
  · rintro rfl
    exact hedacMatrix_mulVec_hedacSolution G hα s

/-- For `0 < α`, the discrete Neumann HEDAC linear system admits a unique solution for every
source field `s : V → ℝ`. -/
theorem existsUnique_hedacMatrix_mulVec_eq {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (s : V → ℝ) :
    ∃! u : V → ℝ, hedacMatrix G α *ᵥ u = s :=
  ⟨hedacSolution G α s, hedacMatrix_mulVec_hedacSolution G hα s, fun u hu ↦
    (hedacMatrix_mulVec_eq_iff G hα s u).mp hu⟩

/-- Pointwise weighted-average balance satisfied by `hedacSolution G α s` at every maze node. -/
theorem hedacSolution_eq_div {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ} (hα : 0 < α)
    (s : V → ℝ) (v : V) :
    hedacSolution G α s v =
      ((∑ w : V, (neumannWeight G v w.1 : ℝ) * hedacSolution G α s w) + s v) /
        ((neumannDegree G v : ℝ) + α) := by
  have hv := congr_fun (hedacMatrix_mulVec_hedacSolution G hα s) v
  rw [hedacMatrix_mulVec_apply] at hv
  rw [eq_div_iff (hedacDiag_pos G hα v).ne']
  linarith

/-- For `0 < α`, `hedacSolution G α s` is a fixed point of the point Jacobi operator
`hedacJacobiStep G α s`. -/
theorem hedacJacobiStep_hedacSolution {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (s : V → ℝ) :
    hedacJacobiStep G α s (hedacSolution G α s) = hedacSolution G α s := by
  ext v
  rw [hedacJacobiStep_apply, ← hedacSolution_eq_div G hα s v]

end DiagDominanceAndSolution

section SplittingAndConvergence

/-- For `0 < α`, the diagonal/off-diagonal decomposition of `hedacMatrix G α` forms a valid matrix
splitting `IsMatrixSplitting`. -/
theorem isMatrixSplitting_jacobi_hedacMatrix {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) :
    (hedacMatrix G α).IsMatrixSplitting (hedacMatrix G α).diagPart
      ((hedacMatrix G α).diagPart - hedacMatrix G α) :=
  Matrix.isMatrixSplitting_jacobi (isStrictlyRowDiagDominant_hedacMatrix G hα).diag_ne_zero

/-- For `0 < α`, the explicit stencil update `hedacJacobiStep G α s` coincides with the canonical
stationary iteration `Matrix.splittingStep` associated with the Jacobi splitting of
`hedacMatrix G α`. -/
theorem hedacJacobiStep_eq_splittingStep {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (s u : V → ℝ) :
    hedacJacobiStep G α s u =
      Matrix.splittingStep (hedacMatrix G α).diagPart
        ((hedacMatrix G α).diagPart - hedacMatrix G α) s u := by
  classical
  have hinv : (hedacMatrix G α).diagPart⁻¹ =
      Matrix.diagonal (fun v : V ↦ (hedacMatrix G α v v)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagPart_def, Matrix.diagonal_mul_diagonal]
      ext v w
      by_cases hvw : v = w
      · subst hvw
        simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ ((isStrictlyRowDiagDominant_hedacMatrix G hα).diag_ne_zero v)
      · simp [hvw])
  ext v
  rw [hedacJacobiStep_apply, Matrix.splittingStep_def, hinv, Matrix.mulVec_diagonal]
  simp only [Pi.add_apply, Matrix.sub_mulVec, Pi.sub_apply]
  rw [Matrix.diagPart_def, Matrix.mulVec_diagonal, Matrix.diag_apply,
    hedacMatrix_apply_diag G α v, hedacMatrix_mulVec_apply G α u v, div_eq_inv_mul]
  ring

/-- Uniform $\ell_\infty$ contraction bound for `hedacJacobiStep`: because every node satisfies
`neumannDegree G v ≤ 4`, `hedacJacobiStep G α s` is a strict contraction in the supremum norm with
Lipschitz constant `4 / (4 + α) < 1`. -/
theorem norm_hedacJacobiStep_sub_le {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (s u₁ u₂ : V → ℝ) :
    ‖hedacJacobiStep G α s u₁ - hedacJacobiStep G α s u₂‖ ≤ (4 / (4 + α)) * ‖u₁ - u₂‖ := by
  have hc_nonneg : 0 ≤ (4 / (4 + α)) * ‖u₁ - u₂‖ :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hc_nonneg]
  intro v
  have hpos : 0 < (neumannDegree G v : ℝ) + α := hedacDiag_pos G hα v
  have hdiff : (hedacJacobiStep G α s u₁ - hedacJacobiStep G α s u₂) v =
      (∑ w : V, (neumannWeight G v w.1 : ℝ) * (u₁ w - u₂ w)) /
        ((neumannDegree G v : ℝ) + α) := by
    simp only [Pi.sub_apply, hedacJacobiStep_apply]
    rw [← sub_div, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine congrArg (· / ((neumannDegree G v : ℝ) + α)) (Finset.sum_congr rfl fun w _ ↦ ?_)
    ring
  rw [hdiff, norm_div, Real.norm_of_nonneg hpos.le]
  have hnum : ‖∑ w : V, (neumannWeight G v w.1 : ℝ) * (u₁ w - u₂ w)‖ ≤
      (neumannDegree G v : ℝ) * ‖u₁ - u₂‖ := by
    calc
      ‖∑ w : V, (neumannWeight G v w.1 : ℝ) * (u₁ w - u₂ w)‖
        ≤ ∑ w : V, ‖(neumannWeight G v w.1 : ℝ) * (u₁ w - u₂ w)‖ := norm_sum_le _ _
      _ ≤ ∑ w : V, (neumannWeight G v w.1 : ℝ) * ‖u₁ - u₂‖ := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u₁ - u₂) w) (Nat.cast_nonneg _)
      _ = (neumannDegree G v : ℝ) * ‖u₁ - u₂‖ := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, sum_univ_neumannWeight_eq_neumannDegree]
  have hdeg : (neumannDegree G v : ℝ) ≤ 4 := by exact_mod_cast neumannDegree_le_four G v
  have hfrac : (neumannDegree G v : ℝ) / ((neumannDegree G v : ℝ) + α) ≤ 4 / (4 + α) := by
    rw [div_le_div_iff₀ hpos (by linarith)]
    nlinarith
  calc
    ‖∑ w : V, (neumannWeight G v w.1 : ℝ) * (u₁ w - u₂ w)‖ / ((neumannDegree G v : ℝ) + α)
      ≤ ((neumannDegree G v : ℝ) * ‖u₁ - u₂‖) / ((neumannDegree G v : ℝ) + α) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = ((neumannDegree G v : ℝ) / ((neumannDegree G v : ℝ) + α)) * ‖u₁ - u₂‖ :=
        mul_div_right_comm _ _ _
    _ ≤ (4 / (4 + α)) * ‖u₁ - u₂‖ :=
        mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)

/-- On a nonempty maze domain, the $\ell_\infty$ operator norm of the Jacobi iteration matrix of
`hedacMatrix G α` is strictly less than `1` for every `0 < α`. -/
theorem linfty_opNorm_jacobiMatrix_hedacMatrix_lt_one {V : Finset (ℤ × ℤ)} [Nonempty V]
    (G : SimpleGraph V) {α : ℝ} (hα : 0 < α) :
    ‖(hedacMatrix G α).jacobiMatrix‖ < 1 :=
  (isStrictlyRowDiagDominant_hedacMatrix G hα).linfty_opNorm_jacobiMatrix_lt_one

/-- Unconditional convergence of the point Jacobi iteration: for `0 < α`, any source field `s`,
and any initial vector `u₀ : V → ℝ`, the iterates `(hedacJacobiStep G α s)^[r] u₀` converge to
`hedacSolution G α s` as `r → ∞`. -/
theorem hedacJacobiStep_tendsto_hedacSolution {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ}
    (hα : 0 < α) (s u₀ : V → ℝ) :
    Filter.Tendsto (fun r : ℕ ↦ (hedacJacobiStep G α s)^[r] u₀) Filter.atTop
      (nhds (hedacSolution G α s)) := by
  have hq_nonneg : 0 ≤ 4 / (4 + α) := div_nonneg (by norm_num) (by linarith)
  have hbound : ∀ r : ℕ, ‖(hedacJacobiStep G α s)^[r] u₀ - hedacSolution G α s‖ ≤
      (4 / (4 + α)) ^ r * ‖u₀ - hedacSolution G α s‖ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        ‖(hedacJacobiStep G α s)^[r + 1] u₀ - hedacSolution G α s‖
          = ‖hedacJacobiStep G α s ((hedacJacobiStep G α s)^[r] u₀) -
              hedacJacobiStep G α s (hedacSolution G α s)‖ := by
            rw [Function.iterate_succ_apply', hedacJacobiStep_hedacSolution G hα s]
        _ ≤ (4 / (4 + α)) * ‖(hedacJacobiStep G α s)^[r] u₀ - hedacSolution G α s‖ :=
            norm_hedacJacobiStep_sub_le G hα s _ _
        _ ≤ (4 / (4 + α)) ^ (r + 1) * ‖u₀ - hedacSolution G α s‖ := by
            rw [pow_succ', mul_assoc]
            exact mul_le_mul_of_nonneg_left ih hq_nonneg
  have hq_lt_one : 4 / (4 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hzero : Filter.Tendsto (fun r : ℕ ↦ (4 / (4 + α)) ^ r * ‖u₀ - hedacSolution G α s‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
      ‖u₀ - hedacSolution G α s‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero

/-- Combined existence, uniqueness, and unconditional global Jacobi convergence for the discrete
Neumann HEDAC linear system whenever `0 < α`. -/
theorem existsUnique_solution_and_hedacJacobiStep_tendsto {V : Finset (ℤ × ℤ)} (G : SimpleGraph V)
    {α : ℝ} (hα : 0 < α) (s : V → ℝ) :
    ∃! u_tilde : V → ℝ, hedacMatrix G α *ᵥ u_tilde = s ∧
      ∀ u₀ : V → ℝ, Filter.Tendsto (fun r : ℕ ↦ (hedacJacobiStep G α s)^[r] u₀)
        Filter.atTop (nhds u_tilde) := by
  refine ⟨hedacSolution G α s,
    ⟨hedacMatrix_mulVec_hedacSolution G hα s, hedacJacobiStep_tendsto_hedacSolution G hα s⟩, ?_⟩
  rintro u_tilde ⟨hu, _⟩
  exact (hedacMatrix_mulVec_eq_iff G hα s u_tilde).mp hu

end SplittingAndConvergence

section MaximumPrinciplesAndNonDeadlock

private lemma hedacMatrix_mulVec_eq_alpha_mul_add_sum_sub {V : Finset (ℤ × ℤ)} (G : SimpleGraph V)
    (α : ℝ) (u : V → ℝ) (v : V) :
    (hedacMatrix G α *ᵥ u) v =
      α * u v + ∑ w : V, (neumannWeight G v w.1 : ℝ) * (u v - u w) := by
  rw [hedacMatrix_mulVec_apply]
  have hsum : ∑ w : V, (neumannWeight G v w.1 : ℝ) * (u v - u w) =
      (neumannDegree G v : ℝ) * u v - ∑ w : V, (neumannWeight G v w.1 : ℝ) * u w := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_univ_neumannWeight_eq_neumannDegree]
  linarith

private lemma hedacTrajectorySource_nonneg {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ} {S : ℕ → ℝ}
    {k : ℕ} (hS : 0 ≤ S k) (x : ℤ × ℤ) : 0 ≤ hedacTrajectorySource z S x k := by
  rw [hedacTrajectorySource_def]
  exact hedacSourceFromCoverage_nonneg hS x

private lemma hedacTrajectorySource_pos_iff {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ} {S : ℕ → ℝ}
    {k : ℕ} (hS : 0 < S k) (x : ℤ × ℤ) :
    0 < hedacTrajectorySource z S x k ↔ ¬ IsVisitedBy z x k := by
  rw [hedacTrajectorySource_def, hedacSourceFromCoverage_pos_iff hS, coverageCount_eq_zero_iff]

private lemma hedacTrajectorySource_eq_zero_of_isVisitedBy {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ}
    (S : ℕ → ℝ) {x : ℤ × ℤ} {k : ℕ} (h : IsVisitedBy z x k) :
    hedacTrajectorySource z S x k = 0 := by
  rw [hedacTrajectorySource_def]
  exact hedacSourceFromCoverage_of_pos (coverageCount_pos_iff.mpr h)

private lemma hedacTrajectorySource_of_not_isVisitedBy {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ}
    (S : ℕ → ℝ) {x : ℤ × ℤ} {k : ℕ} (h : ¬ IsVisitedBy z x k) :
    hedacTrajectorySource z S x k = S k := by
  rw [hedacTrajectorySource_def]
  exact hedacSourceFromCoverage_of_eq_zero (coverageCount_eq_zero_iff.mpr h)

/-- Discrete minimum principle / non-negativity: for `0 < α` and a non-negative source field
`0 ≤ s`, the stationary potential `hedacSolution G α s` is everywhere non-negative. -/
theorem hedacSolution_nonneg {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ} (hα : 0 < α)
    {s : V → ℝ} (hs : ∀ v : V, 0 ≤ s v) (v : V) :
    0 ≤ hedacSolution G α s v := by
  let u := hedacSolution G α s
  obtain ⟨vmin, _, hvmin⟩ := Finset.exists_min_image Finset.univ u ⟨v, Finset.mem_univ v⟩
  have heq : s vmin = α * u vmin + ∑ w : V, (neumannWeight G vmin w.1 : ℝ) * (u vmin - u w) := by
    rw [← hedacMatrix_mulVec_eq_alpha_mul_add_sum_sub G α u vmin,
      hedacMatrix_mulVec_hedacSolution G hα s]
  have hsum_nonpos : ∑ w : V, (neumannWeight G vmin w.1 : ℝ) * (u vmin - u w) ≤ 0 :=
    Finset.sum_nonpos fun w _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr (hvmin w (Finset.mem_univ w)))
  have hu_vmin : 0 ≤ u vmin :=
    nonneg_of_mul_nonneg_right (by linarith [hs vmin] : 0 ≤ α * u vmin) hα
  exact hu_vmin.trans (hvmin v (Finset.mem_univ v))

/-- Componentwise strict positivity characterization on a grid maze: for `0 < α` and `0 ≤ s`,
`0 < hedacSolution G α s v` holds if and only if some node `w` reachable from `v` in `G` has
strictly positive source `0 < s w`. -/
theorem hedacSolution_pos_iff_exists_reachable_pos {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {α : ℝ} (hα : 0 < α) {s : V → ℝ} (hs : ∀ u : V, 0 ≤ s u) (v : V) :
    0 < hedacSolution G α s v ↔ ∃ w : V, G.Reachable v w ∧ 0 < s w := by
  constructor
  · intro huv_pos
    by_contra! hzero
    classical
    let C : Finset V := Finset.univ.filter fun w : V ↦ G.Reachable v w
    have hv_mem : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩
    obtain ⟨vmax, hvmax_mem, hvmax⟩ :=
      Finset.exists_max_image C (hedacSolution G α s) ⟨v, hv_mem⟩
    have hvmax_reach : G.Reachable v vmax := (Finset.mem_filter.mp hvmax_mem).2
    have hsvmax : s vmax = 0 := le_antisymm (hzero vmax hvmax_reach) (hs vmax)
    have heq : s vmax = α * hedacSolution G α s vmax +
        ∑ w : V, (neumannWeight G vmax w.1 : ℝ) *
          (hedacSolution G α s vmax - hedacSolution G α s w) := by
      rw [← hedacMatrix_mulVec_eq_alpha_mul_add_sum_sub G α (hedacSolution G α s) vmax,
        hedacMatrix_mulVec_hedacSolution G hα s]
    have hsum_nonneg : 0 ≤ ∑ w : V, (neumannWeight G vmax w.1 : ℝ) *
        (hedacSolution G α s vmax - hedacSolution G α s w) := by
      refine Finset.sum_nonneg fun w _ ↦ ?_
      by_cases hw0 : neumannWeight G vmax w.1 = 0
      · simp [hw0]
      · have hadj : G.Adj vmax w :=
          (neumannWeight_pos_iff_adj hG vmax w).mp (Nat.pos_of_ne_zero hw0)
        have hw_mem : w ∈ C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvmax_reach.trans hadj.reachable⟩
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hvmax w hw_mem))
    have hu_nonpos : hedacSolution G α s vmax ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith : α * hedacSolution G α s vmax ≤ 0) hα
    exact not_lt.mpr ((hvmax v hv_mem).trans hu_nonpos) huv_pos
  · rintro ⟨w, hreach, hsw⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [hedacSolution_eq_div G hα s w]
      have hsum_nonneg : 0 ≤ ∑ x : V, (neumannWeight G w x.1 : ℝ) * hedacSolution G α s x :=
        Finset.sum_nonneg fun x _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hedacSolution_nonneg G hα hs x)
      exact div_pos (add_pos_of_nonneg_of_pos hsum_nonneg hsw) (hedacDiag_pos G hα w)
    | @head v₁ v₂ hadj _ ih =>
      rw [hedacSolution_eq_div G hα s v₁]
      have hw_pos : 0 < (neumannWeight G v₁ v₂.1 : ℝ) := by
        exact_mod_cast (neumannWeight_pos_iff_adj hG v₁ v₂).mpr hadj
      have hsum_pos : 0 < ∑ x : V, (neumannWeight G v₁ x.1 : ℝ) * hedacSolution G α s x :=
        Finset.sum_pos'
          (fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (hedacSolution_nonneg G hα hs x))
          ⟨v₂, Finset.mem_univ v₂, mul_pos hw_pos ih⟩
      exact div_pos (add_pos_of_pos_of_nonneg hsum_pos (hs v₁)) (hedacDiag_pos G hα v₁)

/-- Graph-theoretic local maximum predicate on a maze: `u` attains a local maximum at `v` if no
open neighbor `w` of `v` in `G` has a strictly larger value of `u`. -/
def IsLocalMaxOnMaze {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (u : V → ℝ) (v : V) : Prop :=
  ∀ w : V, G.Adj v w → u w ≤ u v

/-- Definitional unfolding of `IsLocalMaxOnMaze`. -/
theorem isLocalMaxOnMaze_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (u : V → ℝ) (v : V) :
    IsLocalMaxOnMaze G u v ↔ ∀ w : V, G.Adj v w → u w ≤ u v := by rfl

/-- Characterization of `IsLocalMaxOnMaze` via open-neighbor inequalities. -/
theorem isLocalMaxOnMaze_iff {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} {u : V → ℝ} {v : V} :
    IsLocalMaxOnMaze G u v ↔ ∀ w : V, G.Adj v w → u w ≤ u v := by rfl

private lemma neumannDegree_pos_of_reachable_pos {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {s : V → ℝ} {v : V} (hv0 : s v = 0)
    (hreach : ∃ w : V, G.Reachable v w ∧ 0 < s w) :
    0 < (neumannDegree G v : ℝ) := by
  rcases hreach with ⟨w, ⟨p⟩, hsw⟩
  have hne : v ≠ w := by rintro rfl; linarith
  have hex_adj : ∃ w₁ : V, G.Adj v w₁ := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  have h2 := (two_le_neumannDegree_of_exists_adj hG hex_adj).1
  exact_mod_cast (by omega : 0 < neumannDegree G v)

/-- Strict weighted neighbor-average inequality at any zero-source node `v` from which a node with
strictly positive source is reachable in the grid maze `G`. -/
theorem hedacSolution_lt_avg_of_reachable {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {α : ℝ} (hα : 0 < α) {s : V → ℝ} (hs : ∀ u : V, 0 ≤ s u) {v : V}
    (hv0 : s v = 0) (hreach : ∃ w : V, G.Reachable v w ∧ 0 < s w) :
    hedacSolution G α s v <
      (∑ w : V, (neumannWeight G v w.1 : ℝ) * hedacSolution G α s w) /
        (neumannDegree G v : ℝ) := by
  have huv_pos : 0 < hedacSolution G α s v :=
    (hedacSolution_pos_iff_exists_reachable_pos hG hα hs v).mpr hreach
  have hdeg_pos : 0 < (neumannDegree G v : ℝ) := neumannDegree_pos_of_reachable_pos hG hv0 hreach
  have heq : hedacSolution G α s v =
      (∑ x : V, (neumannWeight G v x.1 : ℝ) * hedacSolution G α s x) /
        ((neumannDegree G v : ℝ) + α) := by
    simpa [hv0] using hedacSolution_eq_div G hα s v
  have hnum_pos : 0 < ∑ x : V, (neumannWeight G v x.1 : ℝ) * hedacSolution G α s x := by
    rw [heq] at huv_pos
    exact (div_pos_iff_of_pos_right (hedacDiag_pos G hα v)).mp huv_pos
  rw [heq]
  exact div_lt_div_of_pos_left hnum_pos hdeg_pos (by linarith)

/-- Steepest-ascent non-deadlock lemma: at any zero-source node `v` reaching a positive-source
node in the grid maze `G`, there exists an adjacent open neighbor `w` with strictly larger
stationary potential `hedacSolution G α s v < hedacSolution G α s w`. -/
theorem exists_adj_hedacSolution_gt_of_reachable {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {α : ℝ} (hα : 0 < α) {s : V → ℝ} (hs : ∀ u : V, 0 ≤ s u) {v : V}
    (hv0 : s v = 0) (hreach : ∃ w : V, G.Reachable v w ∧ 0 < s w) :
    ∃ w : V, G.Adj v w ∧ hedacSolution G α s v < hedacSolution G α s w := by
  have hlt := hedacSolution_lt_avg_of_reachable hG hα hs hv0 hreach
  have hdeg_pos : 0 < (neumannDegree G v : ℝ) := neumannDegree_pos_of_reachable_pos hG hv0 hreach
  by_contra! hle
  have hsum_le : ∑ w : V, (neumannWeight G v w.1 : ℝ) * hedacSolution G α s w ≤
      (neumannDegree G v : ℝ) * hedacSolution G α s v := by
    rw [← sum_univ_neumannWeight_eq_neumannDegree, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    by_cases hw0 : neumannWeight G v w.1 = 0
    · simp [hw0]
    · have hadj : G.Adj v w :=
        (neumannWeight_pos_iff_adj hG v w).mp (Nat.pos_of_ne_zero hw0)
      exact mul_le_mul_of_nonneg_left (hle w hadj) (Nat.cast_nonneg _)
  have havg_le : (∑ w : V, (neumannWeight G v w.1 : ℝ) * hedacSolution G α s w) /
      (neumannDegree G v : ℝ) ≤ hedacSolution G α s v :=
    (div_le_iff₀ hdeg_pos).mpr (by linarith)
  linarith

/-- Local maxima of the stationary HEDAC potential lie at unvisited nodes whenever at least one
unvisited node is reachable from `v` in the grid maze `G` (`0 < α`, `0 < S k`). -/
theorem hedacSolution_localMax_not_isVisitedBy_of_reachable {V : Finset (ℤ × ℤ)}
    {G : SimpleGraph V} (hG : IsGridMaze G) {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ} {S : ℕ → ℝ}
    {k : ℕ} {α : ℝ} (hα : 0 < α) (hS : 0 < S k) {v : V}
    (hreach : ∃ w : V, G.Reachable v w ∧ ¬ IsVisitedBy z w.1 k)
    (hmax : IsLocalMaxOnMaze G (hedacSolution G α (fun u ↦ hedacTrajectorySource z S u.1 k)) v) :
    ¬ IsVisitedBy z v.1 k := by
  rcases hreach with ⟨w, hw_reach, hw_unvis⟩
  intro hvis
  obtain ⟨w', hadj, hgt⟩ := exists_adj_hedacSolution_gt_of_reachable hG hα
    (fun u ↦ hedacTrajectorySource_nonneg hS.le u.1)
    (hedacTrajectorySource_eq_zero_of_isVisitedBy S hvis)
    ⟨w, hw_reach, (hedacTrajectorySource_pos_iff hS w.1).mpr hw_unvis⟩
  exact not_lt_of_ge (isLocalMaxOnMaze_iff.mp hmax w' hadj) hgt

/-- On any connected grid maze with at least one unvisited node (`0 < α`, `0 < S k`), every local
maximum of `hedacSolution` is an unvisited node. -/
theorem hedacSolution_localMax_not_isVisitedBy_of_connected {V : Finset (ℤ × ℤ)}
    {G : SimpleGraph V} (hG : IsGridMaze G) (hconn : G.Connected) {N : ℕ}
    {z : Fin N → ℕ → ℤ × ℤ} {S : ℕ → ℝ} {k : ℕ} {α : ℝ} (hα : 0 < α) (hS : 0 < S k)
    (hunvis : ∃ w : V, ¬ IsVisitedBy z w.1 k) {v : V}
    (hmax : IsLocalMaxOnMaze G (hedacSolution G α (fun u ↦ hedacTrajectorySource z S u.1 k)) v) :
    ¬ IsVisitedBy z v.1 k := by
  rcases hunvis with ⟨w, hw⟩
  exact hedacSolution_localMax_not_isVisitedBy_of_reachable hG hα hS ⟨w, hconn v w, hw⟩ hmax

/-- Unconditional strict local maximum principle: on any grid maze `G` (without connectivity
assumptions), any non-isolated node `v` at which `hedacSolution` is strictly larger than at all of
its open neighbors is necessarily unvisited and forces `0 < S k`. -/
theorem hedacSolution_strictLocalMax_not_isVisitedBy {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ} {S : ℕ → ℝ} {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hS : 0 ≤ S k) {v : V} (hadj_ex : ∃ w : V, G.Adj v w)
    (hstrict : ∀ w : V, G.Adj v w →
      hedacSolution G α (fun u ↦ hedacTrajectorySource z S u.1 k) w <
        hedacSolution G α (fun u ↦ hedacTrajectorySource z S u.1 k) v) :
    ¬ IsVisitedBy z v.1 k ∧ 0 < S k := by
  let s : V → ℝ := fun u ↦ hedacTrajectorySource z S u.1 k
  have hs : ∀ u : V, 0 ≤ s u := fun u ↦ hedacTrajectorySource_nonneg hS u.1
  rcases hadj_ex with ⟨w₀, hadj₀⟩
  have huv_pos : 0 < hedacSolution G α s v :=
    (hedacSolution_nonneg G hα hs w₀).trans_lt (hstrict w₀ hadj₀)
  have heq : s v = α * hedacSolution G α s v +
      ∑ w : V, (neumannWeight G v w.1 : ℝ) *
        (hedacSolution G α s v - hedacSolution G α s w) := by
    rw [← hedacMatrix_mulVec_eq_alpha_mul_add_sum_sub G α (hedacSolution G α s) v,
      hedacMatrix_mulVec_hedacSolution G hα s]
  have hsum_nonneg : 0 ≤ ∑ w : V, (neumannWeight G v w.1 : ℝ) *
      (hedacSolution G α s v - hedacSolution G α s w) := by
    refine Finset.sum_nonneg fun w _ ↦ ?_
    by_cases hw0 : neumannWeight G v w.1 = 0
    · simp [hw0]
    · have hadj : G.Adj v w :=
        (neumannWeight_pos_iff_adj hG v w).mp (Nat.pos_of_ne_zero hw0)
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hstrict w hadj).le)
  have hsv_pos : 0 < hedacTrajectorySource z S v.1 k := by
    change 0 < s v
    linarith [mul_pos hα huv_pos]
  have hSk_pos : 0 < S k := by
    rcases eq_or_lt_of_le hS with hSk0 | hSk_pos
    · exfalso
      have : hedacTrajectorySource z S v.1 k = 0 := by simp [hedacTrajectorySource_apply, ← hSk0]
      linarith
    · exact hSk_pos
  exact ⟨(hedacTrajectorySource_pos_iff hSk_pos v.1).mp hsv_pos, hSk_pos⟩

/-- Unconditional global maximum principle: on any graph `G` (without connectivity or grid
assumptions), if `0 < α`, `0 < S k`, and at least one node in `V` is unvisited, then every global
maximizer of `hedacSolution` on `V` is an unvisited node. -/
theorem hedacSolution_globalMax_not_isVisitedBy {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {N : ℕ}
    {z : Fin N → ℕ → ℤ × ℤ} {S : ℕ → ℝ} {k : ℕ} {α : ℝ} (hα : 0 < α) (hS : 0 < S k)
    (hunvis : ∃ w : V, ¬ IsVisitedBy z w.1 k) {v : V}
    (hglob : ∀ w : V,
      hedacSolution G α (fun u ↦ hedacTrajectorySource z S u.1 k) w ≤
        hedacSolution G α (fun u ↦ hedacTrajectorySource z S u.1 k) v) :
    ¬ IsVisitedBy z v.1 k := by
  let s : V → ℝ := fun u ↦ hedacTrajectorySource z S u.1 k
  have hs : ∀ u : V, 0 ≤ s u := fun u ↦ hedacTrajectorySource_nonneg hS.le u.1
  rcases hunvis with ⟨w₀, hw₀⟩
  have hsw₀ : 0 < s w₀ := (hedacTrajectorySource_pos_iff hS w₀.1).mpr hw₀
  have huw₀_pos : 0 < hedacSolution G α s w₀ := by
    rw [hedacSolution_eq_div G hα s w₀]
    have hsum_nonneg : 0 ≤ ∑ x : V, (neumannWeight G w₀ x.1 : ℝ) * hedacSolution G α s x :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hedacSolution_nonneg G hα hs x)
    exact div_pos (add_pos_of_nonneg_of_pos hsum_nonneg hsw₀) (hedacDiag_pos G hα w₀)
  have huv_pos : 0 < hedacSolution G α s v := huw₀_pos.trans_le (hglob w₀)
  have heq : s v = α * hedacSolution G α s v +
      ∑ w : V, (neumannWeight G v w.1 : ℝ) *
        (hedacSolution G α s v - hedacSolution G α s w) := by
    rw [← hedacMatrix_mulVec_eq_alpha_mul_add_sum_sub G α (hedacSolution G α s) v,
      hedacMatrix_mulVec_hedacSolution G hα s]
  have hsum_nonneg : 0 ≤ ∑ w : V, (neumannWeight G v w.1 : ℝ) *
      (hedacSolution G α s v - hedacSolution G α s w) :=
    Finset.sum_nonneg fun w _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hglob w))
  have hsv_pos : 0 < hedacTrajectorySource z S v.1 k := by
    change 0 < s v
    linarith [mul_pos hα huv_pos]
  exact (hedacTrajectorySource_pos_iff hS v.1).mp hsv_pos

end MaximumPrinciplesAndNonDeadlock

section BenchmarksAndCounterexamples

/-- Perfect-maze witness on the 3-node L-corridor `{(0, 0), (1, 0), (1, 1)}`:
`polyominoGraph` forms a genuine connected perfect maze (`IsPerfectMaze`) on which all hypotheses
of `hedacSolution_localMax_not_isVisitedBy_of_connected` hold simultaneously and `hedacSolution`
attains its local maximum at an unvisited node. -/
theorem exists_lCorridor_perfectMaze_localMax_benchmark :
    let V_L : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1)}
    let G_L : SimpleGraph V_L := polyominoGraph V_L
    let z : Fin 1 → ℕ → ℤ × ℤ := fun _ _ ↦ (0, 0)
    let S : ℕ → ℝ := fun _ ↦ 1
    IsPerfectMaze G_L ∧ G_L.Connected ∧
      (∃ w : V_L, ¬ IsVisitedBy z w.1 0) ∧
      (∃ v : V_L,
        IsLocalMaxOnMaze G_L
          (hedacSolution G_L 1 (fun u ↦ hedacTrajectorySource z S u.1 0)) v ∧
        ¬ IsVisitedBy z v.1 0) := by
  intro V_L G_L z S
  have hpoly2 : IsPolyomino ({(1, 0), (0, 0)} : Finset (ℤ × ℤ)) :=
    (isPolyomino_singleton (0, 0)).insert_of_adj (Finset.mem_singleton_self (0, 0)) (by decide)
  have hpoly3 : IsPolyomino ({(1, 1), (1, 0), (0, 0)} : Finset (ℤ × ℤ)) :=
    hpoly2.insert_of_adj (by decide : (1, 0) ∈ ({(1, 0), (0, 0)} : Finset (ℤ × ℤ))) (by decide)
  have hconn : G_L.Connected := by
    change (polyominoGraph V_L).Connected
    rw [show V_L = {(1, 1), (1, 0), (0, 0)} by decide]
    exact hpoly3.connected
  have htree : G_L.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact ⟨hconn, by decide⟩
  have hperf : IsPerfectMaze G_L :=
    (isPerfectMaze_def G_L).mpr ⟨isGridMaze_polyominoGraph V_L, htree⟩
  let w11 : V_L := ⟨(1, 1), by decide⟩
  have hw11_unvis : ¬ IsVisitedBy z w11.1 0 := by simp [z, w11]
  let u := hedacSolution G_L 1 (fun x ↦ hedacTrajectorySource z S x.1 0)
  obtain ⟨vmax, _, hvmax⟩ := Finset.exists_max_image Finset.univ u ⟨w11, Finset.mem_univ w11⟩
  have hmax : IsLocalMaxOnMaze G_L u vmax :=
    (isLocalMaxOnMaze_def G_L u vmax).mpr fun w _ ↦ hvmax w (Finset.mem_univ w)
  have hvmax_unvis : ¬ IsVisitedBy z vmax.1 0 :=
    hedacSolution_localMax_not_isVisitedBy_of_connected hperf.isGridMaze hconn
      zero_lt_one zero_lt_one ⟨w11, hw11_unvis⟩ hmax
  exact ⟨hperf, hconn, ⟨w11, hw11_unvis⟩, ⟨vmax, hmax, hvmax_unvis⟩⟩

/-- Disconnected discovered sub-maze counterexample: on `V_disc = {(0, 0), (1, 0), (3, 0), (4, 0)}`
(representing two agents discovering opposite ends of the 5-node corridor
`{(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}` before `(2, 0)` is sensed), every node has Neumann
stencil degree `2 ∈ [2, 4]`, `(3, 0)` is unvisited, yet `hedacSolution` vanishes on the visited
component `{(0, 0), (1, 0)}` and attains a local maximum at the visited node `(0, 0)`. -/
theorem counterexample_thm_jacobi_disconnected_discovered :
    let V_disc : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (3, 0), (4, 0)}
    let G_disc : SimpleGraph V_disc := polyominoGraph V_disc
    let z : Fin 2 → ℕ → ℤ × ℤ := fun p _ ↦ if p = 0 then (0, 0) else (1, 0)
    IsGridMaze G_disc ∧
      (∀ v : V_disc, 2 ≤ neumannDegree G_disc v ∧ neumannDegree G_disc v ≤ 4) ∧
      (∃ w : V_disc, ¬ IsVisitedBy z w.1 0) ∧
      (∃ v : V_disc, IsVisitedBy z v.1 0 ∧
        IsLocalMaxOnMaze G_disc
          (hedacSolution G_disc (3 / 10)
            (fun u ↦ hedacTrajectorySource z (fun _ ↦ 1) u.1 0)) v) := by
  intro V_disc G_disc z
  have hgrid : IsGridMaze G_disc := isGridMaze_polyominoGraph V_disc
  have hex_adj : ∀ v : V_disc, ∃ w : V_disc, G_disc.Adj v w := by decide
  have hdeg : ∀ v : V_disc, 2 ≤ neumannDegree G_disc v ∧ neumannDegree G_disc v ≤ 4 :=
    fun v ↦ two_le_neumannDegree_of_exists_adj hgrid (hex_adj v)
  have hadj_same : ∀ u w : V_disc, G_disc.Adj u w → (u.1.1 ≤ 1 ↔ w.1.1 ≤ 1) := by decide
  have hvis_left : ∀ v : V_disc, v.1.1 ≤ 1 → IsVisitedBy z v.1 0 := by
    intro v hv
    rcases (by revert v hv; decide : v.1 = (0, 0) ∨ v.1 = (1, 0)) with h0 | h1
    · rw [h0]; exact isVisitedBy_iff.mpr ⟨0, le_rfl, 0, rfl⟩
    · rw [h1]; exact isVisitedBy_iff.mpr ⟨0, le_rfl, 1, rfl⟩
  have hunvis_right : ∀ v : V_disc, ¬ v.1.1 ≤ 1 → ¬ IsVisitedBy z v.1 0 := by
    intro v hv
    rw [isVisitedBy_iff]
    rintro ⟨_, _, p, hp⟩
    rw [← hp] at hv
    fin_cases p <;> exact hv (by decide)
  let v00 : V_disc := ⟨(0, 0), by decide⟩
  let v30 : V_disc := ⟨(3, 0), by decide⟩
  let s : V_disc → ℝ := fun u ↦ hedacTrajectorySource z (fun _ ↦ 1) u.1 0
  let u_cand : V_disc → ℝ := fun u ↦ if u.1.1 ≤ 1 then 0 else (10 / 3 : ℝ)
  have hu_eq : u_cand = hedacSolution G_disc (3 / 10) s := by
    rw [← hedacMatrix_mulVec_eq_iff G_disc (by norm_num : (0 : ℝ) < 3 / 10) s u_cand]
    ext v
    rw [hedacMatrix_mulVec_eq_alpha_mul_add_sum_sub]
    have hsum : ∑ w : V_disc, (neumannWeight G_disc v w.1 : ℝ) * (u_cand v - u_cand w) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw0 : neumannWeight G_disc v w.1 = 0
      · simp [hw0]
      · have hadj := (neumannWeight_pos_iff_adj hgrid v w).mp (Nat.pos_of_ne_zero hw0)
        simp [u_cand, hadj_same v w hadj]
    rw [hsum, add_zero]
    change 3 / 10 * u_cand v = hedacTrajectorySource z (fun _ ↦ 1) v.1 0
    by_cases hv : v.1.1 ≤ 1
    · rw [hedacTrajectorySource_eq_zero_of_isVisitedBy _ (hvis_left v hv)]; simp [u_cand, hv]
    · rw [hedacTrajectorySource_of_not_isVisitedBy _ (hunvis_right v hv)]
      simp only [u_cand, hv, ite_false]; norm_num
  have hmax00 : IsLocalMaxOnMaze G_disc (hedacSolution G_disc (3 / 10) s) v00 := by
    rw [← hu_eq, isLocalMaxOnMaze_iff]
    intro w hadj
    simp [u_cand, v00, (hadj_same v00 w hadj).mp (by decide)]
  exact ⟨hgrid, hdeg, ⟨v30, hunvis_right v30 (by decide)⟩,
    ⟨v00, hvis_left v00 (by decide), hmax00⟩⟩

/-- Three-wall stencil right-hand-side counterexample on the connected 6-node maze
`V_fig2b = {(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (1, 1)}` with an insulating horizontal wall
between `(0, 0)` and `(0, 1)`: node `(0, 1)` has insulating walls on the left, top, and bottom and
open right neighbor `(1, 1)`, yet when `(0, 0)` is visited and `(0, 1)` is unvisited (`α = 1`,
`S = 1`), `(2 + 1) * u(0, 1) - 2 * u(1, 1) = s(0, 1) = 1 ≠ 0 = s(0, 0)`. -/
theorem counterexample_eq_iteration3_rhs :
    let V_fig2b : Finset (ℤ × ℤ) := {(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (1, 1)}
    let v00 : V_fig2b := ⟨(0, 0), by decide⟩
    let v01 : V_fig2b := ⟨(0, 1), by decide⟩
    let v11 : V_fig2b := ⟨(1, 1), by decide⟩
    let G_fig2b : SimpleGraph V_fig2b := (polyominoGraph V_fig2b).deleteEdges {s(v00, v01)}
    let z : Fin 1 → ℕ → ℤ × ℤ := fun _ _ ↦ (0, 0)
    let s : V_fig2b → ℝ := fun u ↦ hedacTrajectorySource z (fun _ ↦ 1) u.1 0
    let u : V_fig2b → ℝ := hedacSolution G_fig2b 1 s
    G_fig2b.Connected ∧ IsGridMaze G_fig2b ∧ G_fig2b.Adj v01 v11 ∧
      ¬ HasOpenNeighborAt G_fig2b v01 (-1, 1) ∧
      ¬ HasOpenNeighborAt G_fig2b v01 (0, 2) ∧
      ¬ HasOpenNeighborAt G_fig2b v01 (0, 0) ∧
      (2 + 1) * u v01 - 2 * u v11 ≠ s v00 := by
  intro V_fig2b v00 v01 v11 G_fig2b z s u
  let vm10 : V_fig2b := ⟨(-1, 0), by decide⟩
  let v10 : V_fig2b := ⟨(1, 0), by decide⟩
  let v0m1 : V_fig2b := ⟨(0, -1), by decide⟩
  have hgrid : IsGridMaze G_fig2b := (isGridMaze_def G_fig2b).mpr (SimpleGraph.deleteEdges_le _)
  have mkAdj : ∀ {a b : V_fig2b}, gridGraphZ2.Adj a.1 b.1 →
      (a.1 ≠ (0, 0) ∨ b.1 ≠ (0, 1)) → (a.1 ≠ (0, 1) ∨ b.1 ≠ (0, 0)) → G_fig2b.Adj a b := by
    intro a b hga h1 h2
    rw [SimpleGraph.deleteEdges_adj, polyominoGraph_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hga, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h1.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · exact h2.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  have hadj_m10 : G_fig2b.Adj v00 vm10 :=
    mkAdj (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have hadj_10 : G_fig2b.Adj v00 v10 :=
    mkAdj (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have hadj_0m1 : G_fig2b.Adj v00 v0m1 :=
    mkAdj (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have hadj_10_11 : G_fig2b.Adj v10 v11 :=
    mkAdj (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have hadj_01_11 : G_fig2b.Adj v01 v11 :=
    mkAdj (by decide) (Or.inl (by decide)) (Or.inr (by decide))
  have hconn : G_fig2b.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨v00, fun w ↦ ?_⟩
    rcases w with ⟨wx, hwx⟩
    have hwx_cases :
        wx = (0, 0) ∨ wx = (-1, 0) ∨ wx = (1, 0) ∨ wx = (0, -1) ∨ wx = (0, 1) ∨ wx = (1, 1) := by
      simpa [V_fig2b] using hwx
    rcases hwx_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl v00
    · exact hadj_m10.reachable
    · exact hadj_10.reachable
    · exact hadj_0m1.reachable
    · exact (hadj_10.reachable.trans hadj_10_11.reachable).trans hadj_01_11.symm.reachable
    · exact hadj_10.reachable.trans hadj_10_11.reachable
  have hL_wall : ¬ HasOpenNeighborAt G_fig2b v01 (-1, 1) :=
    fun h ↦ (by decide : (-1, 1) ∉ V_fig2b) h.mem
  have hU_wall : ¬ HasOpenNeighborAt G_fig2b v01 (0, 2) :=
    fun h ↦ (by decide : (0, 2) ∉ V_fig2b) h.mem
  have hD_wall : ¬ HasOpenNeighborAt G_fig2b v01 (0, 0) := by
    change ¬ HasOpenNeighborAt G_fig2b v01 v00.1
    rw [hasOpenNeighborAt_coe, SimpleGraph.deleteEdges_adj]
    exact fun ⟨_, hne⟩ ↦ hne (Set.mem_singleton_iff.mpr Sym2.eq_swap)
  have hlhs : (2 + 1) * u v01 - 2 * u v11 = s v01 := by
    have h3 :=
      hedacMatrix_mulVec_three_walls G_fig2b 1 u v01 rfl hadj_01_11 hL_wall hU_wall hD_wall
    have hsol := congr_fun (hedacMatrix_mulVec_hedacSolution G_fig2b zero_lt_one s) v01
    linarith
  have hs01 : s v01 = 1 :=
    hedacTrajectorySource_of_not_isVisitedBy _ (by simp [z, v01])
  have hs00 : s v00 = 0 :=
    hedacTrajectorySource_eq_zero_of_isVisitedBy _ (isVisitedBy_iff.mpr ⟨0, le_rfl, 0, rfl⟩)
  refine ⟨hconn, hgrid, hadj_01_11, hL_wall, hU_wall, hD_wall, ?_⟩
  rw [hlhs, hs01, hs00]
  exact one_ne_zero

end BenchmarksAndCounterexamples

end Papers.arxiv_2310_02121
