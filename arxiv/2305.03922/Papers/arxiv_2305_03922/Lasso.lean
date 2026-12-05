module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2305_03922.PartialProximalConvergence
public import Papers.arxiv_2305_03922.SingleBlockALM
public import Papers.arxiv_2305_03922.SplittingConvergence

/-!
# LASSO Regularized Least-Squares Application and Multi-Block PDP-ALM Benchmarks

This module formalizes the $\ell_1$-regularized least-squares (LASSO) model, its two-block
linearly constrained splitting reformulation, unconditional minimizer and Karush–Kuhn–Tucker
saddle-point existence, closed-form proximal subproblem updates, unconditional global convergence
and worst-case $O(1/t)$ ergodic rate for both the two-block splitting and full-column-rank
partial-proximal penalty dual-primal augmented Lagrangian methods, concrete counterexamples for
printed update discrepancies, and non-degenerate multi-block intended-domain benchmarks under
standard Lean axioms for `arXiv:2305.03922v1`:

- **LASSO objective and unconditional minimizer existence**: `lassoObj`, nonnegativity,
  $\ell_2$ coercivity `mul_norm_le_lassoObj`, convexity `convexOn_lassoObj`, continuity
  `continuous_lassoObj`, and global minimizer existence `exists_isMinOn_lassoObj` for `0 < σ`.
- **Two-block splitting reformulation and KKT saddle-point equivalence**: `lassoDim`,
  `mkLassoPrimal`, `mkLassoPrimalDual`, `lassoBlockObj`, `lassoBlockMat`,
  `multiResidual_lassoBlockMat`, exact primal equivalence `isMinOn_lassoObj_iff_multiEqFeasible`,
  unconditional KKT saddle-point lift `mkLassoPrimalDual_mem_multiViSolutionSet_of_isMinOn`,
  unconditional solution-set nonemptiness `lasso_multiViSolutionSet_nonempty`, and converse
  optimality `isMinOn_lassoObj_of_mem_multiViSolutionSet`.
- **Proximal subproblems and closed-form splitting PDP-ALM**: `lassoBeta`, `lassoProxMat`,
  `posDef_lassoProxMat`, `lassoXUpdate`, `lassoYUpdate`, unique subproblem characterizations
  `isMinOn_splitPrimalObj_lasso_zero_iff` and `isMinOn_splitPrimalObj_lasso_one_iff`, explicit
  iteration `lassoSplitStep` / `lassoSplitIter`, agreement `lassoSplitIter_eq_splitEqIter`,
  unconditional global iterate convergence `lassoSplitIter_tendsto_solution`, and unconditional
  $O(1/t)$ ergodic rate `lassoSplitIter_ergodic_rate`.
- **Partial-proximal PDP-ALM on full-column-rank LASSO**: `lassoPartialProxMat`,
  `lassoPartialIter`, closed-form `x`-block update `ofLp_lassoPartialIter_succ_zero`,
  unconditional global convergence `lassoPartialIter_tendsto_solution` under
  `Function.Injective A.mulVec`, and unconditional $O(1/t)$ ergodic rate
  `lassoPartialIter_ergodic_rate`.
- **Source discrepancy counterexamples and multi-block benchmarks**:
  `erratum_lasso_xUpdate_printed_counterexample`, `erratum_lasso_yUpdate_sign_counterexample`,
  and `exists_nondegenerate_lasso_splitting_and_partial_benchmarks`.

## Main declarations

- `Papers.arxiv_2305_03922.lassoObj`, `Papers.arxiv_2305_03922.convexOn_lassoObj`,
  `Papers.arxiv_2305_03922.continuous_lassoObj`,
  `Papers.arxiv_2305_03922.exists_isMinOn_lassoObj`.
- `Papers.arxiv_2305_03922.lassoDim`, `Papers.arxiv_2305_03922.mkLassoPrimal`,
  `Papers.arxiv_2305_03922.mkLassoPrimalDual`, `Papers.arxiv_2305_03922.lassoBlockObj`,
  `Papers.arxiv_2305_03922.lassoBlockMat`,
  `Papers.arxiv_2305_03922.multiResidual_lassoBlockMat`,
  `Papers.arxiv_2305_03922.isMinOn_lassoObj_iff_multiEqFeasible`,
  `Papers.arxiv_2305_03922.mkLassoPrimalDual_mem_multiViSolutionSet_of_isMinOn`,
  `Papers.arxiv_2305_03922.lasso_multiViSolutionSet_nonempty`,
  `Papers.arxiv_2305_03922.isMinOn_lassoObj_of_mem_multiViSolutionSet`.
- `Papers.arxiv_2305_03922.lassoProxMat`, `Papers.arxiv_2305_03922.posDef_lassoProxMat`,
  `Papers.arxiv_2305_03922.lassoXUpdate`, `Papers.arxiv_2305_03922.lassoYUpdate`,
  `Papers.arxiv_2305_03922.isMinOn_splitPrimalObj_lasso_zero_iff`,
  `Papers.arxiv_2305_03922.isMinOn_splitPrimalObj_lasso_one_iff`,
  `Papers.arxiv_2305_03922.lassoSplitStep`, `Papers.arxiv_2305_03922.lassoSplitIter`,
  `Papers.arxiv_2305_03922.isEqSplitPDPALMTraj_lassoSplitIter`,
  `Papers.arxiv_2305_03922.lassoSplitIter_tendsto_solution`,
  `Papers.arxiv_2305_03922.lassoSplitIter_ergodic_rate`.
- `Papers.arxiv_2305_03922.lassoPartialProxMat`, `Papers.arxiv_2305_03922.lassoPartialIter`,
  `Papers.arxiv_2305_03922.lassoPartialIter_tendsto_solution`,
  `Papers.arxiv_2305_03922.lassoPartialIter_ergodic_rate`.
- `Papers.arxiv_2305_03922.erratum_lasso_xUpdate_printed_counterexample`,
  `Papers.arxiv_2305_03922.erratum_lasso_yUpdate_sign_counterexample`,
  `Papers.arxiv_2305_03922.exists_nondegenerate_lasso_splitting_and_partial_benchmarks`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`), Section 6:
- Example 6.2 LASSO problem (`\label{6.2}`, lines 1086–1090): `lassoObj`, `convexOn_lassoObj`,
  `continuous_lassoObj`, `exists_isMinOn_lassoObj`.
- Two-block linearly constrained splitting (`\label{6.3}`, lines 1091–1097): `lassoDim`,
  `mkLassoPrimal`, `mkLassoPrimalDual`, `lassoBlockObj`, `lassoBlockMat`,
  `multiResidual_lassoBlockMat`, `isMinOn_lassoObj_iff_multiEqFeasible`,
  `mkLassoPrimalDual_mem_multiViSolutionSet_of_isMinOn`, `lasso_multiViSolutionSet_nonempty`,
  `isMinOn_lassoObj_of_mem_multiViSolutionSet`.
- Proximal splitting subproblems (`\label{6.4}`, lines 1100–1117) and explicit closed-form updates
  (lines 1155–1164): `lassoBeta`, `lassoProxMat`, `posDef_lassoProxMat`, `lassoXUpdate`,
  `lassoYUpdate`, `isMinOn_splitPrimalObj_lasso_zero_iff`,
  `isMinOn_splitPrimalObj_lasso_one_iff`, `lassoSplitStep`, `lassoSplitIter`,
  `isEqSplitPDPALMTraj_lassoSplitIter`, `lassoSplitIter_tendsto_solution`,
  `lassoSplitIter_ergodic_rate`.
- Section 5 Algorithm 3 (`\label{5.1}`) instantiated on full-column-rank LASSO:
  `lassoPartialProxMat`, `lassoPartialIter`, `lassoPartialIter_tendsto_solution`,
  `lassoPartialIter_ergodic_rate`.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_03922

/-! ### 1. LASSO Objective, Convexity, Continuity, Coercivity, and Minimizer Existence -/

section LassoModel

/-- Unconstrained $\ell_1$-regularized least-squares (LASSO) objective
`(1 / 2) * ‖A y - b‖ ^ 2 + σ * ‖y‖₁` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lassoObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ‖Matrix.toEuclideanLin A y - b‖ ^ 2 + σ * EuclideanSpace.l1Norm y

/-- Definitional unfolding of `lassoObj`. -/
theorem lassoObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lassoObj A b σ y =
      (1 / 2) * ‖Matrix.toEuclideanLin A y - b‖ ^ 2 + σ * EuclideanSpace.l1Norm y := rfl

/-- Evaluation of `lassoObj` at `0 : EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem lassoObj_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    lassoObj A b σ 0 = (1 / 2) * ‖b‖ ^ 2 := by simp [lassoObj_def]

/-- Nonnegativity of `lassoObj A b σ y` whenever `0 ≤ σ`. -/
theorem lassoObj_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lassoObj A b σ y :=
  add_nonneg (by positivity) (mul_nonneg hσ (EuclideanSpace.l1Norm_nonneg y))

/-- Euclidean $\ell_2$ coercivity lower bound `σ * ‖y‖ ≤ lassoObj A b σ y` for `0 ≤ σ`. -/
theorem mul_norm_le_lassoObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ) (y : EuclideanSpace ℝ (Fin n)) :
    σ * ‖y‖ ≤ lassoObj A b σ y := by
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A y - b‖ ^ 2 := by positivity
  have hl1 := mul_le_mul_of_nonneg_left (EuclideanSpace.norm_le_l1Norm y) hσ
  rw [lassoObj_def]; linarith

private lemma lasso_quadForm_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) y.ofLp = ‖Matrix.toEuclideanLin A y‖ ^ 2 := by
  have hmul : (Aᵀ * A).mulVec y.ofLp = Aᵀ.mulVec (Matrix.toEuclideanLin A y).ofLp := by
    change (Aᵀ * A) *ᵥ y.ofLp = Aᵀ *ᵥ (A *ᵥ y.ofLp); rw [Matrix.mulVec_mulVec]
  rw [quadForm_def, hmul, ← inner_toEuclideanLin_right, ← inner_toEuclideanLin_transpose,
    real_inner_self_eq_norm_sq]

private lemma lasso_posSemidef_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]))
    fun v ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hstar : star v = y.ofLp := rfl
  have hvy : v = y.ofLp := rfl
  rw [hstar, hvy, ← quadForm_def, lasso_quadForm_gram]; exact sq_nonneg _

private lemma lassoLeastSquares_eq_quadRegTerm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (1 / 2) * ‖Matrix.toEuclideanLin A y - b‖ ^ 2 =
      quadRegTerm (Matrix.toEuclideanLin Aᵀ b) ((1 / 2) * ‖b‖ ^ 2) (Aᵀ * A) 0 y := by
  rw [quadRegTerm_def, sub_zero, lasso_quadForm_gram, norm_sub_sq_real]
  have hadj : ⟪Matrix.toEuclideanLin Aᵀ b, y⟫_ℝ = ⟪Matrix.toEuclideanLin A y, b⟫_ℝ := by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm]
  rw [hadj]; ring

private lemma convexOn_l1Norm_smul {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ σ * EuclideanSpace.l1Norm y) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a c ha hc _ ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri := EuclideanSpace.l1Norm_add_le (a • y₁) (c • y₂)
  rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ha,
    abs_of_nonneg hc] at htri
  linarith [mul_le_mul_of_nonneg_left htri hσ]

/-- Convexity of `lassoObj A b σ` on `Set.univ` whenever `0 ≤ σ`. -/
theorem convexOn_lassoObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ) :
    ConvexOn ℝ Set.univ (lassoObj A b σ) := by
  have hls_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2) * ‖Matrix.toEuclideanLin A y - b‖ ^ 2) =
      quadRegTerm (Matrix.toEuclideanLin Aᵀ b) ((1 / 2) * ‖b‖ ^ 2) (Aᵀ * A) 0 :=
    funext (lassoLeastSquares_eq_quadRegTerm A b)
  have hls : ConvexOn ℝ Set.univ
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ‖Matrix.toEuclideanLin A y - b‖ ^ 2) := by
    rw [hls_eq]; exact convexOn_quadRegTerm convex_univ _ _ (lasso_posSemidef_gram A) 0
  exact hls.add (convexOn_l1Norm_smul hσ)

/-- Continuity of `lassoObj A b σ` on `EuclideanSpace ℝ (Fin n)`. -/
@[continuity, fun_prop]
theorem continuous_lassoObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    Continuous (lassoObj A b σ) := by
  have hA : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ Matrix.toEuclideanLin A y - b) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.sub continuous_const
  exact (continuous_const.mul ((continuous_norm.comp hA).pow 2)).add
    (continuous_const.mul EuclideanSpace.continuous_l1Norm)

/-- Unconditional existence of a global LASSO minimizer on `Set.univ` for any dimensions
`m, n : ℕ`, design matrix `A`, response vector `b`, and regularization parameter `0 < σ`. -/
theorem exists_isMinOn_lassoObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ yStar : EuclideanSpace ℝ (Fin n), IsMinOn (lassoObj A b σ) Set.univ yStar := by
  set R : ℝ := lassoObj A b σ 0 / σ
  have hR_nn : 0 ≤ R := div_nonneg (lassoObj_nonneg A b hσ.le 0) hσ.le
  set K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by simp [K, hR_nn]
  obtain ⟨yStar, _, hyStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      ⟨0, h0K⟩ (continuous_lassoObj A b σ).continuousOn
  refine ⟨yStar, fun y _ ↦ ?_⟩
  by_cases hy : ‖y‖ ≤ R
  · exact hyStar_min (by simpa [K, dist_zero_right] using hy)
  · have h0_le : lassoObj A b σ yStar ≤ lassoObj A b σ 0 := hyStar_min h0K
    have hlt : lassoObj A b σ 0 < σ * ‖y‖ := by
      rw [← mul_div_cancel₀ (lassoObj A b σ 0) hσ.ne']
      exact mul_lt_mul_of_pos_left (lt_of_not_ge hy) hσ
    have hcoerc := mul_norm_le_lassoObj A b hσ.le y
    change lassoObj A b σ yStar ≤ lassoObj A b σ y; linarith

end LassoModel

/-! ### 2. Two-Block Splitting Reformulation, Primal Equivalence, and KKT Saddle Points -/

section TwoBlockSplitting

/-- Block dimension tuple `![m, n]` for the two-block LASSO splitting `x - A y = 0`. -/
abbrev lassoDim (m n : ℕ) : Fin 2 → ℕ :=
  fun i ↦ Nat.casesOn i.val m (fun _ ↦ n)

theorem lassoDim_eq_vec (m n : ℕ) : lassoDim m n = ![m, n] := by
  ext i; fin_cases i <;> rfl

theorem lassoDim_zero (m n : ℕ) : lassoDim m n 0 = m := rfl
theorem lassoDim_one (m n : ℕ) : lassoDim m n 1 = n := rfl

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Two-block primal constructor pairing `x : EuclideanSpace ℝ (Fin m)` and
`y : EuclideanSpace ℝ (Fin n)` into `MultiPrimal 2 (lassoDim m n)`. -/
def mkLassoPrimal {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : MultiPrimal 2 (lassoDim m n) :=
  WithLp.toLp 2 fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y

/-- Definitional unfolding of `mkLassoPrimal`. -/
theorem mkLassoPrimal_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    mkLassoPrimal x y = WithLp.toLp 2 fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y := rfl

@[simp, grind =]
theorem ofLp_mkLassoPrimal_zero {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : (mkLassoPrimal x y).ofLp 0 = x := rfl

@[simp, grind =]
theorem ofLp_mkLassoPrimal_one {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : (mkLassoPrimal x y).ofLp 1 = y := rfl

@[simp, grind =]
theorem mkLassoPrimal_ofLp {m n : ℕ} (w : MultiPrimal 2 (lassoDim m n)) :
    mkLassoPrimal (w.ofLp 0) (w.ofLp 1) = w := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl

/-- Two-block primal-dual constructor pairing `(x, y, lam)` into
`MultiPrimalDual 2 (lassoDim m n) m`. -/
def mkLassoPrimalDual {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    MultiPrimalDual 2 (lassoDim m n) m :=
  mkMultiPrimalDual (mkLassoPrimal x y) lam

/-- Definitional unfolding of `mkLassoPrimalDual`. -/
theorem mkLassoPrimalDual_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    mkLassoPrimalDual x y lam = mkMultiPrimalDual (mkLassoPrimal x y) lam := rfl

@[simp, grind =]
theorem fst_mkLassoPrimalDual {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    (mkLassoPrimalDual x y lam).fst = mkLassoPrimal x y := rfl

@[simp, grind =]
theorem snd_mkLassoPrimalDual {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    (mkLassoPrimalDual x y lam).snd = lam := rfl

@[simp, grind =]
theorem mkLassoPrimalDual_eta {m n : ℕ} (ω : MultiPrimalDual 2 (lassoDim m n) m) :
    mkLassoPrimalDual (ω.fst.ofLp 0) (ω.fst.ofLp 1) ω.snd = ω := by
  rw [mkLassoPrimalDual_def, mkLassoPrimal_ofLp, mkMultiPrimalDual_fst_snd]

/-- Separable two-block LASSO objective family: block `0` is `x ↦ (1 / 2) * ‖x - b‖ ^ 2` and
block `1` is `y ↦ σ * ‖y‖₁`. -/
noncomputable def lassoBlockObj {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    ∀ i : Fin 2, EuclideanSpace ℝ (Fin (lassoDim m n i)) → ℝ :=
  fun i ↦ match i with
    | ⟨0, _⟩ => fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2) * ‖x - b‖ ^ 2
    | ⟨1, _⟩ => fun y : EuclideanSpace ℝ (Fin n) ↦ σ * EuclideanSpace.l1Norm y

/-- Definitional unfolding of `lassoBlockObj`. -/
theorem lassoBlockObj_def {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    lassoBlockObj (n := n) b σ = fun i ↦ match i with
      | ⟨0, _⟩ => fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2) * ‖x - b‖ ^ 2
      | ⟨1, _⟩ => fun y : EuclideanSpace ℝ (Fin n) ↦ σ * EuclideanSpace.l1Norm y := rfl

@[simp, grind =]
theorem lassoBlockObj_zero {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    lassoBlockObj (n := n) b σ 0 = fun x : EuclideanSpace ℝ (Fin m) ↦ (1 / 2) * ‖x - b‖ ^ 2 := rfl

@[simp, grind =]
theorem lassoBlockObj_one {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    lassoBlockObj (n := n) b σ 1 =
      fun y : EuclideanSpace ℝ (Fin n) ↦ σ * EuclideanSpace.l1Norm y := rfl

/-- Blockwise convexity of `lassoBlockObj b σ` on `Set.univ` whenever `0 ≤ σ`. -/
theorem convexOn_lassoBlockObj {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∀ i : Fin 2, ConvexOn ℝ Set.univ (lassoBlockObj (n := n) b σ i) := by
  intro i; rcases fin_two_eq_zero_or_one i with rfl | rfl
  · have heq : lassoBlockObj (n := n) b σ 0 = lassoObj (1 : Matrix (Fin m) (Fin m) ℝ) b 0 := by
      ext x; simp [lassoObj_def]
    rw [heq]; exact convexOn_lassoObj (1 : Matrix (Fin m) (Fin m) ℝ) b le_rfl
  · exact convexOn_l1Norm_smul hσ

/-- Blockwise continuity of `lassoBlockObj b σ`. -/
theorem continuous_lassoBlockObj {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    ∀ i : Fin 2, Continuous (lassoBlockObj (n := n) b σ i) := by
  intro i; rcases fin_two_eq_zero_or_one i with rfl | rfl
  · rw [lassoBlockObj_zero]
    exact continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2)
  · rw [lassoBlockObj_one]
    exact continuous_const.mul EuclideanSpace.continuous_l1Norm

/-- Two-block LASSO constraint matrix family: block `0` is `1` and block `1` is `-A`,
encoding `x - A y = 0` with zero right-hand side. -/
def lassoBlockMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ i : Fin 2, Matrix (Fin m) (Fin (lassoDim m n i)) ℝ :=
  fun i ↦ match i with | ⟨0, _⟩ => (1 : Matrix (Fin m) (Fin m) ℝ) | ⟨1, _⟩ => -A

/-- Definitional unfolding of `lassoBlockMat`. -/
theorem lassoBlockMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lassoBlockMat A = fun i ↦ match i with
      | ⟨0, _⟩ => (1 : Matrix (Fin m) (Fin m) ℝ) | ⟨1, _⟩ => -A := rfl

@[simp, grind =]
theorem lassoBlockMat_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lassoBlockMat A 0 = (1 : Matrix (Fin m) (Fin m) ℝ) := rfl

@[simp, grind =]
theorem lassoBlockMat_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lassoBlockMat A 1 = -A := rfl

private lemma toEuclideanLin_one_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) v = v := by ext j; simp

private lemma toEuclideanLin_neg_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (-A) v = -(Matrix.toEuclideanLin A v) := by
  ext j; simp

/-- First primal block `x : EuclideanSpace ℝ (Fin m)` of `w : MultiPrimal 2 (lassoDim m n)`. -/
def lassoFst {m n : ℕ} (w : MultiPrimal 2 (lassoDim m n)) : EuclideanSpace ℝ (Fin m) :=
  w.ofLp 0

/-- Second primal block `y : EuclideanSpace ℝ (Fin n)` of `w : MultiPrimal 2 (lassoDim m n)`. -/
def lassoSnd {m n : ℕ} (w : MultiPrimal 2 (lassoDim m n)) : EuclideanSpace ℝ (Fin n) :=
  w.ofLp 1

@[simp, grind =]
theorem lassoFst_mkLassoPrimal {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : lassoFst (mkLassoPrimal x y) = x := rfl

@[simp, grind =]
theorem lassoSnd_mkLassoPrimal {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : lassoSnd (mkLassoPrimal x y) = y := rfl

/-- Explicit expansion of `multiObj (lassoBlockObj b σ)` on `MultiPrimal 2 (lassoDim m n)`. -/
theorem multiObj_lassoBlockObj {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (w : MultiPrimal 2 (lassoDim m n)) :
    multiObj (lassoBlockObj (n := n) b σ) w =
      (1 / 2) * ‖lassoFst w - b‖ ^ 2 + σ * EuclideanSpace.l1Norm (lassoSnd w) := by
  rw [multiObj_def, Fin.sum_univ_two, lassoBlockObj_zero, lassoBlockObj_one]
  rfl

@[simp, grind =]
theorem multiObj_lassoBlockObj_mkLassoPrimal {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    multiObj (lassoBlockObj b σ) (mkLassoPrimal x y) =
      (1 / 2) * ‖x - b‖ ^ 2 + σ * EuclideanSpace.l1Norm y :=
  multiObj_lassoBlockObj b σ (mkLassoPrimal x y)

/-- Explicit residual formula `lassoFst w - A (lassoSnd w)` for
`multiResidual (lassoBlockMat A) 0`. -/
theorem multiResidual_lassoBlockMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : MultiPrimal 2 (lassoDim m n)) :
    multiResidual (lassoBlockMat A) 0 w = lassoFst w - Matrix.toEuclideanLin A (lassoSnd w) := by
  rw [multiResidual_def, Fin.sum_univ_two, lassoBlockMat_zero, lassoBlockMat_one]
  change Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) (lassoFst w) +
      Matrix.toEuclideanLin (-A) (lassoSnd w) - 0 =
    lassoFst w - Matrix.toEuclideanLin A (lassoSnd w)
  rw [toEuclideanLin_one_apply, toEuclideanLin_neg_apply, sub_zero, sub_eq_add_neg]

/-- Linear constraint residual identity `multiResidual (lassoBlockMat A) 0 (mkLassoPrimal x y) =
x - A y`. -/
@[simp, grind =]
theorem multiResidual_lassoBlockMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    multiResidual (lassoBlockMat A) 0 (mkLassoPrimal x y) = x - Matrix.toEuclideanLin A y :=
  multiResidual_lassoBlockMat_apply A (mkLassoPrimal x y)

/-- Characterization of the two-block equality feasible set `x - A y = 0`. -/
theorem mem_multiEqFeasibleSet_lassoBlockMat_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : MultiPrimal 2 (lassoDim m n)) :
    w ∈ multiEqFeasibleSet (fun _ ↦ Set.univ) (lassoBlockMat A) 0 ↔
      w.ofLp 0 = Matrix.toEuclideanLin A (w.ofLp 1) := by
  rw [mem_multiEqFeasibleSet_iff, Fin.sum_univ_two, lassoBlockMat_zero, lassoBlockMat_one]
  change ((∀ i : Fin 2, w.ofLp i ∈ Set.univ) ∧
      Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) (lassoFst w) +
        Matrix.toEuclideanLin (-A) (lassoSnd w) = 0) ↔
    lassoFst w = Matrix.toEuclideanLin A (lassoSnd w)
  rw [toEuclideanLin_one_apply, toEuclideanLin_neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ trivial, h⟩⟩

/-- Exact primal equivalence between unconstrained LASSO optimality and optimality of the
two-block linearly constrained splitting reformulation. -/
theorem isMinOn_lassoObj_iff_multiEqFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (yStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (lassoObj A b σ) Set.univ yStar ↔
      (mkLassoPrimal (Matrix.toEuclideanLin A yStar) yStar ∈
          multiEqFeasibleSet (fun _ ↦ Set.univ) (lassoBlockMat A) 0 ∧
        IsMinOn (multiObj (lassoBlockObj b σ))
          (multiEqFeasibleSet (fun _ ↦ Set.univ) (lassoBlockMat A) 0)
          (mkLassoPrimal (Matrix.toEuclideanLin A yStar) yStar)) := by
  have hfeas_y : ∀ y : EuclideanSpace ℝ (Fin n),
      mkLassoPrimal (Matrix.toEuclideanLin A y) y ∈
        multiEqFeasibleSet (fun _ ↦ Set.univ) (lassoBlockMat A) 0 :=
    fun y ↦ (mem_multiEqFeasibleSet_lassoBlockMat_iff A _).mpr rfl
  constructor
  · intro hmin
    refine ⟨hfeas_y yStar, fun w hw ↦ ?_⟩
    have hw_eq : lassoFst w = Matrix.toEuclideanLin A (lassoSnd w) :=
      (mem_multiEqFeasibleSet_lassoBlockMat_iff A w).mp hw
    have hle := hmin (show lassoSnd w ∈ Set.univ from trivial)
    change multiObj (lassoBlockObj b σ) (mkLassoPrimal (Matrix.toEuclideanLin A yStar) yStar) ≤
      multiObj (lassoBlockObj b σ) w
    rw [multiObj_lassoBlockObj_mkLassoPrimal, multiObj_lassoBlockObj, hw_eq]; exact hle
  · rintro ⟨_, hmin_multi⟩ y _
    have hle := hmin_multi (hfeas_y y)
    change multiObj (lassoBlockObj b σ) (mkLassoPrimal (Matrix.toEuclideanLin A yStar) yStar) ≤
      multiObj (lassoBlockObj b σ) (mkLassoPrimal (Matrix.toEuclideanLin A y) y) at hle
    rwa [multiObj_lassoBlockObj_mkLassoPrimal, multiObj_lassoBlockObj_mkLassoPrimal] at hle

/-- Every global minimizer `yStar` of `lassoObj A b σ` (for `0 ≤ σ`) lifts via
`xStar := A yStar` and `lamStar := xStar - b` to a Karush–Kuhn–Tucker multi-block variational
inequality solution in `multiViSolutionSet`. -/
theorem mkLassoPrimalDual_mem_multiViSolutionSet_of_isMinOn {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ)
    {yStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (lassoObj A b σ) Set.univ yStar) :
    let xStar := Matrix.toEuclideanLin A yStar
    mkLassoPrimalDual xStar yStar (xStar - b) ∈
      multiViSolutionSet (lassoBlockObj b σ) (fun _ ↦ Set.univ) (eqDualCone m)
        (lassoBlockMat A) 0 := by
  intro xStar
  set lamStar : EuclideanSpace ℝ (Fin m) := xStar - b
  rw [mem_multiViSolutionSet_iff_isMultiSaddlePoint, isMultiSaddlePoint_iff_blockwise_vi]
  refine ⟨fun _ ↦ trivial, mem_eqDualCone _, ?_, ?_⟩
  · intro i; rcases fin_two_eq_zero_or_one i with rfl | rfl
    · intro (xi : EuclideanSpace ℝ (Fin m)) _
      simp only [lassoBlockObj_zero, lassoBlockMat_zero, fst_mkLassoPrimalDual,
        ofLp_mkLassoPrimal_zero, snd_mkLassoPrimalDual, transpose_one, toEuclideanLin_one_apply]
      have hdiff : xi - xStar = (xi - b) - lamStar := by dsimp only [lamStar]; abel
      have hsq := norm_sub_sq_real (xi - b) lamStar
      rw [hdiff, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖(xi - b) - lamStar‖]
    · intro (xi : EuclideanSpace ℝ (Fin n)) _
      simp only [lassoBlockObj_one, lassoBlockMat_one, fst_mkLassoPrimalDual,
        ofLp_mkLassoPrimal_one, snd_mkLassoPrimalDual, transpose_neg, toEuclideanLin_neg_apply,
        neg_neg]
      have hmin_quad : IsMinOn (fun y ↦ σ * EuclideanSpace.l1Norm y +
          quadRegTerm (Matrix.toEuclideanLin Aᵀ b) ((1 / 2) * ‖b‖ ^ 2) (Aᵀ * A) 0 y)
          Set.univ yStar := by
        intro y hy; have h := hmin hy
        change lassoObj A b σ yStar ≤ lassoObj A b σ y at h
        rwa [lassoObj_def, lassoObj_def, lassoLeastSquares_eq_quadRegTerm,
          lassoLeastSquares_eq_quadRegTerm, add_comm, add_comm (quadRegTerm _ _ _ _ y)] at h
      have hvi := ((isMinOn_add_quadRegTerm_iff (convexOn_l1Norm_smul hσ)
        (Matrix.toEuclideanLin Aᵀ b) ((1 / 2) * ‖b‖ ^ 2) (lasso_posSemidef_gram A) 0).mp
        ⟨trivial, hmin_quad⟩).2 xi trivial
      have hgrad_eq : -(Matrix.toEuclideanLin Aᵀ b) +
          Matrix.toEuclideanLin (Aᵀ * A) (yStar - 0) = Matrix.toEuclideanLin Aᵀ lamStar := by
        have hgram_apply : Matrix.toEuclideanLin (Aᵀ * A) yStar =
            Matrix.toEuclideanLin Aᵀ xStar := by
          apply WithLp.ofLp_injective 2
          change (Aᵀ * A) *ᵥ yStar.ofLp = Aᵀ *ᵥ (A *ᵥ yStar.ofLp); rw [Matrix.mulVec_mulVec]
        rw [sub_zero, hgram_apply]; dsimp only [lamStar]; rw [map_sub]; abel
      rwa [hgrad_eq] at hvi
  · intro lam _
    rw [fst_mkLassoPrimalDual, multiResidual_lassoBlockMat, sub_self, inner_zero_right]

/-- Unconditional nonemptiness of the two-block LASSO KKT variational inequality solution set
for all dimensions `m, n : ℕ`, all `A`, all `b`, and all `0 < σ`. -/
theorem lasso_multiViSolutionSet_nonempty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ) :
    (multiViSolutionSet (lassoBlockObj b σ) (fun _ ↦ Set.univ) (eqDualCone m)
      (lassoBlockMat A) 0).Nonempty := by
  obtain ⟨yStar, hyStar⟩ := exists_isMinOn_lassoObj A b hσ
  exact ⟨_, mkLassoPrimalDual_mem_multiViSolutionSet_of_isMinOn A b hσ.le hyStar⟩

/-- Every solution `ωStar` in the two-block LASSO KKT variational inequality solution set
satisfies `ωStar.fst.ofLp 0 = A (ωStar.fst.ofLp 1)` and minimizes `lassoObj A b σ` on `Set.univ`. -/
theorem isMinOn_lassoObj_of_mem_multiViSolutionSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {ωStar : MultiPrimalDual 2 (lassoDim m n) m}
    (hωStar : ωStar ∈ multiViSolutionSet (lassoBlockObj b σ) (fun _ ↦ Set.univ) (eqDualCone m)
      (lassoBlockMat A) 0) :
    ωStar.fst.ofLp 0 = Matrix.toEuclideanLin A (ωStar.fst.ofLp 1) ∧
      IsMinOn (lassoObj A b σ) Set.univ (ωStar.fst.ofLp 1) := by
  obtain ⟨hfeas, hmin_multi⟩ :=
    (mem_multiViSolutionSet_iff_isMultiSaddlePoint.mp hωStar).eqFeasible_and_isMinOn
  have hx_eq := (mem_multiEqFeasibleSet_lassoBlockMat_iff A ωStar.fst).mp hfeas
  have hfst_eq : mkLassoPrimal (Matrix.toEuclideanLin A (ωStar.fst.ofLp 1))
      (ωStar.fst.ofLp 1) = ωStar.fst := by
    rw [← hx_eq, mkLassoPrimal_ofLp]
  exact ⟨hx_eq, (isMinOn_lassoObj_iff_multiEqFeasible A b σ (ωStar.fst.ofLp 1)).mpr
    ⟨hfst_eq.symm ▸ hfeas, hfst_eq.symm ▸ hmin_multi⟩⟩

end TwoBlockSplitting

/-! ### 3. Proximal Splitting Subproblems, Closed-Form Updates, and Global Convergence -/

section SplittingLasso

/-- Two-block penalty parameter tuple `![β₁, β₂]`. -/
def lassoBeta (β₁ β₂ : ℝ) : Fin 2 → ℝ := ![β₁, β₂]

/-- Definitional unfolding of `lassoBeta`. -/
theorem lassoBeta_def (β₁ β₂ : ℝ) : lassoBeta β₁ β₂ = ![β₁, β₂] := rfl

@[simp, grind =] theorem lassoBeta_zero (β₁ β₂ : ℝ) : lassoBeta β₁ β₂ 0 = β₁ := rfl
@[simp, grind =] theorem lassoBeta_one (β₁ β₂ : ℝ) : lassoBeta β₁ β₂ 1 = β₂ := rfl

/-- Positivity of `lassoBeta β₁ β₂` when `0 < β₁` and `0 < β₂`. -/
theorem lassoBeta_pos {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ∀ i : Fin 2, 0 < lassoBeta β₁ β₂ i := by
  intro i; fin_cases i <;> assumption

/-- Harmonic dual step-size formula `(β₁⁻¹ + β₂⁻¹)⁻¹` for `lassoBeta β₁ β₂`. -/
@[simp, grind =]
theorem splitDualStepSize_lassoBeta (β₁ β₂ : ℝ) :
    splitDualStepSize (lassoBeta β₁ β₂) = (β₁⁻¹ + β₂⁻¹)⁻¹ := by
  rw [splitDualStepSize_def, Fin.sum_univ_two, lassoBeta_zero, lassoBeta_one]

/-- Explicit dual update `λ - (β₁⁻¹ + β₂⁻¹)⁻¹ • (x - A y)` for two-block LASSO splitting. -/
theorem splitEqDualUpdate_lasso {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β₁ β₂ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (w : MultiPrimal 2 (lassoDim m n)) :
    splitEqDualUpdate (lassoBlockMat A) 0 (lassoBeta β₁ β₂) lam w =
      lam - (β₁⁻¹ + β₂⁻¹)⁻¹ • (lassoFst w - Matrix.toEuclideanLin A (lassoSnd w)) := by
  rw [splitEqDualUpdate_def, splitDualStepSize_lassoBeta, multiResidual_lassoBlockMat_apply]

/-- Two-block proximal matrix family `Q_0 = τ₁ I - β₁ I` and `Q_1 = τ₂ I - β₂ Aᵀ A`
decoupling both LASSO primal subproblems into Euclidean proximal operators. -/
def lassoProxMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β₁ τ₁ β₂ τ₂ : ℝ) :
    ∀ i : Fin 2, Matrix (Fin (lassoDim m n i)) (Fin (lassoDim m n i)) ℝ :=
  fun i ↦ match i with
    | ⟨0, _⟩ => pdpProxMatrixOne (1 : Matrix (Fin m) (Fin m) ℝ) β₁ τ₁
    | ⟨1, _⟩ => pdpProxMatrixOne (-A) β₂ τ₂

/-- Definitional unfolding of `lassoProxMat`. -/
theorem lassoProxMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β₁ τ₁ β₂ τ₂ : ℝ) :
    lassoProxMat A β₁ τ₁ β₂ τ₂ = fun i ↦ match i with
      | ⟨0, _⟩ => pdpProxMatrixOne (1 : Matrix (Fin m) (Fin m) ℝ) β₁ τ₁
      | ⟨1, _⟩ => pdpProxMatrixOne (-A) β₂ τ₂ := rfl

@[simp, grind =]
theorem lassoProxMat_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β₁ τ₁ β₂ τ₂ : ℝ) :
    lassoProxMat A β₁ τ₁ β₂ τ₂ 0 = pdpProxMatrixOne (1 : Matrix (Fin m) (Fin m) ℝ) β₁ τ₁ := rfl

@[simp, grind =]
theorem lassoProxMat_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β₁ τ₁ β₂ τ₂ : ℝ) :
    lassoProxMat A β₁ τ₁ β₂ τ₂ 1 = pdpProxMatrixOne (-A) β₂ τ₂ := rfl

/-- Scalar-identity simplification `lassoProxMat A β₁ τ₁ β₂ τ₂ 0 = (τ₁ - β₁) • 1`. -/
theorem lassoProxMat_zero_eq_smul_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (β₁ τ₁ β₂ τ₂ : ℝ) :
    lassoProxMat A β₁ τ₁ β₂ τ₂ 0 = (τ₁ - β₁) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [lassoProxMat_zero, pdpProxMatrixOne_def, transpose_one, mul_one, sub_smul]

/-- Sign-invariance `lassoProxMat A β₁ τ₁ β₂ τ₂ 1 = pdpProxMatrixOne A β₂ τ₂`. -/
theorem lassoProxMat_one_eq_pdpProxMatrixOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (β₁ τ₁ β₂ τ₂ : ℝ) :
    lassoProxMat A β₁ τ₁ β₂ τ₂ 1 = pdpProxMatrixOne A β₂ τ₂ := by
  rw [lassoProxMat_one, pdpProxMatrixOne_def, pdpProxMatrixOne_def, transpose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- Operator-norm bound `‖1ᵀ * 1‖ ≤ 1` for the `m × m` identity matrix in every `m : ℕ`. -/
theorem norm_transpose_mul_self_one_le (m : ℕ) :
    ‖(1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * (1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := by
  have hdiag : (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * 1 =
      Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) := by
    rw [transpose_one, mul_one, Matrix.diagonal_one]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num

/-- Positive definiteness of `pdpProxMatrixOne 1 β₁ τ₁` for all `m : ℕ` whenever `0 < β₁` and
`β₁ < τ₁`. -/
theorem posDef_pdpProxMatrixOne_identity {m : ℕ} {β₁ τ₁ : ℝ} (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) :
    (pdpProxMatrixOne (1 : Matrix (Fin m) (Fin m) ℝ) β₁ τ₁).PosDef := by
  have hle := mul_le_mul_of_nonneg_left (norm_transpose_mul_self_one_le m) hβ₁.le
  exact posDef_pdpProxMatrixOne 1 hβ₁ (lt_of_le_of_lt (by simpa using hle) hτ₁)

/-- Blockwise positive definiteness of `lassoProxMat A β₁ τ₁ β₂ τ₂` whenever `0 < β₁`, `β₁ < τ₁`,
`0 < β₂`, and `β₂ * ‖Aᵀ * A‖ < τ₂`. -/
theorem posDef_lassoProxMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {β₁ τ₁ β₂ τ₂ : ℝ} (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂) :
    ∀ i : Fin 2, (lassoProxMat A β₁ τ₁ β₂ τ₂ i).PosDef := by
  intro i; rcases fin_two_eq_zero_or_one i with rfl | rfl
  · exact posDef_pdpProxMatrixOne_identity hβ₁ hτ₁
  · rw [lassoProxMat_one_eq_pdpProxMatrixOne]; exact posDef_pdpProxMatrixOne A hβ₂ hτ₂

private lemma splitPrimalObj_eq_pdpPrimalObj {d m : ℕ} (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Matrix (Fin m) (Fin d) ℝ) (rhs : EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (xk : EuclideanSpace ℝ (Fin d))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    splitPrimalObj θ M rhs Q β xk lam lamNext = pdpPrimalObj θ M rhs Q β xk lam lamNext := rfl

/-- Repaired closed-form `x`-block update
`(1 + τ₁)⁻¹ • (b + τ₁ • x^k + (2 • λ^{k+1} - λ^k))`. -/
noncomputable def lassoXUpdate {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) (τ₁ : ℝ)
    (xk lamk lamNext : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (1 + τ₁)⁻¹ • (b + τ₁ • xk + ((2 : ℝ) • lamNext - lamk))

/-- Definitional unfolding of `lassoXUpdate`. -/
theorem lassoXUpdate_def {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) (τ₁ : ℝ)
    (xk lamk lamNext : EuclideanSpace ℝ (Fin m)) :
    lassoXUpdate b τ₁ xk lamk lamNext =
      (1 + τ₁)⁻¹ • (b + τ₁ • xk + ((2 : ℝ) • lamNext - lamk)) := rfl

/-- Equivalence between block `0`'s `splitPrimalObj` and the Euclidean proximal least-squares
objective `x ↦ (1 / 2) * ‖x - b‖ ^ 2 + (τ₁ / 2) * ‖x - x^k - τ₁⁻¹ • (2 • λ^{k+1} - λ^k)‖ ^ 2`. -/
theorem isMinOn_splitPrimalObj_lasso_zero_prox_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    {β₁ τ₁ : ℝ} (β₂ τ₂ : ℝ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁)
    (xk lamk lamNext xStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (splitPrimalObj (lassoBlockObj (n := n) b σ 0) (lassoBlockMat A 0) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 0) β₁ xk lamk lamNext) Set.univ xStar ↔
      IsMinOn (fun x ↦ (1 / 2) * ‖x - b‖ ^ 2 +
        (τ₁ / 2) * ‖x - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2) Set.univ xStar := by
  have hle := mul_le_mul_of_nonneg_left (norm_transpose_mul_self_one_le m) hβ₁.le
  have hτ₁' : β₁ * ‖(1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * 1‖ < τ₁ :=
    lt_of_le_of_lt (by simpa using hle) hτ₁
  rw [lassoBlockObj_zero, lassoBlockMat_zero, lassoProxMat_zero, splitPrimalObj_eq_pdpPrimalObj,
    isMinOn_pdpPrimalObj_proxOne_iff _ Set.univ (1 : Matrix (Fin m) (Fin m) ℝ) 0
      hβ₁ hτ₁' xk lamk lamNext xStar]
  simp only [transpose_one, toEuclideanLin_one_apply]

private lemma lassoXProxObj_gap {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (xk lamk lamNext x : EuclideanSpace ℝ (Fin m)) :
    let xHat := lassoXUpdate b τ₁ xk lamk lamNext
    (1 / 2) * ‖x - b‖ ^ 2 + (τ₁ / 2) * ‖x - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2 =
      ((1 / 2) * ‖xHat - b‖ ^ 2 +
          (τ₁ / 2) * ‖xHat - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2) +
        ((1 + τ₁) / 2) * ‖x - xHat‖ ^ 2 := by
  intro xHat
  set u := (2 : ℝ) • lamNext - lamk
  set w := xk + τ₁⁻¹ • u
  have h1τ_pos : 0 < 1 + τ₁ := by linarith
  have hbw : b + τ₁ • w = b + τ₁ • xk + u := by
    simp only [w, smul_add, smul_smul, mul_inv_cancel₀ hτ₁.ne', one_smul]; abel
  have h1τ_xHat : (1 + τ₁) • xHat = b + τ₁ • w := by
    dsimp only [xHat]
    rw [lassoXUpdate_def, ← hbw, smul_smul, mul_inv_cancel₀ h1τ_pos.ne', one_smul]
  have hstat : (xHat - b) + τ₁ • (xHat - w) = 0 := by
    have hexp : (xHat - b) + τ₁ • (xHat - w) = (1 + τ₁) • xHat - (b + τ₁ • w) := by
      rw [add_smul, one_smul, smul_sub]; abel
    rw [hexp, h1τ_xHat, sub_self]
  have hshift_x : x - xk - τ₁⁻¹ • u = (x - xHat) + (xHat - w) := by simp only [w]; abel
  have hshift_hat : xHat - xk - τ₁⁻¹ • u = xHat - w := by simp only [w]; abel
  have hxb : x - b = (x - xHat) + (xHat - b) := by abel
  rw [hxb, hshift_x, hshift_hat, norm_add_sq_real (x - xHat) (xHat - b),
    norm_add_sq_real (x - xHat) (xHat - w)]
  have hinner_zero : ⟪x - xHat, xHat - b⟫_ℝ + τ₁ * ⟪x - xHat, xHat - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← inner_add_right, hstat, inner_zero_right]
  linarith

/-- Unique global optimality of `lassoXUpdate b τ₁ xk lamk lamNext` for the Euclidean proximal
`x`-subproblem whenever `0 < τ₁`. -/
theorem isMinOn_lassoXProxObj_iff_eq {m : ℕ} (b : EuclideanSpace ℝ (Fin m))
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (xk lamk lamNext xStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun x ↦ (1 / 2) * ‖x - b‖ ^ 2 +
        (τ₁ / 2) * ‖x - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2) Set.univ xStar ↔
      xStar = lassoXUpdate b τ₁ xk lamk lamNext := by
  set xHat := lassoXUpdate b τ₁ xk lamk lamNext
  have hcoef : 0 < (1 + τ₁) / 2 := by linarith
  constructor
  · intro hmin
    have hle := hmin (show xHat ∈ Set.univ from trivial)
    change (1 / 2) * ‖xStar - b‖ ^ 2 +
        (τ₁ / 2) * ‖xStar - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2 ≤
      (1 / 2) * ‖xHat - b‖ ^ 2 +
        (τ₁ / 2) * ‖xHat - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2 at hle
    rw [lassoXProxObj_gap b hτ₁ xk lamk lamNext xStar] at hle
    have hsq_le : ‖xStar - xHat‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hcoef
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
  · rintro rfl x _
    change (1 / 2) * ‖xHat - b‖ ^ 2 +
        (τ₁ / 2) * ‖xHat - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2 ≤
      (1 / 2) * ‖x - b‖ ^ 2 +
        (τ₁ / 2) * ‖x - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2
    rw [lassoXProxObj_gap b hτ₁ xk lamk lamNext x]
    linarith [mul_nonneg hcoef.le (sq_nonneg ‖x - xHat‖)]

/-- Exact closed-form characterization of block `0`'s `splitPrimalObj` minimizers on `Set.univ`
when `0 < β₁` and `β₁ < τ₁`. -/
theorem isMinOn_splitPrimalObj_lasso_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    {β₁ τ₁ : ℝ} (β₂ τ₂ : ℝ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁)
    (xk lamk lamNext xStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (splitPrimalObj (lassoBlockObj (n := n) b σ 0) (lassoBlockMat A 0) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 0) β₁ xk lamk lamNext) Set.univ xStar ↔
      xStar = lassoXUpdate b τ₁ xk lamk lamNext :=
  (isMinOn_splitPrimalObj_lasso_zero_prox_iff A b σ β₂ τ₂ hβ₁ hτ₁ xk lamk lamNext xStar).trans
    (isMinOn_lassoXProxObj_iff_eq b (lt_trans hβ₁ hτ₁) xk lamk lamNext xStar)

/-- Repaired closed-form `y`-block soft-thresholding update
`S_{σ / τ₂}(y^k - τ₂⁻¹ • Aᵀ (2 • λ^{k+1} - λ^k))`. -/
noncomputable def lassoYUpdate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ τ₂ : ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.softThreshold (σ / τ₂)
    (yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk))

/-- Definitional unfolding of `lassoYUpdate`. -/
theorem lassoYUpdate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ τ₂ : ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m)) :
    lassoYUpdate A σ τ₂ yk lamk lamNext =
      EuclideanSpace.softThreshold (σ / τ₂)
        (yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)) := rfl

/-- Equivalence between block `1`'s `splitPrimalObj` (with constraint matrix `-A`) and the
Euclidean proximal $\ell_1$ objective
`y ↦ σ * ‖y‖₁ + (τ₂ / 2) * ‖y - (y^k - τ₂⁻¹ • Aᵀ (2 • λ^{k+1} - λ^k))‖ ^ 2`. -/
theorem isMinOn_splitPrimalObj_lasso_one_prox_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ β₁ τ₁ : ℝ)
    {β₂ τ₂ : ℝ} (hβ₂ : 0 < β₂) (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂)
    (yk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m))
    (yStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (splitPrimalObj (lassoBlockObj b σ 1) (lassoBlockMat A 1) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 1) β₂ yk lamk lamNext) Set.univ yStar ↔
      IsMinOn (fun y ↦ σ * EuclideanSpace.l1Norm y +
        (τ₂ / 2) * ‖y - (yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk))‖ ^ 2)
        Set.univ yStar := by
  have hτ₂' : β₂ * ‖(-A)ᵀ * (-A)‖ < τ₂ := by
    rwa [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hcenter : ∀ y : EuclideanSpace ℝ (Fin n),
      y - yk - τ₂⁻¹ • Matrix.toEuclideanLin (-A)ᵀ ((2 : ℝ) • lamNext - lamk) =
        y - (yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)) := by
    intro y; rw [transpose_neg, toEuclideanLin_neg_apply, smul_neg]; abel
  rw [lassoBlockObj_one, lassoBlockMat_one, lassoProxMat_one, splitPrimalObj_eq_pdpPrimalObj,
    isMinOn_pdpPrimalObj_proxOne_iff _ Set.univ (-A) 0 hβ₂ hτ₂' yk lamk lamNext yStar]
  simp only [hcenter]

/-- Unique global optimality of `lassoYUpdate A σ τ₂ yk lamk lamNext` for the Euclidean proximal
$\ell_1$ `y`-subproblem whenever `0 ≤ σ` and `0 < τ₂`. -/
theorem isMinOn_lassoYProxObj_iff_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {σ τ₂ : ℝ} (hσ : 0 ≤ σ) (hτ₂ : 0 < τ₂)
    (yk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m))
    (yStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun y ↦ σ * EuclideanSpace.l1Norm y +
        (τ₂ / 2) * ‖y - (yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk))‖ ^ 2)
        Set.univ yStar ↔
      yStar = lassoYUpdate A σ τ₂ yk lamk lamNext := by
  set c := yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)
  have hδ : 0 ≤ σ / τ₂ := div_nonneg hσ hτ₂.le
  have hscale : ∀ y : EuclideanSpace ℝ (Fin n),
      σ * EuclideanSpace.l1Norm y + (τ₂ / 2) * ‖y - c‖ ^ 2 =
        τ₂ * ((1 / 2) * ‖c - y‖ ^ 2 + (σ / τ₂) * ∑ j : Fin n, |y j|) := by
    intro y; rw [← EuclideanSpace.l1Norm_def, norm_sub_rev y c]; field_simp [hτ₂.ne']; ring
  rw [isMinOn_univ_iff, lassoYUpdate_def,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hδ c yStar]
  refine forall_congr' fun y ↦ ?_
  rw [hscale yStar, hscale y, mul_le_mul_iff_right₀ hτ₂]

/-- Exact closed-form characterization of block `1`'s `splitPrimalObj` minimizers on `Set.univ`
when `0 ≤ σ`, `0 < β₂`, and `β₂ * ‖Aᵀ * A‖ < τ₂`. -/
theorem isMinOn_splitPrimalObj_lasso_one_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (β₁ τ₁ : ℝ) {β₂ τ₂ : ℝ} (hσ : 0 ≤ σ) (hβ₂ : 0 < β₂)
    (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂) (yk : EuclideanSpace ℝ (Fin n))
    (lamk lamNext : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (splitPrimalObj (lassoBlockObj b σ 1) (lassoBlockMat A 1) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 1) β₂ yk lamk lamNext) Set.univ yStar ↔
      yStar = lassoYUpdate A σ τ₂ yk lamk lamNext := by
  have hτ₂_pos : 0 < τ₂ := lt_of_le_of_lt (mul_nonneg hβ₂.le (norm_nonneg _)) hτ₂
  exact (isMinOn_splitPrimalObj_lasso_one_prox_iff A b σ β₁ τ₁ hβ₂ hτ₂ yk lamk lamNext yStar).trans
    (isMinOn_lassoYProxObj_iff_eq A hσ hτ₂_pos yk lamk lamNext yStar)

/-- Closed-form single-step operator of the repaired two-block LASSO splitting penalty dual-primal
augmented Lagrangian method. -/
noncomputable def lassoSplitStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ β₁ τ₁ β₂ τ₂ : ℝ)
    (ω : MultiPrimalDual 2 (lassoDim m n) m) : MultiPrimalDual 2 (lassoDim m n) m :=
  let lamNext := splitEqDualUpdate (lassoBlockMat A) 0 (lassoBeta β₁ β₂) ω.snd ω.fst
  mkLassoPrimalDual
    (lassoXUpdate b τ₁ (ω.fst.ofLp 0) ω.snd lamNext)
    (lassoYUpdate A σ τ₂ (ω.fst.ofLp 1) ω.snd lamNext)
    lamNext

/-- Definitional unfolding of `lassoSplitStep`. -/
theorem lassoSplitStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ β₁ τ₁ β₂ τ₂ : ℝ)
    (ω : MultiPrimalDual 2 (lassoDim m n) m) :
    lassoSplitStep A b σ β₁ τ₁ β₂ τ₂ ω =
      let lamNext := splitEqDualUpdate (lassoBlockMat A) 0 (lassoBeta β₁ β₂) ω.snd ω.fst
      mkLassoPrimalDual
        (lassoXUpdate b τ₁ (ω.fst.ofLp 0) ω.snd lamNext)
        (lassoYUpdate A σ τ₂ (ω.fst.ofLp 1) ω.snd lamNext)
        lamNext := rfl

/-- Closed-form iterate sequence generated by `lassoSplitStep` from initial iterate `ω₀`. -/
noncomputable def lassoSplitIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ β₁ τ₁ β₂ τ₂ : ℝ)
    (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) : ℕ → MultiPrimalDual 2 (lassoDim m n) m
  | 0 => ω₀
  | k + 1 => lassoSplitStep A b σ β₁ τ₁ β₂ τ₂ (lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀ k)

@[simp, grind =]
theorem lassoSplitIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ β₁ τ₁ β₂ τ₂ : ℝ)
    (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) :
    lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀ 0 = ω₀ := rfl

@[simp, grind =]
theorem lassoSplitIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ β₁ τ₁ β₂ τ₂ : ℝ)
    (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) (k : ℕ) :
    lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀ (k + 1) =
      lassoSplitStep A b σ β₁ τ₁ β₂ τ₂ (lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀ k) := rfl

/-- `lassoSplitStep` satisfies `IsEqSplitPDPALMStep` whenever `0 ≤ σ`, `0 < β₁`, `β₁ < τ₁`,
`0 < β₂`, and `β₂ * ‖Aᵀ * A‖ < τ₂`. -/
theorem isEqSplitPDPALMStep_lassoSplitStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ τ₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂) (ω : MultiPrimalDual 2 (lassoDim m n) m) :
    IsEqSplitPDPALMStep (lassoBlockObj b σ) (fun _ ↦ Set.univ) (lassoBlockMat A) 0
      (lassoProxMat A β₁ τ₁ β₂ τ₂) (lassoBeta β₁ β₂) ω
      (lassoSplitStep A b σ β₁ τ₁ β₂ τ₂ ω) := by
  refine ⟨rfl, fun i ↦ ⟨trivial, ?_⟩⟩
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · exact (isMinOn_splitPrimalObj_lasso_zero_iff A b σ β₂ τ₂ hβ₁ hτ₁ _ _ _ _).mpr rfl
  · exact (isMinOn_splitPrimalObj_lasso_one_iff A b β₁ τ₁ hσ hβ₂ hτ₂ _ _ _ _).mpr rfl

/-- Every `lassoSplitIter` sequence is a valid `IsEqSplitPDPALMTraj` trajectory when `0 ≤ σ`,
`0 < β₁`, `β₁ < τ₁`, `0 < β₂`, and `β₂ * ‖Aᵀ * A‖ < τ₂`. -/
theorem isEqSplitPDPALMTraj_lassoSplitIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ τ₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂) (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) :
    IsEqSplitPDPALMTraj (lassoBlockObj b σ) (fun _ ↦ Set.univ) (lassoBlockMat A) 0
      (lassoProxMat A β₁ τ₁ β₂ τ₂) (lassoBeta β₁ β₂)
      (lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀) :=
  fun _ ↦ isEqSplitPDPALMStep_lassoSplitStep A b hσ hβ₁ hτ₁ hβ₂ hτ₂ _

/-- Exact step-by-step agreement between the explicit closed-form iterate sequence
`lassoSplitIter` and the abstract subproblem-minimizer sequence `splitEqIter`. -/
theorem lassoSplitIter_eq_splitEqIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ τ₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂)
    (hXne : ∀ i : Fin 2, (Set.univ : Set (EuclideanSpace ℝ (Fin (lassoDim m n i)))).Nonempty)
    (hXcl : ∀ i : Fin 2, IsClosed (Set.univ : Set (EuclideanSpace ℝ (Fin (lassoDim m n i)))))
    (hθ : ∀ i : Fin 2, ConvexOn ℝ Set.univ (lassoBlockObj (n := n) b σ i))
    (hθ_lsc : ∀ i : Fin 2, LowerSemicontinuousOn (lassoBlockObj (n := n) b σ i) Set.univ)
    (hβ : ∀ i : Fin 2, 0 < lassoBeta β₁ β₂ i)
    (hQ : ∀ i : Fin 2, (lassoProxMat A β₁ τ₁ β₂ τ₂ i).PosDef)
    (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) (k : ℕ) :
    lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀ k =
      splitEqIter (fun _ ↦ Set.univ) hXne hXcl (lassoBlockObj b σ) hθ hθ_lsc
        (lassoBlockMat A) 0 (lassoProxMat A β₁ τ₁ β₂ τ₂) (lassoBeta β₁ β₂) hβ hQ ω₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lassoSplitIter_succ, ih]
    set ω := splitEqIter (fun _ ↦ Set.univ) hXne hXcl (lassoBlockObj b σ) hθ hθ_lsc
      (lassoBlockMat A) 0 (lassoProxMat A β₁ τ₁ β₂ τ₂) (lassoBeta β₁ β₂) hβ hQ ω₀ k
    have hstep1 := isEqSplitPDPALMStep_lassoSplitStep A b hσ hβ₁ hτ₁ hβ₂ hτ₂ ω
    have hstep2 := isEqSplitPDPALMTraj_splitEqIter (fun _ ↦ Set.univ) hXne hXcl
      (lassoBlockObj b σ) hθ hθ_lsc (lassoBlockMat A) 0 (lassoProxMat A β₁ τ₁ β₂ τ₂)
      (lassoBeta β₁ β₂) hβ hQ ω₀ k
    rw [splitEqIter_succ] at hstep2 ⊢
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ (hstep1.1.trans hstep2.1.symm)
    apply WithLp.ofLp_injective 2
    funext i
    have h1i := hstep1.2 i
    have h2i := hstep2.2 i
    rw [hstep1.1] at h1i
    rw [hstep2.1] at h2i
    exact (existsUnique_splitPrimalBlock (hXne i) (hXcl i) (hθ i) (hθ_lsc i)
      (lassoBlockMat A i) 0 (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd
      (splitEqDualUpdate (lassoBlockMat A) 0 (lassoBeta β₁ β₂) ω.snd ω.fst)).unique h1i h2i

/-- Unconditional global iterate convergence of `lassoSplitIter` for all dimensions `m, n : ℕ`,
design matrices `A`, response vectors `b`, parameters `0 < σ`, `0 < β₁`, `0 < β₂`, `β₁ < τ₁`,
`β₂ * ‖Aᵀ * A‖ < τ₂`, and initial points `ω₀`. -/
theorem lassoSplitIter_tendsto_solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ τ₂ : ℝ}
    (hσ : 0 < σ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hτ₁ : β₁ < τ₁) (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂)
    (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) :
    ∃ ωBar ∈ multiViSolutionSet (lassoBlockObj b σ) (fun _ ↦ Set.univ) (eqDualCone m)
        (lassoBlockMat A) 0,
      IsMinOn (lassoObj A b σ) Set.univ (ωBar.fst.ofLp 1) ∧
      ωBar.fst.ofLp 0 = Matrix.toEuclideanLin A (ωBar.fst.ofLp 1) ∧
      Tendsto (lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀) atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := splitEq_tendsto_multiViSolutionSet
    (fun _ ↦ isClosed_univ) (convexOn_lassoBlockObj b hσ.le)
    (fun i ↦ (continuous_lassoBlockObj b σ i).continuousOn.lowerSemicontinuousOn)
    (lassoBeta_pos hβ₁ hβ₂) (posDef_lassoProxMat A hβ₁ hτ₁ hβ₂ hτ₂)
    (lasso_multiViSolutionSet_nonempty A b hσ)
    (isEqSplitPDPALMTraj_lassoSplitIter A b hσ.le hβ₁ hτ₁ hβ₂ hτ₂ ω₀)
  obtain ⟨hx_eq, hy_min⟩ := isMinOn_lassoObj_of_mem_multiViSolutionSet hωBar
  exact ⟨ωBar, hωBar, hy_min, hx_eq, hlim⟩

/-- Unconditional worst-case $O(1/t)$ ergodic variational convergence rate for `lassoSplitIter`. -/
theorem lassoSplitIter_ergodic_rate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ τ₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hτ₁ : β₁ < τ₁) (hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂)
    (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) (t : ℕ) :
    ADMM.ergodicAvg (lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀) (t + 1) ∈
        multiOmegaSet (fun _ ↦ Set.univ) (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet (fun _ ↦ Set.univ) (eqDualCone m),
        multiObj (lassoBlockObj b σ)
            (ADMM.ergodicAvg (lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀) (t + 1)).fst -
          multiObj (lassoBlockObj b σ) ωRef.fst +
          ⟪ADMM.ergodicAvg (lassoSplitIter A b σ β₁ τ₁ β₂ τ₂ ω₀) (t + 1) - ωRef,
            multiSaddleOperator (lassoBlockMat A) 0 ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm
              (splitMetricMatrix (lassoBlockMat A) (lassoProxMat A β₁ τ₁ β₂ τ₂) (lassoBeta β₁ β₂))
              (multiPrimalDualEquiv 2 (lassoDim m n) m (ωRef - ω₀)).ofLp :=
  splitEq_ergodic_rate (convexOn_lassoBlockObj b hσ) (lassoBeta_pos hβ₁ hβ₂)
    (fun i ↦ (posDef_lassoProxMat A hβ₁ hτ₁ hβ₂ hτ₂ i).posSemidef)
    (isEqSplitPDPALMTraj_lassoSplitIter A b hσ hβ₁ hτ₁ hβ₂ hτ₂ ω₀) t

end SplittingLasso

/-! ### 4. Partial-Proximal PDP-ALM on Full-Column-Rank LASSO -/

section PartialProximalLasso

/-- Partial proximal matrix family for two-block LASSO (`p = 2, p₁ = 1`): block `0` carries
`pdpProxMatrixOne 1 β₁ τ₁ = (τ₁ - β₁) • 1` while block `1` is unproximalized (`0`). -/
def lassoPartialProxMat (m n : ℕ) (β₁ τ₁ : ℝ) :
    ∀ i : Fin 2, Matrix (Fin (lassoDim m n i)) (Fin (lassoDim m n i)) ℝ :=
  fun i ↦ match i with
    | ⟨0, _⟩ => pdpProxMatrixOne (1 : Matrix (Fin m) (Fin m) ℝ) β₁ τ₁
    | ⟨1, _⟩ => 0

/-- Definitional unfolding of `lassoPartialProxMat`. -/
theorem lassoPartialProxMat_def (m n : ℕ) (β₁ τ₁ : ℝ) :
    lassoPartialProxMat m n β₁ τ₁ = fun i ↦ match i with
      | ⟨0, _⟩ => pdpProxMatrixOne (1 : Matrix (Fin m) (Fin m) ℝ) β₁ τ₁
      | ⟨1, _⟩ => 0 := rfl

@[simp, grind =]
theorem lassoPartialProxMat_zero (m n : ℕ) (β₁ τ₁ : ℝ) :
    lassoPartialProxMat m n β₁ τ₁ 0 = pdpProxMatrixOne (1 : Matrix (Fin m) (Fin m) ℝ) β₁ τ₁ := rfl

@[simp, grind =]
theorem lassoPartialProxMat_one (m n : ℕ) (β₁ τ₁ : ℝ) :
    lassoPartialProxMat m n β₁ τ₁ 1 = 0 := rfl

/-- Positive definiteness of `lassoPartialProxMat m n β₁ τ₁` on proximalized blocks `i.val < 1`
whenever `0 < β₁` and `β₁ < τ₁`. -/
theorem posDef_lassoPartialProxMat_lt_one (m n : ℕ) {β₁ τ₁ : ℝ}
    (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) :
    ∀ i : Fin 2, i.val < 1 → (lassoPartialProxMat m n β₁ τ₁ i).PosDef := by
  intro i hi; rcases fin_two_eq_zero_or_one i with rfl | rfl
  · exact posDef_pdpProxMatrixOne_identity hβ₁ hτ₁
  · exact absurd hi (by decide)

/-- Equivalence `Function.Injective (lassoBlockMat A 1).mulVec ↔ Function.Injective A.mulVec`. -/
theorem injective_lassoBlockMat_one_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Injective (lassoBlockMat A 1).mulVec ↔ Function.Injective A.mulVec := by
  change Function.Injective (-A).mulVec ↔ Function.Injective A.mulVec
  refine ⟨fun hinj u v huv ↦ hinj ?_, fun hinj u v huv ↦ hinj ?_⟩
  · rw [Matrix.neg_mulVec, Matrix.neg_mulVec, huv]
  · rw [Matrix.neg_mulVec, Matrix.neg_mulVec] at huv; exact neg_injective huv

/-- Unproximalized block injectivity on `1 ≤ i.val` under `Function.Injective A.mulVec`. -/
theorem injective_lassoBlockMat_ge_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) :
    ∀ i : Fin 2, 1 ≤ i.val → Function.Injective (lassoBlockMat A i).mulVec := by
  intro i hi; rcases fin_two_eq_zero_or_one i with rfl | rfl
  · exact absurd hi (by decide)
  · exact (injective_lassoBlockMat_one_iff A).mpr hA

/-- Concrete partial-proximal PDP-ALM iterate sequence on full-column-rank two-block LASSO
(`p = 2, p₁ = 1`), proximalizing only the `x`-block with `Q 0 = (τ₁ - β₁) • 1`. -/
noncomputable def lassoPartialIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hA : Function.Injective A.mulVec)
    (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) : ℕ → MultiPrimalDual 2 (lassoDim m n) m :=
  partialEqIter 1 (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty) (fun _ ↦ isClosed_univ)
    (lassoBlockObj b σ) (convexOn_lassoBlockObj b hσ)
    (fun i ↦ (continuous_lassoBlockObj b σ i).continuousOn.lowerSemicontinuousOn)
    (lassoBlockMat A) 0 (lassoPartialProxMat m n β₁ τ₁) (lassoBeta β₁ β₂)
    (lassoBeta_pos hβ₁ hβ₂) (posDef_lassoPartialProxMat_lt_one m n hβ₁ hτ₁)
    (injective_lassoBlockMat_ge_one hA) ω₀

@[simp, grind =]
theorem lassoPartialIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hA : Function.Injective A.mulVec) (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) :
    lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀ 0 = ω₀ := rfl

/-- `lassoPartialIter` forms a valid `IsEqPartialPDPALMTraj` trajectory with `p₁ = 1`. -/
theorem isEqPartialPDPALMTraj_lassoPartialIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hA : Function.Injective A.mulVec) (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) :
    IsEqPartialPDPALMTraj 1 (lassoBlockObj b σ) (fun _ ↦ Set.univ) (lassoBlockMat A) 0
      (lassoPartialProxMat m n β₁ τ₁) (lassoBeta β₁ β₂)
      (lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀) :=
  isEqPartialPDPALMTraj_partialEqIter 1 (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty)
    (fun _ ↦ isClosed_univ) (lassoBlockObj b σ) (convexOn_lassoBlockObj b hσ)
    (fun i ↦ (continuous_lassoBlockObj b σ i).continuousOn.lowerSemicontinuousOn)
    (lassoBlockMat A) 0 (lassoPartialProxMat m n β₁ τ₁) (lassoBeta β₁ β₂)
    (lassoBeta_pos hβ₁ hβ₂) (posDef_lassoPartialProxMat_lt_one m n hβ₁ hτ₁)
    (injective_lassoBlockMat_ge_one hA) ω₀

/-- Closed-form `x`-block formula for `lassoPartialIter`: on the proximalized block `0`, every
step of `lassoPartialIter` coincides with `lassoXUpdate`. -/
theorem ofLp_lassoPartialIter_succ_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hA : Function.Injective A.mulVec) (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) (k : ℕ) :
    let ω := lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀
    (ω (k + 1)).fst.ofLp 0 = lassoXUpdate b τ₁ ((ω k).fst.ofLp 0) (ω k).snd (ω (k + 1)).snd := by
  intro ω
  have hstep := (isEqPartialPDPALMTraj_lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀ k).2 0
  have hobjeq : partialPrimalObj 1 (lassoBlockObj b σ) (lassoBlockMat A) 0
      (lassoPartialProxMat m n β₁ τ₁) (lassoBeta β₁ β₂) 0
      ((ω k).fst.ofLp 0) (ω k).snd (ω (k + 1)).snd =
      splitPrimalObj (lassoBlockObj (n := n) b σ 0) (lassoBlockMat A 0) 0
        (lassoProxMat A β₁ τ₁ β₂ 0 0) β₁ ((ω k).fst.ofLp 0) (ω k).snd (ω (k + 1)).snd := by
    ext x
    rw [partialPrimalObj_lt (lassoBlockObj b σ) (lassoBlockMat A) 0
      (lassoPartialProxMat m n β₁ τ₁) (lassoBeta β₁ β₂) (show (0 : Fin 2).val < 1 by decide)]
    rfl
  exact (isMinOn_splitPrimalObj_lasso_zero_iff A b σ β₂ 0 hβ₁ hτ₁ _ _ _ _).mp (hobjeq ▸ hstep.2)

/-- Unconditional global iterate convergence of `lassoPartialIter` on full-column-rank LASSO
(`Function.Injective A.mulVec`) for `0 < σ`, `0 < β₁`, `β₁ < τ₁`, and `0 < β₂`. -/
theorem lassoPartialIter_tendsto_solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ : ℝ}
    (hσ : 0 < σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hA : Function.Injective A.mulVec) (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) :
    ∃ ωBar ∈ multiViSolutionSet (lassoBlockObj b σ) (fun _ ↦ Set.univ) (eqDualCone m)
        (lassoBlockMat A) 0,
      IsMinOn (lassoObj A b σ) Set.univ (ωBar.fst.ofLp 1) ∧
      ωBar.fst.ofLp 0 = Matrix.toEuclideanLin A (ωBar.fst.ofLp 1) ∧
      Tendsto (lassoPartialIter A b hσ.le hβ₁ hτ₁ hβ₂ hA ω₀) atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, _, hlim⟩ := partialEqIter_tendsto_multiViSolutionSet 1
    le_rfl (by decide) (fun _ ↦ Set.univ) (fun _ ↦ Set.univ_nonempty) (fun _ ↦ isClosed_univ)
    (lassoBlockObj b σ) (convexOn_lassoBlockObj b hσ.le)
    (fun i ↦ (continuous_lassoBlockObj b σ i).continuousOn.lowerSemicontinuousOn)
    (lassoBlockMat A) 0 (lassoPartialProxMat m n β₁ τ₁) (lassoBeta β₁ β₂)
    (lassoBeta_pos hβ₁ hβ₂) (posDef_lassoPartialProxMat_lt_one m n hβ₁ hτ₁)
    (injective_lassoBlockMat_ge_one hA) (lasso_multiViSolutionSet_nonempty A b hσ) ω₀
  obtain ⟨hx_eq, hy_min⟩ := isMinOn_lassoObj_of_mem_multiViSolutionSet hωBar
  exact ⟨ωBar, hωBar, hy_min, hx_eq, hlim⟩

/-- Unconditional worst-case $O(1/t)$ ergodic variational convergence rate for
`lassoPartialIter`. -/
theorem lassoPartialIter_ergodic_rate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ β₁ τ₁ β₂ : ℝ}
    (hσ : 0 ≤ σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
    (hA : Function.Injective A.mulVec) (ω₀ : MultiPrimalDual 2 (lassoDim m n) m) (t : ℕ) :
    ADMM.ergodicAvg (lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀) (t + 1) ∈
        multiOmegaSet (fun _ ↦ Set.univ) (eqDualCone m) ∧
      ∀ ωRef ∈ multiOmegaSet (fun _ ↦ Set.univ) (eqDualCone m),
        multiObj (lassoBlockObj b σ)
            (ADMM.ergodicAvg (lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀) (t + 1)).fst -
          multiObj (lassoBlockObj b σ) ωRef.fst +
          ⟪ADMM.ergodicAvg (lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀) (t + 1) - ωRef,
            multiSaddleOperator (lassoBlockMat A) 0 ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm
              (partialMetricMatrix 1 (lassoBlockMat A) (lassoPartialProxMat m n β₁ τ₁)
                (lassoBeta β₁ β₂))
              (multiPrimalDualEquiv 2 (lassoDim m n) m (ωRef - ω₀)).ofLp :=
  partialEq_ergodic_rate (convexOn_lassoBlockObj b hσ) (lassoBeta_pos hβ₁ hβ₂)
    (fun i hi ↦ (posDef_lassoPartialProxMat_lt_one m n hβ₁ hτ₁ i hi).posSemidef)
    (isEqPartialPDPALMTraj_lassoPartialIter A b hσ hβ₁ hτ₁ hβ₂ hA ω₀) t

end PartialProximalLasso

/-! ### 5. Source Discrepancy Counterexamples and Non-Degenerate Multi-Block Benchmarks -/

section CounterexamplesAndBenchmarks

private def lassoBenchMatUnder : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0

private def lassoBenchRhsUnder : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
private def lassoBenchXStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private def lassoBenchYStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private def lassoBenchLamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))

private lemma lassoBenchMatUnder_apply_toEuclideanLin (y : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanLin lassoBenchMatUnder y).ofLp 0 = y.ofLp 0 := by
  change (lassoBenchMatUnder.mulVec y.ofLp) 0 = y.ofLp 0
  simp [lassoBenchMatUnder, Matrix.mulVec, dotProduct]

private lemma lassoBenchMatUnder_toEuclideanLin_yStar :
    Matrix.toEuclideanLin lassoBenchMatUnder lassoBenchYStar = lassoBenchXStar := by
  apply WithLp.ofLp_injective 2; ext i; rw [Subsingleton.elim i 0]
  exact lassoBenchMatUnder_apply_toEuclideanLin lassoBenchYStar

private lemma lassoBenchMatUnder_transpose_apply (lam : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin lassoBenchMatUnderᵀ lam = WithLp.toLp 2 ![lam.ofLp 0, 0] := by
  apply WithLp.ofLp_injective 2; ext j
  fin_cases j <;> simp [lassoBenchMatUnder, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma opNorm_lassoBenchMatUnder_gram :
    ‖lassoBenchMatUnderᵀ * lassoBenchMatUnder‖ = 1 := by
  have hdiag : lassoBenchMatUnderᵀ * lassoBenchMatUnder =
      Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lassoBenchMatUnder, Matrix.mul_apply]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      fin_cases j <;> norm_num) ?_
  simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0

private lemma isMinOn_lassoBenchYStar :
    IsMinOn (lassoObj lassoBenchMatUnder lassoBenchRhsUnder 1) Set.univ lassoBenchYStar := by
  intro y _
  have hnorm_y : ‖Matrix.toEuclideanLin lassoBenchMatUnder y - lassoBenchRhsUnder‖ ^ 2 =
      (y.ofLp 0 - 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [lassoBenchMatUnder_apply_toEuclideanLin]; rfl
  have hl1_y : EuclideanSpace.l1Norm y = |y.ofLp 0| + |y.ofLp 1| := by
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]
  have hval_star : lassoObj lassoBenchMatUnder lassoBenchRhsUnder 1 lassoBenchYStar = 3 / 2 := by
    rw [lassoObj_def, lassoBenchMatUnder_toEuclideanLin_yStar]
    have hns : ‖lassoBenchXStar - lassoBenchRhsUnder‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [lassoBenchXStar, lassoBenchRhsUnder]; norm_num
    have hl1s : EuclideanSpace.l1Norm lassoBenchYStar = 1 := by
      rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]; simp [lassoBenchYStar]
    rw [hns, hl1s]; norm_num
  change lassoObj lassoBenchMatUnder lassoBenchRhsUnder 1 lassoBenchYStar ≤
    lassoObj lassoBenchMatUnder lassoBenchRhsUnder 1 y
  rw [hval_star, lassoObj_def, hnorm_y, hl1_y, one_mul]
  nlinarith [sq_nonneg (y.ofLp 0 - 1), le_abs_self (y.ofLp 0), abs_nonneg (y.ofLp 1)]

private lemma mem_multiViSolutionSet_lassoBench :
    mkLassoPrimalDual lassoBenchXStar lassoBenchYStar lassoBenchLamStar ∈
      multiViSolutionSet (lassoBlockObj lassoBenchRhsUnder 1) (fun _ ↦ Set.univ) (eqDualCone 1)
        (lassoBlockMat lassoBenchMatUnder) 0 := by
  have hmem := mkLassoPrimalDual_mem_multiViSolutionSet_of_isMinOn
    lassoBenchMatUnder lassoBenchRhsUnder zero_le_one isMinOn_lassoBenchYStar
  dsimp only at hmem
  have hlam : lassoBenchXStar - lassoBenchRhsUnder = lassoBenchLamStar := by
    apply WithLp.ofLp_injective 2; ext i; rw [Subsingleton.elim i 0]
    simp [lassoBenchXStar, lassoBenchRhsUnder, lassoBenchLamStar]; norm_num
  rwa [lassoBenchMatUnder_toEuclideanLin_yStar, hlam] at hmem

private lemma lassoBench_dualUpdate_eq_self (β₁ β₂ : ℝ) :
    splitEqDualUpdate (lassoBlockMat lassoBenchMatUnder) 0 (lassoBeta β₁ β₂) lassoBenchLamStar
        (mkLassoPrimal lassoBenchXStar lassoBenchYStar) = lassoBenchLamStar := by
  rw [splitEqDualUpdate_lasso, lassoFst_mkLassoPrimal, lassoSnd_mkLassoPrimal,
    lassoBenchMatUnder_toEuclideanLin_yStar, sub_self, smul_zero, sub_zero]

/-- Counterexample on a concrete underdetermined `m = 1, n = 2` (`m < n`) LASSO instance
(`σ = 1 > 0`, `A = [[1, 0]]`, `b = [2]`, `β₁ = 1, τ₁ = 2 > β₁`, `β₂ = 1, τ₂ = 2 > β₂ * ‖Aᵀ * A‖`):
at the true KKT saddle point `(xk = [1], yk = [1, 0], lamk = [-1])` (where `lamNext = lamk`),
the unscaled `x`-update `τ₁⁻¹ • (τ₁ • xk + (2 • lamNext - lamk))` evaluates to `[1 / 2] ≠ xk`
and fails to minimize the `x`-subproblem, whereas `lassoXUpdate` uniquely minimizes it at `xk`. -/
theorem erratum_lasso_xUpdate_printed_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let σ : ℝ := 1
    let β₁ : ℝ := 1
    let τ₁ : ℝ := 2
    let β₂ : ℝ := 1
    let τ₂ : ℝ := 2
    let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let yk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let lamNext : EuclideanSpace ℝ (Fin 1) :=
      splitEqDualUpdate (lassoBlockMat A) 0 (lassoBeta β₁ β₂) lamk (mkLassoPrimal xk yk)
    let xPrinted : EuclideanSpace ℝ (Fin 1) := τ₁⁻¹ • (τ₁ • xk + ((2 : ℝ) • lamNext - lamk))
    0 < σ ∧ 0 < β₁ ∧ β₁ < τ₁ ∧
      β₁ * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1‖ < τ₁ ∧
      IsMinOn (lassoObj A b σ) Set.univ yk ∧
      mkLassoPrimalDual xk yk lamk ∈
        multiViSolutionSet (lassoBlockObj b σ) (fun _ ↦ Set.univ) (eqDualCone 1)
          (lassoBlockMat A) 0 ∧
      lamNext = lamk ∧
      lassoXUpdate b τ₁ xk lamk lamNext = xk ∧
      IsMinOn (fun x ↦ (1 / 2) * ‖x - b‖ ^ 2 +
        (τ₁ / 2) * ‖x - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2)
        Set.univ (lassoXUpdate b τ₁ xk lamk lamNext) ∧
      IsMinOn (splitPrimalObj (lassoBlockObj (n := 2) b σ 0) (lassoBlockMat A 0) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 0) β₁ xk lamk lamNext)
        Set.univ (lassoXUpdate b τ₁ xk lamk lamNext) ∧
      xPrinted ≠ xk ∧
      ¬ IsMinOn (fun x ↦ (1 / 2) * ‖x - b‖ ^ 2 +
        (τ₁ / 2) * ‖x - xk - τ₁⁻¹ • ((2 : ℝ) • lamNext - lamk)‖ ^ 2) Set.univ xPrinted ∧
      ¬ IsMinOn (splitPrimalObj (lassoBlockObj (n := 2) b σ 0) (lassoBlockMat A 0) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 0) β₁ xk lamk lamNext) Set.univ xPrinted := by
  intro A b σ β₁ τ₁ β₂ τ₂ xk yk lamk lamNext xPrinted
  have hβ₁ : 0 < β₁ := by norm_num [β₁]
  have hτ₁ : β₁ < τ₁ := by norm_num [β₁, τ₁]
  have hτ₁_pos : 0 < τ₁ := by norm_num [τ₁]
  have hnorm1 : β₁ * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1‖ < τ₁ := by
    linarith [norm_transpose_mul_self_one_le 1]
  have hlamNext : lamNext = lamk := lassoBench_dualUpdate_eq_self β₁ β₂
  have hxUpd : lassoXUpdate b τ₁ xk lamk lamNext = xk := by
    rw [hlamNext, lassoXUpdate_def]
    apply WithLp.ofLp_injective 2; ext i; rw [Subsingleton.elim i 0]
    simp [b, τ₁, xk, lamk]; norm_num
  have hxPrint_ne : xPrinted ≠ xk := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    dsimp only [xPrinted] at h0; rw [hlamNext] at h0; simp [τ₁, xk, lamk] at h0; norm_num at h0
  refine ⟨by norm_num [σ], hβ₁, hτ₁, hnorm1, isMinOn_lassoBenchYStar,
    mem_multiViSolutionSet_lassoBench, hlamNext, hxUpd,
    (isMinOn_lassoXProxObj_iff_eq b hτ₁_pos xk lamk lamNext _).mpr rfl,
    (isMinOn_splitPrimalObj_lasso_zero_iff A b σ β₂ τ₂ hβ₁ hτ₁ xk lamk lamNext _).mpr rfl,
    hxPrint_ne, ?_, ?_⟩
  · rw [isMinOn_lassoXProxObj_iff_eq b hτ₁_pos xk lamk lamNext xPrinted, hxUpd]; exact hxPrint_ne
  · rw [isMinOn_splitPrimalObj_lasso_zero_iff A b σ β₂ τ₂ hβ₁ hτ₁ xk lamk lamNext xPrinted, hxUpd]
    exact hxPrint_ne

/-- Counterexample on the same underdetermined `m = 1, n = 2` (`m < n`) LASSO instance
(`σ = 1 > 0`, `A = [[1, 0]]`, `b = [2]`, `β₂ = 1, τ₂ = 2 > β₂ * ‖Aᵀ * A‖`): at the true KKT
saddle point `(xk = [1], yk = [1, 0], lamk = [-1])` (where `lamNext = lamk`), the `+` soft-threshold
formula `S_{σ / τ₂}(yk + τ₂⁻¹ • Aᵀ (2 • lamNext - lamk))` evaluates to `0 ≠ yk`, minimizes the
`+`-shifted proximal expression, and fails to minimize block `1`'s `splitPrimalObj`, whereas
`lassoYUpdate` (`= yk`) uniquely minimizes block `1`'s `splitPrimalObj`. -/
theorem erratum_lasso_yUpdate_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 0
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let σ : ℝ := 1
    let β₁ : ℝ := 1
    let τ₁ : ℝ := 2
    let β₂ : ℝ := 1
    let τ₂ : ℝ := 2
    let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let yk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lamk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let lamNext : EuclideanSpace ℝ (Fin 1) :=
      splitEqDualUpdate (lassoBlockMat A) 0 (lassoBeta β₁ β₂) lamk (mkLassoPrimal xk yk)
    let yPrinted : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.softThreshold (σ / τ₂)
        (yk + τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk))
    0 < σ ∧ 0 < β₂ ∧ β₂ * ‖Aᵀ * A‖ < τ₂ ∧
      IsMinOn (lassoObj A b σ) Set.univ yk ∧
      mkLassoPrimalDual xk yk lamk ∈
        multiViSolutionSet (lassoBlockObj b σ) (fun _ ↦ Set.univ) (eqDualCone 1)
          (lassoBlockMat A) 0 ∧
      lamNext = lamk ∧
      lassoYUpdate A σ τ₂ yk lamk lamNext = yk ∧
      IsMinOn (splitPrimalObj (lassoBlockObj b σ 1) (lassoBlockMat A 1) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 1) β₂ yk lamk lamNext)
        Set.univ (lassoYUpdate A σ τ₂ yk lamk lamNext) ∧
      yPrinted = 0 ∧ yPrinted ≠ yk ∧
      IsMinOn (fun y ↦ σ * EuclideanSpace.l1Norm y +
        (τ₂ / 2) * ‖y - yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)‖ ^ 2)
        Set.univ yPrinted ∧
      ¬ IsMinOn (splitPrimalObj (lassoBlockObj b σ 1) (lassoBlockMat A 1) 0
        (lassoProxMat A β₁ τ₁ β₂ τ₂ 1) β₂ yk lamk lamNext) Set.univ yPrinted := by
  intro A b σ β₁ τ₁ β₂ τ₂ xk yk lamk lamNext yPrinted
  have hσ : 0 < σ := by norm_num [σ]
  have hβ₂ : 0 < β₂ := by norm_num [β₂]
  have hτ₂ : β₂ * ‖Aᵀ * A‖ < τ₂ := by
    have hnorm : ‖Aᵀ * A‖ = 1 := opNorm_lassoBenchMatUnder_gram
    rw [hnorm]; norm_num [β₂, τ₂]
  have hτ₂_pos : 0 < τ₂ := by norm_num [τ₂]
  have hlamNext : lamNext = lamk := lassoBench_dualUpdate_eq_self β₁ β₂
  have hdual_comb : (2 : ℝ) • lamNext - lamk = lamk := by
    rw [hlamNext, two_smul, add_sub_cancel_right]
  have hAt_lamk : Matrix.toEuclideanLin Aᵀ lamk = WithLp.toLp 2 ![-1, 0] :=
    lassoBenchMatUnder_transpose_apply lamk
  have hyUpd : lassoYUpdate A σ τ₂ yk lamk lamNext = yk := by
    rw [lassoYUpdate_def, hdual_comb, hAt_lamk]; ext j; fin_cases j
    · simp only [EuclideanSpace.softThreshold_apply, σ, τ₂, yk]
      change Real.softThreshold (1 / 2) (1 - 2⁻¹ * (-1)) = 1
      rw [show (1 : ℝ) - 2⁻¹ * (-1) = 3 / 2 by norm_num,
        Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    · simp only [EuclideanSpace.softThreshold_apply, σ, τ₂, yk]
      change Real.softThreshold (1 / 2) (0 - 2⁻¹ * 0) = 0
      rw [show (0 : ℝ) - 2⁻¹ * 0 = 0 by norm_num]
      exact Real.softThreshold_zero_right_of_nonneg (by norm_num)
  have hyPrint_zero : yPrinted = 0 := by
    dsimp only [yPrinted]; rw [hdual_comb, hAt_lamk]
    refine (EuclideanSpace.softThreshold_eq_zero_iff (by norm_num [σ, τ₂]) _).mpr fun j ↦ ?_
    fin_cases j
    · change |(1 : ℝ) + 2⁻¹ * (-1)| ≤ 1 / 2; norm_num
    · change |(0 : ℝ) + 2⁻¹ * 0| ≤ 1 / 2; norm_num
  have hyPrint_ne : yPrinted ≠ yk := by
    rw [hyPrint_zero]; intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; simp [yk] at hc
  have hmin_plus : IsMinOn (fun y ↦ σ * EuclideanSpace.l1Norm y +
      (τ₂ / 2) * ‖y - yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)‖ ^ 2)
      Set.univ yPrinted := by
    have heq_fn : (fun y ↦ σ * EuclideanSpace.l1Norm y +
        (τ₂ / 2) * ‖y - yk - τ₂⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)‖ ^ 2) =
        (fun y ↦ σ * EuclideanSpace.l1Norm y +
          (τ₂ / 2) * ‖y - (yk - τ₂⁻¹ • Matrix.toEuclideanLin (-A)ᵀ
            ((2 : ℝ) • lamNext - lamk))‖ ^ 2) := by
      ext y; rw [transpose_neg, toEuclideanLin_neg_apply, smul_neg, sub_sub]; congr 2; abel_nf
    rw [heq_fn, isMinOn_lassoYProxObj_iff_eq (-A) hσ.le hτ₂_pos yk lamk lamNext yPrinted]
    dsimp only [yPrinted, lassoYUpdate]
    rw [transpose_neg, toEuclideanLin_neg_apply, smul_neg, sub_neg_eq_add]
  refine ⟨hσ, hβ₂, hτ₂, isMinOn_lassoBenchYStar, mem_multiViSolutionSet_lassoBench,
    hlamNext, hyUpd,
    (isMinOn_splitPrimalObj_lasso_one_iff A b β₁ τ₁ hσ.le hβ₂ hτ₂ yk lamk lamNext _).mpr rfl,
    hyPrint_zero, hyPrint_ne, hmin_plus, ?_⟩
  rw [isMinOn_splitPrimalObj_lasso_one_iff A b β₁ τ₁ hσ.le hβ₂ hτ₂ yk lamk lamNext yPrinted, hyUpd]
  exact hyPrint_ne

private def lassoBenchMatOver : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then (1 : ℝ) else 0

private lemma injective_lassoBenchMatOver : Function.Injective lassoBenchMatOver.mulVec := by
  intro u v huv; ext j; fin_cases j
  · have h0 := congrFun huv ⟨0, by decide⟩
    simpa [lassoBenchMatOver, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · have h1 := congrFun huv ⟨1, by decide⟩
    simpa [lassoBenchMatOver, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- Non-degenerate multi-block LASSO benchmarks simultaneously inhabiting all hypotheses of both
multi-block PDP-ALM extensions:
1. Underdetermined `m = 1 < n = 2` LASSO (`A₁ : Matrix (Fin 1) (Fin 2) ℝ` with nontrivial kernel)
   for the two-block splitting PDP-ALM (`splitMetricMatrix` positive definite, KKT solution set
   nonempty, global convergence of `lassoSplitIter` from every initial point `ω₀`).
2. Overdetermined full-column-rank `m = 3 > n = 2` LASSO (`A₂ : Matrix (Fin 3) (Fin 2) ℝ` with
   `Function.Injective A₂.mulVec` and `p₁ = 1 < p = 2`) for the partial-proximal PDP-ALM
   (`partialMetricMatrix 1` positive definite, KKT solution set nonempty, global convergence of
   `lassoPartialIter` from every initial point `ω₀`). -/
theorem exists_nondegenerate_lasso_splitting_and_partial_benchmarks :
    (∃ (A₁ : Matrix (Fin 1) (Fin 2) ℝ) (b₁ : EuclideanSpace ℝ (Fin 1))
        (σ β₁ τ₁ β₂ τ₂ : ℝ),
      ¬ Function.Injective A₁.mulVec ∧ b₁ ≠ 0 ∧
      0 < σ ∧ 0 < β₁ ∧ 0 < β₂ ∧ β₁ < τ₁ ∧ β₂ * ‖A₁ᵀ * A₁‖ < τ₂ ∧
      (∀ i : Fin 2, (lassoProxMat A₁ β₁ τ₁ β₂ τ₂ i).PosDef) ∧
      (splitMetricMatrix (lassoBlockMat A₁) (lassoProxMat A₁ β₁ τ₁ β₂ τ₂)
        (lassoBeta β₁ β₂)).PosDef ∧
      (multiViSolutionSet (lassoBlockObj b₁ σ) (fun _ ↦ Set.univ) (eqDualCone 1)
        (lassoBlockMat A₁) 0).Nonempty ∧
      ∀ ω₀ : MultiPrimalDual 2 (lassoDim 1 2) 1,
        ∃ ωBar ∈ multiViSolutionSet (lassoBlockObj b₁ σ) (fun _ ↦ Set.univ) (eqDualCone 1)
            (lassoBlockMat A₁) 0,
          IsMinOn (lassoObj A₁ b₁ σ) Set.univ (ωBar.fst.ofLp 1) ∧
          Tendsto (lassoSplitIter A₁ b₁ σ β₁ τ₁ β₂ τ₂ ω₀) atTop (𝓝 ωBar)) ∧
    (∃ (A₂ : Matrix (Fin 3) (Fin 2) ℝ) (b₂ : EuclideanSpace ℝ (Fin 3))
        (σ β₁ τ₁ β₂ : ℝ) (hσ : 0 < σ) (hβ₁ : 0 < β₁) (hτ₁ : β₁ < τ₁) (hβ₂ : 0 < β₂)
        (hA₂ : Function.Injective A₂.mulVec),
      b₂ ≠ 0 ∧
      (partialMetricMatrix 1 (lassoBlockMat A₂) (lassoPartialProxMat 3 2 β₁ τ₁)
        (lassoBeta β₁ β₂)).PosDef ∧
      (multiViSolutionSet (lassoBlockObj b₂ σ) (fun _ ↦ Set.univ) (eqDualCone 3)
        (lassoBlockMat A₂) 0).Nonempty ∧
      ∀ ω₀ : MultiPrimalDual 2 (lassoDim 3 2) 3,
        ∃ ωBar ∈ multiViSolutionSet (lassoBlockObj b₂ σ) (fun _ ↦ Set.univ) (eqDualCone 3)
            (lassoBlockMat A₂) 0,
          IsMinOn (lassoObj A₂ b₂ σ) Set.univ (ωBar.fst.ofLp 1) ∧
          Tendsto (lassoPartialIter A₂ b₂ hσ.le hβ₁ hτ₁ hβ₂ hA₂ ω₀) atTop (𝓝 ωBar)) := by
  refine ⟨?_, ?_⟩
  · have hnot_inj : ¬ Function.Injective lassoBenchMatUnder.mulVec := by
      intro hinj
      have hmul : lassoBenchMatUnder.mulVec ![0, 1] = lassoBenchMatUnder.mulVec 0 := by
        ext i; fin_cases i; simp [lassoBenchMatUnder, Matrix.mulVec, dotProduct]
      have h1 := congrFun (hinj hmul) 1; simp at h1
    have hb₁_ne : lassoBenchRhsUnder ≠ 0 := by
      intro h0; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
      simp [lassoBenchRhsUnder] at hc
    have hτ₂ : (1 : ℝ) * ‖lassoBenchMatUnderᵀ * lassoBenchMatUnder‖ < 2 := by
      rw [opNorm_lassoBenchMatUnder_gram]; norm_num
    have hQ := posDef_lassoProxMat lassoBenchMatUnder (β₁ := 1) (τ₁ := 2) (β₂ := 1) (τ₂ := 2)
      zero_lt_one (by norm_num) zero_lt_one hτ₂
    have hH : (splitMetricMatrix (lassoBlockMat lassoBenchMatUnder)
        (lassoProxMat lassoBenchMatUnder 1 2 1 2) (lassoBeta 1 1)).PosDef :=
      posDef_splitMetricMatrix (lassoBlockMat lassoBenchMatUnder)
        (lassoBeta_pos zero_lt_one zero_lt_one) hQ
    refine ⟨lassoBenchMatUnder, lassoBenchRhsUnder, 1, 1, 2, 1, 2, hnot_inj, hb₁_ne,
      zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, hτ₂, hQ, hH,
      ⟨_, mem_multiViSolutionSet_lassoBench⟩, fun ω₀ ↦ ?_⟩
    obtain ⟨ωBar, hωBar, hy_min, _, hlim⟩ := lassoSplitIter_tendsto_solution
      lassoBenchMatUnder lassoBenchRhsUnder (σ := 1) (β₁ := 1) (τ₁ := 2) (β₂ := 1) (τ₂ := 2)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num) hτ₂ ω₀
    exact ⟨ωBar, hωBar, hy_min, hlim⟩
  · let b₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -3, 1]
    have hb₂_ne : b₂ ≠ 0 := by
      intro h0; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
      simp [b₂] at hc
    have hH₂ : (partialMetricMatrix 1 (lassoBlockMat lassoBenchMatOver)
        (lassoPartialProxMat 3 2 1 2) (lassoBeta 1 1)).PosDef :=
      (posDef_partialMetricMatrix_iff (p₁ := 1) (p := 2) le_rfl (by decide)
        (lassoBlockMat lassoBenchMatOver) (lassoBeta_pos zero_lt_one zero_lt_one)
        (posDef_lassoPartialProxMat_lt_one 3 2 zero_lt_one (by norm_num))).mpr
        (injective_lassoBlockMat_ge_one injective_lassoBenchMatOver)
    refine ⟨lassoBenchMatOver, b₂, 1, 1, 2, 1, zero_lt_one, zero_lt_one, by norm_num,
      zero_lt_one, injective_lassoBenchMatOver, hb₂_ne, hH₂,
      lasso_multiViSolutionSet_nonempty lassoBenchMatOver b₂ zero_lt_one, fun ω₀ ↦ ?_⟩
    obtain ⟨ωBar, hωBar, hy_min, _, hlim⟩ := lassoPartialIter_tendsto_solution
      lassoBenchMatOver b₂ (σ := 1) (β₁ := 1) (τ₁ := 2) (β₂ := 1)
      zero_lt_one zero_lt_one (by norm_num) zero_lt_one injective_lassoBenchMatOver ω₀
    exact ⟨ωBar, hωBar, hy_min, hlim⟩

end CounterexamplesAndBenchmarks

end Papers.arxiv_2305_03922
