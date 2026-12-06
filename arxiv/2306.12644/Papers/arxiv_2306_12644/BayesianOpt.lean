module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Ding, Benjamin Hobbs, "Joint
   Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
   Bayesian Optimization Approach", arXiv:2306.12644, https://arxiv.org/abs/2306.12644. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Papers.arxiv_2306_12644.Defs

/-!
# Bayesian Optimization Surrogate Conditioning, Acquisition Calculus, and Grid Search

Formalization of the Bayesian optimization outer loop for calibrating individual microgrid
contract violation budgets in the DRJCC Stackelberg market game (`arXiv:2306.12644`, formalized
under standard Lean axioms).

## Main declarations

- **Empirical violation rate & evaluation loss**: `empiricalJointViolationRate_nonneg`,
  `empiricalJointViolationRate_le_one`, `empiricalJointViolationRate_add_sampleJCCRate`,
  `empiricalJointViolationRate_eq_sum_indicator`, `empiricalJointViolationRate_le_epsJot_iff`,
  `boEvalFun_nonneg`, `boEvalFun_eq_zero_iff`, `boEvalFun_le_eps_iff`,
  `boEvalFun_tol_benchmark_iff`.
- **Gaussian process surrogate conditioning & MLE/Bayes posterior**: `boGramMatrix`,
  `boCrossMatrix`, `IsWellPosedGaussianSurrogate`, `boPredMean`, `boPredCov`, `boPredVar`,
  `boPredStd`, `boPredCov_posSemidef`, `boPredCov_le_prior`, `boPredVar_pos_of_posDef`,
  `boPredMean_obs_eq`, `boPredVar_obs_eq_zero`, `boMvnNegLogLik`, `boHyperparamPosterior`,
  `isProbabilityMeasure_boHyperparamPosterior`, `boConstMeanMvnPDF_le_ordinaryKriging`.
- **Expected Improvement acquisition & finite-step loop**: `boExpectedImprovement`,
  `boExpectedImprovement_eq_integral`, `boExpectedImprovement_pos_of_pos`,
  `boExpectedImprovement_mono_hBest`, `boExpectedImprovement_anti_mean`,
  `boExpectedImprovement_strictMono_std`, `continuous_boExpectedImprovement`, `boExplorationBox`,
  `IsBOAcquisitionMaximizer`, `exists_isBOAcquisitionMaximizer`,
  `exists_gpSurrogate_boAcquisitionMaximizer`, `boBestLoss`, `boBestLoss_cons_le`,
  `boBestLoss_append_singleton_le`, `boRecordSample`.
- **Grid-search partition**: `boGridPoint`, `boGridPoint_zero`, `boGridPoint_last`,
  `boGridPoint_mem_epsIndRange`, `boGridPoint_strictMono`.
- **Benchmark witnesses**: `exists_nontrivial_bo_surrogate_and_grid_witness`.

## Source correspondence

Corresponds to `root.tex` Section IV (`Approximating the optimal
solutions using Bayesian optimization`, Algorithm 1 and equations labeled `gpr`,
`evaluated_function`, `empirical_violation`, `out_of_sample`, `new_sample_point`) and Section VI
(`Numerical results`: subsections B and D, tolerance `0.2 ± 0.05`, and discrete grid search).

## Formalization Notes

The empirical joint violation rate `empiricalJointViolationRate` averages over exactly `nOS`
out-of-sample tests (`Fin nOS`) and flags an event whenever at least one microgrid strictly
exceeds `M.rFupMax`, matching the prose specification rather than the `N_OS + 1` index sum
written in the equation display. Similarly, the Expected Improvement acquisition function
`boExpectedImprovement` is unconditionally nonnegative and strictly positive whenever the predictive
standard deviation is positive (`0 < std`), rather than strictly positive at already-evaluated
zero-variance points with `hBest ≤ mean`.
-/

public section

namespace Papers.arxiv_2306_12644

open Filter Finset Matrix MeasureTheory Set
open scoped BigOperators InnerProductSpace MatrixOrder Topology

/-! ### 1. Empirical joint violation rate and evaluation loss -/

section EmpiricalLoss

/-- Nonnegativity of the empirical joint contract violation rate. -/
theorem empiricalJointViolationRate_nonneg (M : MarketSpec) {nOS : ℕ}
    (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    0 ≤ empiricalJointViolationRate M osSamples Rup := by
  rw [empiricalJointViolationRate_def]
  exact ChanceConstrained.sampleJCCViolationRate_nonneg (contractViolationFun M) Rup osSamples

/-- Upper bound `empiricalJointViolationRate ≤ 1`. -/
theorem empiricalJointViolationRate_le_one (M : MarketSpec) {nOS : ℕ}
    (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalJointViolationRate M osSamples Rup ≤ 1 := by
  rw [empiricalJointViolationRate_def]
  exact ChanceConstrained.sampleJCCViolationRate_le_one (contractViolationFun M) Rup osSamples

/-- Complementarity identity: for `0 < nOS`, the empirical joint violation rate and the empirical
joint satisfaction rate sum to `1`. -/
theorem empiricalJointViolationRate_add_sampleJCCRate (M : MarketSpec) {nOS : ℕ}
    (hnOS : 0 < nOS) (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalJointViolationRate M osSamples Rup +
      ChanceConstrained.sampleJCCRate (contractViolationFun M) Rup osSamples = 1 := by
  rw [empiricalJointViolationRate_def, add_comm]
  exact ChanceConstrained.sampleJCCRate_add_sampleJCCViolationRate
    (contractViolationFun M) Rup osSamples hnOS

/-- Representation of `empiricalJointViolationRate` as `1` minus `sampleJCCRate` for `0 < nOS`. -/
theorem empiricalJointViolationRate_eq_one_sub_sampleJCCRate (M : MarketSpec) {nOS : ℕ}
    (hnOS : 0 < nOS) (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalJointViolationRate M osSamples Rup =
      1 - ChanceConstrained.sampleJCCRate (contractViolationFun M) Rup osSamples := by
  linarith [empiricalJointViolationRate_add_sampleJCCRate M hnOS osSamples Rup]

/-- Explicit indicator-sum formula for `empiricalJointViolationRate`: fraction of out-of-sample
forecast error realizations in which at least one microgrid strictly exceeds `M.rFupMax`. -/
theorem empiricalJointViolationRate_eq_sum_indicator (M : MarketSpec) {nOS : ℕ}
    (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalJointViolationRate M osSamples Rup =
      (nOS : ℝ)⁻¹ * ∑ s : Fin nOS,
        if ∃ i : Fin M.nMG, M.rFupMax < underDeliveredReserve M (Rup i) (osSamples s) then
          (1 : ℝ)
        else 0 := by
  rw [empiricalJointViolationRate_def, ChanceConstrained.sampleJCCViolationRate_def]
  refine congrArg ((nOS : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  split_ifs with hviol
  · have hnot :
        osSamples s ∉ ChanceConstrained.jointSatisfiedEvent (contractViolationFun M) Rup := by
      intro hmem
      obtain ⟨i, hi⟩ := hviol
      have hle := (ChanceConstrained.mem_jointSatisfiedEvent_iff.mp hmem) i
      rw [contractViolationFun_apply, sub_nonpos] at hle
      exact (not_lt_of_ge hle) hi
    rw [Set.indicator_of_mem hnot, Pi.one_apply]
  · have hmem :
        osSamples s ∈ ChanceConstrained.jointSatisfiedEvent (contractViolationFun M) Rup := by
      rw [ChanceConstrained.mem_jointSatisfiedEvent_iff, ChanceConstrained.jointSatisfied_iff]
      intro i
      rw [contractViolationFun_apply, sub_nonpos]
      exact not_lt.mp fun hlt ↦ hviol ⟨i, hlt⟩
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]

/-- For `0 < nOS`, an empirical joint violation rate at most `M.epsJot` is equivalent to
sample-based joint chance-constraint feasibility at budget `M.epsJot`. -/
theorem empiricalJointViolationRate_le_epsJot_iff (M : MarketSpec) {nOS : ℕ}
    (hnOS : 0 < nOS) (osSamples : Fin nOS → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
    (Rup : Fin M.nMG → Fin M.nT → ℝ) :
    empiricalJointViolationRate M osSamples Rup ≤ M.epsJot ↔
      ChanceConstrained.IsSampleJCCFeasible (contractViolationFun M) osSamples M.epsJot Rup := by
  rw [empiricalJointViolationRate_def]
  exact (ChanceConstrained.isSampleJCCFeasible_iff_violationRate_le hnOS
    (contractViolationFun M) osSamples M.epsJot Rup).symm

/-- Nonnegativity of the Bayesian optimization evaluation loss `boEvalFun`. -/
theorem boEvalFun_nonneg (epsEmp epsJot : ℝ) : 0 ≤ boEvalFun epsEmp epsJot := by
  rw [boEvalFun_apply]
  exact abs_nonneg _

/-- Exact vanishing characterization of `boEvalFun`: the loss is zero if and only if the
empirical joint violation rate equals the target budget. -/
theorem boEvalFun_eq_zero_iff (epsEmp epsJot : ℝ) :
    boEvalFun epsEmp epsJot = 0 ↔ epsEmp = epsJot := by
  rw [boEvalFun_apply, abs_eq_zero, sub_eq_zero]

/-- Symmetry of `boEvalFun`. -/
theorem boEvalFun_symm (epsEmp epsJot : ℝ) :
    boEvalFun epsEmp epsJot = boEvalFun epsJot epsEmp := by
  rw [boEvalFun_apply, boEvalFun_apply, abs_sub_comm]

/-- Closed-interval characterization of bounded evaluation loss `boEvalFun epsEmp epsJot ≤ δ`. -/
theorem boEvalFun_le_iff (epsEmp epsJot δ : ℝ) :
    boEvalFun epsEmp epsJot ≤ δ ↔ epsJot - δ ≤ epsEmp ∧ epsEmp ≤ epsJot + δ := by
  rw [boEvalFun_apply, abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Market-budget tolerance characterization: `boEvalFun epsEmp M.epsJot ≤ δ` if and only if
`epsEmp ∈ [M.epsJot - δ, M.epsJot + δ]`. -/
theorem boEvalFun_le_eps_iff (M : MarketSpec) (epsEmp δ : ℝ) :
    boEvalFun epsEmp M.epsJot ≤ δ ↔ M.epsJot - δ ≤ epsEmp ∧ epsEmp ≤ M.epsJot + δ :=
  boEvalFun_le_iff epsEmp M.epsJot δ

/-- Strict-tolerance characterization: `boEvalFun epsEmp M.epsJot < δ` if and only if
`epsEmp ∈ (M.epsJot - δ, M.epsJot + δ)`. -/
theorem boEvalFun_lt_eps_iff (M : MarketSpec) (epsEmp δ : ℝ) :
    boEvalFun epsEmp M.epsJot < δ ↔ M.epsJot - δ < epsEmp ∧ epsEmp < M.epsJot + δ := by
  rw [boEvalFun_apply epsEmp M.epsJot, abs_sub_lt_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Benchmark reliability tolerance check: when `M.epsJot = 0.2`, `boEvalFun epsEmp M.epsJot ≤ 0.05`
characterizes the target window `0.15 ≤ epsEmp ∧ epsEmp ≤ 0.25`. -/
theorem boEvalFun_tol_benchmark_iff (M : MarketSpec) (hJot : M.epsJot = 0.2) (epsEmp : ℝ) :
    boEvalFun epsEmp M.epsJot ≤ 0.05 ↔ 0.15 ≤ epsEmp ∧ epsEmp ≤ 0.25 := by
  rw [boEvalFun_le_eps_iff, hJot]
  norm_num

end EmpiricalLoss

/-! ### 2. Gaussian process surrogate conditioning and Bayesian posterior -/

section GaussianProcessSurrogate

/-- Gram matrix `(K (xs i) (xs j))_{i, j}` of covariance kernel `K` evaluated at sites `xs`. -/
@[expose] def boGramMatrix {X n : Type*} (K : X → X → ℝ) (xs : n → X) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ K (xs i) (xs j)
/-- Definitional unfolding of `boGramMatrix`. -/
theorem boGramMatrix_def {X n : Type*} (K : X → X → ℝ) (xs : n → X) :
    boGramMatrix K xs = Matrix.of fun i j ↦ K (xs i) (xs j) := rfl
/-- Entrywise evaluation of `boGramMatrix`. -/
@[simp, grind =] theorem boGramMatrix_apply {X n : Type*} (K : X → X → ℝ) (xs : n → X)
    (i j : n) : boGramMatrix K xs i j = K (xs i) (xs j) := rfl

/-- Cross-covariance matrix `(K (xt i) (xs j))_{i, j}` between target and observation sites. -/
@[expose]
def boCrossMatrix {X m n : Type*} (K : X → X → ℝ) (xt : m → X) (xs : n → X) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ K (xt i) (xs j)
/-- Definitional unfolding of `boCrossMatrix`. -/
theorem boCrossMatrix_def {X m n : Type*} (K : X → X → ℝ) (xt : m → X) (xs : n → X) :
    boCrossMatrix K xt xs = Matrix.of fun i j ↦ K (xt i) (xs j) := rfl
/-- Entrywise evaluation of `boCrossMatrix`. -/
@[simp, grind =] theorem boCrossMatrix_apply {X m n : Type*} (K : X → X → ℝ) (xt : m → X)
    (xs : n → X) (i : m) (j : n) : boCrossMatrix K xt xs i j = K (xt i) (xs j) := rfl

private lemma posSemidef_boGramMatrix {X n : Type*} [Finite n] {K : X → X → ℝ}
    (hK : ProbabilityTheory.IsCovarianceKernel K) (xs : n → X) :
    (boGramMatrix K xs).PosSemidef := by
  classical
  have hFinN : Fintype n := Fintype.ofFinite n
  have hSub : ((Matrix.of fun i j : Finset.univ ↦ K (xs i.1) (xs j.1)).submatrix
      (fun i : n ↦ ⟨i, Finset.mem_univ i⟩) (fun i : n ↦ ⟨i, Finset.mem_univ i⟩)) =
      boGramMatrix K xs := rfl
  exact hSub ▸ (hK.comp xs Finset.univ).submatrix fun i : n ↦ ⟨i, Finset.mem_univ i⟩

/-- Well-posedness predicate for a Gaussian process surrogate: `K` is a positive-semidefinite
covariance kernel and `boGramMatrix K xs` is positive definite. -/
@[expose] def IsWellPosedGaussianSurrogate {X n : Type*} (K : X → X → ℝ) (xs : n → X) : Prop :=
  ProbabilityTheory.IsCovarianceKernel K ∧ (boGramMatrix K xs).PosDef
/-- Definitional unfolding of `IsWellPosedGaussianSurrogate`. -/
theorem isWellPosedGaussianSurrogate_def {X n : Type*} (K : X → X → ℝ) (xs : n → X) :
    IsWellPosedGaussianSurrogate K xs =
      (ProbabilityTheory.IsCovarianceKernel K ∧ (boGramMatrix K xs).PosDef) := rfl
/-- Equivalence characterization of `IsWellPosedGaussianSurrogate`. -/
@[grind =] theorem isWellPosedGaussianSurrogate_iff {X n : Type*}
    {K : X → X → ℝ} {xs : n → X} :
    IsWellPosedGaussianSurrogate K xs ↔
      ProbabilityTheory.IsCovarianceKernel K ∧ (boGramMatrix K xs).PosDef := Iff.rfl

namespace IsWellPosedGaussianSurrogate
variable {X n : Type*} {K : X → X → ℝ} {xs : n → X}

/-- Extract the underlying `IsCovarianceKernel` witness. -/
theorem isCovarianceKernel (h : IsWellPosedGaussianSurrogate K xs) :
    ProbabilityTheory.IsCovarianceKernel K := h.1
/-- Extract strict positive definiteness of the observation Gram matrix. -/
theorem posDef_gramMatrix (h : IsWellPosedGaussianSurrogate K xs) :
    (boGramMatrix K xs).PosDef := h.2
/-- Observation Gram matrix of a well-posed GP surrogate is positive semidefinite. -/
theorem posSemidef_gramMatrix (h : IsWellPosedGaussianSurrogate K xs) :
    (boGramMatrix K xs).PosSemidef := h.2.posSemidef
/-- Observation Gram matrix of a well-posed GP surrogate has strictly positive determinant. -/
theorem det_gramMatrix_pos [Fintype n] [DecidableEq n]
    (h : IsWellPosedGaussianSurrogate K xs) :
    0 < (boGramMatrix K xs).det := h.2.det_pos
/-- Observation Gram matrix of a well-posed GP surrogate is symmetric. -/
theorem isSymm_gramMatrix (h : IsWellPosedGaussianSurrogate K xs) : (boGramMatrix K xs).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ h.1.symm (xs j) (xs i)

end IsWellPosedGaussianSurrogate

/-- Gaussian process predictive conditional mean vector at target sites `xt`. -/
@[expose] noncomputable def boPredMean {X m n : Type*} [Fintype n] [DecidableEq n]
    (μ : X → ℝ) (K : X → X → ℝ) (xs : n → X) (y : n → ℝ) (xt : m → X) : m → ℝ :=
  ProbabilityTheory.simpleKrigingPredMean
    (boGramMatrix K xs) (boCrossMatrix K xt xs) y (μ ∘ xs) (μ ∘ xt)
/-- Definitional unfolding of `boPredMean`. -/
theorem boPredMean_def {X m n : Type*} [Fintype n] [DecidableEq n]
    (μ : X → ℝ) (K : X → X → ℝ) (xs : n → X) (y : n → ℝ) (xt : m → X) :
    boPredMean μ K xs y xt = ProbabilityTheory.simpleKrigingPredMean
      (boGramMatrix K xs) (boCrossMatrix K xt xs) y (μ ∘ xs) (μ ∘ xt) := rfl
/-- Coordinatewise evaluation of `boPredMean`. -/
@[simp, grind =] theorem boPredMean_apply {X m n : Type*} [Fintype n] [DecidableEq n]
    (μ : X → ℝ) (K : X → X → ℝ) (xs : n → X) (y : n → ℝ) (xt : m → X) (i : m) :
    boPredMean μ K xs y xt i =
      μ (xt i) + (boCrossMatrix K xt xs *ᵥ ((boGramMatrix K xs)⁻¹ *ᵥ (y - μ ∘ xs))) i := by
  rw [boPredMean_def, ProbabilityTheory.simpleKrigingPredMean_apply]; rfl

/-- Gaussian process predictive conditional covariance matrix at target sites `xt`. -/
@[expose] noncomputable def boPredCov {X m n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xt : m → X) : Matrix m m ℝ :=
  ProbabilityTheory.simpleKrigingPredCov
    (boGramMatrix K xt) (boCrossMatrix K xt xs) (boGramMatrix K xs)
/-- Definitional unfolding of `boPredCov`. -/
theorem boPredCov_def {X m n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xt : m → X) :
    boPredCov K xs xt = ProbabilityTheory.simpleKrigingPredCov
      (boGramMatrix K xt) (boCrossMatrix K xt xs) (boGramMatrix K xs) := rfl
/-- Entrywise evaluation of `boPredCov`. -/
@[simp, grind =] theorem boPredCov_apply {X m n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xt : m → X) (i j : m) :
    boPredCov K xs xt i j = K (xt i) (xt j) -
      (boCrossMatrix K xt xs * (boGramMatrix K xs)⁻¹ * (boCrossMatrix K xt xs)ᵀ) i j := by
  rw [boPredCov_def, ProbabilityTheory.simpleKrigingPredCov_apply, boGramMatrix_apply]

/-- Scalar Gaussian process predictive conditional variance at a candidate point `xStar`. -/
@[expose] noncomputable def boPredVar {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xStar : X) : ℝ :=
  boPredCov K xs (fun _ : Fin 1 ↦ xStar) 0 0
/-- Definitional unfolding of `boPredVar`. -/
theorem boPredVar_def {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xStar : X) :
    boPredVar K xs xStar = boPredCov K xs (fun _ : Fin 1 ↦ xStar) 0 0 := rfl

/-- Scalar Gaussian process predictive conditional standard deviation at `xStar`. -/
@[expose] noncomputable def boPredStd {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xStar : X) : ℝ := √(boPredVar K xs xStar)
/-- Definitional unfolding of `boPredStd`. -/
theorem boPredStd_def {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xStar : X) :
    boPredStd K xs xStar = √(boPredVar K xs xStar) := rfl

/-- Positive semidefiniteness of the conditional predictive covariance `boPredCov` for any
well-posed Gaussian process surrogate. -/
theorem boPredCov_posSemidef {X m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs) (xt : m → X) :
    (boPredCov K xs xt).PosSemidef := by
  have hFinM : Fintype m := Fintype.ofFinite m
  have hJointPsd : (boGramMatrix K (Sum.elim xs xt)).PosSemidef :=
    posSemidef_boGramMatrix hSurr.isCovarianceKernel (Sum.elim xs xt)
  have hBlockEq :
      Matrix.fromBlocks (boGramMatrix K xs) (boCrossMatrix K xt xs)ᵀ
          (boCrossMatrix K xt xs) (boGramMatrix K xt) = boGramMatrix K (Sum.elim xs xt) := by
    ext k₁ k₂
    cases k₁ with
    | inl i => cases k₂ with | inl j => simp | inr j => simp [hSurr.isCovarianceKernel.symm]
    | inr i => cases k₂ <;> simp
  rw [boPredCov_def]
  exact ProbabilityTheory.posSemidef_simpleKrigingPredCov hSurr.posDef_gramMatrix
    (hBlockEq ▸ hJointPsd)

/-- Variance reduction in Loewner order: conditional covariance `boPredCov` never exceeds the
prior covariance `boGramMatrix K xt`. -/
theorem boPredCov_le_prior {X m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs) (xt : m → X) :
    boPredCov K xs xt ≤ boGramMatrix K xt := by
  rw [boPredCov_def]
  exact ProbabilityTheory.simpleKrigingPredCov_le
    (boGramMatrix K xt) (boCrossMatrix K xt xs) hSurr.posSemidef_gramMatrix

/-- Nonnegativity of scalar predictive conditional variance `boPredVar`. -/
theorem boPredVar_nonneg {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs) (xStar : X) :
    0 ≤ boPredVar K xs xStar := by
  rw [boPredVar_def]; exact (boPredCov_posSemidef hSurr (fun _ : Fin 1 ↦ xStar)).diag_nonneg

/-- Scalar variance reduction: `boPredVar K xs xStar ≤ K xStar xStar`. -/
theorem boPredVar_le_prior {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs) (xStar : X) :
    boPredVar K xs xStar ≤ K xStar xStar := by
  have hLe := Matrix.le_iff.mp (boPredCov_le_prior hSurr (fun _ : Fin 1 ↦ xStar))
  have hDiag := hLe.diag_nonneg (i := (0 : Fin 1))
  rw [Matrix.sub_apply, boGramMatrix_apply, ← boPredVar_def] at hDiag; linarith

/-- Nonnegativity of scalar predictive conditional standard deviation `boPredStd`. -/
theorem boPredStd_nonneg {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) (xStar : X) : 0 ≤ boPredStd K xs xStar := by
  rw [boPredStd_def]; exact Real.sqrt_nonneg _

/-- Squaring `boPredStd` recovers `boPredVar` for any well-posed Gaussian surrogate. -/
theorem boPredStd_sq {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs) (xStar : X) :
    boPredStd K xs xStar ^ 2 = boPredVar K xs xStar := by
  rw [boPredStd_def, Real.sq_sqrt (boPredVar_nonneg hSurr xStar)]

/-- Well-posedness of the observation Gram matrix follows from positive definiteness of any
augmented Gram matrix. -/
theorem posDef_gramMatrix_of_aug_posDef {X n : Type*}
    {K : X → X → ℝ} {xs : n → X} {xStar : X}
    (hAug : (boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xStar))).PosDef) :
    (boGramMatrix K xs).PosDef :=
  hAug.submatrix Sum.inl_injective

/-- Bridge from `boPredVar` to scalar `ProbabilityTheory.simpleKrigingVar` when `K xStar xStar ≠ 0`.
-/
theorem boPredVar_eq_simpleKrigingVar {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) {xStar : X} (hKxx : K xStar xStar ≠ 0) :
    boPredVar K xs xStar =
      ProbabilityTheory.simpleKrigingVar ((K xStar xStar)⁻¹ • boGramMatrix K xs)
        (fun j ↦ (K xStar xStar)⁻¹ * K xStar (xs j)) (K xStar xStar) := by
  let σSq : ℝ := K xStar xStar
  let Ψ : Matrix n n ℝ := σSq⁻¹ • boGramMatrix K xs
  let v : n → ℝ := fun j ↦ σSq⁻¹ * K xStar (xs j)
  have hScaleMm : σSq • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      boGramMatrix K (fun _ : Fin 1 ↦ xStar) := by
    ext i j; fin_cases i; fin_cases j; simp [σSq]
  have hScaleMn : σSq • Matrix.replicateRow (Fin 1) v =
      boCrossMatrix K (fun _ : Fin 1 ↦ xStar) xs := by
    ext i j; fin_cases i; simp [v, σSq, mul_inv_cancel_left₀ hKxx]
  have hScaleNn : σSq • Ψ = boGramMatrix K xs := by
    ext i j; simp [Ψ, σSq, mul_inv_cancel_left₀ hKxx]
  have hBridge := ProbabilityTheory.simpleKrigingPredCov_replicateRow_apply Ψ v hKxx
  rw [hScaleMm, hScaleMn, hScaleNn, ← boPredCov_def, ← boPredVar_def] at hBridge
  exact hBridge

/-- Unit-prior-variance bridge from `boPredVar` to scalar `ProbabilityTheory.simpleKrigingVar`. -/
theorem boPredVar_unit_eq_simpleKrigingVar {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) {xStar : X} (hOne : K xStar xStar = 1) :
    boPredVar K xs xStar =
      ProbabilityTheory.simpleKrigingVar (boGramMatrix K xs) (fun j ↦ K xStar (xs j)) 1 := by
  rw [boPredVar_def, boPredCov_def]
  exact ProbabilityTheory.simpleKrigingPredCov_diag_eq_simpleKrigingVar
    (boCrossMatrix K (fun _ : Fin 1 ↦ xStar) xs) (boGramMatrix K xs) hOne

/-- Unit-prior-variance bridge from `boPredStd` to scalar `ProbabilityTheory.simpleKrigingStd`. -/
theorem boPredStd_unit_eq_simpleKrigingStd {X n : Type*} [Fintype n] [DecidableEq n]
    (K : X → X → ℝ) (xs : n → X) {xStar : X} (hOne : K xStar xStar = 1) :
    boPredStd K xs xStar =
      ProbabilityTheory.simpleKrigingStd (boGramMatrix K xs) (fun j ↦ K xStar (xs j)) 1 := by
  rw [boPredStd_def, boPredVar_unit_eq_simpleKrigingVar K xs hOne,
    ProbabilityTheory.simpleKrigingVar_def, ProbabilityTheory.simpleKrigingStd_def,
    one_mul, one_mul]

/-- Strict positivity of predictive conditional variance `boPredVar` whenever the augmented
observation-plus-candidate Gram matrix is positive definite. -/
theorem boPredVar_pos_of_posDef {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} {xStar : X}
    (hAug : (boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xStar))).PosDef) :
    0 < boPredVar K xs xStar := by
  have hPriorPos : 0 < K xStar xStar := by
    simpa [boGramMatrix_apply] using hAug.diag_pos (i := Sum.inr (0 : Fin 1))
  let σSq : ℝ := K xStar xStar
  let Ψ : Matrix n n ℝ := σSq⁻¹ • boGramMatrix K xs
  let v : n → ℝ := fun j ↦ σSq⁻¹ * K xStar (xs j)
  have hSymmCross : ∀ j : n, K (xs j) xStar = K xStar (xs j) := fun j ↦ by
    simpa [boGramMatrix_apply] using hAug.isHermitian.apply (Sum.inr (0 : Fin 1)) (Sum.inl j)
  have hBlockEq :
      Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
          (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        σSq⁻¹ • boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xStar)) := by
    ext k₁ k₂
    cases k₁ with
    | inl i =>
      cases k₂ with | inl j => simp [Ψ] | inr j => fin_cases j; simp [v, hSymmCross i]
    | inr i =>
      fin_cases i
      cases k₂ with
      | inl j => simp [v]
      | inr j => fin_cases j; simp [σSq, inv_mul_cancel₀ hPriorPos.ne']
  have hBlockPd :
      (Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
        (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    hBlockEq ▸ hAug.smul (inv_pos.mpr hPriorPos)
  rw [boPredVar_eq_simpleKrigingVar K xs hPriorPos.ne']
  exact ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef hBlockPd hPriorPos

/-- Strict positivity of predictive conditional standard deviation `boPredStd` whenever the
augmented observation-plus-candidate Gram matrix is positive definite. -/
theorem boPredStd_pos_of_posDef {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} {xStar : X}
    (hAug : (boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xStar))).PosDef) :
    0 < boPredStd K xs xStar := by
  rw [boPredStd_def]; exact Real.sqrt_pos.mpr (boPredVar_pos_of_posDef hAug)

private lemma inv_mulVec_gramCol {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hdet : (boGramMatrix K xs).det ≠ 0) (i : n) :
    (boGramMatrix K xs)⁻¹ *ᵥ (fun j ↦ K (xs j) (xs i)) = Pi.single i 1 := by
  have hCol : (fun j ↦ K (xs j) (xs i)) = boGramMatrix K xs *ᵥ Pi.single i 1 := by
    ext j; simp [Matrix.mulVec_single]
  rw [hCol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]

/-- Exact training-site interpolation of `boPredMean`: at any target coordinate matching an
observation site `xt j = xs i`, the predictive mean reproduces the observed value `y i`. -/
theorem boPredMean_obs_eq {X m n : Type*} [Fintype n] [DecidableEq n]
    {μ : X → ℝ} {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs)
    (y : n → ℝ) (xt : m → X) {j : m} {i : n} (hxt : xt j = xs i) :
    boPredMean μ K xs y xt j = y i := by
  have hdet : (boGramMatrix K xs).det ≠ 0 := hSurr.det_gramMatrix_pos.ne'
  have hSymmInv : ((boGramMatrix K xs)⁻¹)ᵀ = (boGramMatrix K xs)⁻¹ :=
    hSurr.isSymm_gramMatrix.inv.eq
  have hRow : boCrossMatrix K xt xs j = fun l ↦ K (xs l) (xs i) := by
    ext l; rw [boCrossMatrix_apply, hxt, hSurr.isCovarianceKernel.symm]
  have hDot : boCrossMatrix K xt xs j ⬝ᵥ ((boGramMatrix K xs)⁻¹ *ᵥ (y - μ ∘ xs)) =
      y i - μ (xs i) := by
    rw [hRow, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymmInv, dotProduct_comm,
      inv_mulVec_gramCol hdet i, dotProduct_single, mul_one]; rfl
  rw [boPredMean_apply, Matrix.mulVec, hDot, hxt]; ring

/-- Single-point training-site interpolation of `boPredMean`. -/
theorem boPredMean_single_obs_eq {X n : Type*} [Fintype n] [DecidableEq n]
    {μ : X → ℝ} {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs)
    (y : n → ℝ) (i : n) : boPredMean μ K xs y (fun _ : Fin 1 ↦ xs i) 0 = y i :=
  boPredMean_obs_eq hSurr y (fun _ : Fin 1 ↦ xs i) rfl

/-- Exact vanishing of the predictive covariance diagonal at any training site `xt j = xs i`. -/
theorem boPredCov_diag_obs_eq_zero {X m n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs)
    (xt : m → X) {j : m} {i : n} (hxt : xt j = xs i) : boPredCov K xs xt j j = 0 := by
  have hdet : (boGramMatrix K xs).det ≠ 0 := hSurr.det_gramMatrix_pos.ne'
  have hRow : (fun l ↦ boCrossMatrix K xt xs j l) = fun l ↦ K (xs l) (xs i) := by
    ext l; rw [boCrossMatrix_apply, hxt, hSurr.isCovarianceKernel.symm]
  have hInv : (boGramMatrix K xs)⁻¹ *ᵥ (fun l ↦ boCrossMatrix K xt xs j l) = Pi.single i 1 := by
    rw [hRow]; exact inv_mulVec_gramCol hdet i
  have hMul :
      (boCrossMatrix K xt xs * (boGramMatrix K xs)⁻¹ * (boCrossMatrix K xt xs)ᵀ) j j =
        K (xt j) (xt j) := by
    have hVec :
        (boCrossMatrix K xt xs * (boGramMatrix K xs)⁻¹ * (boCrossMatrix K xt xs)ᵀ) j j =
          dotProduct (fun l ↦ boCrossMatrix K xt xs j l)
            ((boGramMatrix K xs)⁻¹ *ᵥ (fun l ↦ boCrossMatrix K xt xs j l)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hVec, hInv, dotProduct_single, mul_one, boCrossMatrix_apply, hxt]
  rw [boPredCov_apply, hMul, sub_self]

/-- Exact vanishing of scalar predictive conditional variance `boPredVar` at every training site. -/
theorem boPredVar_obs_eq_zero {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs) (i : n) :
    boPredVar K xs (xs i) = 0 := boPredCov_diag_obs_eq_zero hSurr (fun _ : Fin 1 ↦ xs i) rfl

/-- Exact vanishing of scalar predictive conditional standard deviation `boPredStd` at every
training site. -/
theorem boPredStd_obs_eq_zero {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs) (i : n) :
    boPredStd K xs (xs i) = 0 := by
  rw [boPredStd_def, boPredVar_obs_eq_zero hSurr i, Real.sqrt_zero]

/-- Bridge from `boPredMean` with constant prior mean `μ₀` to scalar
`ProbabilityTheory.simpleKrigingMean`. -/
theorem boPredMean_const_eq_simpleKrigingMean {X n : Type*} [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs)
    (y : n → ℝ) (μ₀ : ℝ) (xStar : X) :
    boPredMean (fun _ ↦ μ₀) K xs y (fun _ : Fin 1 ↦ xStar) 0 =
      ProbabilityTheory.simpleKrigingMean (boGramMatrix K xs) (fun j ↦ K xStar (xs j)) y μ₀ := by
  rw [boPredMean_def]
  exact ProbabilityTheory.simpleKrigingPredMean_const_apply hSurr.isSymm_gramMatrix
    (boCrossMatrix K (fun _ : Fin 1 ↦ xStar) xs) y μ₀ 0

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the single-point GP predictive mean `x ↦ boPredMean μ K xs y (fun _ ↦ x) 0`
when the prior mean and kernel slices `x ↦ K x (xs j)` are continuous. -/
theorem continuous_boPredMean_single {X n : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] {μ : X → ℝ} {K : X → X → ℝ} (xs : n → X) (y : n → ℝ)
    (hμ : Continuous μ) (hK : ∀ j : n, Continuous fun x ↦ K x (xs j)) :
    Continuous fun x : X ↦ boPredMean μ K xs y (fun _ : Fin 1 ↦ x) 0 := by
  have hEq :
      (fun x : X ↦ boPredMean μ K xs y (fun _ : Fin 1 ↦ x) 0) =
        fun x : X ↦
          μ x + ∑ j : n, K x (xs j) * ((boGramMatrix K xs)⁻¹ *ᵥ (y - μ ∘ xs)) j := by
    ext x
    rw [boPredMean_apply]
    simp [Matrix.mulVec, dotProduct]
  rw [hEq]
  exact hμ.add (continuous_sum Finset.univ fun j _ ↦ (hK j).mul continuous_const)

/-- Continuity of the scalar GP predictive variance `boPredVar K xs` when the kernel diagonal and
kernel slices `x ↦ K x (xs j)` are continuous. -/
theorem continuous_boPredVar {X n : Type*} [TopologicalSpace X] [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} (xs : n → X)
    (hDiag : Continuous fun x : X ↦ K x x)
    (hK : ∀ j : n, Continuous fun x ↦ K x (xs j)) :
    Continuous (boPredVar K xs) := by
  have hEq :
      boPredVar K xs = fun x : X ↦
        K x x - ∑ i : n, ∑ j : n, K x (xs i) * (boGramMatrix K xs)⁻¹ i j * K x (xs j) := by
    ext x
    rw [boPredVar_def, boPredCov_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, boCrossMatrix_apply, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
  rw [hEq]
  exact hDiag.sub (continuous_sum Finset.univ fun i _ ↦
    continuous_sum Finset.univ fun j _ ↦ ((hK i).mul continuous_const).mul (hK j))

/-- Continuity of the scalar GP predictive standard deviation `boPredStd K xs` when the kernel
diagonal and kernel slices `x ↦ K x (xs j)` are continuous. -/
theorem continuous_boPredStd {X n : Type*} [TopologicalSpace X] [Fintype n] [DecidableEq n]
    {K : X → X → ℝ} (xs : n → X)
    (hDiag : Continuous fun x : X ↦ K x x)
    (hK : ∀ j : n, Continuous fun x ↦ K x (xs j)) :
    Continuous (boPredStd K xs) := by
  have hEq : boPredStd K xs = fun x : X ↦ √(boPredVar K xs x) := funext fun _ ↦ boPredStd_def _ _ _
  rw [hEq]
  exact (continuous_boPredVar xs hDiag hK).sqrt

/-- Multivariate Gaussian negative log-likelihood potential for GP regression with prior mean `μ`,
covariance kernel `K`, nugget noise scale `σNoise`, observation sites `xs`, and values `y`. -/
@[expose] noncomputable def boMvnNegLogLik {X : Type*} {n : ℕ}
    (μ : X → ℝ) (K : X → X → ℝ) (σNoise : ℝ) (xs : Fin n → X) (y : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.mvnNegLogLik
    (WithLp.toLp 2 fun i ↦ μ (xs i))
    (ProbabilityTheory.nuggetMatrix (boGramMatrix K xs) (σNoise ^ 2))
    (WithLp.toLp 2 y)

/-- Definitional unfolding of `boMvnNegLogLik`. -/
theorem boMvnNegLogLik_def {X : Type*} {n : ℕ}
    (μ : X → ℝ) (K : X → X → ℝ) (σNoise : ℝ) (xs : Fin n → X) (y : Fin n → ℝ) :
    boMvnNegLogLik μ K σNoise xs y =
      ProbabilityTheory.mvnNegLogLik
        (WithLp.toLp 2 fun i ↦ μ (xs i))
        (ProbabilityTheory.nuggetMatrix (boGramMatrix K xs) (σNoise ^ 2))
        (WithLp.toLp 2 y) := rfl

/-- Hyperparameter Bayes posterior measure for Gaussian process regression under prior `ψ₀`,
mean/kernel/noise family `(μθ, Kθ, σNoise)`, observation sites `xs`, and values `y`. -/
@[expose] noncomputable def boHyperparamPosterior {Θ X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (ψ₀ : Measure Θ) (μθ : Θ → X → ℝ) (Kθ : Θ → X → X → ℝ) (σNoise : Θ → ℝ)
    (xs : Fin n → X) (y : Fin n → ℝ) : Measure Θ :=
  ProbabilityTheory.gibbsPosterior ψ₀ fun θ ↦ boMvnNegLogLik (μθ θ) (Kθ θ) (σNoise θ) xs y

/-- Definitional unfolding of `boHyperparamPosterior`. -/
theorem boHyperparamPosterior_def {Θ X : Type*} [MeasurableSpace Θ] {n : ℕ}
    (ψ₀ : Measure Θ) (μθ : Θ → X → ℝ) (Kθ : Θ → X → X → ℝ) (σNoise : Θ → ℝ)
    (xs : Fin n → X) (y : Fin n → ℝ) :
    boHyperparamPosterior ψ₀ μθ Kθ σNoise xs y =
      ProbabilityTheory.gibbsPosterior ψ₀ fun θ ↦
        boMvnNegLogLik (μθ θ) (Kθ θ) (σNoise θ) xs y := rfl

/-- Properness (`IsProbabilityMeasure`) of the GPR hyperparameter Bayes posterior under a nonzero
finite prior `ψ₀`, measurable negative log-likelihood, `ψ₀`-a.e. covariance kernels, and
`ψ₀`-a.e. lower-bounded log-determinant. -/
theorem isProbabilityMeasure_boHyperparamPosterior {Θ X : Type*} [MeasurableSpace Θ] {n : ℕ}
    {ψ₀ : Measure Θ} [IsFiniteMeasure ψ₀] [NeZero ψ₀]
    {μθ : Θ → X → ℝ} {Kθ : Θ → X → X → ℝ} {σNoise : Θ → ℝ}
    {xs : Fin n → X} {y : Fin n → ℝ} {c : ℝ}
    (hΦ_meas : AEStronglyMeasurable (fun θ ↦ boMvnNegLogLik (μθ θ) (Kθ θ) (σNoise θ) xs y) ψ₀)
    (hK_psd : ∀ᵐ θ ∂ψ₀, ProbabilityTheory.IsCovarianceKernel (Kθ θ))
    (hdet_bdd : ∀ᵐ θ ∂ψ₀,
      c ≤ Real.log (ProbabilityTheory.nuggetMatrix
        (boGramMatrix (Kθ θ) xs) (σNoise θ ^ 2)).det) :
    IsProbabilityMeasure (boHyperparamPosterior ψ₀ μθ Kθ σNoise xs y) := by
  rw [boHyperparamPosterior_def]
  have hFun : (fun θ ↦ boMvnNegLogLik (μθ θ) (Kθ θ) (σNoise θ) xs y) =
      fun θ ↦ ProbabilityTheory.mvnNegLogLik (WithLp.toLp 2 fun i ↦ μθ θ (xs i))
        (ProbabilityTheory.nuggetMatrix (boGramMatrix (Kθ θ) xs) (σNoise θ ^ 2))
        (WithLp.toLp 2 y) := funext fun θ ↦ boMvnNegLogLik_def _ _ _ _ _
  rw [hFun] at hΦ_meas ⊢
  refine ProbabilityTheory.isProbabilityMeasure_gibbsPosterior_mvnNegLogLik hΦ_meas ?_ hdet_bdd
  filter_upwards [hK_psd] with θ hK
  rw [ProbabilityTheory.nuggetMatrix_def]
  exact (posSemidef_boGramMatrix hK xs).add (Matrix.PosSemidef.one.smul (sq_nonneg (σNoise θ)))

/-- Properness (`IsProbabilityMeasure`) of the GPR posterior for a fixed covariance kernel `K`
and noise `σNoise` with `ψ₀`-a.e. strongly measurable prior mean family `μθ`. -/
theorem isProbabilityMeasure_boHyperparamPosterior_constCov {Θ X : Type*} [MeasurableSpace Θ]
    {n : ℕ} {ψ₀ : Measure Θ} [IsFiniteMeasure ψ₀] [NeZero ψ₀]
    {μθ : Θ → X → ℝ} {K : X → X → ℝ} {σNoise : ℝ} {xs : Fin n → X} (y : Fin n → ℝ)
    (hμ_meas : AEStronglyMeasurable (fun θ ↦ WithLp.toLp 2 fun i ↦ μθ θ (xs i)) ψ₀)
    (hK : ProbabilityTheory.IsCovarianceKernel K) :
    IsProbabilityMeasure (boHyperparamPosterior ψ₀ μθ (fun _ ↦ K) (fun _ ↦ σNoise) xs y) := by
  rw [boHyperparamPosterior_def]
  have hFun : (fun θ ↦ boMvnNegLogLik (μθ θ) K σNoise xs y) =
      fun θ ↦ ProbabilityTheory.mvnNegLogLik (WithLp.toLp 2 fun i ↦ μθ θ (xs i))
        (ProbabilityTheory.nuggetMatrix (boGramMatrix K xs) (σNoise ^ 2))
        (WithLp.toLp 2 y) := funext fun θ ↦ boMvnNegLogLik_def _ _ _ _ _
  rw [hFun]
  have hS : (ProbabilityTheory.nuggetMatrix (boGramMatrix K xs) (σNoise ^ 2)).PosSemidef := by
    rw [ProbabilityTheory.nuggetMatrix_def]
    exact (posSemidef_boGramMatrix hK xs).add (Matrix.PosSemidef.one.smul (sq_nonneg σNoise))
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior_mvnNegLogLik_constCov
    hμ_meas hS (WithLp.toLp 2 y)

/-- Exact identification of the Gaussian observation likelihood `exp (-boMvnNegLogLik)` with the
multivariate normal density whenever the nugget-regularized Gram matrix is positive definite. -/
theorem boHyperparamLikelihood_eq_mvnPDF {X : Type*} {n : ℕ}
    (μ : X → ℝ) {K : X → X → ℝ} {σNoise : ℝ} {xs : Fin n → X} (y : Fin n → ℝ)
    (hS : (ProbabilityTheory.nuggetMatrix (boGramMatrix K xs) (σNoise ^ 2)).PosDef) :
    TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun i ↦ μ (xs i))
        (ProbabilityTheory.nuggetMatrix (boGramMatrix K xs) (σNoise ^ 2))
        (WithLp.toLp 2 y) =
      Real.exp (-boMvnNegLogLik μ K σNoise xs y) := by
  rw [boMvnNegLogLik_def]
  exact ProbabilityTheory.multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik _ hS _

/-- Positive definiteness of the nugget-regularized GP covariance matrix for any covariance kernel
with nonzero observation noise `σNoise ≠ 0`. -/
theorem posDef_nuggetGramMatrix {X n : Type*} [Finite n] [DecidableEq n]
    {K : X → X → ℝ} {xs : n → X} (hK : ProbabilityTheory.IsCovarianceKernel K)
    {σNoise : ℝ} (hσ : σNoise ≠ 0) :
    (ProbabilityTheory.nuggetMatrix (boGramMatrix K xs) (σNoise ^ 2)).PosDef := by
  have hFinN : Fintype n := Fintype.ofFinite n
  exact ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef
    (posSemidef_boGramMatrix hK xs) (sq_pos_of_ne_zero hσ)

/-- MAP optimality equivalence for GPR hyperparameter estimation: maximizing the posterior density
is equivalent to minimizing `boMvnNegLogLik`. -/
theorem isMaxOn_boHyperparamPosterior_iff_isMinOn_mvnNegLogLik {Θ X : Type*} [MeasurableSpace Θ]
    {n : ℕ} {ψ₀ : Measure Θ} (μθ : Θ → X → ℝ) (Kθ : Θ → X → X → ℝ) (σNoise : Θ → ℝ)
    (xs : Fin n → X) (y : Fin n → ℝ) (s : Set Θ) (θ₀ : Θ)
    (hZ : 0 < ProbabilityTheory.gibbsPartition ψ₀ fun θ ↦
      boMvnNegLogLik (μθ θ) (Kθ θ) (σNoise θ) xs y) :
    IsMaxOn (ProbabilityTheory.gibbsDensity ψ₀ fun θ ↦
      boMvnNegLogLik (μθ θ) (Kθ θ) (σNoise θ) xs y) s θ₀ ↔
      IsMinOn (fun θ ↦ boMvnNegLogLik (μθ θ) (Kθ θ) (σNoise θ) xs y) s θ₀ :=
  ProbabilityTheory.isMaxOn_gibbsDensity_iff_isMinOn_potential hZ s θ₀

/-- Joint maximum likelihood optimality for a constant-mean GP surrogate: for any nonempty
well-posed GP surrogate with positive profile variance MLE, `(ordinaryKrigingMean,
ordinaryKrigingVarMLE)` globally maximizes the multivariate normal likelihood. -/
theorem boConstMeanMvnPDF_le_ordinaryKriging {X n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs)
    {y : n → ℝ} (hvar : 0 < ProbabilityTheory.ordinaryKrigingVarMLE (boGramMatrix K xs) y)
    (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    ProbabilityTheory.constMeanMvnPDF (boGramMatrix K xs) y μ σSq ≤
      ProbabilityTheory.constMeanMvnPDF (boGramMatrix K xs) y
        (ProbabilityTheory.ordinaryKrigingMean (boGramMatrix K xs) y)
        (ProbabilityTheory.ordinaryKrigingVarMLE (boGramMatrix K xs) y) :=
  ProbabilityTheory.constMeanMvnPDF_le_ordinaryKriging hSurr.posDef_gramMatrix hvar μ hσ

/-- Uniqueness of the constant-mean GP maximum likelihood estimates `ordinaryKrigingMean` and
`ordinaryKrigingVarMLE`. -/
theorem boConstMeanMvnPDF_eq_ordinaryKriging_iff {X n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {K : X → X → ℝ} {xs : n → X} (hSurr : IsWellPosedGaussianSurrogate K xs)
    {y : n → ℝ} (hvar : 0 < ProbabilityTheory.ordinaryKrigingVarMLE (boGramMatrix K xs) y)
    (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    ProbabilityTheory.constMeanMvnPDF (boGramMatrix K xs) y μ σSq =
      ProbabilityTheory.constMeanMvnPDF (boGramMatrix K xs) y
        (ProbabilityTheory.ordinaryKrigingMean (boGramMatrix K xs) y)
        (ProbabilityTheory.ordinaryKrigingVarMLE (boGramMatrix K xs) y) ↔
      μ = ProbabilityTheory.ordinaryKrigingMean (boGramMatrix K xs) y ∧
        σSq = ProbabilityTheory.ordinaryKrigingVarMLE (boGramMatrix K xs) y :=
  ProbabilityTheory.constMeanMvnPDF_eq_ordinaryKriging_iff hSurr.posDef_gramMatrix hvar μ hσ

end GaussianProcessSurrogate

/-! ### 3. Repaired Expected Improvement acquisition function and finite-step BO loop -/

section ExpectedImprovementAndLoop

/-- Expected Improvement acquisition value `EI(hBest, mean, std)` for minimizing the evaluation
function against incumbent minimum loss `hBest`. -/
@[expose] noncomputable def boExpectedImprovement (hBest mean std : ℝ) : ℝ :=
  ProbabilityTheory.expectedImprovement hBest mean std
/-- Definitional unfolding of `boExpectedImprovement`. -/
theorem boExpectedImprovement_def (hBest mean std : ℝ) :
    boExpectedImprovement hBest mean std =
      ProbabilityTheory.expectedImprovement hBest mean std := rfl
/-- At zero predictive standard deviation, `boExpectedImprovement` reduces to
`max (hBest - mean) 0`. -/
@[simp, grind =] theorem boExpectedImprovement_zero (hBest mean : ℝ) :
    boExpectedImprovement hBest mean 0 = max (hBest - mean) 0 := by
  rw [boExpectedImprovement_def, ProbabilityTheory.expectedImprovement_zero]

/-- Closed-form expression for `boExpectedImprovement` when `0 < std`. -/
theorem boExpectedImprovement_of_pos (hBest mean : ℝ) {std : ℝ} (hstd : 0 < std) :
    boExpectedImprovement hBest mean std =
      (hBest - mean) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (ProbabilityTheory.standardizedImprovement hBest mean std) +
        std * ProbabilityTheory.gaussianPDFReal 0 1
          (ProbabilityTheory.standardizedImprovement hBest mean std) := by
  rw [boExpectedImprovement_def, ProbabilityTheory.expectedImprovement_of_pos hstd]

/-- Deterministic reduction of `boExpectedImprovement` when `std ≤ 0`. -/
theorem boExpectedImprovement_of_nonpos (hBest mean : ℝ) {std : ℝ} (hstd : std ≤ 0) :
    boExpectedImprovement hBest mean std = max (hBest - mean) 0 := by
  rw [boExpectedImprovement_def, ProbabilityTheory.expectedImprovement_of_nonpos hstd]

/-- Zero-improvement characterization when `std ≤ 0` and `hBest ≤ mean`. -/
theorem boExpectedImprovement_zero_of_le (hBest mean : ℝ) {std : ℝ}
    (hstd : std ≤ 0) (hle : hBest ≤ mean) : boExpectedImprovement hBest mean std = 0 := by
  rw [boExpectedImprovement_of_nonpos hBest mean hstd, max_eq_right (sub_nonpos.mpr hle)]

/-- Exact Gaussian integral representation of `boExpectedImprovement` for all `0 ≤ std`. -/
theorem boExpectedImprovement_eq_integral (hBest mean : ℝ) {std : ℝ} (hstd : 0 ≤ std) :
    boExpectedImprovement hBest mean std =
      ∫ z : ℝ, max (hBest - (mean + std * z)) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z := by
  rw [boExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_eq_integral_of_nonneg hBest mean hstd

/-- Predictive-density set-integral representation of `boExpectedImprovement` on `(-∞, hBest]`
for `0 < std`. -/
theorem boExpectedImprovement_eq_setIntegral_gaussianPDFReal (hBest mean : ℝ) {std : ℝ}
    (hstd : 0 < std) :
    boExpectedImprovement hBest mean std =
      ∫ t in Set.Iic hBest,
        (hBest - t) * ProbabilityTheory.gaussianPDFReal mean (Real.toNNReal (std ^ 2)) t := by
  rw [boExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_eq_setIntegral_gaussianPDFReal hBest mean hstd

/-- Unconditional nonnegativity of `boExpectedImprovement`. -/
theorem boExpectedImprovement_nonneg (hBest mean std : ℝ) :
    0 ≤ boExpectedImprovement hBest mean std := by
  rw [boExpectedImprovement_def]; exact ProbabilityTheory.expectedImprovement_nonneg hBest mean std

/-- Strict positivity of `boExpectedImprovement` whenever `0 < std`. -/
theorem boExpectedImprovement_pos_of_pos (hBest mean : ℝ) {std : ℝ} (hstd : 0 < std) :
    0 < boExpectedImprovement hBest mean std := by
  rw [boExpectedImprovement_def]; exact ProbabilityTheory.expectedImprovement_pos hBest mean hstd

/-- Monotonicity of `boExpectedImprovement` in the incumbent best evaluation loss `hBest`. -/
theorem boExpectedImprovement_mono_hBest (mean std : ℝ) :
    Monotone (fun hBest ↦ boExpectedImprovement hBest mean std) := by
  intro y₁ y₂ hy; dsimp only; rw [boExpectedImprovement_def, boExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_mono_yTarget mean std hy

/-- Antitonicity of `boExpectedImprovement` in the surrogate predictive mean `mean`. -/
theorem boExpectedImprovement_anti_mean (hBest std : ℝ) :
    Antitone (fun mean ↦ boExpectedImprovement hBest mean std) := by
  intro m₁ m₂ hm; dsimp only; rw [boExpectedImprovement_def, boExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_anti_mean hBest std hm

/-- Strict monotonicity of `boExpectedImprovement` with respect to the predictive standard
deviation on `[0, ∞)`. -/
theorem boExpectedImprovement_strictMono_std (hBest mean : ℝ) :
    StrictMonoOn (boExpectedImprovement hBest mean) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt; rw [boExpectedImprovement_def, boExpectedImprovement_def]
  exact ProbabilityTheory.strictMonoOn_expectedImprovement_stdDev hBest mean hs₁ hs₂ hlt

private lemma boExpectedImprovement_eq_integral_max_zero (hBest mean std : ℝ) :
    boExpectedImprovement hBest mean std =
      ∫ z : ℝ,
        max (hBest - (mean + max std 0 * z)) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z := by
  rcases le_total std 0 with hle | hge
  · rw [boExpectedImprovement_of_nonpos hBest mean hle, max_eq_right hle]
    simpa [boExpectedImprovement_zero] using boExpectedImprovement_eq_integral hBest mean le_rfl
  · rw [max_eq_left hge]; exact boExpectedImprovement_eq_integral hBest mean hge

/-- Joint continuity of `boExpectedImprovement` on `ℝ × ℝ × ℝ`, including the degenerate
boundary `std = 0`. -/
theorem continuous_boExpectedImprovement :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ boExpectedImprovement p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨y₀, m₀, s₀⟩
  have hFunEq : (fun p : ℝ × ℝ × ℝ ↦ boExpectedImprovement p.1 p.2.1 p.2.2) = fun p ↦
      ∫ z : ℝ, max (p.1 - (p.2.1 + max p.2.2 0 * z)) 0 *
        ProbabilityTheory.gaussianPDFReal 0 1 z :=
    funext fun ⟨y, m, s⟩ ↦ boExpectedImprovement_eq_integral_max_zero y m s
  rw [hFunEq]
  let C : ℝ := |y₀ - m₀| + 2
  let D : ℝ := |s₀| + 1
  have hD : 0 ≤ D := by positivity
  let bound : ℝ → ℝ := fun z ↦
    (max (C - (0 + (-D) * z)) 0 + max (C - (0 + D * z)) 0) *
      ProbabilityTheory.gaussianPDFReal 0 1 z
  have hBoundInt : Integrable bound := by
    have hEqBound : bound = fun z ↦
        max (C - (0 + (-D) * z)) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z +
          max (C - (0 + D * z)) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z := by
      ext z; dsimp only [bound]; ring
    rw [hEqBound]
    exact (ProbabilityTheory.integrable_improvement_mul_gaussianPDFReal C 0 (-D)).add
      (ProbabilityTheory.integrable_improvement_mul_gaussianPDFReal C 0 D)
  have hNhd :
      {p : ℝ × ℝ × ℝ | |p.1 - y₀| < 1 ∧ |p.2.1 - m₀| < 1 ∧ |p.2.2 - s₀| < 1} ∈ 𝓝 (y₀, m₀, s₀) :=
    IsOpen.mem_nhds
      ((isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.1 - y₀|) continuous_const).inter
        ((isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.1 - m₀|)
          continuous_const).inter
          (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.2 - s₀|)
            continuous_const))) ⟨by simp, by simp, by simp⟩
  refine MeasureTheory.continuousAt_of_dominated (bound := bound)
    (Filter.Eventually.of_forall fun ⟨y, m, s⟩ ↦
      (ProbabilityTheory.integrable_improvement_mul_gaussianPDFReal
        y m (max s 0)).aestronglyMeasurable)
    ?_ hBoundInt (Filter.Eventually.of_forall fun z ↦ Continuous.continuousAt (by fun_prop))
  filter_upwards [hNhd] with ⟨y, m, s⟩ ⟨hy, hm, hs⟩
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have hym : |y - m| ≤ C := by
    have hTri := abs_add_three (y - y₀) (y₀ - m₀) (-(m - m₀))
    rw [abs_neg] at hTri
    have hSubEq : (y - y₀) + (y₀ - m₀) + -(m - m₀) = y - m := by ring
    rw [hSubEq] at hTri; linarith
  have hsMax : max s 0 ≤ D :=
    max_le (by linarith [le_abs_self (s - s₀), abs_sub_lt_iff.mp hs, le_abs_self s₀]) hD
  have hPosZ : y - (m + max s 0 * z) ≤
      max (C - (0 + (-D) * z)) 0 + max (C - (0 + D * z)) 0 := by
    have h1 : y - m ≤ C := le_trans (le_abs_self _) hym
    have h2 : -(max s 0 * z) ≤ D * |z| := calc
      -(max s 0 * z) ≤ |-(max s 0 * z)| := le_abs_self _
      _ = max s 0 * |z| := by rw [abs_neg, abs_mul, abs_of_nonneg (le_max_right s 0)]
      _ ≤ D * |z| := mul_le_mul_of_nonneg_right hsMax (abs_nonneg z)
    have hAbsMax : C + D * |z| ≤ max (C - (0 + (-D) * z)) 0 + max (C - (0 + D * z)) 0 := by
      rcases le_total z 0 with hz | hz
      · rw [abs_of_nonpos hz]
        have hLeft : 0 ≤ max (C - (0 + (-D) * z)) 0 := le_max_right _ _
        have hRight : C + D * (-z) ≤ max (C - (0 + D * z)) 0 :=
          le_trans (by linarith) (le_max_left _ _)
        linarith
      · rw [abs_of_nonneg hz]
        have hRight : 0 ≤ max (C - (0 + D * z)) 0 := le_max_right _ _
        have hLeft : C + D * z ≤ max (C - (0 + (-D) * z)) 0 :=
          le_trans (by linarith) (le_max_left _ _)
        linarith
    linarith
  have hMaxLe : max (y - (m + max s 0 * z)) 0 ≤
      max (C - (0 + (-D) * z)) 0 + max (C - (0 + D * z)) 0 :=
    max_le hPosZ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _)
    (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z))]
  exact mul_le_mul_of_nonneg_right hMaxLe (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)

/-- Exploration hypercube `[ε^{jot}/N_{MG}, ε^{jot}]^{N_{MG}}` for individual violation rates. -/
@[expose] noncomputable def boExplorationBox (M : MarketSpec) : Set (Fin M.nMG → ℝ) :=
  Set.pi Set.univ fun (_ : Fin M.nMG) ↦ epsIndRange M.epsJot M.nMG
/-- Definitional unfolding of `boExplorationBox`. -/
theorem boExplorationBox_def (M : MarketSpec) :
    boExplorationBox M = Set.pi Set.univ fun (_ : Fin M.nMG) ↦ epsIndRange M.epsJot M.nMG := rfl
/-- Membership characterization for `boExplorationBox`. -/
@[grind =] theorem mem_boExplorationBox_iff {M : MarketSpec} {eps : Fin M.nMG → ℝ} :
    eps ∈ boExplorationBox M ↔ ∀ i : Fin M.nMG, eps i ∈ epsIndRange M.epsJot M.nMG := by
  rw [boExplorationBox_def, Set.mem_univ_pi]

/-- Nonemptiness of `epsIndRange epsJot nMG` whenever `0 < nMG` and `0 ≤ epsJot`. -/
theorem nonempty_epsIndRange {epsJot : ℝ} {nMG : ℕ} (hnMG : 0 < nMG) (heps : 0 ≤ epsJot) :
    (epsIndRange epsJot nMG).Nonempty := by
  refine ⟨epsJot, ?_⟩
  rw [mem_epsIndRange_iff]
  exact ⟨div_le_self heps (by exact_mod_cast hnMG), le_rfl⟩

/-- Compactness of the individual violation-rate interval `epsIndRange epsJot nMG`. -/
theorem isCompact_epsIndRange (epsJot : ℝ) (nMG : ℕ) : IsCompact (epsIndRange epsJot nMG) := by
  rw [epsIndRange_def]; exact isCompact_Icc

/-- Nonemptiness of `boExplorationBox M` whenever `0 < M.nMG` and `0 ≤ M.epsJot`. -/
theorem nonempty_boExplorationBox {M : MarketSpec} (hnMG : 0 < M.nMG) (heps : 0 ≤ M.epsJot) :
    (boExplorationBox M).Nonempty := by
  refine ⟨fun _ ↦ M.epsJot, ?_⟩
  rw [mem_boExplorationBox_iff]
  intro _; rw [mem_epsIndRange_iff]
  exact ⟨div_le_self heps (by exact_mod_cast hnMG), le_rfl⟩

/-- Compactness of the exploration hypercube `boExplorationBox M`. -/
theorem isCompact_boExplorationBox (M : MarketSpec) : IsCompact (boExplorationBox M) := by
  rw [boExplorationBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_epsIndRange M.epsJot M.nMG

/-- Candidate vector `epsStar` maximizes Expected Improvement over `boExplorationBox M`. -/
@[expose] def IsBOAcquisitionMaximizer (M : MarketSpec) (hBest : ℝ)
    (gpMean gpStd : (Fin M.nMG → ℝ) → ℝ) (epsStar : Fin M.nMG → ℝ) : Prop :=
  epsStar ∈ boExplorationBox M ∧
    IsMaxOn (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps))
      (boExplorationBox M) epsStar
/-- Definitional unfolding of `IsBOAcquisitionMaximizer`. -/
theorem isBOAcquisitionMaximizer_def (M : MarketSpec) (hBest : ℝ)
    (gpMean gpStd : (Fin M.nMG → ℝ) → ℝ) (epsStar : Fin M.nMG → ℝ) :
    IsBOAcquisitionMaximizer M hBest gpMean gpStd epsStar = (epsStar ∈ boExplorationBox M ∧
      IsMaxOn (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps))
        (boExplorationBox M) epsStar) := rfl
/-- Equivalence characterization of `IsBOAcquisitionMaximizer`. -/
@[grind =] theorem isBOAcquisitionMaximizer_iff {M : MarketSpec} {hBest : ℝ}
    {gpMean gpStd : (Fin M.nMG → ℝ) → ℝ} {epsStar : Fin M.nMG → ℝ} :
    IsBOAcquisitionMaximizer M hBest gpMean gpStd epsStar ↔
      epsStar ∈ boExplorationBox M ∧
        IsMaxOn (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps))
          (boExplorationBox M) epsStar := Iff.rfl

/-- Well-definedness and global attainment of `IsBOAcquisitionMaximizer`: whenever `M` is
well-posed and `gpMean`, `gpStd` are continuous on `boExplorationBox M`, Expected Improvement
attains its maximum on `boExplorationBox M`. -/
theorem exists_isBOAcquisitionMaximizer {M : MarketSpec} (hM : IsWellPosedMarket M)
    (hBest : ℝ) {gpMean gpStd : (Fin M.nMG → ℝ) → ℝ}
    (hMeanCont : ContinuousOn gpMean (boExplorationBox M))
    (hStdCont : ContinuousOn gpStd (boExplorationBox M)) :
    ∃ epsStar, IsBOAcquisitionMaximizer M hBest gpMean gpStd epsStar := by
  have hWell := (isWellPosedMarket_iff M).mp hM
  have hAcqCont :
      ContinuousOn (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps))
        (boExplorationBox M) := by
    have hComp : (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps)) =
        (fun p : ℝ × ℝ × ℝ ↦ boExpectedImprovement p.1 p.2.1 p.2.2) ∘
          fun eps ↦ (hBest, gpMean eps, gpStd eps) := rfl
    rw [hComp]
    exact continuous_boExpectedImprovement.comp_continuousOn
      (continuousOn_const.prodMk (hMeanCont.prodMk hStdCont))
  obtain ⟨epsStar, hMem, hMax⟩ := (isCompact_boExplorationBox M).exists_isMaxOn
    (nonempty_boExplorationBox hWell.2.1 hWell.2.2.2.2.2.2.1.1.le) hAcqCont
  exact ⟨epsStar, hMem, hMax⟩

/-- Attainment of a global Expected Improvement maximizer on `boExplorationBox M` directly for the
conditioned GP surrogate `(boPredMean μ K xs y, boPredStd K xs)`. -/
theorem exists_gpSurrogate_boAcquisitionMaximizer {M : MarketSpec} {n : ℕ}
    (hM : IsWellPosedMarket M) (hBest : ℝ)
    {μ : (Fin M.nMG → ℝ) → ℝ} {K : (Fin M.nMG → ℝ) → (Fin M.nMG → ℝ) → ℝ}
    {xs : Fin n → (Fin M.nMG → ℝ)} (y : Fin n → ℝ)
    (hSurr : IsWellPosedGaussianSurrogate K xs) (hμ : Continuous μ)
    (hDiag : Continuous fun x : Fin M.nMG → ℝ ↦ K x x)
    (hK : ∀ j : Fin n, Continuous fun x : Fin M.nMG → ℝ ↦ K x (xs j)) :
    ∃ epsStar, IsBOAcquisitionMaximizer M hBest
        (fun eps ↦ boPredMean μ K xs y (fun _ : Fin 1 ↦ eps) 0) (boPredStd K xs) epsStar ∧
        0 ≤ boPredVar K xs epsStar ∧ boPredStd K xs epsStar ^ 2 = boPredVar K xs epsStar := by
  obtain ⟨epsStar, hMax⟩ := exists_isBOAcquisitionMaximizer hM hBest
    (continuous_boPredMean_single xs y hμ hK).continuousOn
    (continuous_boPredStd xs hDiag hK).continuousOn
  exact ⟨epsStar, hMax, boPredVar_nonneg hSurr epsStar, boPredStd_sq hSurr epsStar⟩

/-- Attainment of an Expected Improvement maximizer along the symmetric scalar diagonal over the
compact interval `epsIndRange M.epsJot M.nMG`. -/
theorem exists_diag_boAcquisitionMaximizer {M : MarketSpec} (hM : IsWellPosedMarket M)
    (hBest : ℝ) {gpMean gpStd : ℝ → ℝ}
    (hMeanCont : ContinuousOn gpMean (epsIndRange M.epsJot M.nMG))
    (hStdCont : ContinuousOn gpStd (epsIndRange M.epsJot M.nMG)) :
    ∃ epsStar ∈ epsIndRange M.epsJot M.nMG,
      IsMaxOn (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps))
        (epsIndRange M.epsJot M.nMG) epsStar := by
  have hWell := (isWellPosedMarket_iff M).mp hM
  have hAcqCont : ContinuousOn (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps))
      (epsIndRange M.epsJot M.nMG) := by
    have hComp : (fun eps ↦ boExpectedImprovement hBest (gpMean eps) (gpStd eps)) =
        (fun p : ℝ × ℝ × ℝ ↦ boExpectedImprovement p.1 p.2.1 p.2.2) ∘
          fun eps ↦ (hBest, gpMean eps, gpStd eps) := rfl
    rw [hComp]
    exact continuous_boExpectedImprovement.comp_continuousOn
      (continuousOn_const.prodMk (hMeanCont.prodMk hStdCont))
  exact (isCompact_epsIndRange M.epsJot M.nMG).exists_isMaxOn
    (nonempty_epsIndRange hWell.2.1 hWell.2.2.2.2.2.2.1.1.le) hAcqCont

/-- Best observed evaluation loss `H' = min_{(ε, ε^e) ∈ history} |ε^e - ε^{jot}|` across the
accumulated Bayesian optimization history (returning `0` on the empty list). -/
@[expose] def boBestLoss {nMG : ℕ} (epsJot : ℝ) : List ((Fin nMG → ℝ) × ℝ) → ℝ
  | [] => 0
  | [p] => boEvalFun p.2 epsJot
  | p :: q :: rest => min (boEvalFun p.2 epsJot) (boBestLoss epsJot (q :: rest))
/-- Evaluation of `boBestLoss` on the empty history. -/
@[simp, grind =] theorem boBestLoss_nil {nMG : ℕ} (epsJot : ℝ) :
    boBestLoss (nMG := nMG) epsJot [] = 0 := rfl
/-- Evaluation of `boBestLoss` on a singleton history. -/
@[simp, grind =] theorem boBestLoss_singleton {nMG : ℕ} (epsJot : ℝ) (p : (Fin nMG → ℝ) × ℝ) :
    boBestLoss epsJot [p] = boEvalFun p.2 epsJot := rfl

/-- Recursive `min` unfolding of `boBestLoss` when prepending to a nonempty history. -/
theorem boBestLoss_cons_ne_nil {nMG : ℕ} (epsJot : ℝ) (p : (Fin nMG → ℝ) × ℝ)
    {h : List ((Fin nMG → ℝ) × ℝ)} (hh : h ≠ []) :
    boBestLoss epsJot (p :: h) = min (boEvalFun p.2 epsJot) (boBestLoss epsJot h) := by
  cases h with | nil => exact (hh rfl).elim | cons q rest => rfl

/-- Nonnegativity of `boBestLoss` on any history list. -/
theorem boBestLoss_nonneg {nMG : ℕ} (epsJot : ℝ) :
    ∀ h : List ((Fin nMG → ℝ) × ℝ), 0 ≤ boBestLoss epsJot h
  | [] => le_rfl
  | [p] => boEvalFun_nonneg p.2 epsJot
  | p :: q :: rest => by
    rw [boBestLoss_cons_ne_nil epsJot p (List.cons_ne_nil q rest)]
    exact le_min (boEvalFun_nonneg p.2 epsJot) (boBestLoss_nonneg epsJot (q :: rest))

/-- Finite-step incumbent monotonicity under prepending a new observation to a nonempty history `h`.
-/
theorem boBestLoss_cons_le {nMG : ℕ} (epsJot : ℝ) (p : (Fin nMG → ℝ) × ℝ)
    {h : List ((Fin nMG → ℝ) × ℝ)} (hh : h ≠ []) :
    boBestLoss epsJot (p :: h) ≤ boBestLoss epsJot h := by
  rw [boBestLoss_cons_ne_nil epsJot p hh]; exact min_le_right _ _

/-- The incumbent best loss on `p :: h` is bounded above by `boEvalFun p.2 epsJot`. -/
theorem boBestLoss_cons_le_eval {nMG : ℕ} (epsJot : ℝ) (p : (Fin nMG → ℝ) × ℝ)
    (h : List ((Fin nMG → ℝ) × ℝ)) : boBestLoss epsJot (p :: h) ≤ boEvalFun p.2 epsJot := by
  cases h with
  | nil => simp
  | cons q rest =>
    rw [boBestLoss_cons_ne_nil epsJot p (List.cons_ne_nil q rest)]; exact min_le_left _ _

/-- Every recorded observation in `h` has evaluation loss at least `boBestLoss epsJot h`. -/
theorem boBestLoss_le_of_mem {nMG : ℕ} (epsJot : ℝ) :
    ∀ {h : List ((Fin nMG → ℝ) × ℝ)} {p : (Fin nMG → ℝ) × ℝ},
      p ∈ h → boBestLoss epsJot h ≤ boEvalFun p.2 epsJot
  | [], _, hp => by simp at hp
  | [q], p, hp => by simp only [List.mem_singleton] at hp; subst hp; exact le_rfl
  | q :: r :: rest, p, hp => by
    rw [boBestLoss_cons_ne_nil epsJot q (List.cons_ne_nil r rest)]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (boBestLoss_le_of_mem epsJot hmem)

/-- On any nonempty history `h`, `boBestLoss epsJot h` is attained at some observation `p ∈ h`. -/
theorem boBestLoss_exists_mem {nMG : ℕ} (epsJot : ℝ) :
    ∀ {h : List ((Fin nMG → ℝ) × ℝ)}, h ≠ [] →
      ∃ p ∈ h, boBestLoss epsJot h = boEvalFun p.2 epsJot
  | [], hh => (hh rfl).elim
  | [q], _ => ⟨q, List.mem_singleton.mpr rfl, rfl⟩
  | q :: r :: rest, _ => by
    rw [boBestLoss_cons_ne_nil epsJot q (List.cons_ne_nil r rest)]
    rcases le_total (boEvalFun q.2 epsJot) (boBestLoss epsJot (r :: rest)) with hle | hge
    · exact ⟨q, List.mem_cons_self, min_eq_left hle⟩
    · obtain ⟨p, hpMem, hpEq⟩ := boBestLoss_exists_mem epsJot (List.cons_ne_nil r rest)
      exact ⟨p, List.mem_cons_of_mem q hpMem, (min_eq_right hge).trans hpEq⟩

/-- Exact `min` formula for appending a single observation to a nonempty history `h`. -/
theorem boBestLoss_append_singleton {nMG : ℕ} (epsJot : ℝ) (p : (Fin nMG → ℝ) × ℝ) :
    ∀ {h : List ((Fin nMG → ℝ) × ℝ)}, h ≠ [] →
      boBestLoss epsJot (h ++ [p]) = min (boBestLoss epsJot h) (boEvalFun p.2 epsJot)
  | [], hh => (hh rfl).elim
  | [q], _ => rfl
  | q :: r :: rest, _ => by
    have hSubNe : r :: rest ≠ [] := List.cons_ne_nil r rest
    have hAppNe : r :: rest ++ [p] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil p [])
    change boBestLoss epsJot (q :: (r :: rest ++ [p])) =
      min (boBestLoss epsJot (q :: (r :: rest))) (boEvalFun p.2 epsJot)
    rw [boBestLoss_cons_ne_nil epsJot q hAppNe, boBestLoss_cons_ne_nil epsJot q hSubNe,
      boBestLoss_append_singleton epsJot p hSubNe, min_assoc]

/-- Finite-step incumbent monotonicity under appending a new observation to a nonempty history. -/
theorem boBestLoss_append_singleton_le {nMG : ℕ} (epsJot : ℝ) (p : (Fin nMG → ℝ) × ℝ)
    {h : List ((Fin nMG → ℝ) × ℝ)} (hh : h ≠ []) :
    boBestLoss epsJot (h ++ [p]) ≤ boBestLoss epsJot h := by
  rw [boBestLoss_append_singleton epsJot p hh]; exact min_le_left _ _

private lemma foldl_min_init {α : Type*} (f : α → ℝ) (a b : ℝ) (l : List α) :
    l.foldl (fun acc x ↦ min acc (f x)) (min a b) =
      min a (l.foldl (fun acc x ↦ min acc (f x)) b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons hd tl ih => simp only [List.foldl_cons, min_assoc]; exact ih a (min b (f hd))

/-- Equivalence between `boBestLoss` on a nonempty history `p :: h` and `List.foldl`. -/
theorem boBestLoss_eq_foldl {nMG : ℕ} (epsJot : ℝ) (p : (Fin nMG → ℝ) × ℝ) :
    ∀ h : List ((Fin nMG → ℝ) × ℝ), boBestLoss epsJot (p :: h) =
      h.foldl (fun acc q ↦ min acc (boEvalFun q.2 epsJot)) (boEvalFun p.2 epsJot)
  | [] => rfl
  | q :: rest => by
    rw [boBestLoss_cons_ne_nil epsJot p (List.cons_ne_nil q rest),
      boBestLoss_eq_foldl epsJot q rest]
    simp only [List.foldl_cons]
    exact (foldl_min_init (fun r : (Fin nMG → ℝ) × ℝ ↦ boEvalFun r.2 epsJot)
      (boEvalFun p.2 epsJot) (boEvalFun q.2 epsJot) rest).symm

/-- Single Bayesian optimization loop state update recording `(epsNew, epsEmpNew)` in `history`.
-/
@[expose] def boRecordSample {nMG nT nOS : ℕ} (s : BayesianOptState nMG nT nOS)
    (epsNew : Fin nMG → ℝ) (epsEmpNew : ℝ) : BayesianOptState nMG nT nOS :=
  { s with history := s.history ++ [(epsNew, epsEmpNew)] }
/-- Definitional unfolding of `boRecordSample`. -/
theorem boRecordSample_def {nMG nT nOS : ℕ} (s : BayesianOptState nMG nT nOS)
    (epsNew : Fin nMG → ℝ) (epsEmpNew : ℝ) :
    boRecordSample s epsNew epsEmpNew = { s with history := s.history ++ [(epsNew, epsEmpNew)] } :=
  rfl

/-- Appending an observation via `boRecordSample` preserves nonemptiness of `history`. -/
theorem boRecordSample_history_ne_nil {nMG nT nOS : ℕ} (s : BayesianOptState nMG nT nOS)
    (epsNew : Fin nMG → ℝ) (epsEmpNew : ℝ) : (boRecordSample s epsNew epsEmpNew).history ≠ [] := by
  rw [boRecordSample_def]
  exact List.append_ne_nil_of_right_ne_nil s.history (List.cons_ne_nil (epsNew, epsEmpNew) [])

/-- One-step incumbent loss monotonicity for `boRecordSample` from any nonempty initial history. -/
theorem boRecordSample_bestLoss_le {nMG nT nOS : ℕ} (epsJot : ℝ)
    (s : BayesianOptState nMG nT nOS) (hs : s.history ≠ [])
    (epsNew : Fin nMG → ℝ) (epsEmpNew : ℝ) :
    boBestLoss epsJot (boRecordSample s epsNew epsEmpNew).history ≤
      boBestLoss epsJot s.history := by
  rw [boRecordSample_def s epsNew epsEmpNew]
  exact boBestLoss_append_singleton_le epsJot (epsNew, epsEmpNew) hs

end ExpectedImprovementAndLoop

/-! ### 4. Grid-search partition spacing -/

section GridSearch

/-- `m`-th discrete grid-search point `ε^{jot}/N_{MG} + m * d` across `nSch` grid points on
`[ε^{jot}/N_{MG}, ε^{jot}]`. -/
@[expose] noncomputable def boGridPoint (epsJot : ℝ) (nMG nSch : ℕ) (m : ℕ) : ℝ :=
  epsJot / (nMG : ℝ) + (m : ℝ) * boGridStep epsJot nMG nSch

/-- Definitional unfolding of `boGridPoint`. -/
theorem boGridPoint_def (epsJot : ℝ) (nMG nSch : ℕ) (m : ℕ) :
    boGridPoint epsJot nMG nSch m =
      epsJot / (nMG : ℝ) + (m : ℝ) * boGridStep epsJot nMG nSch := rfl

/-- Initial grid-search point `m = 0` equals the Bonferroni lower endpoint `epsJot / nMG`. -/
@[simp, grind =]
theorem boGridPoint_zero (epsJot : ℝ) (nMG nSch : ℕ) :
    boGridPoint epsJot nMG nSch 0 = epsJot / (nMG : ℝ) := by
  rw [boGridPoint_def, Nat.cast_zero, zero_mul, add_zero]

/-- Constant step identity between consecutive grid-search points. -/
theorem boGridPoint_succ (epsJot : ℝ) (nMG nSch m : ℕ) :
    boGridPoint epsJot nMG nSch (m + 1) =
      boGridPoint epsJot nMG nSch m + boGridStep epsJot nMG nSch := by
  rw [boGridPoint_def, boGridPoint_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Nonnegativity of `boGridStep` whenever `0 < nMG`, `1 < nSch`, and `0 ≤ epsJot`. -/
theorem boGridStep_nonneg {epsJot : ℝ} {nMG nSch : ℕ}
    (hnMG : 0 < nMG) (hnSch : 1 < nSch) (heps : 0 ≤ epsJot) :
    0 ≤ boGridStep epsJot nMG nSch := by
  rw [boGridStep_def]
  have hnMG_ge : (1 : ℝ) ≤ (nMG : ℝ) := by exact_mod_cast hnMG
  have hnSch_gt : (0 : ℝ) < (nSch : ℝ) - 1 := by
    have hlt : (1 : ℝ) < (nSch : ℝ) := by exact_mod_cast hnSch
    linarith
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hnMG_ge) heps)
    (mul_pos (by linarith) hnSch_gt).le

/-- Strict positivity of `boGridStep` whenever `1 < nMG`, `1 < nSch`, and `0 < epsJot`. -/
theorem boGridStep_pos {epsJot : ℝ} {nMG nSch : ℕ}
    (hnMG : 1 < nMG) (hnSch : 1 < nSch) (heps : 0 < epsJot) :
    0 < boGridStep epsJot nMG nSch := by
  rw [boGridStep_def]
  have hnMG_gt : (1 : ℝ) < (nMG : ℝ) := by exact_mod_cast hnMG
  have hnSch_gt : (1 : ℝ) < (nSch : ℝ) := by exact_mod_cast hnSch
  exact div_pos (mul_pos (by linarith) heps) (mul_pos (by linarith) (by linarith))

/-- Terminal grid-search point `m = nSch - 1` equals the upper endpoint `epsJot` for all
`0 < nMG` and `1 < nSch`. -/
theorem boGridPoint_last (epsJot : ℝ) {nMG nSch : ℕ} (hnMG : 0 < nMG) (hnSch : 1 < nSch) :
    boGridPoint epsJot nMG nSch (nSch - 1) = epsJot := by
  rw [boGridPoint_def, boGridStep_def]
  have hSubCast : ((nSch - 1 : ℕ) : ℝ) = (nSch : ℝ) - 1 := by
    rw [Nat.cast_sub (le_of_lt hnSch), Nat.cast_one]
  have hnMG_ne : (nMG : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnMG.ne'
  have hnSch_ne : (nSch : ℝ) - 1 ≠ 0 := by
    have hlt : (1 : ℝ) < (nSch : ℝ) := by exact_mod_cast hnSch
    linarith
  rw [hSubCast]
  field_simp [hnMG_ne, hnSch_ne]
  ring

/-- Every discrete grid-search point `m ≤ nSch - 1` lies inside the exploration interval
`epsIndRange epsJot nMG` when `0 < nMG`, `1 < nSch`, and `0 ≤ epsJot`. -/
theorem boGridPoint_mem_epsIndRange {epsJot : ℝ} {nMG nSch m : ℕ}
    (hnMG : 0 < nMG) (hnSch : 1 < nSch) (heps : 0 ≤ epsJot) (hm : m ≤ nSch - 1) :
    boGridPoint epsJot nMG nSch m ∈ epsIndRange epsJot nMG := by
  rw [mem_epsIndRange_iff]
  have hStep : 0 ≤ boGridStep epsJot nMG nSch := boGridStep_nonneg hnMG hnSch heps
  have hmCast : (m : ℝ) ≤ ((nSch - 1 : ℕ) : ℝ) := by exact_mod_cast hm
  constructor
  · rw [boGridPoint_def]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hStep)
  · calc
      boGridPoint epsJot nMG nSch m
          = epsJot / (nMG : ℝ) + (m : ℝ) * boGridStep epsJot nMG nSch := boGridPoint_def _ _ _ _
      _ ≤ epsJot / (nMG : ℝ) + ((nSch - 1 : ℕ) : ℝ) * boGridStep epsJot nMG nSch :=
        add_le_add_right (mul_le_mul_of_nonneg_right hmCast hStep) _
      _ = boGridPoint epsJot nMG nSch (nSch - 1) := (boGridPoint_def _ _ _ _).symm
      _ = epsJot := boGridPoint_last epsJot hnMG hnSch

/-- Strict monotonicity of `m ↦ boGridPoint epsJot nMG nSch m` whenever
`0 < epsJot`, `1 < nMG`, and `1 < nSch`. -/
theorem boGridPoint_strictMono {epsJot : ℝ} {nMG nSch : ℕ}
    (heps : 0 < epsJot) (hnMG : 1 < nMG) (hnSch : 1 < nSch) :
    StrictMono (boGridPoint epsJot nMG nSch) := by
  intro m₁ m₂ hlt
  rw [boGridPoint_def, boGridPoint_def]
  have hCast : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hlt
  linarith [mul_lt_mul_of_pos_right hCast (boGridStep_pos hnMG hnSch heps)]

/-- Monotonicity of `m ↦ boGridPoint epsJot nMG nSch m` for `0 ≤ epsJot`, `0 < nMG`, and
`1 < nSch`. -/
theorem boGridPoint_mono {epsJot : ℝ} {nMG nSch : ℕ}
    (heps : 0 ≤ epsJot) (hnMG : 0 < nMG) (hnSch : 1 < nSch) :
    Monotone (boGridPoint epsJot nMG nSch) := by
  intro m₁ m₂ hle
  rw [boGridPoint_def, boGridPoint_def]
  have hCast : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hle
  linarith [mul_le_mul_of_nonneg_right hCast (boGridStep_nonneg hnMG hnSch heps)]

end GridSearch

/-! ### 5. Non-vacuity and benchmark witnesses -/

section Witnesses

private noncomputable abbrev witnessMarket : MarketSpec where
  nB := 3; nLN := 2; nK := 1; nJ := 1; nMG := 2; nT := 1; nS := 1
  Bbus := 1; Bline := Matrix.of fun _ _ ↦ 1
  Cg := Matrix.of fun _ _ ↦ 1; Cl := Matrix.of fun _ _ ↦ 1; Cmg := Matrix.of fun _ _ ↦ 1
  mgCostquad := fun _ ↦ 1; mgCostRes := fun _ ↦ 5
  genCostQuad := fun _ ↦ 1; genCostRes := fun _ ↦ 15; voll := fun _ ↦ 1
  genCap := fun _ _ ↦ 10; netLoad := fun _ _ ↦ 2; mgNetLoad := fun _ _ ↦ 2
  resReq := fun _ ↦ 1; lineLimit := fun _ ↦ 10
  psMin := 0; psMax := 3; gamma := 0.5; rFupMax := 1.5; dt := 0.5; nu := 0.035; epsJot := 0.2
  samples := fun _ ↦ WithLp.toLp 1 (fun _ ↦ 0)

private lemma witnessMarket_wellPosed : IsWellPosedMarket witnessMarket := by
  rw [isWellPosedMarket_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, isUnit_one⟩

private noncomputable def witnessInnerKernel (x y : Fin 2 → ℝ) : ℝ :=
  ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ

private lemma isCovarianceKernel_witnessInnerKernel :
    ProbabilityTheory.IsCovarianceKernel witnessInnerKernel :=
  ProbabilityTheory.isCovarianceKernel_inner (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 x)

private lemma witnessGram_posDef :
    (boGramMatrix witnessInnerKernel ![
      (![0.1, 0.2] : Fin 2 → ℝ), (![0.2, 0.1] : Fin 2 → ℝ)]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.ext fun i j ↦ by
      simp [boGramMatrix_apply, witnessInnerKernel, real_inner_comm])
    fun v hv ↦ ?_
  have hQuad :
      star v ⬝ᵥ (boGramMatrix witnessInnerKernel ![
        (![0.1, 0.2] : Fin 2 → ℝ), (![0.2, 0.1] : Fin 2 → ℝ)] *ᵥ v) =
        (1 / 100 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) + (4 / 100 : ℝ) * (v 0 + v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, boGramMatrix_apply,
      witnessInnerKernel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hvNe : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hZero; push Not at hZero
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hZero.1; exact hZero.2])
  have hSqPos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases hvNe with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  rw [hQuad]
  linarith [sq_nonneg (v 0 + v 1)]

/-- Concrete non-vacuity witness on a well-posed 2-microgrid market (`epsJot = 0.2`,
`rFupMax = 1.5`, `dt = 0.5`, `nSch = 20`) verifying:
1. Non-degenerate out-of-sample empirical joint violation rate `1 / 5 = 0.2` (zero evaluation
   loss and feasible for `IsSampleJCCFeasible`).
2. Well-posed Gaussian process surrogates (`IsWellPosedGaussianSurrogate`) on two distinct
   training points in `boExplorationBox`, with exact training-site interpolation
   (`boPredMean = y 0`, `boPredVar = 0`) and strict positivity of `boPredVar` and
   `boExpectedImprovement` at an unseen interior point.
3. Attainment of `IsBOAcquisitionMaximizer` on `boExplorationBox`, strict incumbent decrease of
   `boBestLoss`, and exact grid-search endpoints on `epsIndRange 0.2 2 = [0.1, 0.2]`. -/
theorem exists_nontrivial_bo_surrogate_and_grid_witness :
    ∃ (M : MarketSpec) (osSamples : Fin 5 → PiLp 1 (fun _ : Fin M.nT ↦ ℝ))
      (Rup : Fin M.nMG → Fin M.nT → ℝ) (xs : Fin 2 → (Fin M.nMG → ℝ))
      (K₀ K : (Fin M.nMG → ℝ) → (Fin M.nMG → ℝ) → ℝ)
      (y : Fin 2 → ℝ) (μ : (Fin M.nMG → ℝ) → ℝ) (xNew : Fin M.nMG → ℝ),
      IsWellPosedMarket M ∧ M.epsJot = 0.2 ∧ M.nMG = 2 ∧
      empiricalJointViolationRate M osSamples Rup = 0.2 ∧
      boEvalFun (empiricalJointViolationRate M osSamples Rup) M.epsJot = 0 ∧
      ChanceConstrained.IsSampleJCCFeasible (contractViolationFun M) osSamples M.epsJot Rup ∧
      IsWellPosedGaussianSurrogate K₀ xs ∧
      (xs 0 ∈ boExplorationBox M ∧ xs 1 ∈ boExplorationBox M) ∧
      boPredMean μ K₀ xs y (fun _ : Fin 1 ↦ xs 0) 0 = y 0 ∧
      boPredVar K₀ xs (xs 0) = 0 ∧
      IsWellPosedGaussianSurrogate K xs ∧
      0 < boPredVar K xs xNew ∧
      0 < boExpectedImprovement 0.10
        (boPredMean μ K xs y (fun _ : Fin 1 ↦ xNew) 0) (boPredStd K xs xNew) ∧
      (∃ epsStar, IsBOAcquisitionMaximizer M 0.10
        (fun eps ↦ boPredMean μ K₀ xs y (fun _ : Fin 1 ↦ eps) 0) (boPredStd K₀ xs) epsStar) ∧
      boBestLoss M.epsJot [(xs 1, 0.25), (xs 0, 0.10)] < boBestLoss M.epsJot [(xs 0, 0.10)] ∧
      boGridPoint M.epsJot M.nMG 20 0 = 0.1 ∧
      boGridPoint M.epsJot M.nMG 20 19 = 0.2 ∧
      boGridPoint M.epsJot M.nMG 20 10 ∈ epsIndRange M.epsJot M.nMG := by
  let osSamples : Fin 5 → PiLp 1 (fun _ : Fin witnessMarket.nT ↦ ℝ) :=
    ![WithLp.toLp 1 ![2.0], WithLp.toLp 1 ![0.5], WithLp.toLp 1 ![0.0],
      WithLp.toLp 1 ![-1.0], WithLp.toLp 1 ![1.0]]
  let Rup : Fin witnessMarket.nMG → Fin witnessMarket.nT → ℝ := fun _ _ ↦ 2.0
  let xs : Fin 2 → (Fin witnessMarket.nMG → ℝ) := ![![0.1, 0.2], ![0.2, 0.1]]
  let K : (Fin witnessMarket.nMG → ℝ) → (Fin witnessMarket.nMG → ℝ) → ℝ :=
    fun x y ↦ witnessInnerKernel x y + if x = y then 0.01 else 0
  let y : Fin 2 → ℝ := ![0.10, 0.25]
  let μ : (Fin witnessMarket.nMG → ℝ) → ℝ := fun _ ↦ 0.1
  let xNew : Fin witnessMarket.nMG → ℝ := ![0.15, 0.15]
  have hRate : empiricalJointViolationRate witnessMarket osSamples Rup = 0.2 := by
    rw [empiricalJointViolationRate_eq_sum_indicator, Fin.sum_univ_five]
    simp [Rup, osSamples, underDeliveredReserve_apply]
    norm_num
  have hSurrBase : IsWellPosedGaussianSurrogate witnessInnerKernel xs :=
    ⟨isCovarianceKernel_witnessInnerKernel, witnessGram_posDef⟩
  have hKdiagCov :
      ProbabilityTheory.IsCovarianceKernel
        (fun a b : Fin 2 → ℝ ↦ if a = b then (0.01 : ℝ) else 0) := by
    intro I
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by by_cases hij : (i : Fin 2 → ℝ) = j <;> simp [eq_comm])
      fun v ↦ ?_
    have hSum :
        star v ⬝ᵥ
            ((Matrix.of fun i j : I ↦ if (i : Fin 2 → ℝ) = j then (0.01 : ℝ) else 0) *ᵥ v) =
          (0.01 : ℝ) * ∑ i : I, v i ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji
        have hVal : (i : Fin 2 → ℝ) ≠ (j : Fin 2 → ℝ) := fun h ↦ hji (Subtype.ext h).symm
        simp [hVal]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hSum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hKCov : ProbabilityTheory.IsCovarianceKernel K :=
    isCovarianceKernel_witnessInnerKernel.add hKdiagCov
  have hKAugEq :
      boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xNew)) =
        ProbabilityTheory.nuggetMatrix
          (boGramMatrix witnessInnerKernel (Sum.elim xs (fun _ : Fin 1 ↦ xNew)))
          ((0.1 : ℝ) ^ 2) := by
    have hNe01 : xs 0 ≠ xs 1 := fun h ↦ by have h0 := congrFun h 0; norm_num [xs] at h0
    have hNe0P : xs 0 ≠ xNew := fun h ↦ by have h0 := congrFun h 0; norm_num [xs, xNew] at h0
    have hNe1P : xs 1 ≠ xNew := fun h ↦ by have h0 := congrFun h 0; norm_num [xs, xNew] at h0
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · fin_cases a <;> fin_cases b <;>
        simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K, hNe01, hNe01.symm] <;>
        norm_num
    · obtain rfl := Fin.eq_zero b
      fin_cases a <;>
        simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K, hNe0P, hNe1P]
    · obtain rfl := Fin.eq_zero a
      fin_cases b <;>
        simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K, hNe0P.symm, hNe1P.symm]
    · obtain rfl := Fin.eq_zero a
      obtain rfl := Fin.eq_zero b
      simp [boGramMatrix_apply, ProbabilityTheory.nuggetMatrix_apply, K]
      norm_num
  have hKAugPd : (boGramMatrix K (Sum.elim xs (fun _ : Fin 1 ↦ xNew))).PosDef := by
    rw [hKAugEq]
    exact posDef_nuggetGramMatrix isCovarianceKernel_witnessInnerKernel (by norm_num)
  have hSurrK : IsWellPosedGaussianSurrogate K xs :=
    ⟨hKCov, posDef_gramMatrix_of_aug_posDef hKAugPd⟩
  have hDiagCont : Continuous fun x : Fin 2 → ℝ ↦ witnessInnerKernel x x := by
    have hEq : (fun x : Fin 2 → ℝ ↦ witnessInnerKernel x x) =
        fun x ↦ x 0 * x 0 + x 1 * x 1 := funext fun x ↦ by
      simp only [witnessInnerKernel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two]
    rw [hEq]; fun_prop
  have hSliceCont : ∀ j : Fin 2, Continuous fun x : Fin 2 → ℝ ↦ witnessInnerKernel x (xs j) :=
    fun j ↦ by
    have hEq : (fun x : Fin 2 → ℝ ↦ witnessInnerKernel x (xs j)) =
        fun x ↦ xs j 0 * x 0 + xs j 1 * x 1 := funext fun x ↦ by
      simp only [witnessInnerKernel, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two]
    rw [hEq]; fun_prop
  have hMax := exists_gpSurrogate_boAcquisitionMaximizer witnessMarket_wellPosed 0.10 (μ := μ)
    y hSurrBase continuous_const hDiagCont hSliceCont
  refine ⟨witnessMarket, osSamples, Rup, xs, witnessInnerKernel, K, y, μ, xNew,
    witnessMarket_wellPosed, rfl, rfl, hRate, ?_, ?_, hSurrBase, ⟨?_, ?_⟩,
    boPredMean_single_obs_eq hSurrBase y 0, boPredVar_obs_eq_zero hSurrBase 0,
    hSurrK, boPredVar_pos_of_posDef hKAugPd,
    boExpectedImprovement_pos_of_pos _ _ (boPredStd_pos_of_posDef hKAugPd),
    ⟨hMax.choose, hMax.choose_spec.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [hRate, boEvalFun_eq_zero_iff]
  · rw [← empiricalJointViolationRate_le_epsJot_iff witnessMarket (by norm_num) osSamples Rup,
      hRate]
  · rw [mem_boExplorationBox_iff]; intro i; rw [mem_epsIndRange_iff]
    fin_cases i <;> simp [xs] <;> norm_num
  · rw [mem_boExplorationBox_iff]; intro i; rw [mem_epsIndRange_iff]
    fin_cases i <;> simp [xs] <;> norm_num
  · rw [boBestLoss_cons_ne_nil 0.2 (xs 1, 0.25) (List.cons_ne_nil _ _),
      boBestLoss_singleton, boEvalFun_apply, boEvalFun_apply]
    norm_num
  · rw [boGridPoint_zero]; norm_num
  · rw [show (19 : ℕ) = 20 - 1 from rfl, boGridPoint_last 0.2 (by norm_num) (by norm_num)]
  · exact boGridPoint_mem_epsIndRange (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2306_12644
