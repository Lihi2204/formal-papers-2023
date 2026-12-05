module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassidy K. Buhler, Hande Y. Benson,
   "Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
   Sparsification", arXiv:2306.12639 (v1), https://arxiv.org/abs/2306.12639v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Estimation.Empirical.SampleMoments
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Probability.Moments.Variance

/-!
# Markowitz Mean–Variance Model, Efficient Frontier Convergence, and Dimension Reduction

This module formalizes the mathematical portfolio optimization framework from Sections 1 and 3 of
Buhler and Benson, *"Efficient Solution of Portfolio Optimization Problems via Dimension Reduction
and Sparsification"* (`arXiv:2306.12639v1`):

1. **Asset returns and sample/population covariance matrices**: `returnsMatrix`,
   `portfolioReturnVec`, `expectedReturn`, `portfolioVariance`, `sampleMeanReturns`,
   `deviationMatrix`, `deviationGram`, `popCovMatrix` (`:= Statistics.sampleCovMatrix`), and
   `sampleCovMatrix` (`:= Statistics.unbiasedSampleCovMatrix`), proved symmetric and positive
   semidefinite and linked directly to `PaperLib.Statistics.Estimation.Empirical.SampleMoments` and
   `ProbabilityTheory.sampleVariance`, together with Equation (3) probabilistic expectation and
   variance identities (`expectedReturn_eq_integral_portfolioReturn`,
   `portfolioVariance_eq_variance_portfolioReturn`, `posSemidef_probCovMatrix`).
2. **Markowitz convex quadratic program**: `markowitzObj`, `IsMarkowitzOptimal`, `markowitzVal`,
   `IsFrontierAsset`, and `frontierTarget`, with concavity (`PosSemidef`), strict concavity
   (`PosDef`), existence, uniqueness, positive covariance rescaling, and quadratic-programming
   correspondence with `Optimization.qpObj`.
3. **Efficient frontier monotonicity and minimum-risk convergence**: `minPortfolioRisk`
   (`= Optimization.stqpVal Σ`), `IsMinRiskOptimal`, `actualReturn`, frontier monotonicity in
   risk aversion `λ`, the exact `O(1/λ)` variance-gap bound
   `portfolioVariance_sub_minRisk_le`, finite `maxLambda` $\epsilon$-guarantees
   `exists_maxLambda_risk_gap_lt`, and asymptotic convergence `tendsto_portfolioVariance_atTop`.
4. **Dimension reduction invariance**: `reducedMean`, `reducedCov`, `embedPortfolio`, and
   `restrictPortfolio`, proving exact optimal-value and optimizer preservation whenever the active
   support lies inside the predicted subset `S` and strict suboptimality when an active asset is
   omitted under strict convexity.

## Main declarations

- `returnsMatrix`, `portfolioReturnVec`, `expectedReturn`, `portfolioVariance`,
  `sampleMeanReturns`, `deviationMatrix`, `deviationGram`, `popCovMatrix`, `sampleCovMatrix`.
- `posSemidef_deviationGram`, `posSemidef_popCovMatrix`, `posSemidef_sampleCovMatrix`,
  `portfolioVariance_popCovMatrix_eq_sampleVariance`,
  `expectedReturn_eq_integral_portfolioReturn`, `portfolioVariance_eq_variance_portfolioReturn`,
  `posSemidef_probCovMatrix`.
- `markowitzObj`, `IsMarkowitzOptimal`, `markowitzVal`, `IsFrontierAsset`, `frontierTarget`,
  `frontierTarget_eq_zero_iff_forall`, `exists_isMarkowitzOptimal`, `eq_of_isMarkowitzOptimal`,
  `existsUnique_isMarkowitzOptimal`, `isMarkowitzOptimal_smul_cov`,
  `isMarkowitzOptimal_iff_returnPenalty`, `markowitzObj_eq_neg_qpObj`.
- `minPortfolioRisk`, `IsMinRiskOptimal`, `actualReturn`, `efficientFrontier_mono_of_lt`,
  `portfolioVariance_sub_minRisk_le`, `exists_maxLambda_risk_gap_lt`,
  `tendsto_portfolioVariance_atTop`.
- `reducedMean`, `reducedCov`, `embedPortfolio`, `restrictPortfolio`, `markowitzVal_reduced_le`,
  `markowitzVal_reduced_eq_of_support_subset`, `markowitzVal_reduced_lt_of_omitted_active`.

## Source correspondence

- `main.tex` (`arXiv:2306.12639v1`), Section
  (Equations (1)–(4), dimension reduction, and Equation (5) in Section ),
  Section  (Equation (8)  and `\lambda_{\max}` convergence), and
  Section  (actual portfolio return).

## Source notes

Equation (1) (`main.tex` line 227) prints $p_{t-1,t}$ in the numerator for $p_{t-1,j}$; we use the
intended percentage-change definition `(P t.succ j - P t.castSucc j) / P t.castSucc j` consistent
with Appendix A.2 and Section 3. See `Papers/arxiv_2306_12639/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace ProbabilityTheory

/-- Finite probability distribution predicate on `ι → ℝ`: entrywise nonnegative and summing to `1`.
-/
def IsProbDist {ι : Type*} [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

lemma isProbDist_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    IsProbDist w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

lemma IsProbDist.nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) (i : ι) :
    0 ≤ w i :=
  hw.1 i

lemma IsProbDist.sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    ∑ i, w i = 1 :=
  hw.2

lemma IsProbDist.nonempty {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := hw.2
  simp at hsum

end ProbabilityTheory

namespace Optimization

open Matrix

/-- Standard probability simplex `{w : ι → ℝ | IsProbDist w}`. -/
def piStdSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | ProbabilityTheory.IsProbDist w}

lemma mem_piStdSimplex_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    w ∈ piStdSimplex ι ↔ ProbabilityTheory.IsProbDist w :=
  Iff.rfl

lemma single_mem_piStdSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Pi.single i (1 : ℝ) : ι → ℝ) ∈ piStdSimplex ι := by
  rw [mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma nonempty_piStdSimplex {ι : Type*} [Fintype ι] [Nonempty ι] :
    (piStdSimplex ι).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 1, single_mem_piStdSimplex i⟩

lemma convex_piStdSimplex {ι : Type*} [Fintype ι] : Convex ℝ (piStdSimplex ι) := by
  intro x hx y hy a b ha hb hab
  rw [mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

lemma isCompact_piStdSimplex {ι : Type*} [Fintype ι] : IsCompact (piStdSimplex ι) := by
  have hsub : piStdSimplex ι ⊆ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    rw [mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff] at hw
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : ι, w j :=
          Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2
  have hclosed : IsClosed (piStdSimplex ι) := by
    have heq : piStdSimplex ι =
        (⋂ i : ι, {w : ι → ℝ | 0 ≤ w i}) ∩ {w : ι → ℝ | ∑ i : ι, w i = 1} := by
      ext w
      simp [mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Optimal value of the standard quadratic program `min {w ⬝ᵥ (Q *ᵥ w) | w ∈ piStdSimplex ι}`. -/
noncomputable def stqpVal {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun w : ι → ℝ ↦ w ⬝ᵥ (Q *ᵥ w)) '' piStdSimplex ι)

lemma exists_isMinOn_quadForm_piStdSimplex {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : Matrix ι ι ℝ) :
    ∃ w ∈ piStdSimplex ι, IsMinOn (fun w : ι → ℝ ↦ w ⬝ᵥ (Q *ᵥ w)) (piStdSimplex ι) w := by
  have hcont : Continuous (fun w : ι → ℝ ↦ w ⬝ᵥ (Q *ᵥ w)) := by
    change Continuous (fun w : ι → ℝ ↦ ∑ i : ι, w i * ∑ j : ι, Q i j * w j)
    fun_prop
  exact isCompact_piStdSimplex.exists_isMinOn nonempty_piStdSimplex hcont.continuousOn

lemma stqpVal_le {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) {w : ι → ℝ}
    (hw : w ∈ piStdSimplex ι) : stqpVal Q ≤ w ⬝ᵥ (Q *ᵥ w) := by
  have hcont : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ (Q *ᵥ v)) := by
    change Continuous (fun v : ι → ℝ ↦ ∑ i : ι, v i * ∑ j : ι, Q i j * v j)
    fun_prop
  exact csInf_le (isCompact_piStdSimplex.image hcont).bddBelow ⟨w, hw, rfl⟩

lemma stqpVal_eq_of_isMinOn {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} {w : ι → ℝ}
    (hw : w ∈ piStdSimplex ι)
    (hmin : IsMinOn (fun v : ι → ℝ ↦ v ⬝ᵥ (Q *ᵥ v)) (piStdSimplex ι) w) :
    stqpVal Q = w ⬝ᵥ (Q *ᵥ w) := by
  refine le_antisymm (stqpVal_le Q hw) ?_
  refine le_csInf ⟨_, ⟨w, hw, rfl⟩⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hmin hv

end Optimization

namespace Papers.arxiv_2306_12639

open Matrix Optimization ProbabilityTheory PaperLib

/-! ### 1. Returns, Deviations, and Covariance Matrices -/

section ReturnsAndCovariance

/-- Daily percentage return matrix `X : Matrix (Fin m) ι ℝ` computed from closing prices
`P : Matrix (Fin (m + 1)) ι ℝ` via `(P t.succ j - P t.castSucc j) / P t.castSucc j`. -/
noncomputable def returnsMatrix {m : ℕ} {ι : Type*} (P : Matrix (Fin (m + 1)) ι ℝ) :
    Matrix (Fin m) ι ℝ :=
  Matrix.of fun t j ↦ (P t.succ j - P t.castSucc j) / P t.castSucc j

lemma returnsMatrix_def {m : ℕ} {ι : Type*} (P : Matrix (Fin (m + 1)) ι ℝ) :
    returnsMatrix P = Matrix.of fun t j ↦ (P t.succ j - P t.castSucc j) / P t.castSucc j :=
  rfl

@[simp, grind =]
lemma returnsMatrix_apply {m : ℕ} {ι : Type*} (P : Matrix (Fin (m + 1)) ι ℝ)
    (t : Fin m) (j : ι) :
    returnsMatrix P t j = (P t.succ j - P t.castSucc j) / P t.castSucc j :=
  rfl

/-- Price transition identity `(1 + returnsMatrix P t j) * P t.castSucc j = P t.succ j` whenever
`P t.castSucc j ≠ 0`. -/
theorem one_add_returnsMatrix_mul {m : ℕ} {ι : Type*} (P : Matrix (Fin (m + 1)) ι ℝ)
    {t : Fin m} {j : ι} (hP : P t.castSucc j ≠ 0) :
    (1 + returnsMatrix P t j) * P t.castSucc j = P t.succ j := by
  rw [returnsMatrix_apply, add_mul, one_mul, div_mul_cancel₀ _ hP]
  ring

/-- Vector of historical portfolio returns `R = X *ᵥ w` across periods `τ`. -/
def portfolioReturnVec {τ ι : Type*} [Fintype ι] (X : Matrix τ ι ℝ) (w : ι → ℝ) : τ → ℝ :=
  X *ᵥ w

lemma portfolioReturnVec_def {τ ι : Type*} [Fintype ι] (X : Matrix τ ι ℝ) (w : ι → ℝ) :
    portfolioReturnVec X w = X *ᵥ w :=
  rfl

@[simp, grind =]
lemma portfolioReturnVec_apply {τ ι : Type*} [Fintype ι] (X : Matrix τ ι ℝ) (w : ι → ℝ)
    (t : τ) : portfolioReturnVec X w t = ∑ j : ι, X t j * w j :=
  rfl

/-- Expected portfolio return `μ ⬝ᵥ w`. -/
def expectedReturn {ι : Type*} [Fintype ι] (μ w : ι → ℝ) : ℝ :=
  μ ⬝ᵥ w

lemma expectedReturn_def {ι : Type*} [Fintype ι] (μ w : ι → ℝ) :
    expectedReturn μ w = μ ⬝ᵥ w :=
  rfl

@[simp, grind =]
lemma expectedReturn_apply {ι : Type*} [Fintype ι] (μ w : ι → ℝ) :
    expectedReturn μ w = ∑ j : ι, μ j * w j :=
  rfl

/-- Portfolio return variance `w ⬝ᵥ (cov *ᵥ w)`. -/
def portfolioVariance {ι : Type*} [Fintype ι] (cov : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  w ⬝ᵥ (cov *ᵥ w)

lemma portfolioVariance_def {ι : Type*} [Fintype ι] (cov : Matrix ι ι ℝ) (w : ι → ℝ) :
    portfolioVariance cov w = w ⬝ᵥ (cov *ᵥ w) :=
  rfl

@[simp, grind =]
lemma portfolioVariance_zero {ι : Type*} [Fintype ι] (cov : Matrix ι ι ℝ) :
    portfolioVariance cov 0 = 0 := by
  simp [portfolioVariance_def]

/-- Scaling rule `portfolioVariance (c • cov) w = c * portfolioVariance cov w`. -/
theorem portfolioVariance_smul {ι : Type*} [Fintype ι] (c : ℝ) (cov : Matrix ι ι ℝ)
    (w : ι → ℝ) : portfolioVariance (c • cov) w = c * portfolioVariance cov w := by
  simp [portfolioVariance_def, Matrix.smul_mulVec, dotProduct_smul]

/-- Empirical mean return of stock `j` across periods `τ`, via `ProbabilityTheory.sampleMean`. -/
noncomputable def sampleMeanReturns {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (j : ι) : ℝ :=
  ProbabilityTheory.sampleMean (fun t ↦ X t j)

lemma sampleMeanReturns_def {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (j : ι) :
    sampleMeanReturns X j = ProbabilityTheory.sampleMean (fun t ↦ X t j) :=
  rfl

@[simp, grind =]
lemma sampleMeanReturns_apply {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (j : ι) :
    sampleMeanReturns X j = (∑ t : τ, X t j) / (Fintype.card τ : ℝ) :=
  rfl

/-- Centered return deviation matrix `A = X - \bar{X}` whose `j`-th column is
`ProbabilityTheory.centerVec (fun t ↦ X t j)`. -/
noncomputable def deviationMatrix {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) : Matrix τ ι ℝ :=
  Matrix.of fun t j ↦ ProbabilityTheory.centerVec (fun t' ↦ X t' j) t

lemma deviationMatrix_def {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) :
    deviationMatrix X = Matrix.of fun t j ↦ ProbabilityTheory.centerVec (fun t' ↦ X t' j) t :=
  rfl

@[simp, grind =]
lemma deviationMatrix_apply {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (t : τ) (j : ι) :
    deviationMatrix X t j = X t j - sampleMeanReturns X j :=
  rfl

/-- Every column of `deviationMatrix X` sums to zero. -/
theorem deviationMatrix_col_sum_eq_zero {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (j : ι) :
    ∑ t : τ, deviationMatrix X t j = 0 :=
  ProbabilityTheory.sum_centerVec (fun t' ↦ X t' j)

/-- Unnormalized Gram covariance matrix `Aᵀ * A` of the centered returns `A = deviationMatrix X`.
-/
noncomputable def deviationGram {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) : Matrix ι ι ℝ :=
  (deviationMatrix X)ᵀ * deviationMatrix X

lemma deviationGram_def {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) :
    deviationGram X = (deviationMatrix X)ᵀ * deviationMatrix X :=
  rfl

@[simp, grind =]
lemma deviationGram_apply {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (i j : ι) :
    deviationGram X i j = ∑ t : τ, deviationMatrix X t i * deviationMatrix X t j :=
  Matrix.mul_apply

/-- Population-normalized covariance matrix of returns `X`, defined via
`Statistics.sampleCovMatrix (fun t j ↦ X t j)`. -/
noncomputable def popCovMatrix {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) : Matrix ι ι ℝ :=
  Statistics.sampleCovMatrix (fun t j ↦ X t j)

lemma popCovMatrix_def {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) :
    popCovMatrix X = Statistics.sampleCovMatrix (fun t j ↦ X t j) :=
  rfl

@[simp, grind =]
lemma popCovMatrix_apply {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (i j : ι) :
    popCovMatrix X i j =
      (∑ t : τ, deviationMatrix X t i * deviationMatrix X t j) / (Fintype.card τ : ℝ) := by
  rw [popCovMatrix_def, Statistics.sampleCovMatrix_apply, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [deviationMatrix_apply, Statistics.vecSampleMean_pi_apply,
    Statistics.vecSampleMean_eq_prob_sampleMean]

/-- Diagonal entries of `popCovMatrix X` equal `ProbabilityTheory.sampleVariance`. -/
theorem popCovMatrix_apply_self {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (i : ι) :
    popCovMatrix X i i = ProbabilityTheory.sampleVariance (fun t ↦ X t i) := by
  rw [popCovMatrix_def, Statistics.sampleCovMatrix_diag,
    Statistics.sampleVariance_eq_prob_sampleVariance]

/-- Bessel-corrected sample covariance matrix of returns `X`, defined via
`Statistics.unbiasedSampleCovMatrix (fun t j ↦ X t j)`. -/
noncomputable def sampleCovMatrix {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) : Matrix ι ι ℝ :=
  Statistics.unbiasedSampleCovMatrix (fun t j ↦ X t j)

lemma sampleCovMatrix_def {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) :
    sampleCovMatrix X = Statistics.unbiasedSampleCovMatrix (fun t j ↦ X t j) :=
  rfl

@[simp, grind =]
lemma sampleCovMatrix_apply {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) (i j : ι) :
    sampleCovMatrix X i j =
      (∑ t : τ, deviationMatrix X t i * deviationMatrix X t j) /
        ((Fintype.card τ - 1 : ℕ) : ℝ) := by
  rcases isEmpty_or_nonempty τ with hemp | hne
  · simp [sampleCovMatrix_def]
  · have h1 : 1 ≤ Fintype.card τ := Fintype.card_pos
    rw [sampleCovMatrix_def, Statistics.unbiasedSampleCovMatrix_apply, Nat.cast_sub h1,
      Nat.cast_one, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [deviationMatrix_apply, Statistics.vecSampleMean_pi_apply,
      Statistics.vecSampleMean_eq_prob_sampleMean]

/-- Scaling relation between `popCovMatrix X` and `deviationGram X`. -/
theorem popCovMatrix_eq_smul_deviationGram {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) :
    popCovMatrix X = (Fintype.card τ : ℝ)⁻¹ • deviationGram X := by
  ext i j
  simp [popCovMatrix_apply, deviationGram_apply, div_eq_inv_mul]

/-- Scaling relation between `sampleCovMatrix X` and `deviationGram X` for every finite index
type `τ` (including `Fintype.card τ = 0` and `Fintype.card τ = 1`). -/
theorem sampleCovMatrix_eq_smul_deviationGram {τ ι : Type*} [Fintype τ] (X : Matrix τ ι ℝ) :
    sampleCovMatrix X = ((Fintype.card τ - 1 : ℕ) : ℝ)⁻¹ • deviationGram X := by
  ext i j
  simp [sampleCovMatrix_apply, deviationGram_apply, div_eq_inv_mul]

/-- `deviationGram X` is positive semidefinite for any return matrix `X`. -/
theorem posSemidef_deviationGram {τ ι : Type*} [Fintype τ] [Finite ι] (X : Matrix τ ι ℝ) :
    (deviationGram X).PosSemidef := by
  have hct : (deviationMatrix X)ᵀ = (deviationMatrix X)ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [deviationGram_def, hct]
  exact Matrix.posSemidef_conjTranspose_mul_self (deviationMatrix X)

/-- `deviationGram X` is symmetric over `ℝ`. -/
theorem isSymm_deviationGram {τ ι : Type*} [Fintype τ] [Finite ι] (X : Matrix τ ι ℝ) :
    (deviationGram X).IsSymm :=
  (posSemidef_deviationGram X).isHermitian

/-- `popCovMatrix X` is positive semidefinite for any return matrix `X`. -/
theorem posSemidef_popCovMatrix {τ ι : Type*} [Fintype τ] [Finite ι] (X : Matrix τ ι ℝ) :
    (popCovMatrix X).PosSemidef :=
  Statistics.posSemidef_sampleCovMatrix (fun t j ↦ X t j)

/-- `popCovMatrix X` is symmetric over `ℝ`. -/
theorem isSymm_popCovMatrix {τ ι : Type*} [Fintype τ] [Finite ι] (X : Matrix τ ι ℝ) :
    (popCovMatrix X).IsSymm :=
  (posSemidef_popCovMatrix X).isHermitian

/-- `sampleCovMatrix X` is positive semidefinite for any return matrix `X`. -/
theorem posSemidef_sampleCovMatrix {τ ι : Type*} [Fintype τ] [Finite ι] (X : Matrix τ ι ℝ) :
    (sampleCovMatrix X).PosSemidef :=
  Statistics.posSemidef_unbiasedSampleCovMatrix (fun t j ↦ X t j)

/-- `sampleCovMatrix X` is symmetric over `ℝ`. -/
theorem isSymm_sampleCovMatrix {τ ι : Type*} [Fintype τ] [Finite ι] (X : Matrix τ ι ℝ) :
    (sampleCovMatrix X).IsSymm :=
  (posSemidef_sampleCovMatrix X).isHermitian

/-- Variance identity connecting the portfolio quadratic form and the historical return sample
variance: `portfolioVariance (popCovMatrix X) w = sampleVariance (portfolioReturnVec X w)`. -/
theorem portfolioVariance_popCovMatrix_eq_sampleVariance {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (w : ι → ℝ) :
    portfolioVariance (popCovMatrix X) w =
      ProbabilityTheory.sampleVariance (portfolioReturnVec X w) := by
  rw [portfolioVariance_def, popCovMatrix_def,
    Statistics.dotProduct_mulVec_sampleCovMatrix (fun t j ↦ X t j) w,
    Statistics.sampleVariance_eq_prob_sampleVariance]
  congr 1
  ext t
  simp [dotProduct, portfolioReturnVec_apply, mul_comm]

/-- When `cov` is positive semidefinite, portfolio variance is always nonnegative. -/
theorem portfolioVariance_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {cov : Matrix ι ι ℝ}
    (hcov : cov.PosSemidef) (w : ι → ℝ) : 0 ≤ portfolioVariance cov w := by
  simpa only [portfolioVariance_def, star_trivial] using hcov.dotProduct_mulVec_nonneg w

/-- When `cov` is positive definite, every nonzero portfolio has strictly positive variance. -/
theorem portfolioVariance_pos_of_posDef {ι : Type*} [Fintype ι] {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) {w : ι → ℝ} (hw : w ≠ 0) : 0 < portfolioVariance cov w := by
  simpa only [portfolioVariance_def, star_trivial] using hcov.dotProduct_mulVec_pos hw

/-- **Equation (3) expected portfolio return**: for integrable random asset returns `Y_j` under a
measure `P` and portfolio weights `w`, the expectation of `∑ j, w j * Y j ω` equals
`expectedReturn (fun j ↦ ∫ ω, Y j ω ∂P) w`. -/
theorem expectedReturn_eq_integral_portfolioReturn {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (hY : ∀ j, MeasureTheory.Integrable (Y j) P) (w : ι → ℝ) :
    (∫ ω, ∑ j : ι, w j * Y j ω ∂P) =
      expectedReturn (fun j ↦ ∫ ω, Y j ω ∂P) w := by
  have hsum : ∀ s : Finset ι,
      MeasureTheory.Integrable (fun ω ↦ ∑ j ∈ s, w j * Y j ω) P ∧
        (∫ ω, ∑ j ∈ s, w j * Y j ω ∂P) = ∑ j ∈ s, w j * ∫ ω, Y j ω ∂P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ⟨((hY a).const_mul (w a)).add ih.1, ?_⟩
      rw [MeasureTheory.integral_add ((hY a).const_mul (w a)) ih.1,
        MeasureTheory.integral_const_mul, ih.2]
  simpa only [expectedReturn_apply, mul_comm] using (hsum Finset.univ).2

/-- **Equation (3) portfolio return variance**: for square-integrable random asset returns `Y_j`
under a finite measure `P` (in particular any probability measure) and portfolio weights `w`,
`Var[∑ j, w j * Y j; P]` equals `portfolioVariance Σ w` where `Σ_{i,j} = cov[Y_i, Y_j; P]`. -/
theorem portfolioVariance_eq_variance_portfolioReturn {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P]
    {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (hY : ∀ j, MeasureTheory.MemLp (Y j) 2 P) (w : ι → ℝ) :
    ProbabilityTheory.variance (fun ω ↦ ∑ j : ι, w j * Y j ω) P =
      portfolioVariance
        (Matrix.of fun i j ↦ ProbabilityTheory.covariance (Y i) (Y j) P) w := by
  have hX : ∀ j : ι, MeasureTheory.MemLp (fun ω ↦ w j * Y j ω) 2 P :=
    fun j ↦ (hY j).const_mul (w j)
  have hsum : MeasureTheory.MemLp (fun ω ↦ ∑ j : ι, w j * Y j ω) 2 P := by
    convert MeasureTheory.memLp_finsetSum' Finset.univ fun j _ ↦ hX j using 1
    ext ω
    simp
  rw [← ProbabilityTheory.covariance_self hsum.aemeasurable,
    ProbabilityTheory.covariance_fun_sum_fun_sum hX hX]
  simp only [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right, portfolioVariance_def, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The probabilistic covariance matrix `Σ_{i,j} = cov[Y_i, Y_j; P]` of square-integrable
random variables `Y_j` under a finite measure `P` is positive semidefinite. -/
theorem posSemidef_probCovMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P]
    {ι : Type*} {Y : ι → Ω → ℝ}
    (hY : ∀ j, MeasureTheory.MemLp (Y j) 2 P) :
    (Matrix.of fun i j ↦ ProbabilityTheory.covariance (Y i) (Y j) P).PosSemidef := by
  refine ⟨?_, fun w ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, ProbabilityTheory.covariance_comm]
  · have hX : ∀ j : ι, MeasureTheory.MemLp (fun ω ↦ w j * Y j ω) 2 P :=
      fun j ↦ (hY j).const_mul (w j)
    have hsum : MeasureTheory.MemLp (fun ω ↦ ∑ j ∈ w.support, w j * Y j ω) 2 P := by
      convert MeasureTheory.memLp_finsetSum' w.support fun j _ ↦ hX j using 1
      ext ω
      simp
    have hquad : (w.sum fun i xi ↦ w.sum fun j xj ↦
        star xi * (Matrix.of fun i j ↦ ProbabilityTheory.covariance (Y i) (Y j) P) i j * xj) =
          ProbabilityTheory.variance (fun ω ↦ ∑ j ∈ w.support, w j * Y j ω) P := by
      rw [← ProbabilityTheory.covariance_self hsum.aemeasurable,
        ProbabilityTheory.covariance_fun_sum_fun_sum' (fun j _ ↦ hX j) (fun j _ ↦ hX j)]
      simp only [Finsupp.sum, star_trivial, Matrix.of_apply,
        ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    exact ProbabilityTheory.variance_nonneg _ P

end ReturnsAndCovariance

/-! ### 2. Markowitz Mean–Variance Model, Concavity, and Existence/Uniqueness -/

section MarkowitzModel

variable {ι : Type*} [Fintype ι]

/-- Markowitz mean–variance objective `μ ⬝ᵥ w - λ * (w ⬝ᵥ (cov *ᵥ w))`. -/
def markowitzObj (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) : ℝ :=
  expectedReturn μ w - lam * portfolioVariance cov w

lemma markowitzObj_def (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) :
    markowitzObj μ cov lam w = expectedReturn μ w - lam * portfolioVariance cov w :=
  rfl

@[simp, grind =]
lemma markowitzObj_zero (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (w : ι → ℝ) :
    markowitzObj μ cov 0 w = expectedReturn μ w := by
  simp [markowitzObj_def]

/-- Exact bridge to `Optimization.qpObj`: `markowitzObj μ cov lam w` equals the negated quadratic
program objective `-Optimization.qpObj ((2 * lam) • cov) (-μ) w`. -/
theorem markowitzObj_eq_neg_qpObj (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) :
    markowitzObj μ cov lam w = -Optimization.qpObj ((2 * lam) • cov) (-μ) w := by
  rw [markowitzObj_def, Optimization.qpObj_def, expectedReturn_def, portfolioVariance_def,
    neg_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- A portfolio `w` is Markowitz-optimal for `(μ, cov, λ)` if `w ∈ Optimization.piStdSimplex ι`
maximizes `markowitzObj μ cov λ` over `Optimization.piStdSimplex ι`. -/
def IsMarkowitzOptimal (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) : Prop :=
  w ∈ Optimization.piStdSimplex ι ∧
    ∀ w' ∈ Optimization.piStdSimplex ι, markowitzObj μ cov lam w' ≤ markowitzObj μ cov lam w

lemma isMarkowitzOptimal_def (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) :
    IsMarkowitzOptimal μ cov lam w =
      (w ∈ Optimization.piStdSimplex ι ∧
        ∀ w' ∈ Optimization.piStdSimplex ι,
          markowitzObj μ cov lam w' ≤ markowitzObj μ cov lam w) :=
  rfl

@[simp, grind =]
lemma isMarkowitzOptimal_iff {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {lam : ℝ} {w : ι → ℝ} :
    IsMarkowitzOptimal μ cov lam w ↔
      w ∈ Optimization.piStdSimplex ι ∧
        ∀ w' ∈ Optimization.piStdSimplex ι, markowitzObj μ cov lam w' ≤ markowitzObj μ cov lam w :=
  Iff.rfl

/-- Characterization of `IsMarkowitzOptimal` as `IsMaxOn` over `Optimization.piStdSimplex ι`. -/
theorem isMarkowitzOptimal_iff_isMaxOn {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {lam : ℝ} {w : ι → ℝ} :
    IsMarkowitzOptimal μ cov lam w ↔
      w ∈ Optimization.piStdSimplex ι ∧
        IsMaxOn (markowitzObj μ cov lam) (Optimization.piStdSimplex ι) w :=
  Iff.rfl

/-- Membership in `Optimization.piStdSimplex ι` from `IsMarkowitzOptimal`. -/
theorem IsMarkowitzOptimal.mem_stdSimplex {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {lam : ℝ} {w : ι → ℝ}
    (hw : IsMarkowitzOptimal μ cov lam w) : w ∈ Optimization.piStdSimplex ι :=
  hw.1

/-- Optimal value `sup {markowitzObj μ cov λ w | w ∈ piStdSimplex ι}` of the Markowitz problem. -/
noncomputable def markowitzVal (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) : ℝ :=
  sSup (markowitzObj μ cov lam '' Optimization.piStdSimplex ι)

lemma markowitzVal_def (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) :
    markowitzVal μ cov lam = sSup (markowitzObj μ cov lam '' Optimization.piStdSimplex ι) :=
  rfl

/-- Continuity of `markowitzObj μ cov lam` on `ι → ℝ`. -/
theorem continuous_markowitzObj (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) :
    Continuous (markowitzObj μ cov lam) := by
  have heq : markowitzObj μ cov lam = fun w ↦ -Optimization.qpObj ((2 * lam) • cov) (-μ) w :=
    funext (markowitzObj_eq_neg_qpObj μ cov lam)
  rw [heq]
  exact (Optimization.continuous_qpObj _ _).neg

/-- Boundedness above of the Markowitz objective image on `Optimization.piStdSimplex ι`. -/
theorem bddAbove_markowitzObj_image_stdSimplex (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) :
    BddAbove (markowitzObj μ cov lam '' Optimization.piStdSimplex ι) :=
  (Optimization.isCompact_piStdSimplex.image (continuous_markowitzObj μ cov lam)).bddAbove

/-- Any feasible portfolio gives a lower bound on `markowitzVal`. -/
theorem markowitzObj_le_markowitzVal (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) {w : ι → ℝ}
    (hw : w ∈ Optimization.piStdSimplex ι) :
    markowitzObj μ cov lam w ≤ markowitzVal μ cov lam :=
  le_csSup (bddAbove_markowitzObj_image_stdSimplex μ cov lam) ⟨w, hw, rfl⟩

/-- Any Markowitz-optimal portfolio attains `markowitzVal`. -/
theorem IsMarkowitzOptimal.markowitzObj_eq_markowitzVal {μ : ι → ℝ} {cov : Matrix ι ι ℝ}
    {lam : ℝ} {w : ι → ℝ} (hw : IsMarkowitzOptimal μ cov lam w) :
    markowitzObj μ cov lam w = markowitzVal μ cov lam := by
  refine le_antisymm (markowitzObj_le_markowitzVal μ cov lam hw.1) ?_
  rw [markowitzVal_def]
  refine csSup_le ⟨markowitzObj μ cov lam w, w, hw.1, rfl⟩ ?_
  rintro _ ⟨w', hw', rfl⟩
  exact hw.2 w' hw'

/-- Whenever `ι` is nonempty, the Markowitz problem attains its global maximum on
`Optimization.piStdSimplex ι` for every `λ : ℝ`. -/
theorem exists_isMarkowitzOptimal [Nonempty ι] (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) :
    ∃ w, IsMarkowitzOptimal μ cov lam w :=
  Optimization.isCompact_piStdSimplex.exists_isMaxOn Optimization.nonempty_piStdSimplex
    (continuous_markowitzObj μ cov lam).continuousOn

/-- When `cov.PosSemidef` and `0 ≤ λ`, `markowitzObj μ cov λ` is concave on `piStdSimplex ι`. -/
theorem concaveOn_markowitzObj (μ : ι → ℝ) {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (Optimization.piStdSimplex ι) (markowitzObj μ cov lam) := by
  have hhess : ((2 * lam) • cov).PosSemidef := hcov.smul (by positivity)
  have hconv := (Optimization.convexOn_qpObj_of_posSemidef hhess (-μ)).subset
    (Set.subset_univ _) Optimization.convex_piStdSimplex
  have heq : (fun w ↦ -Optimization.qpObj ((2 * lam) • cov) (-μ) w) = markowitzObj μ cov lam :=
    funext fun w ↦ (markowitzObj_eq_neg_qpObj μ cov lam w).symm
  rw [← heq]
  exact hconv.neg

/-- When `cov.PosDef` and `0 < λ`, `markowitzObj μ cov λ` is strictly concave on `piStdSimplex ι`.
-/
theorem strictConcaveOn_markowitzObj (μ : ι → ℝ) {cov : Matrix ι ι ℝ} (hcov : cov.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictConcaveOn ℝ (Optimization.piStdSimplex ι) (markowitzObj μ cov lam) := by
  have hhess : ((2 * lam) • cov).PosDef := hcov.smul (by positivity)
  have hsconv := (Optimization.strictConvexOn_qpObj_of_posDef hhess (-μ)).subset
    (Set.subset_univ _) Optimization.convex_piStdSimplex
  have heq : (fun w ↦ -Optimization.qpObj ((2 * lam) • cov) (-μ) w) = markowitzObj μ cov lam :=
    funext fun w ↦ (markowitzObj_eq_neg_qpObj μ cov lam w).symm
  rw [← heq]
  exact hsconv.neg

/-- Uniqueness of the Markowitz-optimal portfolio when `cov.PosDef` and `0 < λ`. -/
theorem eq_of_isMarkowitzOptimal {μ : ι → ℝ} {cov : Matrix ι ι ℝ} (hcov : cov.PosDef)
    {lam : ℝ} (hlam : 0 < lam) {w₁ w₂ : ι → ℝ}
    (hw₁ : IsMarkowitzOptimal μ cov lam w₁) (hw₂ : IsMarkowitzOptimal μ cov lam w₂) :
    w₁ = w₂ := by
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ Optimization.piStdSimplex ι :=
    Optimization.convex_piStdSimplex hw₁.1 hw₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConcaveOn_markowitzObj μ hcov hlam).2 hw₁.1 hw₂.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : markowitzObj μ cov lam w₁ = markowitzObj μ cov lam w₂ :=
    le_antisymm (hw₂.2 w₁ hw₁.1) (hw₁.2 w₂ hw₂.1)
  have hopt : markowitzObj μ cov lam ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ≤
      markowitzObj μ cov lam w₁ := hw₁.2 _ hmid_mem
  simp only [smul_eq_mul] at hlt
  linarith

/-- Existence and uniqueness of the Markowitz-optimal portfolio for nonempty `ι`, positive definite
`cov`, and `0 < λ`. -/
theorem existsUnique_isMarkowitzOptimal [Nonempty ι] (μ : ι → ℝ) {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    ∃! w, IsMarkowitzOptimal μ cov lam w := by
  obtain ⟨w, hw⟩ := exists_isMarkowitzOptimal μ cov lam
  exact ⟨w, hw, fun w' hw' ↦ eq_of_isMarkowitzOptimal hcov hlam hw' hw⟩

/-- Covariance rescaling invariance: multiplying `cov` by `c : ℝ` rescales `λ` to `c * λ` inside
`markowitzObj` and `IsMarkowitzOptimal`. -/
theorem markowitzObj_smul_cov (μ : ι → ℝ) (c : ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ)
    (w : ι → ℝ) :
    markowitzObj μ (c • cov) lam w = markowitzObj μ cov (lam * c) w := by
  rw [markowitzObj_def, markowitzObj_def, portfolioVariance_smul, mul_assoc]

/-- Positive covariance rescaling equivalence for Markowitz optimality (connecting unnormalized
`deviationGram`, `popCovMatrix`, and `sampleCovMatrix`). -/
theorem isMarkowitzOptimal_smul_cov (μ : ι → ℝ) (c : ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ)
    (w : ι → ℝ) :
    IsMarkowitzOptimal μ (c • cov) lam w ↔ IsMarkowitzOptimal μ cov (lam * c) w := by
  simp only [isMarkowitzOptimal_iff, markowitzObj_smul_cov]

/-- Penalty-parameter shift characterization (Section 2.2): for `0 < λ`, `w` is Markowitz-optimal
at risk aversion `λ` if and only if `w ∈ Optimization.piStdSimplex ι` maximizes
`(1 / λ) * expectedReturn μ w' - portfolioVariance cov w'` (with return penalty `γ = 1 / λ`). -/
theorem isMarkowitzOptimal_iff_returnPenalty (μ : ι → ℝ) (cov : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : 0 < lam) (w : ι → ℝ) :
    IsMarkowitzOptimal μ cov lam w ↔
      w ∈ Optimization.piStdSimplex ι ∧
        ∀ w' ∈ Optimization.piStdSimplex ι,
          (1 / lam) * expectedReturn μ w' - portfolioVariance cov w' ≤
            (1 / lam) * expectedReturn μ w - portfolioVariance cov w := by
  simp only [isMarkowitzOptimal_iff, markowitzObj_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun w' _ ↦ ?_
  have hinv : 0 < (1 / lam : ℝ) := one_div_pos.mpr hlam
  have h1 :
      (1 / lam) * expectedReturn μ w' - portfolioVariance cov w' =
        (1 / lam) * (expectedReturn μ w' - lam * portfolioVariance cov w') := by
    field_simp
  have h2 :
      (1 / lam) * expectedReturn μ w - portfolioVariance cov w =
        (1 / lam) * (expectedReturn μ w - lam * portfolioVariance cov w) := by
    field_simp
  rw [h1, h2, mul_le_mul_iff_right₀ hinv]

/-- Asset `i` is active on the Markowitz efficient frontier if there exists `λ ≥ 0` and a
Markowitz-optimal portfolio `w` at `λ` assigning positive (nonzero) weight `w i ≠ 0`. -/
def IsFrontierAsset (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (i : ι) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ ∃ w, IsMarkowitzOptimal μ cov lam w ∧ w i ≠ 0

lemma isFrontierAsset_def (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (i : ι) :
    IsFrontierAsset μ cov i =
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ w, IsMarkowitzOptimal μ cov lam w ∧ w i ≠ 0 :=
  rfl

@[simp, grind =]
lemma isFrontierAsset_iff {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {i : ι} :
    IsFrontierAsset μ cov i ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ w, IsMarkowitzOptimal μ cov lam w ∧ w i ≠ 0 :=
  Iff.rfl

/-- Binary frontier classification target vector `y^*` (`0` if `w_i = 0` for all `λ ≥ 0`, and `1`
otherwise). -/
noncomputable def frontierTarget (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (i : ι) : ℝ :=
  by classical exact if IsFrontierAsset μ cov i then 1 else 0

lemma frontierTarget_def (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (i : ι) :
    frontierTarget μ cov i = (by classical exact if IsFrontierAsset μ cov i then 1 else 0) :=
  rfl

/-- Characterization of `frontierTarget μ cov i = 1`. -/
theorem frontierTarget_eq_one_iff (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (i : ι) :
    frontierTarget μ cov i = 1 ↔ IsFrontierAsset μ cov i := by
  classical
  rw [frontierTarget_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of `frontierTarget μ cov i = 0`. -/
theorem frontierTarget_eq_zero_iff (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (i : ι) :
    frontierTarget μ cov i = 0 ↔ ¬IsFrontierAsset μ cov i := by
  classical
  rw [frontierTarget_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Equation (5) Class 0 characterization: `frontierTarget μ cov i = 0` if and only if
`w i = 0` for every `λ ≥ 0` and every Markowitz-optimal portfolio `w` at `λ`. -/
theorem frontierTarget_eq_zero_iff_forall (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (i : ι) :
    frontierTarget μ cov i = 0 ↔
      ∀ lam : ℝ, 0 ≤ lam → ∀ w, IsMarkowitzOptimal μ cov lam w → w i = 0 := by
  rw [frontierTarget_eq_zero_iff, isFrontierAsset_iff]
  push Not
  rfl

end MarkowitzModel

/-! ### 3. Minimum-Risk Problem, Frontier Monotonicity, and `λ → +∞` Convergence -/

section MinRiskAndFrontier

variable {ι : Type*} [Fintype ι]

/-- Global minimum portfolio variance over the standard simplex `Optimization.piStdSimplex ι`,
defined directly as `Optimization.stqpVal cov`. -/
noncomputable def minPortfolioRisk (cov : Matrix ι ι ℝ) : ℝ :=
  Optimization.stqpVal cov

lemma minPortfolioRisk_def (cov : Matrix ι ι ℝ) :
    minPortfolioRisk cov = Optimization.stqpVal cov :=
  rfl

/-- Optimality predicate for the minimum-risk problem `min {w ⬝ᵥ (cov *ᵥ w) | w ∈ piStdSimplex ι}`.
-/
def IsMinRiskOptimal (cov : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  w ∈ Optimization.piStdSimplex ι ∧
    IsMinOn (portfolioVariance cov) (Optimization.piStdSimplex ι) w

lemma isMinRiskOptimal_def (cov : Matrix ι ι ℝ) (w : ι → ℝ) :
    IsMinRiskOptimal cov w =
      (w ∈ Optimization.piStdSimplex ι ∧
        IsMinOn (portfolioVariance cov) (Optimization.piStdSimplex ι) w) :=
  rfl

@[simp, grind =]
lemma isMinRiskOptimal_iff {cov : Matrix ι ι ℝ} {w : ι → ℝ} :
    IsMinRiskOptimal cov w ↔
      w ∈ Optimization.piStdSimplex ι ∧
        IsMinOn (portfolioVariance cov) (Optimization.piStdSimplex ι) w :=
  Iff.rfl

/-- Actual portfolio return `R̃ = μ̃ ⬝ᵥ w` realized against day-`T` returns `μ̃`. -/
def actualReturn (tildeMu w : ι → ℝ) : ℝ :=
  tildeMu ⬝ᵥ w

lemma actualReturn_def (tildeMu w : ι → ℝ) : actualReturn tildeMu w = tildeMu ⬝ᵥ w := rfl

@[simp, grind =]
lemma actualReturn_apply (tildeMu w : ι → ℝ) : actualReturn tildeMu w = ∑ j : ι, tildeMu j * w j :=
  rfl

/-- On any nonempty finite asset universe, a minimum-risk portfolio exists. -/
theorem exists_isMinRiskOptimal [Nonempty ι] (cov : Matrix ι ι ℝ) :
    ∃ w, IsMinRiskOptimal cov w :=
  Optimization.exists_isMinOn_quadForm_piStdSimplex cov

/-- Any minimum-risk optimal portfolio attains `minPortfolioRisk cov`. -/
theorem IsMinRiskOptimal.variance_eq_minPortfolioRisk {cov : Matrix ι ι ℝ} {w : ι → ℝ}
    (hw : IsMinRiskOptimal cov w) : portfolioVariance cov w = minPortfolioRisk cov :=
  (Optimization.stqpVal_eq_of_isMinOn hw.1 hw.2).symm

/-- Every feasible portfolio has variance at least `minPortfolioRisk cov`. -/
theorem minPortfolioRisk_le_portfolioVariance (cov : Matrix ι ι ℝ) {w : ι → ℝ}
    (hw : w ∈ Optimization.piStdSimplex ι) : minPortfolioRisk cov ≤ portfolioVariance cov w :=
  Optimization.stqpVal_le cov hw

/-- At `λ = 0`, Markowitz optimality characterizes maximum expected return on the simplex. -/
theorem isMarkowitzOptimal_zero_iff {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {w : ι → ℝ} :
    IsMarkowitzOptimal μ cov 0 w ↔
      w ∈ Optimization.piStdSimplex ι ∧
        ∀ w' ∈ Optimization.piStdSimplex ι, expectedReturn μ w' ≤ expectedReturn μ w := by
  simp only [isMarkowitzOptimal_iff, markowitzObj_zero]

/-- **Efficient frontier monotonicity**: if `0 ≤ λ₁ < λ₂` with optimal portfolios `w₁, w₂`, then
both risk `w ⬝ᵥ (cov *ᵥ w)` and expected return `μ ⬝ᵥ w` are nonincreasing from `λ₁` to `λ₂`. -/
theorem efficientFrontier_mono_of_lt {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂) {w₁ w₂ : ι → ℝ}
    (hw₁ : IsMarkowitzOptimal μ cov lam₁ w₁) (hw₂ : IsMarkowitzOptimal μ cov lam₂ w₂) :
    portfolioVariance cov w₂ ≤ portfolioVariance cov w₁ ∧
      expectedReturn μ w₂ ≤ expectedReturn μ w₁ := by
  have h1 : markowitzObj μ cov lam₁ w₂ ≤ markowitzObj μ cov lam₁ w₁ := hw₁.2 w₂ hw₂.1
  have h2 : markowitzObj μ cov lam₂ w₁ ≤ markowitzObj μ cov lam₂ w₂ := hw₂.2 w₁ hw₁.1
  simp only [markowitzObj_def] at h1 h2
  have hdiff : 0 ≤ (lam₂ - lam₁) * (portfolioVariance cov w₁ - portfolioVariance cov w₂) := by
    linarith
  have hvar : portfolioVariance cov w₂ ≤ portfolioVariance cov w₁ := by
    nlinarith [sub_pos.mpr hlt]
  have hret : expectedReturn μ w₂ ≤ expectedReturn μ w₁ := by
    have hmul : lam₁ * (portfolioVariance cov w₂ - portfolioVariance cov w₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam₁ (sub_nonpos.mpr hvar)
    linarith
  exact ⟨hvar, hret⟩

/-- Strictly lower variance relative to a Markowitz-optimal portfolio at `0 < λ` implies
strictly lower expected return. -/
theorem expectedReturn_lt_of_portfolioVariance_lt {μ : ι → ℝ} {cov : Matrix ι ι ℝ}
    {lam : ℝ} (hlam : 0 < lam) {w₁ w₂ : ι → ℝ}
    (hw₁ : IsMarkowitzOptimal μ cov lam w₁) (hw₂ : w₂ ∈ Optimization.piStdSimplex ι)
    (hvar : portfolioVariance cov w₂ < portfolioVariance cov w₁) :
    expectedReturn μ w₂ < expectedReturn μ w₁ := by
  have h1 : markowitzObj μ cov lam w₂ ≤ markowitzObj μ cov lam w₁ := hw₁.2 w₂ hw₂
  simp only [markowitzObj_def] at h1
  nlinarith

/-- Total return spread `max_j μ_j - min_j μ_j` across assets in a nonempty universe. -/
def returnSpread [Nonempty ι] (μ : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty μ - Finset.univ.inf' Finset.univ_nonempty μ

lemma returnSpread_def [Nonempty ι] (μ : ι → ℝ) :
    returnSpread μ =
      Finset.univ.sup' Finset.univ_nonempty μ - Finset.univ.inf' Finset.univ_nonempty μ :=
  rfl

/-- `0 ≤ returnSpread μ` on any nonempty asset universe. -/
theorem returnSpread_nonneg [Nonempty ι] (μ : ι → ℝ) : 0 ≤ returnSpread μ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hinf := Finset.inf'_le μ (Finset.mem_univ i)
  have hsup := Finset.le_sup' μ (Finset.mem_univ i)
  linarith [returnSpread_def μ]

/-- Any feasible portfolio `w ∈ piStdSimplex ι` has expected return in `[min μ, max μ]`. -/
theorem expectedReturn_mem_Icc_of_mem_stdSimplex [Nonempty ι] (μ : ι → ℝ) {w : ι → ℝ}
    (hw : w ∈ Optimization.piStdSimplex ι) :
    Finset.univ.inf' Finset.univ_nonempty μ ≤ expectedReturn μ w ∧
      expectedReturn μ w ≤ Finset.univ.sup' Finset.univ_nonempty μ := by
  have hprob : ProbabilityTheory.IsProbDist w := Optimization.mem_piStdSimplex_iff.mp hw
  have hinf : Finset.univ.inf' Finset.univ_nonempty μ ≤ expectedReturn μ w := by
    calc Finset.univ.inf' Finset.univ_nonempty μ
        = (∑ i : ι, w i) * Finset.univ.inf' Finset.univ_nonempty μ := by
          rw [hprob.sum_eq_one, one_mul]
      _ = ∑ i : ι, Finset.univ.inf' Finset.univ_nonempty μ * w i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ ≤ ∑ i : ι, μ i * w i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le μ (Finset.mem_univ i)) (hprob.nonneg i)
  have hsup : expectedReturn μ w ≤ Finset.univ.sup' Finset.univ_nonempty μ := by
    calc ∑ i : ι, μ i * w i
        ≤ ∑ i : ι, Finset.univ.sup' Finset.univ_nonempty μ * w i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' μ (Finset.mem_univ i)) (hprob.nonneg i)
      _ = (∑ i : ι, w i) * Finset.univ.sup' Finset.univ_nonempty μ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = Finset.univ.sup' Finset.univ_nonempty μ := by rw [hprob.sum_eq_one, one_mul]
  exact ⟨hinf, hsup⟩

/-- **Minimum-risk `O(1/λ)` convergence bound**: for any `0 < λ` and any Markowitz-optimal
portfolio `w`, `0 ≤ portfolioVariance cov w - minPortfolioRisk cov ≤ returnSpread μ / λ`. -/
theorem portfolioVariance_sub_minRisk_le [Nonempty ι] {μ : ι → ℝ} {cov : Matrix ι ι ℝ}
    {lam : ℝ} (hlam : 0 < lam) {w : ι → ℝ} (hw : IsMarkowitzOptimal μ cov lam w) :
    0 ≤ portfolioVariance cov w - minPortfolioRisk cov ∧
      portfolioVariance cov w - minPortfolioRisk cov ≤ returnSpread μ / lam := by
  obtain ⟨wMin, hwMin⟩ := exists_isMinRiskOptimal cov
  have hge : 0 ≤ portfolioVariance cov w - minPortfolioRisk cov :=
    sub_nonneg.mpr (minPortfolioRisk_le_portfolioVariance cov hw.1)
  have hopt := hw.2 wMin hwMin.1
  simp only [markowitzObj_def] at hopt
  have hmin_eq : portfolioVariance cov wMin = minPortfolioRisk cov :=
    hwMin.variance_eq_minPortfolioRisk
  have hspread : expectedReturn μ w - expectedReturn μ wMin ≤ returnSpread μ := by
    have h1 := (expectedReturn_mem_Icc_of_mem_stdSimplex μ hw.1).2
    have h2 := (expectedReturn_mem_Icc_of_mem_stdSimplex μ hwMin.1).1
    rw [returnSpread_def]
    linarith
  have hmul : lam * (portfolioVariance cov w - minPortfolioRisk cov) ≤ returnSpread μ := by
    rw [← hmin_eq, mul_sub]
    linarith [hopt, hspread]
  exact ⟨hge, (le_div_iff₀ hlam).mpr (by linarith [hmul])⟩

/-- **Section 3 `λ_max` existence guarantee**: for every tolerance `ε > 0`, there exists
`λ_max > 0` such that every Markowitz-optimal portfolio for `λ ≥ λ_max` has variance within `ε`
of `minPortfolioRisk cov`. -/
theorem exists_maxLambda_risk_gap_lt [Nonempty ι] (μ : ι → ℝ) (cov : Matrix ι ι ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ lamMax > 0, ∀ lam ≥ lamMax, ∀ w, IsMarkowitzOptimal μ cov lam w →
      |portfolioVariance cov w - minPortfolioRisk cov| < ε := by
  refine ⟨(returnSpread μ + 1) / ε, div_pos (by linarith [returnSpread_nonneg μ]) hε, ?_⟩
  intro lam hlam w hw
  have hlamMax_pos : 0 < (returnSpread μ + 1) / ε :=
    div_pos (by linarith [returnSpread_nonneg μ]) hε
  have hlam_pos : 0 < lam := hlamMax_pos.trans_le hlam
  obtain ⟨hnn, hle⟩ := portfolioVariance_sub_minRisk_le hlam_pos hw
  rw [abs_of_nonneg hnn]
  have hstrict : returnSpread μ / lam < (returnSpread μ + 1) / lam :=
    div_lt_div_of_pos_right (by linarith) hlam_pos
  have hbound : (returnSpread μ + 1) / lam ≤ ε := by
    rw [div_le_iff₀ hlam_pos]
    have h1 : (returnSpread μ + 1) / ε * ε ≤ lam * ε := mul_le_mul_of_nonneg_right hlam hε.le
    rw [div_mul_cancel₀ _ hε.ne', mul_comm] at h1
    exact h1
  exact hle.trans_lt (hstrict.trans_le hbound)

/-- **Asymptotic minimum-risk convergence**: for any path `w : ℝ → ι → ℝ` of Markowitz-optimal
portfolios as `λ → +∞`, `portfolioVariance cov (w λ)` converges to `minPortfolioRisk cov`. -/
theorem tendsto_portfolioVariance_atTop [Nonempty ι] (μ : ι → ℝ) (cov : Matrix ι ι ℝ)
    {w : ℝ → ι → ℝ} (hw : ∀ lam : ℝ, 0 ≤ lam → IsMarkowitzOptimal μ cov lam (w lam)) :
    Filter.Tendsto (fun lam ↦ portfolioVariance cov (w lam)) Filter.atTop
      (nhds (minPortfolioRisk cov)) := by
  have hdiv : Filter.Tendsto (fun lam : ℝ ↦ minPortfolioRisk cov + returnSpread μ / lam)
      Filter.atTop (nhds (minPortfolioRisk cov)) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := minPortfolioRisk cov)).add
        ((tendsto_const_nhds (x := returnSpread μ)).div_atTop (Filter.tendsto_id (α := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact minPortfolioRisk_le_portfolioVariance cov (hw lam hlam).1
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hgap := (portfolioVariance_sub_minRisk_le hlam (hw lam hlam.le)).2
    linarith

end MinRiskAndFrontier

/-! ### 4. Dimension Reduction Invariance and Support Exactness -/

section DimensionReduction

variable {ι : Type*}

/-- Restricted expected return vector on a predicted subset `S : Finset ι`. -/
def reducedMean (μ : ι → ℝ) (S : Finset ι) : {i : ι // i ∈ S} → ℝ :=
  fun (i : {i : ι // i ∈ S}) ↦ μ i.1

lemma reducedMean_def (μ : ι → ℝ) (S : Finset ι) :
    reducedMean μ S = fun (i : {i : ι // i ∈ S}) ↦ μ i.1 :=
  rfl

@[simp, grind =]
lemma reducedMean_apply (μ : ι → ℝ) (S : Finset ι) (i : {i : ι // i ∈ S}) :
    reducedMean μ S i = μ i.1 :=
  rfl

/-- Restricted principal submatrix `cov_S = cov.submatrix Subtype.val Subtype.val` on
`S : Finset ι`. -/
def reducedCov (cov : Matrix ι ι ℝ) (S : Finset ι) :
    Matrix {i : ι // i ∈ S} {i : ι // i ∈ S} ℝ :=
  cov.submatrix (Subtype.val : {i : ι // i ∈ S} → ι) Subtype.val

lemma reducedCov_def (cov : Matrix ι ι ℝ) (S : Finset ι) :
    reducedCov cov S = cov.submatrix (Subtype.val : {i : ι // i ∈ S} → ι) Subtype.val :=
  rfl

@[simp, grind =]
lemma reducedCov_apply (cov : Matrix ι ι ℝ) (S : Finset ι) (i j : {i : ι // i ∈ S}) :
    reducedCov cov S i j = cov i.1 j.1 :=
  rfl

/-- Principal covariance reduction preserves positive semidefiniteness. -/
theorem posSemidef_reducedCov {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef) (S : Finset ι) :
    (reducedCov cov S).PosSemidef :=
  hcov.submatrix Subtype.val

/-- Principal covariance reduction preserves positive definiteness. -/
theorem posDef_reducedCov {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) (S : Finset ι) :
    (reducedCov cov S).PosDef :=
  hcov.submatrix Subtype.val_injective

/-- Zero-padded embedding of a reduced portfolio `u : {i : ι // i ∈ S} → ℝ` into `ι → ℝ`. -/
noncomputable def embedPortfolio (S : Finset ι) (u : {i : ι // i ∈ S} → ℝ) : ι → ℝ :=
  by classical exact fun i ↦ if h : i ∈ S then u ⟨i, h⟩ else 0

lemma embedPortfolio_def (S : Finset ι) (u : {i : ι // i ∈ S} → ℝ) :
    embedPortfolio S u = (by classical exact fun i ↦ if h : i ∈ S then u ⟨i, h⟩ else 0) :=
  rfl

@[simp, grind =]
lemma embedPortfolio_apply_mem {S : Finset ι} (u : {i : ι // i ∈ S} → ℝ) {i : ι} (hi : i ∈ S) :
    embedPortfolio S u i = u ⟨i, hi⟩ := by
  classical
  simp [embedPortfolio_def, hi]

@[simp, grind =]
lemma embedPortfolio_apply_notMem {S : Finset ι} (u : {i : ι // i ∈ S} → ℝ) {i : ι}
    (hi : i ∉ S) : embedPortfolio S u i = 0 := by
  classical
  simp [embedPortfolio_def, hi]

/-- Restriction of a full portfolio `w : ι → ℝ` to a subset `S : Finset ι`. -/
def restrictPortfolio (S : Finset ι) (w : ι → ℝ) : {i : ι // i ∈ S} → ℝ :=
  fun (i : {i : ι // i ∈ S}) ↦ w i.1

lemma restrictPortfolio_def (S : Finset ι) (w : ι → ℝ) :
    restrictPortfolio S w = fun (i : {i : ι // i ∈ S}) ↦ w i.1 :=
  rfl

@[simp, grind =]
lemma restrictPortfolio_apply (S : Finset ι) (w : ι → ℝ) (i : {i : ι // i ∈ S}) :
    restrictPortfolio S w i = w i.1 :=
  rfl

/-- If `w` is supported on `S`, then `embedPortfolio S (restrictPortfolio S w) = w`. -/
theorem embedPortfolio_restrictPortfolio_eq {S : Finset ι} {w : ι → ℝ}
    (hsupp : ∀ i, w i ≠ 0 → i ∈ S) :
    embedPortfolio S (restrictPortfolio S w) = w := by
  ext i
  by_cases hi : i ∈ S
  · simp [hi]
  · rw [embedPortfolio_apply_notMem _ hi]
    by_contra hne
    exact hi (hsupp i (Ne.symm hne))

section FintypeReduction

variable [Fintype ι]

/-- Zero-padding embeds the reduced simplex into `Optimization.piStdSimplex ι`. -/
theorem embedPortfolio_mem_stdSimplex {S : Finset ι} {u : {i : ι // i ∈ S} → ℝ}
    (hu : u ∈ Optimization.piStdSimplex {i : ι // i ∈ S}) :
    embedPortfolio S u ∈ Optimization.piStdSimplex ι := by
  have hprob : ProbabilityTheory.IsProbDist u := Optimization.mem_piStdSimplex_iff.mp hu
  rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ S
    · rw [embedPortfolio_apply_mem u hi]; exact hprob.nonneg ⟨i, hi⟩
    · rw [embedPortfolio_apply_notMem u hi]
  · have hsum : ∑ i : ι, embedPortfolio S u i = ∑ i : {i : ι // i ∈ S}, u i := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_coe_sort S (embedPortfolio S u)]
        refine Finset.sum_congr rfl fun i _ ↦ embedPortfolio_apply_mem u i.2
      · intro i _ hi
        exact embedPortfolio_apply_notMem u hi
    rw [hsum, hprob.sum_eq_one]

/-- Zero-padding preserves expected return. -/
theorem expectedReturn_embedPortfolio (μ : ι → ℝ) (S : Finset ι) (u : {i : ι // i ∈ S} → ℝ) :
    expectedReturn μ (embedPortfolio S u) = expectedReturn (reducedMean μ S) u := by
  simp only [expectedReturn_apply, reducedMean_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_coe_sort S (fun i ↦ μ i * embedPortfolio S u i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [embedPortfolio_apply_mem u i.2]
  · intro i _ hi
    rw [embedPortfolio_apply_notMem u hi, mul_zero]

/-- Zero-padding preserves portfolio variance. -/
theorem portfolioVariance_embedPortfolio (cov : Matrix ι ι ℝ) (S : Finset ι)
    (u : {i : ι // i ∈ S} → ℝ) :
    portfolioVariance cov (embedPortfolio S u) = portfolioVariance (reducedCov cov S) u := by
  classical
  simp only [portfolioVariance_def, dotProduct, Matrix.mulVec, reducedCov_apply]
  have houter : ∀ x : ι,
      embedPortfolio S u x * ∑ j : ι, cov x j * embedPortfolio S u j =
        if hx : x ∈ S then u ⟨x, hx⟩ * ∑ j : {j : ι // j ∈ S}, cov x j.1 * u j else 0 := by
    intro x
    by_cases hx : x ∈ S
    · rw [embedPortfolio_apply_mem u hx]
      split_ifs
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_coe_sort S (fun j ↦ cov x j * embedPortfolio S u j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [embedPortfolio_apply_mem u j.2]
      · intro j _ hj
        rw [embedPortfolio_apply_notMem u hj, mul_zero]
    · rw [embedPortfolio_apply_notMem u hx, zero_mul]
      split_ifs
      rfl
  calc ∑ x : ι, embedPortfolio S u x * ∑ j : ι, cov x j * embedPortfolio S u j
      = ∑ x : ι,
          if hx : x ∈ S then u ⟨x, hx⟩ * ∑ j : {j : ι // j ∈ S}, cov x j.1 * u j else 0 :=
          Finset.sum_congr rfl fun x _ ↦ houter x
    _ = ∑ x ∈ S,
          if hx : x ∈ S then u ⟨x, hx⟩ * ∑ j : {j : ι // j ∈ S}, cov x j.1 * u j else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro x _ hx
          split_ifs
          rfl
    _ = ∑ x : {x : ι // x ∈ S}, u x * ∑ j : {j : ι // j ∈ S}, cov x.1 j.1 * u j := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with hx
          · rfl
          · exact False.elim (hx x.2)

/-- Zero-padding preserves the Markowitz objective value. -/
theorem markowitzObj_embedPortfolio (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) (S : Finset ι)
    (u : {i : ι // i ∈ S} → ℝ) :
    markowitzObj μ cov lam (embedPortfolio S u) =
      markowitzObj (reducedMean μ S) (reducedCov cov S) lam u := by
  rw [markowitzObj_def, markowitzObj_def, expectedReturn_embedPortfolio,
    portfolioVariance_embedPortfolio]

/-- Restricting a portfolio supported on `S` yields a reduced simplex vector with identical
objective value. -/
theorem restrictPortfolio_mem_stdSimplex {S : Finset ι} {w : ι → ℝ}
    (hw : w ∈ Optimization.piStdSimplex ι) (hsupp : ∀ i, w i ≠ 0 → i ∈ S) :
    restrictPortfolio S w ∈ Optimization.piStdSimplex {i : ι // i ∈ S} := by
  have hprob : ProbabilityTheory.IsProbDist w := Optimization.mem_piStdSimplex_iff.mp hw
  rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ hprob.nonneg i.1, ?_⟩
  have hsum : ∑ i : {i : ι // i ∈ S}, w i.1 = ∑ i : ι, w i := by
    rw [Finset.sum_coe_sort S w]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    by_contra hne
    exact hi (hsupp i hne)
  simpa only [restrictPortfolio_apply] using hsum.trans hprob.sum_eq_one

/-- For any nonempty predicted subset `S : Finset ι`, the reduced optimal value is always at most
the full optimal value. -/
theorem markowitzVal_reduced_le (μ : ι → ℝ) (cov : Matrix ι ι ℝ) (lam : ℝ) {S : Finset ι}
    [Nonempty {i : ι // i ∈ S}] :
    markowitzVal (reducedMean μ S) (reducedCov cov S) lam ≤ markowitzVal μ cov lam := by
  rw [markowitzVal_def]
  refine csSup_le (Optimization.nonempty_piStdSimplex.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [← markowitzObj_embedPortfolio μ cov lam S u]
  exact markowitzObj_le_markowitzVal μ cov lam (embedPortfolio_mem_stdSimplex hu)

/-- **Dimension reduction exactness theorem**: if a Markowitz-optimal portfolio `w*` at `λ` is
supported inside `S : Finset ι`, then:
1. `S` is nonempty and `restrictPortfolio S w*` is optimal for the reduced Markowitz problem;
2. `markowitzVal (reducedMean μ S) (reducedCov cov S) lam = markowitzVal μ cov lam`; and
3. every reduced-optimal portfolio `u*` embeds via `embedPortfolio S u*` to a full optimal
   portfolio. -/
theorem markowitzVal_reduced_eq_of_support_subset {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {lam : ℝ}
    {S : Finset ι} {wStar : ι → ℝ} (hwStar : IsMarkowitzOptimal μ cov lam wStar)
    (hsupp : ∀ i, wStar i ≠ 0 → i ∈ S) :
    Nonempty {i : ι // i ∈ S} ∧
      IsMarkowitzOptimal (reducedMean μ S) (reducedCov cov S) lam (restrictPortfolio S wStar) ∧
      markowitzVal (reducedMean μ S) (reducedCov cov S) lam = markowitzVal μ cov lam ∧
      ∀ uStar, IsMarkowitzOptimal (reducedMean μ S) (reducedCov cov S) lam uStar →
        IsMarkowitzOptimal μ cov lam (embedPortfolio S uStar) := by
  have hw_restr_mem : restrictPortfolio S wStar ∈ Optimization.piStdSimplex {i : ι // i ∈ S} :=
    restrictPortfolio_mem_stdSimplex hwStar.1 hsupp
  have hne : Nonempty {i : ι // i ∈ S} :=
    (Optimization.mem_piStdSimplex_iff.mp hw_restr_mem).nonempty
  have hobj_eq :
      markowitzObj (reducedMean μ S) (reducedCov cov S) lam (restrictPortfolio S wStar) =
        markowitzObj μ cov lam wStar := by
    rw [← markowitzObj_embedPortfolio, embedPortfolio_restrictPortfolio_eq hsupp]
  have hred_opt :
      IsMarkowitzOptimal (reducedMean μ S) (reducedCov cov S) lam (restrictPortfolio S wStar) := by
    refine ⟨hw_restr_mem, fun u hu ↦ ?_⟩
    rw [hobj_eq, ← markowitzObj_embedPortfolio]
    exact hwStar.2 _ (embedPortfolio_mem_stdSimplex hu)
  have hval_eq : markowitzVal (reducedMean μ S) (reducedCov cov S) lam = markowitzVal μ cov lam :=
    le_antisymm (markowitzVal_reduced_le μ cov lam) <| by
      rw [← hwStar.markowitzObj_eq_markowitzVal, ← hobj_eq, hred_opt.markowitzObj_eq_markowitzVal]
  refine ⟨hne, hred_opt, hval_eq, fun uStar huStar ↦ ?_⟩
  refine ⟨embedPortfolio_mem_stdSimplex huStar.1, fun w' hw' ↦ ?_⟩
  rw [markowitzObj_embedPortfolio, huStar.markowitzObj_eq_markowitzVal, hval_eq]
  exact markowitzObj_le_markowitzVal μ cov lam hw'

/-- **Essential-asset sharpness theorem**: if `cov.PosDef`, `0 < λ`, `w*` is optimal at `λ`, and
some active asset `i ∉ S` satisfies `w* i ≠ 0`, then the reduced optimal value on `S` is strictly
smaller than the full optimal value. -/
theorem markowitzVal_reduced_lt_of_omitted_active {μ : ι → ℝ} {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) {lam : ℝ} (hlam : 0 < lam) {S : Finset ι} [Nonempty {i : ι // i ∈ S}]
    {wStar : ι → ℝ} (hwStar : IsMarkowitzOptimal μ cov lam wStar)
    (homit : ∃ i, i ∉ S ∧ wStar i ≠ 0) :
    markowitzVal (reducedMean μ S) (reducedCov cov S) lam < markowitzVal μ cov lam := by
  obtain ⟨uStar, huStar⟩ :=
    exists_isMarkowitzOptimal (reducedMean μ S) (reducedCov cov S) lam
  have hval_u :
      markowitzVal (reducedMean μ S) (reducedCov cov S) lam =
        markowitzObj μ cov lam (embedPortfolio S uStar) := by
    rw [← huStar.markowitzObj_eq_markowitzVal, markowitzObj_embedPortfolio]
  have hne : embedPortfolio S uStar ≠ wStar := by
    intro heq
    obtain ⟨i, hi_not, hwi⟩ := homit
    have hi_eq := congrFun heq i
    rw [embedPortfolio_apply_notMem uStar hi_not] at hi_eq
    exact hwi hi_eq.symm
  have hlt : markowitzObj μ cov lam (embedPortfolio S uStar) < markowitzObj μ cov lam wStar := by
    refine lt_of_le_of_ne (hwStar.2 _ (embedPortfolio_mem_stdSimplex huStar.1)) fun heq ↦ hne ?_
    exact eq_of_isMarkowitzOptimal hcov hlam
      ⟨embedPortfolio_mem_stdSimplex huStar.1, fun w' hw' ↦ (hwStar.2 w' hw').trans_eq heq.symm⟩
      hwStar
  rw [hval_u, ← hwStar.markowitzObj_eq_markowitzVal]
  exact hlt

end FintypeReduction

end DimensionReduction

end Papers.arxiv_2306_12639
