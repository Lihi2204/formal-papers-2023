module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Ciszewski, Jakob Söhl, Ton Leenen,
   Bart van Trigt, Geurt Jongbloed, "Testing for no effect in regression problems: a permutation
   approach", arXiv:2305.02685 (v3), https://arxiv.org/abs/2305.02685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2305_02685.RegressionNull
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.Exchangeability.Symmetrization
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Empirical Risk, $R^2$ Bounds, and Conditional Permutation Invariance

Formalizes the empirical risk minimizer, coefficient of determination $R^2$, and conditional
permutation invariance results of Section 2.2 of Ciszewski, Söhl, Leenen,
van Trigt, and Jongbloed (`arXiv:2305.02685v3`). See `PermutationTestProcedure.lean` for the
permutation test quantiles, $p$-values, and finite-sample Type-I error bounds, and see
`PermutationCounterexample.lean` and `README.md#formalization-notes` for explicit counterexamples to
Propositions 1
and 2 as literally stated:

- **Empirical risk & $R^2$ (Eqs. (4)–(5))**: `quadraticLoss`,
  `empiricalRisk`, `IsEmpiricalRiskMinimizer`, `sampleRSquared`, exact bridge
  `sampleRSquared_eq_varianceAccountedFor` to `Statistics.varianceAccountedFor`, upper bound
  `sampleRSquared_le_one`, nonnegativity `sampleRSquared_nonneg_of_const_mem` when $\mathcal{F}$
  contains constant functions under quadratic loss, monotonicity
  `sampleRSquared_le_of_isEmpiricalRiskMinimizer_subset` under class inclusion, and
  `exists_sampleRSquared_neg_without_const` showing $R^2 < 0$ when constants are omitted.
- **Repaired Propositions 1 & 2**:
  1. Conditioning on the $\mathcal{F}$-evaluation empirical measure $P_n^{\mathcal{F}(X)}$ and
     $P_n^Y$ under $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ (`repaired_prop1_joint_law_eval`,
     `repaired_prop1_condProb_eval`, `repaired_prop1_condProb_marginal_eval`,
     `repaired_prop1_condDistrib_finTuple`, `repaired_prop1_condDistrib_marginal_finTuple`,
     `repaired_prop1_condDistrib_countable`, `repaired_prop1_condDistrib_marginal_countable`,
     `repaired_prop2_condDistrib_rSquared_eval`,
     `repaired_prop2_condDistrib_rSquared_of_evalFactor`,
     `repaired_prop2_condDistrib_rSquared_of_finite_erm`), holding both marginally for each $i$
     and jointly across all $i \in \mathrm{Fin}\,n$ simultaneously.
  2. Conditioning on $(P_n^X, P_n^Y)$ under $Y \perp X$ (`repaired_prop1_condDistrib_predictor`,
     `repaired_prop1_condDistrib_marginal_predictor`,
     `repaired_prop2_condDistrib_rSquared_predictor`), which is equivalent to $H_0$ whenever
     $\sigma((f(X))_{f \in \mathcal{F}}) = \sigma(X)$.

## Source correspondence

- `main.tex` (`arXiv:2305.02685v3`, Section 2.2):
  - Eqs. (4)–(5): `quadraticLoss`, `empiricalRisk`,
    `IsEmpiricalRiskMinimizer`, `sampleRSquared`, `sampleRSquared_eq_varianceAccountedFor`,
    `sampleRSquared_le_one`, `sampleRSquared_const_sampleMean`,
    `sampleRSquared_nonneg_of_const_mem`, `sampleRSquared_le_of_isEmpiricalRiskMinimizer_subset`,
    `exists_sampleRSquared_neg_without_const`.
  - Repaired Propositions 1 (`main.tex`, line 284) and 2 (`main.tex`, line 317):
    `repaired_prop1_joint_law_eval`, `repaired_prop1_condProb_eval`,
    `repaired_prop1_condProb_marginal_eval`, `repaired_prop1_condDistrib_finTuple`,
    `repaired_prop1_condDistrib_marginal_finTuple`, `repaired_prop1_condDistrib_countable`,
    `repaired_prop1_condDistrib_marginal_countable`, `repaired_prop1_condDistrib_predictor`,
    `repaired_prop1_condDistrib_marginal_predictor`, `repaired_prop2_condDistrib_rSquared_eval`,
    `repaired_prop2_condDistrib_rSquared_of_evalFactor`,
    `exists_measurable_evalFactor_erm_of_finite`,
    `repaired_prop2_condDistrib_rSquared_of_finite_erm`,
    `repaired_prop2_condDistrib_rSquared_predictor`.

## Formalization Notes

See `README.md#formalization-notes` and `PermutationCounterexample.lean` for mathematical
documentation and formal counterexamples to the conditioning statement in Propositions 1 and 2 of
`arXiv:2305.02685v3`.
-/

public section

namespace Papers.arxiv_2305_02685

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-! ### 1. Empirical Risk Estimator and Sample $R^2$ -/

section EmpiricalRiskAndRSquared

variable {𝒳 : Type*} {n : ℕ}

/-- Squared error (quadratic) loss $L(\hat{y}, y) = (y - \hat{y})^2$. -/
@[expose, nolint defsWithUnderscore] def quadraticLoss (ŷ y : ℝ) : ℝ :=
  (y - ŷ) ^ 2

lemma quadraticLoss_def (ŷ y : ℝ) :
    quadraticLoss ŷ y = (y - ŷ) ^ 2 :=
  rfl

/-- Nonnegativity of `quadraticLoss`. -/
theorem quadraticLoss_nonneg (ŷ y : ℝ) : 0 ≤ quadraticLoss ŷ y :=
  sq_nonneg _

/-- Empirical risk $\sum_{i=1}^n L(f(x_i), y_i)$ of predictor $f : \mathcal{X} \to \mathbb{R}$
on sample $(x, y)$ under loss $L$ (Eq. (4)). -/
@[expose, nolint defsWithUnderscore]
def empiricalRisk (L : ℝ → ℝ → ℝ) (f : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, L (f (x i)) (y i)

lemma empiricalRisk_def (L : ℝ → ℝ → ℝ) (f : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    empiricalRisk L f x y = ∑ i : Fin n, L (f (x i)) (y i) :=
  rfl

/-- Predicate characterizing an empirical risk minimizer $\hat{f} \in \arg\min_{f \in \mathcal{F}}
\sum_{i=1}^n L(f(x_i), y_i)$ (Eq. (4)). -/
@[expose, nolint defsWithUnderscore]
def IsEmpiricalRiskMinimizer (ℱ : Set (𝒳 → ℝ)) (L : ℝ → ℝ → ℝ)
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (fHat : 𝒳 → ℝ) : Prop :=
  fHat ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalRisk L fHat x y ≤ empiricalRisk L f x y

lemma isEmpiricalRiskMinimizer_def (ℱ : Set (𝒳 → ℝ)) (L : ℝ → ℝ → ℝ)
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (fHat : 𝒳 → ℝ) :
    IsEmpiricalRiskMinimizer ℱ L x y fHat =
      (fHat ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalRisk L fHat x y ≤ empiricalRisk L f x y) :=
  rfl

@[simp, grind =]
lemma isEmpiricalRiskMinimizer_iff (ℱ : Set (𝒳 → ℝ)) (L : ℝ → ℝ → ℝ)
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (fHat : 𝒳 → ℝ) :
    IsEmpiricalRiskMinimizer ℱ L x y fHat ↔
      (fHat ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalRisk L fHat x y ≤ empiricalRisk L f x y) :=
  Iff.rfl

/-- Sample coefficient of determination $R^2$ (Eq. (5) of
`arXiv:2305.02685v3`):
$$R^2 = 1 - \frac{\sum_{i=1}^n (y_i - f(x_i))^2}{\sum_{i=1}^n (y_i - \bar{y})^2}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def sampleRSquared (f : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) : ℝ :=
  1 - (∑ i : Fin n, (y i - f (x i)) ^ 2) / (∑ i : Fin n, (y i - Statistics.sampleMean y) ^ 2)

lemma sampleRSquared_def (f : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    sampleRSquared f x y =
      1 - (∑ i : Fin n, (y i - f (x i)) ^ 2) /
        (∑ i : Fin n, (y i - Statistics.sampleMean y) ^ 2) :=
  rfl

/-- Exact identification of `sampleRSquared f x y` with `Statistics.varianceAccountedFor` applied
to the predicted vector `fun i ↦ f (x i)` and reference vector `y`. -/
theorem sampleRSquared_eq_varianceAccountedFor (f : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    sampleRSquared f x y = Statistics.varianceAccountedFor (fun i ↦ f (x i)) y := by
  rw [sampleRSquared_def, Statistics.varianceAccountedFor_def,
    Statistics.residualSumSquares_def, Statistics.totalSumSquares_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (y i) (f (x i))

/-- Upper bound $R^2 \le 1$ for every predictor $f$ and dataset $(x, y)$ (Section 2.2 of
`arXiv:2305.02685v3`). -/
theorem sampleRSquared_le_one (f : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    sampleRSquared f x y ≤ 1 := by
  rw [sampleRSquared_eq_varianceAccountedFor]
  exact Statistics.varianceAccountedFor_le_one (fun i ↦ f (x i)) y

/-- On any nonconstant response vector ($0 < \mathrm{TSS}(y)$), the constant predictor
$f(x) \equiv \bar{y}$ yields $R^2 = 0$ (Section 2.2 of `arXiv:2305.02685v3`). -/
theorem sampleRSquared_const_sampleMean (x : Fin n → 𝒳) {y : Fin n → ℝ}
    (htss : 0 < Statistics.totalSumSquares y) :
    sampleRSquared (fun _ ↦ Statistics.sampleMean y) x y = 0 := by
  rw [sampleRSquared_eq_varianceAccountedFor]
  exact Statistics.varianceAccountedFor_const_sampleMean htss

/-- Nonnegativity $0 \le R^2$ whenever $\mathcal{F}$ contains all constant functions and $\hat{f}$
minimizes empirical quadratic risk over $\mathcal{F}$ (Section 2.2 of `arXiv:2305.02685v3`). -/
theorem sampleRSquared_nonneg_of_const_mem {ℱ : Set (𝒳 → ℝ)}
    (hconst : ∀ c : ℝ, (fun _ : 𝒳 ↦ c) ∈ ℱ) {x : Fin n → 𝒳} {y : Fin n → ℝ}
    {fHat : 𝒳 → ℝ} (hmin : IsEmpiricalRiskMinimizer ℱ quadraticLoss x y fHat) :
    0 ≤ sampleRSquared fHat x y := by
  rw [sampleRSquared_eq_varianceAccountedFor, Statistics.varianceAccountedFor_def]
  rcases eq_or_lt_of_le (Statistics.totalSumSquares_nonneg y) with htss0 | htss
  · rw [← htss0, div_zero, sub_zero]
    exact zero_le_one
  · have hrss : Statistics.residualSumSquares (fun i ↦ fHat (x i)) y ≤
        Statistics.totalSumSquares y := by
      have h1 : Statistics.residualSumSquares (fun i ↦ fHat (x i)) y =
          empiricalRisk quadraticLoss fHat x y := by
        rw [Statistics.residualSumSquares_def, empiricalRisk_def]
        exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (fHat (x i)) (y i)
      have h2 : empiricalRisk quadraticLoss (fun _ : 𝒳 ↦ Statistics.sampleMean y) x y =
          Statistics.totalSumSquares y := by
        rw [empiricalRisk_def, Statistics.totalSumSquares_def]
        rfl
      rw [h1, ← h2]
      exact hmin.2 (fun _ ↦ Statistics.sampleMean y) (hconst (Statistics.sampleMean y))
    have hdiv : Statistics.residualSumSquares (fun i ↦ fHat (x i)) y /
        Statistics.totalSumSquares y ≤ 1 :=
      (div_le_one htss).2 hrss
    linarith

/-- Monotonicity of empirical quadratic risk $R^2$ under function-class inclusion: if
$\mathcal{F}_2 \subseteq \mathcal{F}_1$ and $\hat{f}_k$ minimizes empirical quadratic risk over
$\mathcal{F}_k$ on $(x, y)$, then $R^2(\hat{f}_2; x, y) \le R^2(\hat{f}_1; x, y)$. -/
theorem sampleRSquared_le_of_isEmpiricalRiskMinimizer_subset {ℱ₁ ℱ₂ : Set (𝒳 → ℝ)}
    (hsub : ℱ₂ ⊆ ℱ₁) {x : Fin n → 𝒳} {y : Fin n → ℝ} {fHat₁ fHat₂ : 𝒳 → ℝ}
    (hmin₁ : IsEmpiricalRiskMinimizer ℱ₁ quadraticLoss x y fHat₁)
    (hmin₂ : IsEmpiricalRiskMinimizer ℱ₂ quadraticLoss x y fHat₂) :
    sampleRSquared fHat₂ x y ≤ sampleRSquared fHat₁ x y := by
  rw [sampleRSquared_eq_varianceAccountedFor, sampleRSquared_eq_varianceAccountedFor,
    Statistics.varianceAccountedFor_def, Statistics.varianceAccountedFor_def]
  rcases eq_or_lt_of_le (Statistics.totalSumSquares_nonneg y) with htss0 | htss
  · rw [← htss0, div_zero, div_zero]
  · have h1 : Statistics.residualSumSquares (fun i ↦ fHat₁ (x i)) y =
        empiricalRisk quadraticLoss fHat₁ x y := by
      rw [Statistics.residualSumSquares_def, empiricalRisk_def]
      exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (fHat₁ (x i)) (y i)
    have h2 : Statistics.residualSumSquares (fun i ↦ fHat₂ (x i)) y =
        empiricalRisk quadraticLoss fHat₂ x y := by
      rw [Statistics.residualSumSquares_def, empiricalRisk_def]
      exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (fHat₂ (x i)) (y i)
    have hrisk : empiricalRisk quadraticLoss fHat₁ x y ≤ empiricalRisk quadraticLoss fHat₂ x y :=
      hmin₁.2 fHat₂ (hsub hmin₂.1)
    rw [h1, h2]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hrisk htss.le) 1

/-- Witness showing that when $\mathcal{F}$ omits constant functions (e.g. homogeneous linear
models or neural networks without output bias), the empirical quadratic risk minimizer can have
strictly negative $R^2$ (Section 2.2 of `arXiv:2305.02685v3`). -/
theorem exists_sampleRSquared_neg_without_const :
    let ℱ : Set (ℝ → ℝ) := {g | ∃ w : ℝ, g = fun u ↦ w * u}
    ∃ (x y : Fin 2 → ℝ) (fHat : ℝ → ℝ),
      IsEmpiricalRiskMinimizer ℱ quadraticLoss x y fHat ∧ sampleRSquared fHat x y < 0 := by
  intro ℱ
  refine ⟨![1, 2], ![2, 1], fun u ↦ (4 / 5 : ℝ) * u, ⟨⟨4 / 5, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, rfl⟩
    simp only [empiricalRisk_def, quadraticLoss_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (w - 4 / 5)]
  · rw [sampleRSquared_def, Statistics.sampleMean_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fintype.card_fin, Nat.cast_ofNat]
    norm_num

end EmpiricalRiskAndRSquared

/-! ### 2. Empirical Measures and Repaired Propositions 1 and 2 -/

section ConditionalPermutationInvariance

section EmpiricalMeasureDefs

/-- Empirical probability measure $P_n^X = \frac{1}{n} \sum_{i=1}^n \delta_{X_i}$ of the
predictors. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalPredictorMeasure {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} [NeZero n]
    (X : Fin n → Ω → 𝒳) (ω : Ω) : ProbabilityMeasure 𝒳 :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)

lemma empiricalPredictorMeasure_def {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} [NeZero n]
    (X : Fin n → Ω → 𝒳) (ω : Ω) :
    empiricalPredictorMeasure X ω =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) :=
  rfl

/-- Empirical probability measure $P_n^Y = \frac{1}{n} \sum_{i=1}^n \delta_{Y_i}$ of the
responses. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalResponseMeasure {Ω : Type*} {n : ℕ} [NeZero n]
    (Y : Fin n → Ω → ℝ) (ω : Ω) : ProbabilityMeasure ℝ :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω)

lemma empiricalResponseMeasure_def {Ω : Type*} {n : ℕ} [NeZero n]
    (Y : Fin n → Ω → ℝ) (ω : Ω) :
    empiricalResponseMeasure Y ω =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω) :=
  rfl

/-- Empirical probability measure $P_n^{\mathcal{F}(X)} = \frac{1}{n} \sum_{i=1}^n
\delta_{(f(X_i))_{f \in \mathcal{F}}}$ of the $\mathcal{F}$-evaluation profiles. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalEvalMeasure {Ω 𝒳 : Type*} {n : ℕ} [NeZero n]
    (ℱ : Set (𝒳 → ℝ)) (X : Fin n → Ω → 𝒳) (ω : Ω) : ProbabilityMeasure (ℱ → ℝ) :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ evalFamily ℱ (X i ω))

lemma empiricalEvalMeasure_def {Ω 𝒳 : Type*} {n : ℕ} [NeZero n]
    (ℱ : Set (𝒳 → ℝ)) (X : Fin n → Ω → 𝒳) (ω : Ω) :
    empiricalEvalMeasure ℱ X ω =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ evalFamily ℱ (X i ω)) :=
  rfl

/-- Reindexing responses by a permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ leaves the
empirical response measure $P_n^Y$ unchanged. -/
@[simp]
theorem empiricalResponseMeasure_comp_perm {Ω : Type*} {n : ℕ} [NeZero n]
    (Y : Fin n → Ω → ℝ) (τ : Equiv.Perm (Fin n)) (ω : Ω) :
    empiricalResponseMeasure (fun i ↦ Y (τ i)) ω = empiricalResponseMeasure Y ω :=
  TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv τ (fun i ↦ Y i ω)

/-- Measurability of $P_n^X$ for measurable predictors. -/
theorem measurable_empiricalPredictorMeasure {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {n : ℕ} [NeZero n] {X : Fin n → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) :
    Measurable (empiricalPredictorMeasure X) :=
  TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp (measurable_pi_iff.2 hX)

/-- Measurability of $P_n^Y$ for measurable responses. -/
theorem measurable_empiricalResponseMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) :
    Measurable (empiricalResponseMeasure Y) :=
  TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp (measurable_pi_iff.2 hY)

/-- Measurability of $P_n^{\mathcal{F}(X)}$ for measurable $\mathcal{F}$-evaluations. -/
theorem measurable_empiricalEvalMeasure {Ω 𝒳 : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (ℱ : Set (𝒳 → ℝ)) {X : Fin n → Ω → 𝒳}
    (hX : ∀ i (f : ℱ), Measurable (fun ω ↦ f.1 (X i ω))) :
    Measurable (empiricalEvalMeasure ℱ X) :=
  TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun f ↦ hX i f)

end EmpiricalMeasureDefs

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

private lemma indepFun_pi_of_iIndepFun_indepFun {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Fin n → Ω → α} {V : Fin n → Ω → β}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (hUV_iindep : iIndepFun (fun i ω ↦ (U i ω, V i ω)) μ)
    (hUV_pair : ∀ i, IndepFun (U i) (V i) μ)
    (hU_ident : ∀ i j, IdentDistrib (U i) (U j) μ μ)
    (hV_ident : ∀ i j, IdentDistrib (V i) (V j) μ μ) :
    IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_iff.2 hU).aemeasurable (measurable_pi_iff.2 hV).aemeasurable]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin 0) := Fin.isEmpty
    ext s hs
    simp only [Measure.map_apply ((measurable_pi_iff.2 hU).prodMk (measurable_pi_iff.2 hV)) hs,
      Measure.prod_apply hs]
    have huniq : ∀ p q : (Fin 0 → α) × (Fin 0 → β), p = q := fun p q ↦
      Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
    by_cases hne : s.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hs_univ : s = Set.univ := Set.eq_univ_iff_forall.2 fun p ↦ huniq p p₀ ▸ hp₀
      subst hs_univ
      simp
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let μU : Measure α := μ.map (U i₀)
    let μV : Measure β := μ.map (V i₀)
    have hμU : IsProbabilityMeasure μU :=
      ⟨by rw [Measure.map_apply (hU i₀) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hμV : IsProbabilityMeasure μV :=
      ⟨by rw [Measure.map_apply (hV i₀) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hU_law : μ.map (fun ω i ↦ U i ω) = Measure.pi fun _ : Fin n ↦ μU := by
      rw [(hUV_iindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)).map_fun_eq_pi_map
        (fun i ↦ (hU i).aemeasurable)]
      exact congrArg Measure.pi (funext fun i ↦ (hU_ident i i₀).map_eq)
    have hV_law : μ.map (fun ω i ↦ V i ω) = Measure.pi fun _ : Fin n ↦ μV := by
      rw [(hUV_iindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)).map_fun_eq_pi_map
        (fun i ↦ (hV i).aemeasurable)]
      exact congrArg Measure.pi (funext fun i ↦ (hV_ident i i₀).map_eq)
    have hUV_law : μ.map (fun ω i ↦ (U i ω, V i ω)) =
        Measure.pi fun _ : Fin n ↦ μU.prod μV := by
      rw [hUV_iindep.map_fun_eq_pi_map (fun i ↦ ((hU i).prodMk (hV i)).aemeasurable)]
      refine congrArg Measure.pi (funext fun i ↦ ?_)
      rw [(hUV_pair i).map_prod_eq_prod_map_map (hU i).aemeasurable (hV i).aemeasurable,
        (hU_ident i i₀).map_eq, (hV_ident i i₀).map_eq]
    have hmp := (measurePreserving_arrowProdEquivProdArrow α β (Fin n)
      (fun _ ↦ μU) (fun _ ↦ μV)).map_eq
    rw [← hUV_law, Measure.map_map
      (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).measurable
      (measurable_pi_iff.2 fun i ↦ (hU i).prodMk (hV i))] at hmp
    have hcomp : (⇑(MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)) ∘
        fun ω i ↦ (U i ω, V i ω)) = fun ω ↦ (fun i ↦ U i ω, fun i ↦ V i ω) := rfl
    rw [hcomp] at hmp
    rw [hmp, hU_law, hV_law]

/-- For an i.i.d. sample `Z : Fin n → Ω → 𝒳 × ℝ` with law `ν`, if the response `Prod.snd` is
independent of `φ : 𝒳 × ℝ → β` under `ν`, then the sample response vector `ω ↦ (Z i ω).2` is
independent of the feature vector `ω ↦ φ (Z i ω)` under `μ`. -/
theorem indepFun_responseVec_of_isIIDSample {n : ℕ} {β : Type*} [MeasurableSpace β]
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (φ : 𝒳 × ℝ → β) (hφ : Measurable φ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) φ ν) :
    IndepFun (fun ω i ↦ (Z i ω).2) (fun ω i ↦ φ (Z i ω)) μ := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  let U : Fin n → Ω → ℝ := fun i ω ↦ (Z i ω).2
  let V : Fin n → Ω → β := fun i ω ↦ φ (Z i ω)
  have hU : ∀ i, Measurable (U i) := fun i ↦ measurable_snd.comp (hZ.measurable i)
  have hV : ∀ i, Measurable (V i) := fun i ↦ hφ.comp (hZ.measurable i)
  have hUV_iindep : iIndepFun (fun i ω ↦ (U i ω, V i ω)) μ :=
    hZ.iIndepFun.comp (fun _ p ↦ (p.2, φ p)) (fun _ ↦ measurable_snd.prodMk hφ)
  have hUV_pair : ∀ i, IndepFun (U i) (V i) μ := by
    intro i
    have : Nonempty (Fin n) := ⟨i⟩
    have : IsProbabilityMeasure ν := hZ.isProbabilityMeasure_right
    rw [indepFun_iff_map_prod_eq_prod_map_map (hU i).aemeasurable (hV i).aemeasurable]
    have hmap_pair : μ.map (fun ω ↦ (U i ω, V i ω)) = ν.map (fun p : 𝒳 × ℝ ↦ (p.2, φ p)) := by
      rw [← hZ.map_eq i, Measure.map_map (measurable_snd.prodMk hφ) (hZ.measurable i)]
      rfl
    have hmap_U : μ.map (U i) = ν.map Prod.snd := by
      rw [← hZ.map_eq i, Measure.map_map measurable_snd (hZ.measurable i)]
      rfl
    have hmap_V : μ.map (V i) = ν.map φ := by
      rw [← hZ.map_eq i, Measure.map_map hφ (hZ.measurable i)]
      rfl
    rw [hmap_pair, hmap_U, hmap_V]
    exact hIndep.map_prod_eq_prod_map_map measurable_snd.aemeasurable hφ.aemeasurable
  exact indepFun_pi_of_iIndepFun_indepFun hU hV hUV_iindep hUV_pair
    (fun i j ↦ (hZ.identDistrib i j).comp measurable_snd)
    (fun i j ↦ (hZ.identDistrib i j).comp hφ)

private lemma map_perm_joint_pair_eq {n : ℕ} {β : Type*} [MeasurableSpace β]
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (φ : 𝒳 × ℝ → β) (hφ : Measurable φ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) φ ν) (τ : Equiv.Perm (Fin n)) :
    Measure.map (fun ω ↦ (fun i ↦ (Z (τ i) ω).2, fun i ↦ φ (Z i ω))) μ =
      Measure.map (fun ω ↦ (fun i ↦ (Z i ω).2, fun i ↦ φ (Z i ω))) μ := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  let U : Fin n → Ω → ℝ := fun i ω ↦ (Z i ω).2
  let V : Fin n → Ω → β := fun i ω ↦ φ (Z i ω)
  have hU : ∀ i, Measurable (U i) := fun i ↦ measurable_snd.comp (hZ.measurable i)
  have hV : ∀ i, Measurable (V i) := fun i ↦ hφ.comp (hZ.measurable i)
  have hIndepUV := indepFun_responseVec_of_isIIDSample hZ φ hφ hIndep
  have hExch : IsExchangeable (fun ω i ↦ U i ω) μ :=
    IsExchangeable.of_iIndepFun_of_identDistrib
      (hZ.iIndepFun.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
      (fun i j ↦ (hZ.identDistrib i j).comp measurable_snd)
  exact hExch.map_comp_perm_prod_eq (measurable_pi_iff.2 hU).aemeasurable
    (measurable_pi_iff.2 hV).aemeasurable hIndepUV τ

private lemma map_empirical_perm_eq {n : ℕ} [NeZero n] {β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ]
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (φ : 𝒳 × ℝ → β) (hφ : Measurable φ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) φ ν)
    (W : (Fin n → ℝ) × (Fin n → β) → γ) (hW : Measurable W) (τ : Equiv.Perm (Fin n)) :
    Measure.map (fun ω ↦
      ((TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ φ (Z i ω)),
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω),
       W (fun i ↦ (Z (τ i) ω).2, fun i ↦ φ (Z i ω)))) μ =
    Measure.map (fun ω ↦
      ((TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ φ (Z i ω)),
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω),
       W (fun i ↦ (Z i ω).2, fun i ↦ φ (Z i ω)))) μ := by
  let U : Fin n → Ω → ℝ := fun i ω ↦ (Z i ω).2
  let V : Fin n → Ω → β := fun i ω ↦ φ (Z i ω)
  have hU : ∀ i, Measurable (U i) := fun i ↦ measurable_snd.comp (hZ.measurable i)
  have hV : ∀ i, Measurable (V i) := fun i ↦ hφ.comp (hZ.measurable i)
  let Ψ : (Fin n → ℝ) × (Fin n → β) →
      (ProbabilityMeasure β × ProbabilityMeasure ℝ) × γ :=
    fun p ↦ ((TauCeti.Probability.empiricalMeasureOfFintype p.2,
      TauCeti.Probability.empiricalMeasureOfFintype p.1), W p)
  have hΨ : Measurable Ψ :=
    (TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp measurable_snd |>.prodMk
      (TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp measurable_fst)).prodMk hW
  have hm1 : Measurable (fun ω ↦ (fun i ↦ U (τ i) ω, fun i ↦ V i ω)) :=
    (measurable_pi_iff.2 fun i ↦ hU (τ i)).prodMk (measurable_pi_iff.2 hV)
  have hm2 : Measurable (fun ω ↦ (fun i ↦ U i ω, fun i ↦ V i ω)) :=
    (measurable_pi_iff.2 hU).prodMk (measurable_pi_iff.2 hV)
  have hmap := congrArg (Measure.map Ψ) (map_perm_joint_pair_eq hZ φ hφ hIndep τ)
  rw [Measure.map_map hΨ hm1, Measure.map_map hΨ hm2] at hmap
  have hlhs : (Ψ ∘ fun ω ↦ (fun i ↦ U (τ i) ω, fun i ↦ V i ω)) =
      fun ω ↦ ((TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ φ (Z i ω)),
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω),
        W (fun i ↦ (Z (τ i) ω).2, fun i ↦ φ (Z i ω))) := by
    funext ω
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv τ (fun i ↦ (Z i ω).2)
  have hrhs : (Ψ ∘ fun ω ↦ (fun i ↦ U i ω, fun i ↦ V i ω)) =
      fun ω ↦ ((TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ φ (Z i ω)),
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω),
        W (fun i ↦ (Z i ω).2, fun i ↦ φ (Z i ω))) := rfl
  simpa only [hlhs, hrhs] using hmap

private lemma measurable_evalFamily_comp_fst {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) :
    Measurable (fun p : 𝒳 × ℝ ↦ evalFamily ℱ p.1) :=
  (measurable_pi_iff.2 fun f : ℱ ↦ hℱ f.1 f.2).comp measurable_fst

/-- **Repaired Proposition 1 (`main.tex`, line 284, Joint Measure Form)**:
Let $(X_1, Y_1), \dots, (X_n, Y_n)$ be an i.i.d. sample of $(X, Y)$ with $n \ge 1$. Under
$H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ for a class $\mathcal{F}$ of measurable functions, the
joint distribution of the conditioning pair $(P_n^{\mathcal{F}(X)}, P_n^Y)$ and the entire
permuted evaluation array $\big((f(X_i), Y_{\tau(i)})\big)_{i \in \mathrm{Fin}\,n, f \in
\mathcal{F}}$ is invariant under every permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem repaired_prop1_joint_law_eval {n : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)}
    {μ : Measure Ω} (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    (τ : Equiv.Perm (Fin n)) :
    Measure.map (fun ω ↦
      ((empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω),
       fun (i : Fin n) (f : ℱ) ↦ (f.1 (Z i ω).1, (Z (τ i) ω).2))) μ =
    Measure.map (fun ω ↦
      ((empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω),
       fun (i : Fin n) (f : ℱ) ↦ (f.1 (Z i ω).1, (Z i ω).2))) μ := by
  let W : (Fin n → ℝ) × (Fin n → ℱ → ℝ) → (Fin n → ℱ → ℝ × ℝ) :=
    fun p i f ↦ (p.2 i f, p.1 i)
  have hW : Measurable W := measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun f ↦
    ((measurable_pi_apply f).comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  exact map_empirical_perm_eq hZ _ (measurable_evalFamily_comp_fst hℱ) hH0 W hW τ

private lemma measurable_empiricalEvalPair {n : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_meas : ∀ i, Measurable (Z i)) :
    Measurable (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
      empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) :=
  (measurable_empiricalEvalMeasure ℱ fun i f ↦
    (hℱ f.1 f.2).comp (measurable_fst.comp (hZ_meas i))).prodMk
    (measurable_empiricalResponseMeasure fun i ↦ measurable_snd.comp (hZ_meas i))

private lemma measurable_empiricalPredictorPair {n : ℕ} [NeZero n] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_meas : ∀ i, Measurable (Z i)) :
    Measurable (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (Z i ω').1) ω,
      empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) :=
  (measurable_empiricalPredictorMeasure fun i ↦
    measurable_fst.comp (hZ_meas i)).prodMk
    (measurable_empiricalResponseMeasure fun i ↦ measurable_snd.comp (hZ_meas i))

private lemma condDistrib_ae_eq_of_map_prod_eq {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → β} {Y₁ Y₂ : Ω → γ} (hX : Measurable X) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hmap : μ.map (fun ω ↦ (X ω, Y₁ ω)) = μ.map (fun ω ↦ (X ω, Y₂ ω))) :
    condDistrib Y₁ X μ =ᵐ[μ.map X] condDistrib Y₂ X μ :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY₁
    (hmap.trans (compProd_map_condDistrib hX.aemeasurable hY₂.aemeasurable).symm)

/-- **Repaired Proposition 1 (`main.tex`, line 284, Finite-Dimensional `condDistrib` Form)**:
For any finite tuple of functions $f_1, \dots, f_m \in \mathcal{F}$, conditionally on
$(P_n^{\mathcal{F}(X)}, P_n^Y)$, the joint distribution of
$\big((f_1(X_i), Y_{\tau(i)}), \dots, (f_m(X_i), Y_{\tau(i)})\big)_{i \in \mathrm{Fin}\,n}$
is identical almost surely for every permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem repaired_prop1_condDistrib_finTuple {n m : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    (fs : Fin m → ℱ) (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω (i : Fin n) (j : Fin m) ↦ ((fs j).1 (Z i ω).1, (Z (τ i) ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω))]
    condDistrib
      (fun ω (i : Fin n) (j : Fin m) ↦ ((fs j).1 (Z i ω).1, (Z i ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ := by
  let W : (Fin n → ℝ) × (Fin n → ℱ → ℝ) → (Fin n → Fin m → ℝ × ℝ) :=
    fun p i j ↦ (p.2 i (fs j), p.1 i)
  have hW : Measurable W := measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
    ((measurable_pi_apply (fs j)).comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hY : ∀ σ : Equiv.Perm (Fin n), Measurable (fun ω (i : Fin n) (j : Fin m) ↦
      ((fs j).1 (Z i ω).1, (Z (σ i) ω).2)) := fun σ ↦
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
      ((hℱ (fs j).1 (fs j).2).comp (measurable_fst.comp (hZ.measurable i))).prodMk
        (measurable_snd.comp (hZ.measurable (σ i)))
  exact condDistrib_ae_eq_of_map_prod_eq
    (measurable_empiricalEvalPair hℱ hZ.measurable) (hY τ) (hY 1)
    (map_empirical_perm_eq hZ _ (measurable_evalFamily_comp_fst hℱ) hH0 W hW τ)

/-- **Repaired Proposition 1 (`main.tex`, line 284, Fixed-Index Finite-Tuple `condDistrib`)**:
For each fixed index $i \in \mathrm{Fin}\,n$ and finite tuple $f_1, \dots, f_m \in \mathcal{F}$,
conditionally on $(P_n^{\mathcal{F}(X)}, P_n^Y)$, the distribution of
$\big((f_1(X_i), Y_{\tau(i)}), \dots, (f_m(X_i), Y_{\tau(i)})\big)$ is invariant under $\tau$
almost surely. -/
theorem repaired_prop1_condDistrib_marginal_finTuple {n m : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    (i : Fin n) (fs : Fin m → ℱ) (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω (j : Fin m) ↦ ((fs j).1 (Z i ω).1, (Z (τ i) ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω))]
    condDistrib
      (fun ω (j : Fin m) ↦ ((fs j).1 (Z i ω).1, (Z i ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) μ := by
  let W : (Fin n → ℝ) × (Fin n → ℱ → ℝ) → (Fin m → ℝ × ℝ) :=
    fun p j ↦ (p.2 i (fs j), p.1 i)
  have hW : Measurable W := measurable_pi_iff.2 fun j ↦
    ((measurable_pi_apply (fs j)).comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hY : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun ω (j : Fin m) ↦ ((fs j).1 (Z i ω).1, (Z (σ i) ω).2)) := fun σ ↦
    measurable_pi_iff.2 fun j ↦
      ((hℱ (fs j).1 (fs j).2).comp (measurable_fst.comp (hZ.measurable i))).prodMk
        (measurable_snd.comp (hZ.measurable (σ i)))
  exact condDistrib_ae_eq_of_map_prod_eq
    (measurable_empiricalEvalPair hℱ hZ.measurable) (hY τ) (hY 1)
    (map_empirical_perm_eq hZ _ (measurable_evalFamily_comp_fst hℱ) hH0 W hW τ)

/-- **Repaired Proposition 1 (`main.tex`, line 284, Countable-Class `condDistrib` Form)**:
When $\mathcal{F}$ is countable, conditionally on $(P_n^{\mathcal{F}(X)}, P_n^Y)$, the full
infinite-dimensional conditional distribution of
$\big((f(X_i), Y_{\tau(i)})\big)_{i \in \mathrm{Fin}\,n, f \in \mathcal{F}}$ is identical
almost surely for all permutations $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem repaired_prop1_condDistrib_countable {n : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    [Countable ℱ] (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ}
    {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω (i : Fin n) (f : ℱ) ↦ (f.1 (Z i ω).1, (Z (τ i) ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω))]
    condDistrib
      (fun ω (i : Fin n) (f : ℱ) ↦ (f.1 (Z i ω).1, (Z i ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ := by
  have hY : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun ω (i : Fin n) (f : ℱ) ↦ (f.1 (Z i ω).1, (Z (σ i) ω).2)) := fun σ ↦
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun f ↦
      ((hℱ f.1 f.2).comp (measurable_fst.comp (hZ.measurable i))).prodMk
        (measurable_snd.comp (hZ.measurable (σ i)))
  exact condDistrib_ae_eq_of_map_prod_eq (measurable_empiricalEvalPair hℱ hZ.measurable)
    (hY τ) (hY 1) (repaired_prop1_joint_law_eval hℱ hZ hH0 τ)

/-- **Repaired Proposition 1 (`main.tex`, line 284, Fixed-Index Countable-Class Form)**:
When $\mathcal{F}$ is countable, for each fixed $i \in \mathrm{Fin}\,n$, conditionally on
$(P_n^{\mathcal{F}(X)}, P_n^Y)$, the conditional distribution of
$\big((f(X_i), Y_{\tau(i)})\big)_{f \in \mathcal{F}}$ is identical almost surely for all
$\tau$. -/
theorem repaired_prop1_condDistrib_marginal_countable {n : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    [Countable ℱ] (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ}
    {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    (i : Fin n) (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω (f : ℱ) ↦ (f.1 (Z i ω).1, (Z (τ i) ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω))]
    condDistrib
      (fun ω (f : ℱ) ↦ (f.1 (Z i ω).1, (Z i ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) μ := by
  let W : (Fin n → ℝ) × (Fin n → ℱ → ℝ) → (ℱ → ℝ × ℝ) := fun p f ↦ (p.2 i f, p.1 i)
  have hW : Measurable W := measurable_pi_iff.2 fun f ↦
    ((measurable_pi_apply f).comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hY : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun ω (f : ℱ) ↦ (f.1 (Z i ω).1, (Z (σ i) ω).2)) := fun σ ↦
    measurable_pi_iff.2 fun f ↦
      ((hℱ f.1 f.2).comp (measurable_fst.comp (hZ.measurable i))).prodMk
        (measurable_snd.comp (hZ.measurable (σ i)))
  exact condDistrib_ae_eq_of_map_prod_eq
    (measurable_empiricalEvalPair hℱ hZ.measurable) (hY τ) (hY 1)
    (map_empirical_perm_eq hZ _ (measurable_evalFamily_comp_fst hℱ) hH0 W hW τ)

/-- **Repaired Proposition 1 (`main.tex`, line 284, Full-Independence / Predictor-Conditioned
Form)**: When $Y \perp X$ (which is equivalent to $H_0$ whenever $\sigma((f(X))_{f \in
\mathcal{F}}) = \sigma(X)$), conditionally on $(P_n^X, P_n^Y)$, the conditional distribution of
the permuted sample $\big(X_i, Y_{\tau(i)}\big)_{i \in \mathrm{Fin}\,n}$ is identical almost
surely for all permutations $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem repaired_prop1_condDistrib_predictor {n : ℕ} [NeZero n] [StandardBorelSpace 𝒳]
    [Nonempty 𝒳] {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) Prod.fst ν) (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω (i : Fin n) ↦ ((Z i ω).1, (Z (τ i) ω).2))
      (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω))]
    condDistrib
      (fun ω (i : Fin n) ↦ ((Z i ω).1, (Z i ω).2))
      (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ := by
  let W : (Fin n → ℝ) × (Fin n → 𝒳) → (Fin n → 𝒳 × ℝ) := fun p i ↦ (p.2 i, p.1 i)
  have hW : Measurable W := measurable_pi_iff.2 fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hY : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun ω (i : Fin n) ↦ ((Z i ω).1, (Z (σ i) ω).2)) := fun σ ↦
    measurable_pi_iff.2 fun i ↦
      (measurable_fst.comp (hZ.measurable i)).prodMk (measurable_snd.comp (hZ.measurable (σ i)))
  exact condDistrib_ae_eq_of_map_prod_eq
    (measurable_empiricalPredictorPair hZ.measurable) (hY τ) (hY 1)
    (map_empirical_perm_eq hZ Prod.fst measurable_fst hIndep W hW τ)

/-- Measurability of `Statistics.varianceAccountedFor` as a function of prediction and response
vectors in `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem measurable_varianceAccountedFor {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Statistics.varianceAccountedFor p.1 p.2) := by
  simp_rw [Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_def,
    Statistics.totalSumSquares_def, Statistics.sampleMean_def]
  have hmean : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∑ i : Fin n, p.2 i) / (Fintype.card (Fin n) : ℝ)) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).comp measurable_snd).div_const _
  have hrss : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i : Fin n, (p.1 i - p.2 i) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have htss : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i : Fin n, (p.2 i - (∑ j : Fin n, p.2 j) / (Fintype.card (Fin n) : ℝ)) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_snd).sub hmean).pow_const 2
  exact measurable_const.sub (hrss.div htss)

/-- **Repaired Proposition 2 (`main.tex`, line 317, $\mathcal{F}$-Evaluation Conditioned Form)**:
Under $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$, for any measurable empirical-risk fitted-value
map `predVec` depending on $\big((f(X_i))_{f \in \mathcal{F}}\big)_{i \in \mathrm{Fin}\,n}$ and
$Y_{\tau}$, the conditional distribution of $R^2$ given $(P_n^{\mathcal{F}(X)}, P_n^Y)$ is
identical almost surely for all permutations $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem repaired_prop2_condDistrib_rSquared_eval {n : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    {predVec : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ predVec p.1 p.2))
    (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω ↦ Statistics.varianceAccountedFor
        (predVec (fun i ↦ evalFamily ℱ (Z i ω).1) (fun i ↦ (Z (τ i) ω).2))
        (fun i ↦ (Z (τ i) ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω))]
    condDistrib
      (fun ω ↦ Statistics.varianceAccountedFor
        (predVec (fun i ↦ evalFamily ℱ (Z i ω).1) (fun i ↦ (Z i ω).2))
        (fun i ↦ (Z i ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ := by
  let W : (Fin n → ℝ) × (Fin n → ℱ → ℝ) → ℝ :=
    fun p ↦ Statistics.varianceAccountedFor (predVec p.2 p.1) p.1
  have hW : Measurable W := by
    change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Statistics.varianceAccountedFor p.1 p.2) ∘
        fun p : (Fin n → ℝ) × (Fin n → ℱ → ℝ) ↦ (predVec p.2 p.1, p.1))
    exact measurable_varianceAccountedFor.comp
      ((hpred.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_fst)
  have hevalX : Measurable (fun ω (i : Fin n) ↦ evalFamily ℱ (Z i ω).1) :=
    measurable_pi_iff.2 fun i ↦ measurable_evalFamily_comp ℱ (fun ω ↦ (Z i ω).1)
      fun f hf ↦ (hℱ f hf).comp (measurable_fst.comp (hZ.measurable i))
  have hY : ∀ σ : Equiv.Perm (Fin n), Measurable (fun ω ↦ Statistics.varianceAccountedFor
      (predVec (fun i ↦ evalFamily ℱ (Z i ω).1) (fun i ↦ (Z (σ i) ω).2))
      (fun i ↦ (Z (σ i) ω).2)) := fun σ ↦ by
    have hYσ : Measurable (fun ω (i : Fin n) ↦ (Z (σ i) ω).2) :=
      measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable (σ i))
    change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Statistics.varianceAccountedFor p.1 p.2) ∘
        fun ω ↦ (predVec (fun i ↦ evalFamily ℱ (Z i ω).1) (fun i ↦ (Z (σ i) ω).2),
          fun i ↦ (Z (σ i) ω).2))
    exact measurable_varianceAccountedFor.comp ((hpred.comp (hevalX.prodMk hYσ)).prodMk hYσ)
  exact condDistrib_ae_eq_of_map_prod_eq
    (measurable_empiricalEvalPair hℱ hZ.measurable) (hY τ) (hY 1)
    (map_empirical_perm_eq hZ _ (measurable_evalFamily_comp_fst hℱ) hH0 W hW τ)

/-- **Repaired Proposition 2 (`main.tex`, line 317, Factorized Predictor Form)**:
Whenever an estimator `fHat` produces fitted values `(fun i ↦ fHat x y' (x i))` that factor
measurably through the $\mathcal{F}$-evaluation matrix `(fun i ↦ evalFamily ℱ (x i))` and `y'`
(as is the case for any empirical risk minimizer selected from the empirical process over
$\mathcal{F}$), the conditional distribution of `sampleRSquared` given
$(P_n^{\mathcal{F}(X)}, P_n^Y)$ is identical almost surely for all permutations $\tau$ under
$H_0$. -/
theorem repaired_prop2_condDistrib_rSquared_of_evalFactor {n : ℕ} [NeZero n]
    {ℱ : Set (𝒳 → ℝ)} (hℱ : ∀ f ∈ ℱ, Measurable f)
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : IsIIDSample Z ν μ) (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ predVec p.1 p.2))
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ evalFamily ℱ (x i)) y')
    (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω ↦ sampleRSquared
        (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z (τ i) ω).2))
        (fun i ↦ (Z i ω).1) (fun i ↦ (Z (τ i) ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω))]
    condDistrib
      (fun ω ↦ sampleRSquared
        (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
        (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
      (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ := by
  simp_rw [sampleRSquared_eq_varianceAccountedFor, hfactor]
  exact repaired_prop2_condDistrib_rSquared_eval hℱ hZ hH0 hpred τ

/-- **Repaired Proposition 2 (`main.tex`, line 317, Full-Independence / Predictor-Conditioned
Form)**: Under $Y \perp X$ (which is equivalent to $H_0$ whenever $\sigma((f(X))_{f \in
\mathcal{F}}) = \sigma(X)$), for any measurable empirical risk estimator $\hat{f}$, the
conditional distribution of $R^2$ computed on $\{(X_i, Y_{\tau(i)})\}$ given $(P_n^X, P_n^Y)$
does not depend on the permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ almost surely. -/
theorem repaired_prop2_condDistrib_rSquared_predictor {n : ℕ} [NeZero n]
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : IsIIDSample Z ν μ) (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) Prod.fst ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    (hfHat : Measurable (fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ fun i ↦ fHat p.1 p.2 (p.1 i)))
    (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω ↦ sampleRSquared
        (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z (τ i) ω).2))
        (fun i ↦ (Z i ω).1) (fun i ↦ (Z (τ i) ω).2))
      (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω))]
    condDistrib
      (fun ω ↦ sampleRSquared
        (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
        (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
      (fun ω ↦ (empiricalPredictorMeasure (fun i ω' ↦ (Z i ω').1) ω,
        empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ := by
  let W : (Fin n → ℝ) × (Fin n → 𝒳) → ℝ :=
    fun p ↦ Statistics.varianceAccountedFor (fun i ↦ fHat p.2 p.1 (p.2 i)) p.1
  have hW : Measurable W := by
    change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Statistics.varianceAccountedFor p.1 p.2) ∘
        fun p : (Fin n → ℝ) × (Fin n → 𝒳) ↦ (fun i ↦ fHat p.2 p.1 (p.2 i), p.1))
    exact measurable_varianceAccountedFor.comp
      ((hfHat.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_fst)
  have hXvec : Measurable (fun ω (i : Fin n) ↦ (Z i ω).1) :=
    measurable_pi_iff.2 fun i ↦ measurable_fst.comp (hZ.measurable i)
  have hY : ∀ σ : Equiv.Perm (Fin n), Measurable (fun ω ↦ sampleRSquared
      (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z (σ i) ω).2))
      (fun i ↦ (Z i ω).1) (fun i ↦ (Z (σ i) ω).2)) := fun σ ↦ by
    have hYσ : Measurable (fun ω (i : Fin n) ↦ (Z (σ i) ω).2) :=
      measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable (σ i))
    simp_rw [sampleRSquared_eq_varianceAccountedFor]
    change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      Statistics.varianceAccountedFor p.1 p.2) ∘
        fun ω ↦ (fun i ↦ fHat (fun k ↦ (Z k ω).1) (fun k ↦ (Z (σ k) ω).2) (Z i ω).1,
          fun i ↦ (Z (σ i) ω).2))
    exact measurable_varianceAccountedFor.comp ((hfHat.comp (hXvec.prodMk hYσ)).prodMk hYσ)
  refine condDistrib_ae_eq_of_map_prod_eq
    (measurable_empiricalPredictorPair hZ.measurable) (hY τ) (hY 1) ?_
  simp_rw [sampleRSquared_eq_varianceAccountedFor]
  exact map_empirical_perm_eq hZ Prod.fst measurable_fst hIndep W hW τ

/-- **Repaired Proposition 1 (`main.tex`, line 284, Arbitrary-Class Conditional Probability
Form)**: For an arbitrary (possibly uncountable) class $\mathcal{F}$ of measurable functions, under
$H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ and any measurable event $S$ of the evaluation-response
array $\big((f(X_i), Y_{\tau(i)})\big)_{i, f}$, its conditional probability given
$(P_n^{\mathcal{F}(X)}, P_n^Y)$ is invariant under $\tau$ almost surely. -/
theorem repaired_prop1_condProb_eval {n : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    (τ : Equiv.Perm (Fin n)) {S : Set (Fin n → ℱ → ℝ × ℝ)} (hS : MeasurableSet S) :
    μ[((fun ω (i : Fin n) (f : ℱ) ↦ (f.1 (Z i ω).1, (Z (τ i) ω).2)) ⁻¹' S).indicator
        (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap
        (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) inferInstance] =ᵐ[μ]
    μ[((fun ω (i : Fin n) (f : ℱ) ↦ (f.1 (Z i ω).1, (Z i ω).2)) ⁻¹' S).indicator
        (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap
        (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
          empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) inferInstance] := by
  let C : Ω → ProbabilityMeasure (ℱ → ℝ) × ProbabilityMeasure ℝ := fun ω ↦
    (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
      empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)
  let A : Equiv.Perm (Fin n) → Ω → (Fin n → ℱ → ℝ × ℝ) := fun σ ω i f ↦
    (f.1 (Z i ω).1, (Z (σ i) ω).2)
  have hC : Measurable C := measurable_empiricalEvalPair hℱ hZ.measurable
  have hA : ∀ σ, Measurable (A σ) := fun σ ↦
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun f ↦
      ((hℱ f.1 f.2).comp (measurable_fst.comp (hZ.measurable i))).prodMk
        (measurable_snd.comp (hZ.measurable (σ i)))
  have hm : MeasurableSpace.comap C inferInstance ≤ ‹MeasurableSpace Ω› := hC.comap_le
  have hint : ∀ σ, Integrable ((A σ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))) μ := fun σ ↦
    (integrable_const (1 : ℝ)).indicator ((hA σ) hS)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hint τ)
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  · rcases hs with ⟨B, hB, rfl⟩
    have hpre : MeasurableSet (C ⁻¹' B) := hC hB
    change ∫ x in C ⁻¹' B, μ[(A 1 ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap C inferInstance] x ∂μ =
      ∫ x in C ⁻¹' B, (A τ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) x ∂μ
    rw [setIntegral_condExp hm (hint 1) ⟨B, hB, rfl⟩]
    rw [integral_indicator ((hA 1) hS), integral_indicator ((hA τ) hS),
      setIntegral_const, setIntegral_const, Measure.real_def, Measure.real_def,
      Measure.restrict_apply ((hA 1) hS), Measure.restrict_apply ((hA τ) hS)]
    simp only [smul_eq_mul, mul_one]
    have hmap : μ.map (fun ω ↦ (C ω, A τ ω)) = μ.map (fun ω ↦ (C ω, A 1 ω)) :=
      repaired_prop1_joint_law_eval hℱ hZ hH0 τ
    have hBS : MeasurableSet (B ×ˢ S) := hB.prod hS
    have h1 := congrArg (fun M ↦ (M (B ×ˢ S)).toReal) hmap
    rw [Measure.map_apply (hC.prodMk (hA τ)) hBS,
      Measure.map_apply (hC.prodMk (hA 1)) hBS] at h1
    have hpre_eq : ∀ σ, (fun ω ↦ (C ω, A σ ω)) ⁻¹' (B ×ˢ S) = A σ ⁻¹' S ∩ C ⁻¹' B := by
      intro σ; ext ω; simp [and_comm]
    simpa [hpre_eq] using h1.symm

/-- **Repaired Proposition 1 (`main.tex`, line 284, Fixed-Index Arbitrary-Class Conditional
Probability Form)**: For an arbitrary class $\mathcal{F}$ of measurable functions and fixed index
$i \in \mathrm{Fin}\,n$, under $H_0$ the conditional probability of any measurable event of
$\big((f(X_i), Y_{\tau(i)})\big)_{f \in \mathcal{F}}$ given $(P_n^{\mathcal{F}(X)}, P_n^Y)$ is
invariant under $\tau$ almost surely. -/
theorem repaired_prop1_condProb_marginal_eval {n : ℕ} [NeZero n] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    (i : Fin n) (τ : Equiv.Perm (Fin n)) {S : Set (ℱ → ℝ × ℝ)} (hS : MeasurableSet S) :
    μ[((fun ω (f : ℱ) ↦ (f.1 (Z i ω).1, (Z (τ i) ω).2)) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap
        (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
          empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) inferInstance] =ᵐ[μ]
    μ[((fun ω (f : ℱ) ↦ (f.1 (Z i ω).1, (Z i ω).2)) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap
        (fun ω ↦ (empiricalEvalMeasure ℱ (fun k ω' ↦ (Z k ω').1) ω,
          empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) inferInstance] := by
  let S' : Set (Fin n → ℱ → ℝ × ℝ) := (fun g : Fin n → ℱ → ℝ × ℝ ↦ g i) ⁻¹' S
  have hS' : MeasurableSet S' := (measurable_pi_apply i) hS
  simpa [S', Set.preimage_preimage] using repaired_prop1_condProb_eval hℱ hZ hH0 τ hS'

/-- **Repaired Proposition 1 (`main.tex`, line 284, Fixed-Index Predictor-Conditioned Form)**:
For each fixed index $i \in \mathrm{Fin}\,n$, under $Y \perp X$, conditionally on $(P_n^X, P_n^Y)$,
the conditional distribution of $(X_i, Y_{\tau(i)})$ is invariant under $\tau$ almost surely. -/
theorem repaired_prop1_condDistrib_marginal_predictor {n : ℕ} [NeZero n] [StandardBorelSpace 𝒳]
    [Nonempty 𝒳] {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hZ : IsIIDSample Z ν μ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) Prod.fst ν)
    (i : Fin n) (τ : Equiv.Perm (Fin n)) :
    condDistrib
      (fun ω ↦ ((Z i ω).1, (Z (τ i) ω).2))
      (fun ω ↦ (empiricalPredictorMeasure (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) μ
      =ᵐ[μ.map (fun ω ↦ (empiricalPredictorMeasure (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω))]
    condDistrib
      (fun ω ↦ ((Z i ω).1, (Z i ω).2))
      (fun ω ↦ (empiricalPredictorMeasure (fun k ω' ↦ (Z k ω').1) ω,
        empiricalResponseMeasure (fun k ω' ↦ (Z k ω').2) ω)) μ := by
  let W : (Fin n → ℝ) × (Fin n → 𝒳) → 𝒳 × ℝ := fun p ↦ (p.2 i, p.1 i)
  have hW : Measurable W :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hY : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun ω ↦ ((Z i ω).1, (Z (σ i) ω).2)) := fun σ ↦
    (measurable_fst.comp (hZ.measurable i)).prodMk (measurable_snd.comp (hZ.measurable (σ i)))
  exact condDistrib_ae_eq_of_map_prod_eq
    (measurable_empiricalPredictorPair hZ.measurable) (hY τ) (hY 1)
    (map_empirical_perm_eq hZ Prod.fst measurable_fst hIndep W hW τ)

omit [MeasurableSpace 𝒳] in
/-- For any finite nonempty function class $\mathcal{F}$ and measurable loss function $L$, there
exists an empirical risk minimizer selector $\hat{f}$ satisfying Eq. (4) whose fitted
predictions $(x, y') \mapsto (\hat{f}_{x, y'}(x_i))_{i=1}^n$ factor measurably through the
$\mathcal{F}$-evaluation matrix $(f(x_i))_{i, f}$ and $y'$. -/
theorem exists_measurable_evalFactor_erm_of_finite {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    [Finite ℱ] [Nonempty ℱ] {L : ℝ → ℝ → ℝ} (hL : Measurable (Function.uncurry L)) :
    ∃ (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
      (predVec : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ x y', IsEmpiricalRiskMinimizer ℱ L x y' (fHat x y')) ∧
      Measurable (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ predVec p.1 p.2) ∧
      (∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ evalFamily ℱ (x i)) y') := by
  classical
  cases nonempty_fintype ℱ
  let e : Fin (Fintype.card ℱ) ≃ ℱ := (Fintype.equivFin ℱ).symm
  have hcard : 0 < Fintype.card ℱ := Fintype.card_pos
  let risk : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → Fin (Fintype.card ℱ) → ℝ :=
    fun E y' k ↦ ∑ i : Fin n, L (E i (e k)) (y' i)
  have hrisk_meas : ∀ k, Measurable (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦
      risk p.1 p.2 k) := fun k ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ by
      change Measurable (Function.uncurry L ∘
        fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ (p.1 i (e k), p.2 i))
      exact hL.comp
        (((measurable_pi_apply (e k)).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  let minSet : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → Finset (Fin (Fintype.card ℱ)) :=
    fun E y' ↦ Finset.univ.filter fun k ↦ ∀ j, risk E y' k ≤ risk E y' j
  have hminSet_ne : ∀ E y', (minSet E y').Nonempty := fun E y' ↦ by
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_min_image Finset.univ (risk E y') ⟨⟨0, hcard⟩, Finset.mem_univ _⟩
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, fun j ↦ hk j (Finset.mem_univ j)⟩⟩
  let argminIdx : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → Fin (Fintype.card ℱ) :=
    fun E y' ↦ (minSet E y').min' (hminSet_ne E y')
  have hargmin_min : ∀ E y' j, risk E y' (argminIdx E y') ≤ risk E y' j := fun E y' j ↦
    (Finset.mem_filter.1 ((minSet E y').min'_mem (hminSet_ne E y'))).2 j
  have hargmin_eq_iff : ∀ E y' k, argminIdx E y' = k ↔
      (∀ j, risk E y' k ≤ risk E y' j) ∧ (∀ j < k, ∃ m, risk E y' m < risk E y' j) := by
    intro E y' k
    constructor
    · intro hk
      have hmem : argminIdx E y' ∈ minSet E y' := (minSet E y').min'_mem (hminSet_ne E y')
      rw [hk, Finset.mem_filter] at hmem
      refine ⟨hmem.2, fun j hj ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      have hj_mem : j ∈ minSet E y' := Finset.mem_filter.2 ⟨Finset.mem_univ j, hnot⟩
      have hle : argminIdx E y' ≤ j := Finset.min'_le (minSet E y') j hj_mem
      exact hle.not_gt (hk ▸ hj)
    · rintro ⟨hk_min, hj_not⟩
      have hk_mem : k ∈ minSet E y' := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk_min⟩
      refine le_antisymm (Finset.min'_le (minSet E y') k hk_mem) ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨m, hm⟩ := hj_not (argminIdx E y') hlt
      exact (hargmin_min E y' m).not_gt hm
  have hargmin_meas : ∀ k, MeasurableSet {p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) |
      argminIdx p.1 p.2 = k} := by
    intro k
    have heq : {p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) | argminIdx p.1 p.2 = k} =
        (⋂ j, {p | risk p.1 p.2 k ≤ risk p.1 p.2 j}) ∩
          ⋂ j : {j : Fin (Fintype.card ℱ) // j < k},
            ⋃ m, {p | risk p.1 p.2 m < risk p.1 p.2 j.1} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
        Subtype.forall]
      exact hargmin_eq_iff p.1 p.2 k
    rw [heq]
    refine (MeasurableSet.iInter fun j ↦ measurableSet_le (hrisk_meas k) (hrisk_meas j)).inter ?_
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun m ↦
      measurableSet_lt (hrisk_meas m) (hrisk_meas j.1)
  let predVec : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun E y' i ↦ E i (e (argminIdx E y'))
  let fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ) :=
    fun x y' ↦ (e (argminIdx (fun i ↦ evalFamily ℱ (x i)) y')).1
  refine ⟨fHat, predVec, ?_, ?_, ?_⟩
  · intro x y'
    refine ⟨(e _).2, fun f hf ↦ ?_⟩
    let k := e.symm ⟨f, hf⟩
    have hk := hargmin_min (fun i ↦ evalFamily ℱ (x i)) y' k
    simpa [empiricalRisk_def, risk, fHat, k, evalFamily_apply] using hk
  · refine measurable_pi_iff.2 fun i ↦ ?_
    have hsum : (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ predVec p.1 p.2 i) =
        fun p ↦ ∑ k : Fin (Fintype.card ℱ),
          Set.indicator {q : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) | argminIdx q.1 q.2 = k}
            (fun q ↦ q.1 i (e k)) p := by
      ext p
      simp only [predVec]
      rw [Finset.sum_eq_single (argminIdx p.1 p.2)]
      · simp [Set.indicator_of_mem]
      · intro k _ hk
        simp [Set.indicator_of_notMem, hk.symm]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact ((measurable_pi_apply (e k)).comp ((measurable_pi_apply i).comp measurable_fst)).indicator
      (hargmin_meas k)
  · intro x y'
    rfl

/-- **Repaired Proposition 2 (`main.tex`, line 317, Finite-Class Empirical Risk Minimizer Form)**:
For any finite nonempty measurable class $\mathcal{F}$ and measurable loss $L$, there exists an
empirical risk minimizer selector $\hat{f}$ satisfying Eq. (4) for all samples $(x, y')$
such that under $H_0$, the conditional distribution of $R^2$ given $(P_n^{\mathcal{F}(X)}, P_n^Y)$
does not depend on $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ almost surely. -/
theorem repaired_prop2_condDistrib_rSquared_of_finite_erm {n : ℕ} [NeZero n]
    {ℱ : Set (𝒳 → ℝ)} [Finite ℱ] [Nonempty ℱ] (hℱ : ∀ f ∈ ℱ, Measurable f)
    {L : ℝ → ℝ → ℝ} (hL : Measurable (Function.uncurry L)) :
    ∃ fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ),
      (∀ x y', IsEmpiricalRiskMinimizer ℱ L x y' (fHat x y')) ∧
      ∀ {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ],
        IsIIDSample Z ν μ → RegressionNullHypothesis ℱ Prod.fst Prod.snd ν →
        ∀ τ : Equiv.Perm (Fin n),
          condDistrib
            (fun ω ↦ sampleRSquared
              (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z (τ i) ω).2))
              (fun i ↦ (Z i ω).1) (fun i ↦ (Z (τ i) ω).2))
            (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
              empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ
            =ᵐ[μ.map (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
              empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω))]
          condDistrib
            (fun ω ↦ sampleRSquared
              (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
              (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
            (fun ω ↦ (empiricalEvalMeasure ℱ (fun i ω' ↦ (Z i ω').1) ω,
              empiricalResponseMeasure (fun i ω' ↦ (Z i ω').2) ω)) μ := by
  obtain ⟨fHat, predVec, herm, hpred, hfactor⟩ :=
    exists_measurable_evalFactor_erm_of_finite (n := n) (ℱ := ℱ) hL
  exact ⟨fHat, herm, fun hZ hH0 τ ↦
    repaired_prop2_condDistrib_rSquared_of_evalFactor hℱ hZ hH0 hpred hfactor τ⟩

end ConditionalPermutationInvariance

end Papers.arxiv_2305_02685
