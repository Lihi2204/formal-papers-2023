module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.Admissibility.Basic
public import PaperLib.Statistics.Estimation.HudsonIdentity.ShrinkageRisk

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Shrinkage Estimators and Quadratic Risk in Hudson Exponential Families

This module formalizes the foundational definitions, estimators, Condition $\mathbf{C}$, and
main risk-domination theorem (Theorem 2.1) of S. B. Kologrivova and
E. A. Pchelintsev, *Improved parameter estimation for a family of exponential distributions*
(`arXiv:2308.02641`, `v1`).

## Main declarations

- **Definitions (`Papers.arxiv_2308_02641`)**: `quadRisk`, `quadRisk_def`, `mleEstimator`,
  `mleEstimator_def`, `mleEstimator_apply`, `hudsonEstimator`, `hudsonEstimator_def`,
  `hudsonEstimator_apply`, `shrinkageEstimator`, `shrinkageEstimator_def`,
  `shrinkageEstimator_apply`, `shrinkageEstimator_zero_const`, `ConditionC`,
  `conditionC_iff`, `UniformConditionC`, `uniformConditionC_iff`, `DominatesUnderQuadRisk`,
  `dominatesUnderQuadRisk_iff`.
- **Main theorem (`Papers.arxiv_2308_02641`)**: `quadRisk_mle_pi_eq`, `theorem_2_1_risk_eq`,
  `theorem_2_1_dominates`, `theorem_2_1_preserves_minimax`, `theorem_2_1_optimal_choice`. (The
  correlated marginal dependence counterexample lives in
  `Papers.arxiv_2308_02641.DependentCounterexample`, and the unbounded and bounded minimaxity
  counterexamples live in `Papers.arxiv_2308_02641.Theorem21Counterexamples`.)

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`):
  - `\eqref{den}`–`\eqref{lemStein}`: realized by `ProbabilityTheory.HudsonExponentialFamily`.
  - `\eqref{risk}`: `quadRisk`.
  - `\eqref{Hudson_est}`: `hudsonEstimator`.
  - `\eqref{impr}`: `shrinkageEstimator`.
  - Condition $\mathbf{C}$: `ConditionC` and `UniformConditionC`.
  - Theorem 2.1: `theorem_2_1_risk_eq` (part a),
    `theorem_2_1_dominates` / `theorem_2_1_preserves_minimax` (part b),
    `theorem_2_1_optimal_choice` (part c).

## Formalization notes

- **Dependence vs. independence (`main.tex:97, 143, 161–167, 205–206`)**: Theorem 2.1 and the
  introduction specify only the univariate marginal densities `\eqref{den}` and assert validity for
  dependent observation schemes. For a correlated bivariate Gaussian vector `Y ~ N_2(0, V)` with
  `V = !![1, 1 - 2⁻⁸⁰; 1 - 2⁻⁸⁰, 1]` (whose marginals are standard normal `gaussianReal 0 1`),
  Theorem 2.1(a)'s marginal formula `2 + c^2 - 2c E[‖Y‖⁻¹]` becomes strictly negative at `c = 1`
  (`DependentCounterexample`), contradicting nonnegativity of `quadRisk`. Theorem 2.1 is therefore
  formalized under product measures `Measure.pi fun i ↦ E.measure (θ i)`.
- **Minimaxity in Theorem 2.1(b) (`main.tex:101, 164`)**: Strictly dominating `\delta^0`
  preserves minimaxity *whenever* `\delta^0` itself is minimax on `\Theta`
  (`theorem_2_1_preserves_minimax`); see `Theorem21Counterexamples` for both the unbounded-domain
  and bounded-ball refutations.
- **Minimal gain exponent (`main.tex:202`)**: At `c = (d - 1)a^*`, the minimal risk gain is written
  as `\Delta(\theta) \le -(d - 1)a^{*2}` rather than the exact quadratic minimum
  `-(d - 1)^2 a^{*2}`; both inequalities hold for `d \ge 2` (`theorem_2_1_optimal_choice`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_02641

/-! ### Section 1: Quadratic Risk, Estimators, and Condition C -/

/-- Quadratic risk `R(θ, δ) = E_P[‖δ(X) - θ‖₂²]` of an estimator `δ : (ι → ℝ) → (ι → ℝ)` under a
measure `P` on `ι → ℝ` (`\eqref{risk}`). -/
@[expose] def quadRisk {ι : Type*} [Fintype ι] (P : Measure (ι → ℝ)) (θ : ι → ℝ)
    (δ : (ι → ℝ) → (ι → ℝ)) : ℝ :=
  ∫ x : ι → ℝ, ∑ i : ι, (δ x i - θ i) ^ 2 ∂P

/-- Unfolding formula for `quadRisk`. -/
theorem quadRisk_def {ι : Type*} [Fintype ι] (P : Measure (ι → ℝ)) (θ : ι → ℝ)
    (δ : (ι → ℝ) → (ι → ℝ)) :
    quadRisk P θ δ = ∫ x : ι → ℝ, ∑ i : ι, (δ x i - θ i) ^ 2 ∂P := rfl

/-- The classical observation/maximum-likelihood estimator `δ⁰(x) = x`. -/
@[expose] def mleEstimator {ι : Type*} (x : ι → ℝ) : ι → ℝ := x

/-- Unfolding formula for `mleEstimator`. -/
theorem mleEstimator_def {ι : Type*} : (mleEstimator : (ι → ℝ) → (ι → ℝ)) = id := rfl

/-- Coordinatewise evaluation of `mleEstimator`. -/
@[simp, grind =] theorem mleEstimator_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    mleEstimator x i = x i := rfl

/-- Hudson's shrinkage estimator `δᴴ(x) = x - ((|ι| - 2) / S(x)) * b(x)` (`\eqref{Hudson_est}`). -/
@[expose] def hudsonEstimator {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i - (((Fintype.card ι : ℝ) - 2) / canonNormSq b x) * b (x i)

/-- Unfolding formula for `hudsonEstimator`. -/
theorem hudsonEstimator_def {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (x : ι → ℝ) :
    hudsonEstimator b x = fun i ↦ x i - (((Fintype.card ι : ℝ) - 2) / canonNormSq b x) * b (x i) :=
  rfl

/-- Coordinatewise evaluation of `hudsonEstimator`. -/
@[simp, grind =] theorem hudsonEstimator_apply {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (x : ι → ℝ)
    (i : ι) :
    hudsonEstimator b x i = x i - (((Fintype.card ι : ℝ) - 2) / canonNormSq b x) * b (x i) :=
  rfl

/-- Proposed unit-vector shrinkage estimator `δ*(x) = x - (c / √S(x)) * b(x)` (`\eqref{impr}`). -/
@[expose] def shrinkageEstimator {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (c : ℝ) (x : ι → ℝ)
    (i : ι) : ℝ :=
  x i - (c / Real.sqrt (canonNormSq b x)) * b (x i)

/-- Unfolding formula for `shrinkageEstimator`. -/
theorem shrinkageEstimator_def {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (c : ℝ) (x : ι → ℝ) :
    shrinkageEstimator b c x = fun i ↦ x i - (c / Real.sqrt (canonNormSq b x)) * b (x i) := rfl

/-- Coordinatewise evaluation of `shrinkageEstimator`. -/
@[simp, grind =] theorem shrinkageEstimator_apply {ι : Type*} [Fintype ι] (b : ℝ → ℝ) (c : ℝ)
    (x : ι → ℝ) (i : ι) :
    shrinkageEstimator b c x i = x i - (c / Real.sqrt (canonNormSq b x)) * b (x i) := rfl

/-- At `c = 0`, `shrinkageEstimator b 0 x` reduces to the identity observation `x`. -/
@[simp, grind =] theorem shrinkageEstimator_zero_const {ι : Type*} [Fintype ι] (b : ℝ → ℝ)
    (x : ι → ℝ) : shrinkageEstimator b 0 x = x := by ext i; simp

/-- Pointwise **Condition `C`**: there exists `a_* > 0` such that
`a_* ≤ E_P[S(X)⁻¹/²]` where `S(x) = ∑ i, b(x i) ^ 2`. -/
def ConditionC {ι : Type*} [Fintype ι] (P : Measure (ι → ℝ)) (b : ℝ → ℝ) : Prop :=
  ∃ a_star : ℝ, 0 < a_star ∧
    a_star ≤ ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂P

/-- Unfolding equivalence for `ConditionC`. -/
theorem conditionC_iff {ι : Type*} [Fintype ι] (P : Measure (ι → ℝ))
    (b : ℝ → ℝ) :
    ConditionC P b ↔
      ∃ a_star : ℝ, 0 < a_star ∧
        a_star ≤ ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂P :=
  Iff.rfl

/-- Uniform **Condition `C`** over a parameter set `Θ ⊆ ℝ^ι`: there exists a common constant
`a_* > 0` such that `a_* ≤ E_{P θ}[S(X)⁻¹/²]` for every `θ ∈ Θ`. -/
def UniformConditionC {ι : Type*} [Fintype ι] (P : (ι → ℝ) → Measure (ι → ℝ)) (b : ℝ → ℝ)
    (Θ : Set (ι → ℝ)) : Prop :=
  ∃ a_star : ℝ, 0 < a_star ∧
    ∀ θ ∈ Θ, a_star ≤ ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂(P θ)

/-- Unfolding equivalence for `UniformConditionC`. -/
theorem uniformConditionC_iff {ι : Type*} [Fintype ι]
    (P : (ι → ℝ) → Measure (ι → ℝ)) (b : ℝ → ℝ) (Θ : Set (ι → ℝ)) :
    UniformConditionC P b Θ ↔
      ∃ a_star : ℝ, 0 < a_star ∧
        ∀ θ ∈ Θ, a_star ≤ ∫ x : ι → ℝ, (canonNormSq b x) ^ (-(1 / 2 : ℝ)) ∂(P θ) :=
  Iff.rfl

/-- Strict quadratic-risk dominance of estimator `δ₁` over `δ₀` on a parameter set `Θ`. -/
def DominatesUnderQuadRisk {ι : Type*} [Fintype ι] (P : (ι → ℝ) → Measure (ι → ℝ))
    (Θ : Set (ι → ℝ)) (δ₁ δ₀ : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ θ ∈ Θ, quadRisk (P θ) θ δ₁ < quadRisk (P θ) θ δ₀

/-- Unfolding equivalence for `DominatesUnderQuadRisk`. -/
theorem dominatesUnderQuadRisk_iff {ι : Type*} [Fintype ι]
    (P : (ι → ℝ) → Measure (ι → ℝ)) (Θ : Set (ι → ℝ)) (δ₁ δ₀ : (ι → ℝ) → (ι → ℝ)) :
    DominatesUnderQuadRisk P Θ δ₁ δ₀ ↔
      ∀ θ ∈ Θ, quadRisk (P θ) θ δ₁ < quadRisk (P θ) θ δ₀ :=
  Iff.rfl

/-! ### Section 2: Main Result (Theorem 2.1) -/

/-- Under a product of Hudson exponential family laws `Measure.pi fun i ↦ E.measure (θ i)` with
finite coordinate variances, the quadratic risk of `mleEstimator` is the sum of the coordinate
second centered moments. -/
theorem quadRisk_mle_pi_eq (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet)
    (hmse : ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (E.measure (θ i))) :
    quadRisk (Measure.pi fun i ↦ E.measure (θ i)) θ mleEstimator =
      ∑ i : ι, ∫ u : ℝ, (u - θ i) ^ 2 ∂(E.measure (θ i)) := by
  let ν : ι → Measure ℝ := fun i ↦ E.measure (θ i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ E.isProbabilityMeasure (hθ i)
  have hint_i (i : ι) : Integrable (fun x : ι → ℝ ↦ (x i - θ i) ^ 2) (Measure.pi ν) :=
    (measurePreserving_eval ν i).integrable_comp_of_integrable (hmse i)
  rw [quadRisk_def]
  dsimp only [mleEstimator]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∫ a : ι → ℝ, (a i - θ i) ^ 2 ∂Measure.pi ν = ∫ u : ℝ, (u - θ i) ^ 2 ∂ν i
  rw [← (measurePreserving_eval ν i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
    ((measurePreserving_eval ν i).map_eq ▸ (hmse i).aestronglyMeasurable)]

private lemma tendsto_nat_inv_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma mul_rpow_neg_three_half {t : ℝ} (ht : 0 < t) :
    t * t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
  calc t * t ^ (-(3 / 2 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
    _ = t ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add ht _ _).symm
    _ = t ^ (-(1 / 2 : ℝ)) := by norm_num

private lemma integrable_abs_sub_pi {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (θ : ι → ℝ)
    (hmse : ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (ν i)) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ |x i - θ i|) (Measure.pi ν) := by
  refine (measurePreserving_eval ν i).integrable_comp_of_integrable
    (((integrable_const (1 : ℝ)).add (hmse i)).mono'
      (by fun_prop : Continuous fun u : ℝ ↦ |u - θ i|).aestronglyMeasurable ?_)
  filter_upwards with u; simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
  nlinarith [sq_nonneg (|u - θ i| - 1), sq_abs (u - θ i)]

private lemma abs_div_sqrt_canonNormSq_add_le {ι : Type*} [Fintype ι]
    (b : ℝ → ℝ) (i : ι) {ε : ℝ} (hε : 0 ≤ ε) (x : ι → ℝ) :
    |b (x i) / Real.sqrt (canonNormSq b x + ε)| ≤ 1 := by
  by_cases h0 : Real.sqrt (canonNormSq b x + ε) = 0
  · rw [h0, div_zero, abs_zero]; exact zero_le_one
  · have hpos : 0 < Real.sqrt (canonNormSq b x + ε) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact (by rw [Real.sqrt_sq_eq_abs] : |b (x i)| ≤ Real.sqrt (b (x i) ^ 2)).trans
      (Real.sqrt_le_sqrt ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (b (x j)))
        (Finset.mem_univ i)).trans (by linarith [canonNormSq_def b x])))

private lemma aestronglyMeasurable_canonStat_pi (E : HudsonExponentialFamily)
    {ι : Type*} [Fintype ι] (θ : ι → ℝ) (hθ : ∀ j, θ j ∈ E.paramSet)
    {g : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hg : ∀ b : ℝ → ℝ, Measurable b → Measurable (fun x ↦ g x (fun j ↦ b (x j)))) :
    AEStronglyMeasurable (fun x ↦ g x (fun j ↦ E.canonStat (x j)))
      (Measure.pi fun j ↦ E.measure (θ j)) :=
  E.aestronglyMeasurable_of_eqOn_support_pi θ hθ (hg _ E.measurable_indicator_canonStat)
    fun x hx ↦ by congr 1; funext j; exact Set.indicator_of_mem (hx j) E.canonStat

private def regRatio (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (ε : ℝ) (i : ι) (z : ι → ℝ) : ℝ :=
  E.canonStat (z i) / Real.sqrt (canonNormSq E.canonStat z + ε)

private lemma hasFDerivAt_regRatio (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (i : ι) {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ} (hx : ∀ j, x j ∈ E.support) :
    HasFDerivAt (regRatio E ε i)
      (((E.weight (x i))⁻¹ * (canonNormSq E.canonStat x + ε) ^ (-(1 / 2 : ℝ))) •
        ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i +
        E.canonStat (x i) • ((-(1 / 2 : ℝ) * (canonNormSq E.canonStat x + ε) ^ (-(3 / 2 : ℝ))) •
            ∑ j : ι, (2 * E.canonStat (x j) * (E.weight (x j))⁻¹) •
              ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j)) x := by
  have hcoord (j : ι) : HasFDerivAt (fun z : ι → ℝ ↦ E.canonStat (z j))
      ((E.weight (x j))⁻¹ • ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j) x :=
    (E.hasDerivAt_canonStat (x j) (hx j)).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j).hasFDerivAt
  have hsq_j (j : ι) : HasFDerivAt (fun z : ι → ℝ ↦ E.canonStat (z j) ^ 2)
      ((2 * E.canonStat (x j) * (E.weight (x j))⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j) x := by
    have hprod : HasFDerivAt (fun z : ι → ℝ ↦ E.canonStat (z j) * E.canonStat (z j))
        ((2 * E.canonStat (x j) * (E.weight (x j))⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j) x :=
      ((hcoord j).mul (hcoord j)).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
    simpa [sq] using hprod
  have hS : HasFDerivAt (fun z : ι → ℝ ↦ canonNormSq E.canonStat z + ε)
      (∑ j : ι, (2 * E.canonStat (x j) * (E.weight (x j))⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) j) x :=
    (HasFDerivAt.fun_sum fun j _ ↦ hsq_j j).add_const ε
  have hS_pos : 0 < canonNormSq E.canonStat x + ε := by linarith [canonNormSq_nonneg E.canonStat x]
  have hreg_eq : regRatio E ε i =
      fun z ↦ E.canonStat (z i) * (canonNormSq E.canonStat z + ε) ^ (-(1 / 2 : ℝ)) := by
    ext z; dsimp [regRatio]
    have hnn : 0 ≤ ∑ j : ι, E.canonStat (z j) ^ 2 + ε := by positivity
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hnn]
  rw [hreg_eq]
  refine ((hcoord i).mul (((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
    (x := canonNormSq E.canonStat x + ε) (Or.inl hS_pos.ne')).congr_deriv (by
      norm_num : -(1 / 2 : ℝ) * (canonNormSq E.canonStat x + ε) ^ (-(1 / 2 : ℝ) - 1) =
        -(1 / 2 : ℝ) * (canonNormSq E.canonStat x + ε) ^ (-(3 / 2 : ℝ)))).comp_hasFDerivAt
    x hS)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, smul_eq_mul]; ring

private lemma weight_mul_fderiv_regRatio
    (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ} (hx : ∀ j, x j ∈ E.support) :
    E.weight (x i) * fderiv ℝ (regRatio E ε i) x (Pi.single i 1) =
      (canonNormSq E.canonStat x + ε) ^ (-(1 / 2 : ℝ)) -
        E.canonStat (x i) ^ 2 * (canonNormSq E.canonStat x + ε) ^ (-(3 / 2 : ℝ)) := by
  rw [(hasFDerivAt_regRatio E i hε hx).fderiv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hw := mul_inv_cancel₀ (E.weight_pos (x i) (hx i)).ne'
  linear_combination ((canonNormSq E.canonStat x + ε) ^ (-(1 / 2 : ℝ)) -
    E.canonStat (x i) ^ 2 * (canonNormSq E.canonStat x + ε) ^ (-(3 / 2 : ℝ))) * hw

private lemma integrable_cross_reg_pi (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet)
    (hmse : ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (E.measure (θ i)))
    {ε : ℝ} (hε : 0 < ε) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ (x i - θ i) * regRatio E ε i x)
      (Measure.pi fun j ↦ E.measure (θ j)) := by
  have : ∀ j, IsProbabilityMeasure (E.measure (θ j)) := fun j ↦ E.isProbabilityMeasure (hθ j)
  refine (integrable_abs_sub_pi (fun j ↦ E.measure (θ j)) θ hmse i).mono'
    (aestronglyMeasurable_canonStat_pi E θ hθ
      (g := fun x v ↦ (x i - θ i) * (v i / Real.sqrt ((∑ j, v j ^ 2) + ε)))
      fun b _ ↦ by fun_prop) ?_
  filter_upwards with x; rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_div_sqrt_canonNormSq_add_le E.canonStat i hε.le x)
    (abs_nonneg _)).trans_eq (mul_one _)

private lemma integrable_grad_reg_pi (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet) {ε : ℝ} (hε : 0 < ε) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ E.weight (x i) * fderiv ℝ (regRatio E ε i) x (Pi.single i 1))
      (Measure.pi fun j ↦ E.measure (θ j)) := by
  have : ∀ j, IsProbabilityMeasure (E.measure (θ j)) := fun j ↦ E.isProbabilityMeasure (hθ j)
  refine (integrable_const (ε ^ (-(1 / 2 : ℝ)))).mono'
    (E.aestronglyMeasurable_of_eqOn_support_pi θ hθ
      (by have := E.measurable_indicator_canonStat; simp_rw [canonNormSq_def]
          fun_prop : Measurable fun x ↦
            (canonNormSq (E.support.indicator E.canonStat) x + ε) ^ (-(1 / 2 : ℝ)) -
              E.support.indicator E.canonStat (x i) ^ 2 *
                (canonNormSq (E.support.indicator E.canonStat) x + ε) ^ (-(3 / 2 : ℝ)))
      fun x hx ↦ by
        rw [weight_mul_fderiv_regRatio E i hε hx]
        have hsub : ∀ j, E.support.indicator E.canonStat (x j) = E.canonStat (x j) :=
          fun j ↦ by simp [hx j]
        simp_rw [canonNormSq_def, hsub]) ?_
  filter_upwards [E.ae_all_mem_support_pi θ hθ] with x hx
  rw [weight_mul_fderiv_regRatio E i hε hx, Real.norm_eq_abs]
  have hS_nn := canonNormSq_nonneg E.canonStat x
  have hS_pos_e : 0 < canonNormSq E.canonStat x + ε := by linarith
  have hbi : E.canonStat (x i) ^ 2 ≤ canonNormSq E.canonStat x + ε :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (E.canonStat (x j))) (Finset.mem_univ i)).trans
      (by linarith [canonNormSq_def E.canonStat x])
  have hr3_nn : 0 ≤ (canonNormSq E.canonStat x + ε) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg hS_pos_e.le _
  have hmul_le :=
    (mul_le_mul_of_nonneg_right hbi hr3_nn).trans_eq (mul_rpow_neg_three_half hS_pos_e)
  rw [abs_of_nonneg (by linarith)]; exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hr3_nn)).trans
    (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by norm_num))

private lemma tendsto_finsetSum_seq {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_cross_shrinkageEstimator_eq
    (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet)
    (hmse : ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (E.measure (θ i)))
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₀)))
    (hi₁ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₁)))
    (hbdy_lo : ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0)) :
    ∫ x : ι → ℝ, ∑ i : ι, (x i - θ i) *
        (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x))
        ∂(Measure.pi fun j ↦ E.measure (θ j)) =
      ((Fintype.card ι : ℝ) - 1) * ∫ x : ι → ℝ, (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ))
          ∂(Measure.pi fun j ↦ E.measure (θ j)) := by
  classical
  let ν : ι → Measure ℝ := fun j ↦ E.measure (θ j)
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ E.isProbabilityMeasure (hθ j)
  let Pπ := Measure.pi ν; let d : ℝ := (Fintype.card ι : ℝ)
  have hd2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr hcard
  have hS_pos : ∀ᵐ x ∂Pπ, 0 < canonNormSq E.canonStat x :=
    ae_canonNormSq_pos_pi hcard ν E.canonStat (fun i ↦ E.ae_canonStat_ne_zero (θ i))
  let F : ℕ → (ι → ℝ) → ℝ := fun n x ↦ ∑ i : ι, (x i - θ i) * regRatio E (((n : ℝ) + 1)⁻¹) i x
  let G : ℕ → (ι → ℝ) → ℝ := fun n x ↦
    ((d - 1) * canonNormSq E.canonStat x + d * ((n : ℝ) + 1)⁻¹) *
      (canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))
  have heq_n (n : ℕ) : ∫ x, F n x ∂Pπ = ∫ x, G n x ∂Pπ := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
    calc ∫ x, F n x ∂Pπ = ∑ i : ι, ∫ x, (x i - θ i) * regRatio E ε i x ∂Pπ :=
          integral_finsetSum Finset.univ fun i _ ↦ integrable_cross_reg_pi E θ hθ hmse hε i
      _ = ∑ i : ι, ∫ x, E.weight (x i) * fderiv ℝ (regRatio E ε i) x (Pi.single i 1) ∂Pπ :=
          Finset.sum_congr rfl fun i _ ↦
            E.integral_pi_sub_mul_eq_integral_weight_mul_fderiv_of_bound θ hθ (regRatio E ε i) i
              (fun x hx ↦ (hasFDerivAt_regRatio E i hε hx).differentiableAt)
              (integrable_cross_reg_pi E θ hθ hmse hε i) (integrable_grad_reg_pi E θ hθ hε i)
              (C := 1) (fun x _ ↦ abs_div_sqrt_canonNormSq_add_le E.canonStat i hε.le x)
              (hbdy_lo i) (hbdy_hi i)
      _ = ∫ x, ∑ i : ι, E.weight (x i) * fderiv ℝ (regRatio E ε i) x (Pi.single i 1) ∂Pπ :=
          (integral_finsetSum Finset.univ fun i _ ↦ integrable_grad_reg_pi E θ hθ hε i).symm
      _ = ∫ x, G n x ∂Pπ := by
          refine integral_congr_ae ?_; filter_upwards [E.ae_all_mem_support_pi θ hθ] with x hx
          dsimp [G, d, ε]
          rw [Finset.sum_congr rfl fun i _ ↦ weight_mul_fderiv_regRatio E i hε hx,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_mul]
          have hS_e : 0 < canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹ :=
            by linarith [canonNormSq_nonneg E.canonStat x]
          have hmul := mul_rpow_neg_three_half hS_e
          set A := canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹; set B := A ^ (-(3 / 2 : ℝ))
          change (Fintype.card ι : ℝ) * _ - canonNormSq E.canonStat x * B =
            (((Fintype.card ι : ℝ) - 1) * canonNormSq E.canonStat x +
              (Fintype.card ι : ℝ) * ((n : ℝ) + 1)⁻¹) * B
          linear_combination (Fintype.card ι : ℝ) * hmul.symm
  have htendF : Tendsto (fun n ↦ ∫ x, F n x ∂Pπ) atTop (𝓝 (∫ x, ∑ i : ι, (x i - θ i) *
        (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x)) ∂Pπ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ι → ℝ ↦ ∑ i : ι, |x i - θ i|)
      (fun n ↦ aestronglyMeasurable_canonStat_pi E θ hθ
        (g := fun x v ↦ ∑ i : ι, (x i - θ i) * (v i / Real.sqrt ((∑ j, v j ^ 2) + ((n : ℝ) + 1)⁻¹)))
        fun b _ ↦ by fun_prop)
      (integrable_finsetSum Finset.univ fun i _ ↦ integrable_abs_sub_pi ν θ hmse i) ?_ ?_
    · intro n; filter_upwards with x; rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
        (abs_div_sqrt_canonNormSq_add_le E.canonStat i (by positivity) x) (abs_nonneg _)).trans_eq
        (mul_one _)
    · filter_upwards [hS_pos] with x hxS
      refine tendsto_finsetSum_seq Finset.univ _ _ fun i _ ↦ tendsto_const_nhds.mul
        (tendsto_const_nhds.div (by simpa using (tendsto_const_nhds.add
          tendsto_nat_inv_add_one).sqrt) (Real.sqrt_pos.mpr hxS).ne')
  have htendG : Tendsto (fun n ↦ ∫ x, G n x ∂Pπ) atTop
      (𝓝 (∫ x, (d - 1) * (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ)) ∂Pπ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : ι → ℝ ↦ d * (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ)))
      (fun n ↦ aestronglyMeasurable_canonStat_pi E θ hθ
        (g := fun _ v ↦ ((d - 1) * (∑ j, v j ^ 2) + d * ((n : ℝ) + 1)⁻¹) *
          ((∑ j, v j ^ 2) + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ)))
        fun b _ ↦ by fun_prop)
      ((HudsonExponentialFamily.integrable_rpow_neg_half_canonNormSq_pi
        E θ hθ hne hi₀ hi₁).const_mul d) ?_ ?_
    · intro n; filter_upwards [hS_pos] with x hxS
      have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have hS_e : 0 < canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹ := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg hS_e.le _))]
      calc G n x ≤ d * (canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹) *
              (canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hS_e.le _)
        _ = d * (canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) := by
            rw [mul_assoc, mul_rpow_neg_three_half hS_e]
        _ ≤ d * (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hxS (by linarith) (by norm_num)) (by linarith)
    · filter_upwards [hS_pos] with x hxS
      have hbase : Tendsto (fun n : ℕ ↦ canonNormSq E.canonStat x + ((n : ℝ) + 1)⁻¹) atTop
          (𝓝 (canonNormSq E.canonStat x)) := by
        simpa using
          (tendsto_const_nhds (x := canonNormSq E.canonStat x)).add tendsto_nat_inv_add_one
      have hprod := ((tendsto_const_nhds (x := (d - 1) * canonNormSq E.canonStat x)).add
        ((tendsto_const_nhds (x := d)).mul tendsto_nat_inv_add_one)).mul
        (hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hxS.ne'))
      convert hprod using 2
      rw [mul_zero, add_zero, mul_assoc, mul_rpow_neg_three_half hxS]
  have hlim := tendsto_nhds_unique htendF (htendG.congr fun n ↦ (heq_n n).symm)
  dsimp only [F, G, d, Pπ, ν] at hlim; rw [hlim, integral_const_mul]

private lemma card_sub_one_ge_one {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
  have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith

/-- **Theorem 2.1 (a)**: for `d = |ι| ≥ 2`, the quadratic risk of
`shrinkageEstimator E.canonStat c` under `Measure.pi fun j ↦ E.measure (θ j)` satisfies
`R(θ, δ*) = R(θ, δ⁰) + c^2 - 2 c (d - 1) E_θ[S(X)⁻¹/²]`. -/
theorem theorem_2_1_risk_eq (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet)
    (hmse : ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (E.measure (θ i)))
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₀)))
    (hi₁ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₁)))
    (hbdy_lo : ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0)) (c : ℝ) :
    quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ (shrinkageEstimator E.canonStat c) =
      quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ mleEstimator + c ^ 2 -
        2 * c * ((Fintype.card ι : ℝ) - 1) *
          ∫ x : ι → ℝ, (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ))
            ∂(Measure.pi fun j ↦ E.measure (θ j)) := by
  classical
  let ν : ι → Measure ℝ := fun j ↦ E.measure (θ j)
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ E.isProbabilityMeasure (hθ j)
  let Pπ := Measure.pi ν
  have h_mle_int : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, (x i - θ i) ^ 2) Pπ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval ν i).integrable_comp_of_integrable (hmse i)
  have hcross_int : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, (x i - θ i) *
        (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x))) Pπ := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ (integrable_abs_sub_pi ν θ hmse i).mono'
        (aestronglyMeasurable_canonStat_pi E θ hθ
          (g := fun x v ↦ (x i - θ i) * (v i / Real.sqrt (∑ j, v j ^ 2)))
          fun b _ ↦ by fun_prop) ?_
    filter_upwards with x; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (by simpa using abs_div_sqrt_canonNormSq_add_le E.canonStat i le_rfl x)
      (abs_nonneg _)).trans_eq (mul_one _)
  have hexpand : ∀ᵐ x ∂Pπ, (∑ i : ι, (shrinkageEstimator E.canonStat c x i - θ i) ^ 2) =
        (∑ i : ι, (x i - θ i) ^ 2) + c ^ 2 - 2 * c * ∑ i : ι, (x i - θ i) *
            (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x)) := by
    filter_upwards [ae_canonNormSq_pos_pi hcard ν E.canonStat
      (fun i ↦ E.ae_canonStat_ne_zero (θ i))] with x hxS
    have hsq : Real.sqrt (canonNormSq E.canonStat x) ^ 2 = canonNormSq E.canonStat x :=
      Real.sq_sqrt hxS.le
    have hterm (i : ι) : (shrinkageEstimator E.canonStat c x i - θ i) ^ 2 = (x i - θ i) ^ 2 -
        2 * c * ((x i - θ i) * (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x))) +
        c ^ 2 / canonNormSq E.canonStat x * E.canonStat (x i) ^ 2 := by
      simp only [shrinkageEstimator_apply]
      have hring : (x i - c / Real.sqrt (canonNormSq E.canonStat x) * E.canonStat (x i) - θ i) ^ 2 =
          (x i - θ i) ^ 2 -
            2 * c * ((x i - θ i) * (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x))) +
            c ^ 2 / Real.sqrt (canonNormSq E.canonStat x) ^ 2 * E.canonStat (x i) ^ 2 := by ring
      rw [hring, hsq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_b : ∑ i : ι, E.canonStat (x i) ^ 2 = canonNormSq E.canonStat x := rfl
    rw [hsum_b, div_mul_cancel₀ _ hxS.ne']; ring
  have h1 : Integrable (fun x : ι → ℝ ↦ (∑ i : ι, (x i - θ i) ^ 2) + c ^ 2) Pπ :=
    h_mle_int.add (integrable_const (c ^ 2))
  rw [quadRisk_def, quadRisk_def]
  simp only [mleEstimator_apply]
  rw [integral_congr_ae hexpand, integral_sub h1 (hcross_int.const_mul (2 * c)),
    integral_add h_mle_int (integrable_const (c ^ 2)), integral_const, probReal_univ, one_smul,
    integral_const_mul,
    integral_cross_shrinkageEstimator_eq E hcard θ hθ hmse hne hi₀ hi₁ hbdy_lo hbdy_hi]; ring

/-- **Theorem 2.1 (b)** (`\label{Th1}`, dominance): under uniform Condition `C` with constant
`a_* > 0` on `Θ`, for every `0 < c < 2 (|ι| - 1) a_*`, `shrinkageEstimator E.canonStat c`
strictly dominates `mleEstimator` on `Θ`. -/
theorem theorem_2_1_dominates (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (Θ : Set (ι → ℝ))
    (hΘ : ∀ θ ∈ Θ, ∀ i, θ i ∈ E.paramSet)
    (hmse : ∀ θ ∈ Θ, ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (E.measure (θ i)))
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : ∀ θ ∈ Θ, Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₀)))
    (hi₁ : ∀ θ ∈ Θ, Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₁)))
    (hbdy_lo : ∀ θ ∈ Θ, ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : ∀ θ ∈ Θ, ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0))
    {a_star c : ℝ}
    (ha_star : ∀ θ ∈ Θ, a_star ≤ ∫ x : ι → ℝ, (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ))
      ∂(Measure.pi fun j ↦ E.measure (θ j)))
    (hc_pos : 0 < c) (hc_hi : c < 2 * ((Fintype.card ι : ℝ) - 1) * a_star) :
    DominatesUnderQuadRisk (fun θ ↦ Measure.pi fun j ↦ E.measure (θ j)) Θ
      (shrinkageEstimator E.canonStat c) mleEstimator := by
  intro θ hθ_mem
  rw [theorem_2_1_risk_eq E hcard θ (hΘ θ hθ_mem) (hmse θ hθ_mem) hne
    (hi₀ θ hθ_mem) (hi₁ θ hθ_mem) (hbdy_lo θ hθ_mem) (hbdy_hi θ hθ_mem) c]
  have hd := card_sub_one_ge_one hcard
  have hbound : c < 2 * ((Fintype.card ι : ℝ) - 1) *
      ∫ x : ι → ℝ, (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun j ↦ E.measure (θ j)) := by nlinarith [ha_star θ hθ_mem]
  nlinarith

/-- **Theorem 2.1 (b)** (`\label{Th1}`, conditional minimaxity preservation): under the product-law
sampling kernel `PK` and squared-error loss `ℓ`, the quadratic-risk dominance of
`shrinkageEstimator E.canonStat c` over `mleEstimator` (`theorem_2_1_dominates`) implies
decision-theoretic `RiskDominates` and preserves `IsMinimaxEstimator` whenever `mleEstimator` is
minimax on `Θ`. -/
theorem theorem_2_1_preserves_minimax (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (Θ : Set (ι → ℝ)) (PK : Kernel Θ (ι → ℝ))
    (hPK : ∀ θ : Θ, PK θ = Measure.pi fun j ↦ E.measure (θ.1 j))
    (hΘ : ∀ θ ∈ Θ, ∀ i, θ i ∈ E.paramSet)
    (hmse : ∀ θ ∈ Θ, ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (E.measure (θ i)))
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : ∀ θ ∈ Θ, Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₀)))
    (hi₁ : ∀ θ ∈ Θ, Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₁)))
    (hbdy_lo : ∀ θ ∈ Θ, ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : ∀ θ ∈ Θ, ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0))
    {a_star c : ℝ}
    (ha_star : ∀ θ ∈ Θ, a_star ≤ ∫ x : ι → ℝ, (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ))
      ∂(Measure.pi fun j ↦ E.measure (θ j)))
    (hc_pos : 0 < c) (hc_hi : c < 2 * ((Fintype.card ι : ℝ) - 1) * a_star)
    (hshr : Measurable (shrinkageEstimator E.canonStat c)) :
    let ℓ : Θ → (ι → ℝ) → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (∑ i : ι, (y i - θ.1 i) ^ 2)
    DominatesUnderQuadRisk (fun θ ↦ Measure.pi fun j ↦ E.measure (θ j)) Θ
      (shrinkageEstimator E.canonStat c) mleEstimator ∧
    RiskDominates ℓ PK (Kernel.deterministic (shrinkageEstimator E.canonStat c) hshr)
      (Kernel.deterministic mleEstimator measurable_id) ∧
    (IsMinimaxEstimator ℓ PK (Kernel.deterministic mleEstimator measurable_id) →
      IsMinimaxEstimator ℓ PK (Kernel.deterministic (shrinkageEstimator E.canonStat c) hshr)) := by
  dsimp only
  have hdom : DominatesUnderQuadRisk (fun θ ↦ Measure.pi fun j ↦ E.measure (θ j)) Θ
      (shrinkageEstimator E.canonStat c) mleEstimator :=
    theorem_2_1_dominates E hcard Θ hΘ hmse hne hi₀ hi₁ hbdy_lo hbdy_hi ha_star hc_pos hc_hi
  have hest_eq (f : (ι → ℝ) → ι → ℝ) (hf : Measurable f) (θ : Θ)
      (hint : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, (f x i - θ.1 i) ^ 2)
        (Measure.pi fun j ↦ E.measure (θ.1 j))) :
      estimatorRisk (fun θ y ↦ ENNReal.ofReal (∑ i : ι, (y i - θ.1 i) ^ 2)) PK
          (Kernel.deterministic f hf) θ =
        ENNReal.ofReal (quadRisk (Measure.pi fun j ↦ E.measure (θ.1 j)) θ.1 f) := by
    rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hf, hPK θ]
    have hmeas_y : Measurable (fun y : ι → ℝ ↦ ∑ i : ι, (y i - θ.1 i) ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).sub measurable_const).pow_const 2
    change ∫⁻ y : ι → ℝ, ENNReal.ofReal (∑ i : ι, (y i - θ.1 i) ^ 2)
        ∂((Measure.pi fun j ↦ E.measure (θ.1 j)).map f) =
      ENNReal.ofReal (∫ x : ι → ℝ, ∑ i : ι, (f x i - θ.1 i) ^ 2
        ∂(Measure.pi fun j ↦ E.measure (θ.1 j)))
    rw [lintegral_map hmeas_y.ennreal_ofReal hf,
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hrisk_dom : RiskDominates (fun θ y ↦ ENNReal.ofReal (∑ i : ι, (y i - θ.1 i) ^ 2)) PK
      (Kernel.deterministic (shrinkageEstimator E.canonStat c) hshr)
      (Kernel.deterministic mleEstimator measurable_id) := by
    rw [riskDominates_iff]
    intro θ
    let ν : ι → Measure ℝ := fun j ↦ E.measure (θ.1 j)
    have : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ E.isProbabilityMeasure (hΘ θ.1 θ.2 j)
    have hint_mle : Integrable (fun x : ι → ℝ ↦ ∑ i : ι, (mleEstimator x i - θ.1 i) ^ 2)
        (Measure.pi ν) :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (measurePreserving_eval ν i).integrable_comp_of_integrable (hmse θ.1 θ.2 i)
    have hmeas_shr : AEStronglyMeasurable
        (fun x : ι → ℝ ↦ ∑ i : ι, (shrinkageEstimator E.canonStat c x i - θ.1 i) ^ 2)
        (Measure.pi ν) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (((measurable_pi_apply i).comp hshr).sub measurable_const).pow_const 2)
        |>.aestronglyMeasurable
    have hint_shr : Integrable
        (fun x : ι → ℝ ↦ ∑ i : ι, (shrinkageEstimator E.canonStat c x i - θ.1 i) ^ 2)
        (Measure.pi ν) := by
      refine ((hint_mle.const_mul 2).add (integrable_const (2 * c ^ 2))).mono' hmeas_shr ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hterm (i : ι) : (shrinkageEstimator E.canonStat c x i - θ.1 i) ^ 2 ≤
          2 * (mleEstimator x i - θ.1 i) ^ 2 +
            2 * c ^ 2 * (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x)) ^ 2 := by
        simp only [shrinkageEstimator_apply, mleEstimator_apply]
        have hsq : 0 ≤ (x i - θ.1 i + c / Real.sqrt (canonNormSq E.canonStat x) *
            E.canonStat (x i)) ^ 2 := sq_nonneg _
        have hsq2 : (c / Real.sqrt (canonNormSq E.canonStat x) * E.canonStat (x i)) ^ 2 =
            c ^ 2 * (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x)) ^ 2 := by ring
        linarith
      have hunit :
          ∑ i : ι, (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x)) ^ 2 ≤ 1 := by
        by_cases h0 : canonNormSq E.canonStat x = 0
        · have hzero : ∀ i : ι, E.canonStat (x i) ^ 2 = 0 := fun i ↦
            le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (E.canonStat (x j)))
              (Finset.mem_univ i)).trans (by linarith [canonNormSq_def E.canonStat x]))
              (sq_nonneg _)
          simp [hzero]
        · have hpos : 0 < canonNormSq E.canonStat x :=
            lt_of_le_of_ne (canonNormSq_nonneg _ _) (Ne.symm h0)
          simp_rw [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
          have hsum_eq : ∑ i : ι, E.canonStat (x i) ^ 2 = canonNormSq E.canonStat x := rfl
          rw [hsum_eq, div_self hpos.ne']
      calc ∑ i : ι, (shrinkageEstimator E.canonStat c x i - θ.1 i) ^ 2
          ≤ ∑ i : ι, (2 * (mleEstimator x i - θ.1 i) ^ 2 +
              2 * c ^ 2 * (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x)) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * (∑ i : ι, (mleEstimator x i - θ.1 i) ^ 2) +
              2 * c ^ 2 * ∑ i : ι,
                (E.canonStat (x i) / Real.sqrt (canonNormSq E.canonStat x)) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (∑ i : ι, (mleEstimator x i - θ.1 i) ^ 2) + 2 * c ^ 2 := by
            nlinarith [sq_nonneg c]
    have hmle_meas : Measurable (mleEstimator : (ι → ℝ) → (ι → ℝ)) := measurable_id
    rw [hest_eq _ hshr θ hint_shr, hest_eq mleEstimator hmle_meas θ hint_mle]
    exact ENNReal.ofReal_le_ofReal (hdom θ.1 θ.2).le
  exact ⟨hdom, hrisk_dom, fun hmle_min ↦ hrisk_dom.isMinimaxEstimator hmle_min⟩

/-- **Theorem 2.1 (c)**: `c_* = (|ι| - 1) a_*` uniquely minimizes the quadratic
risk upper-bound polynomial `c ↦ c^2 - 2 c (|ι| - 1) a_*`, achieving a risk reduction of at least
`((|ι| - 1) a_*)^2` (and hence at least `(|ι| - 1) a_*^2` for `|ι| ≥ 2`). -/
theorem theorem_2_1_optimal_choice (E : HudsonExponentialFamily) {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ E.paramSet)
    (hmse : ∀ i, Integrable (fun u : ℝ ↦ (u - θ i) ^ 2) (E.measure (θ i)))
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₀)))
    (hi₁ : Integrable (fun u : ℝ ↦ |E.canonStat u| ^ (-(1 / 2 : ℝ))) (E.measure (θ i₁)))
    (hbdy_lo : ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.lower) ⊓ 𝓟 E.support) (𝓝 0))
    (hbdy_hi : ∀ i, Tendsto (fun t ↦ E.weight t * E.density (θ i) t)
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝 E.upper) ⊓ 𝓟 E.support) (𝓝 0))
    {a_star : ℝ} (ha_nonneg : 0 ≤ a_star)
    (ha_star : a_star ≤ ∫ x : ι → ℝ, (canonNormSq E.canonStat x) ^ (-(1 / 2 : ℝ))
      ∂(Measure.pi fun j ↦ E.measure (θ j))) :
    let c_opt : ℝ := ((Fintype.card ι : ℝ) - 1) * a_star
    (∀ c : ℝ, c ≠ c_opt → c_opt ^ 2 - 2 * c_opt * ((Fintype.card ι : ℝ) - 1) * a_star <
      c ^ 2 - 2 * c * ((Fintype.card ι : ℝ) - 1) * a_star) ∧
    quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ (shrinkageEstimator E.canonStat c_opt) ≤
      quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ mleEstimator - c_opt ^ 2 ∧
    quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ (shrinkageEstimator E.canonStat c_opt) ≤
      quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ mleEstimator -
        ((Fintype.card ι : ℝ) - 1) * a_star ^ 2 := by
  dsimp only
  set d1 : ℝ := (Fintype.card ι : ℝ) - 1
  have hd1 : (1 : ℝ) ≤ d1 := card_sub_one_ge_one hcard
  have hopt : quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ
        (shrinkageEstimator E.canonStat (d1 * a_star)) ≤
      quadRisk (Measure.pi fun j ↦ E.measure (θ j)) θ mleEstimator - (d1 * a_star) ^ 2 := by
    rw [theorem_2_1_risk_eq E hcard θ hθ hmse hne hi₀ hi₁ hbdy_lo hbdy_hi (d1 * a_star)]
    have hbound := mul_le_mul_of_nonneg_left ha_star
      (by positivity : 0 ≤ 2 * (d1 * a_star) * d1)
    linarith [show 2 * (d1 * a_star) * d1 * a_star = 2 * (d1 * a_star) ^ 2 by ring]
  refine ⟨fun c hc ↦ ?_, hopt, hopt.trans (sub_le_sub_left ?_ _)⟩
  · have hne_sub : c - d1 * a_star ≠ 0 := sub_ne_zero.mpr hc
    have hsq : 0 < (c - d1 * a_star) ^ 2 := sq_pos_of_ne_zero hne_sub
    linarith [show c ^ 2 - 2 * c * d1 * a_star -
        ((d1 * a_star) ^ 2 - 2 * (d1 * a_star) * d1 * a_star) = (c - d1 * a_star) ^ 2 by ring]
  · calc d1 * a_star ^ 2 = (1 * d1) * a_star ^ 2 := by ring
      _ ≤ (d1 * d1) * a_star ^ 2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hd1 (by linarith)) (sq_nonneg _)
      _ = (d1 * a_star) ^ 2 := by ring

end Papers.arxiv_2308_02641
