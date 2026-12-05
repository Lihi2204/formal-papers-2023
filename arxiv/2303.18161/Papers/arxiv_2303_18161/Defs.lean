module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Probability.StochasticCalculus.Girsanov

/-!
# Definitions for Continuous-Time Price Impact Portfolio Games

This module defines the continuous-time multi-investor price-impact market, admissible and
bounded trading strategies, Nash equilibrium, stock-price and wealth processes under CARA
(linear and nonlinear price impact) and CRRA preferences, auxiliary single-agent problems,
and closed-form equilibrium formulas.

## Main declarations

* `Papers.«arxiv-2303.18161».PriceImpactMarket`, `Papers.«arxiv-2303.18161».RelativeInvestorParams`
* `Papers.«arxiv-2303.18161».IsAdmissibleStrategy`, `Papers.«arxiv-2303.18161».IsBoundedStrategy`,
  `Papers.«arxiv-2303.18161».IsGlobalBoundedStrategy`,
  `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible`,
  `Papers.«arxiv-2303.18161».meanStrategy`, `Papers.«arxiv-2303.18161».stockPrice`,
  `Papers.«arxiv-2303.18161».erealIntegral` (Nash equilibrium reuses canonical
  `GameTheory.IsNashEquilibriumOn`)
* `Papers.«arxiv-2303.18161».caraWealth`, `Papers.«arxiv-2303.18161».caraRelativeTerminalWealth`,
  `Papers.«arxiv-2303.18161».caraDisutility`, `Papers.«arxiv-2303.18161».caraUtility`,
  `Papers.«arxiv-2303.18161».caraObjective`, `Papers.«arxiv-2303.18161».caraBochnerObjective`,
  `Papers.«arxiv-2303.18161».caraAuxInitialCapital`, `Papers.«arxiv-2303.18161».caraAuxOtherMean`,
  `Papers.«arxiv-2303.18161».caraAuxDrift`, `Papers.«arxiv-2303.18161».caraAuxStrategy`,
  `Papers.«arxiv-2303.18161».caraAuxWealth`, `Papers.«arxiv-2303.18161».caraAuxDisutility`,
  `Papers.«arxiv-2303.18161».caraAuxObjective`, `Papers.«arxiv-2303.18161».caraAuxBochnerObjective`,
  `Papers.«arxiv-2303.18161».caraAuxOptStrategy`,
  `Papers.«arxiv-2303.18161».caraHatTheta`, `Papers.«arxiv-2303.18161».caraHatS`,
  `Papers.«arxiv-2303.18161».caraAlphaMax`, `Papers.«arxiv-2303.18161».caraEquilibriumExistsCond`,
  `Papers.«arxiv-2303.18161».caraOptimalStrategy`, `Papers.«arxiv-2303.18161».caraOptimalProfile`,
  `Papers.«arxiv-2303.18161».caraEquilibriumDrift`
* `Papers.«arxiv-2303.18161».nonlinearCaraWealth`,
  `Papers.«arxiv-2303.18161».IsNonlinearCaraDriftIntegrable`,
  `Papers.«arxiv-2303.18161».nonlinearCaraRelativeTerminalWealth`,
  `Papers.«arxiv-2303.18161».nonlinearCaraDisutility`,
  `Papers.«arxiv-2303.18161».nonlinearCaraUtility`,
  `Papers.«arxiv-2303.18161».nonlinearCaraObjective`,
  `Papers.«arxiv-2303.18161».nonlinearCaraBochnerObjective`,
  `Papers.«arxiv-2303.18161».nonlinearCaraAuxObj`, `Papers.«arxiv-2303.18161».signedPowerImpact`
* `Papers.«arxiv-2303.18161».crraUtility`, `Papers.«arxiv-2303.18161».crraWealth`,
  `Papers.«arxiv-2303.18161».crraRelativePerformance`, `Papers.«arxiv-2303.18161».crraObjective`,
  `Papers.«arxiv-2303.18161».crraBochnerObjective`,
  `Papers.«arxiv-2303.18161».crraDenomCond`, `Papers.«arxiv-2303.18161».crraImpactBoundCond`,
  `Papers.«arxiv-2303.18161».crraMatrixDetCond`, `Papers.«arxiv-2303.18161».crraOptimalStrategy`,
  `Papers.«arxiv-2303.18161».crraOptimalProfile`

## Source correspondence

* `revision.tex` (`arXiv:2303.18161v2`):
  Section 2 (`\label{eq:price_impact_dynamic}`), Section 3 (`\label{definition nash}`,
  `\label{eq: price impact nash}`, `\label{eq: def Y_i}`, `\label{eq: def strategy Y_i}`,
  `\label{eq: price impact classic}`, `\label{lemma:loesung_hilfsproblem}`,
  `\label{thm:solution}`, `\label{remark:special_exp}`, `\label{subsec:alpha}`,
  `\label{fig:pi_CARA}`), Section 4 (`\label{eq:problem_g}`, `\label{prop:nonlinear_price_impact}`,
  `\label{eq:optprobsublinear}`, `\label{prop:sublinear}`, `Example 4.4`, `\label{fig:sublinear}`),
  Section 5 (`\label{eq:dynamic_X_price_impact_fraction}`, `\label{eq:problem price impact power}`,
  `\label{thm:price impact power constant}`, `\label{remark:special_pow}`,
  `\label{fig:price_impact_power}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Price-Impact Market, Preferences, Admissibility, and Equilibrium -/

section MarketCore

/-- Continuous-time financial market with `numAgents` investors exerting common arithmetic-mean
price impact `impact` on a single risky asset driven by a continuous filtered Brownian motion
`(filtration, brownian, prob)` over horizon `[0, horizon]`. -/
@[ext]
structure PriceImpactMarket (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  /-- Underlying raw filtration `(ℱ_t)_{t ≥ 0}`. -/
  filtration : Filtration ℝ≥0 mΩ
  /-- Physical probability measure `ℙ`. -/
  prob : Measure Ω
  /-- Driving standard Brownian motion `W`. -/
  brownian : ℝ≥0 → Ω → ℝ
  /-- Proof that `brownian` is a filtered pre-Brownian motion under `(filtration, prob)`. -/
  isFilteredPreBrownian : IsFilteredPreBrownianReal filtration brownian prob
  /-- Almost-sure sample-path continuity of `W`. -/
  ae_continuous_brownian : ∀ᵐ ω ∂prob, Continuous (fun t ↦ brownian t ω)
  /-- Number of competing investors `n ≥ 1`. -/
  numAgents : ℕ
  /-- Positivity of `numAgents`. -/
  numAgents_pos : 0 < numAgents
  /-- Finite investment horizon `T > 0`. -/
  horizon : ℝ≥0
  /-- Positivity of `horizon`. -/
  horizon_pos : 0 < horizon
  /-- Baseline stock drift `μ > 0`. -/
  drift : ℝ
  /-- Positivity of baseline stock drift `μ`. -/
  drift_pos : 0 < drift
  /-- Baseline stock volatility `σ > 0`. -/
  volatility : ℝ
  /-- Positivity of baseline stock volatility `σ`. -/
  volatility_pos : 0 < volatility
  /-- Price-impact coefficient `α ∈ ℝ`. -/
  impact : ℝ
  /-- Initial wealth vector `(x₀¹,...,x₀ⁿ)`. -/
  initCapital : Fin numAgents → ℝ

/-- Preference parameters `δ_i > 0` and relative-performance weights `θ_i ∈ [0, 1]` for `n`
investors. -/
@[ext]
structure RelativeInvestorParams (n : ℕ) where
  /-- Risk tolerance parameters `δ_i > 0`. -/
  riskTolerance : Fin n → ℝ
  /-- Positivity of risk tolerance `δ_i`. -/
  riskTolerance_pos : ∀ i, 0 < riskTolerance i
  /-- Relative-concern weights `θ_i ∈ [0, 1]`. -/
  concernWeight : Fin n → ℝ
  /-- Nonnegativity of `θ_i`. -/
  concernWeight_nonneg : ∀ i, 0 ≤ concernWeight i
  /-- Upper bound `θ_i ≤ 1`. -/
  concernWeight_le_one : ∀ i, concernWeight i ≤ 1

section MarketProps

variable {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)

/-- The physical measure of a `PriceImpactMarket` is a probability measure. -/
theorem PriceImpactMarket.isProbabilityMeasure : IsProbabilityMeasure M.prob :=
  (M.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure

/-- `numAgents` cast to `ℝ` is strictly positive. -/
theorem PriceImpactMarket.numAgents_coe_pos : (0 : ℝ) < M.numAgents :=
  Nat.cast_pos.mpr M.numAgents_pos

/-- `numAgents` cast to `ℝ` is nonzero. -/
theorem PriceImpactMarket.numAgents_coe_ne_zero : (M.numAgents : ℝ) ≠ 0 := M.numAgents_coe_pos.ne'

/-- The real horizon `(M.horizon : ℝ)` is strictly positive. -/
theorem PriceImpactMarket.horizon_coe_pos : (0 : ℝ) < M.horizon := NNReal.coe_pos.mpr M.horizon_pos

/-- Nonzero stock volatility. -/
theorem PriceImpactMarket.volatility_ne_zero : M.volatility ≠ 0 := M.volatility_pos.ne'

/-- Nonzero baseline stock drift. -/
theorem PriceImpactMarket.drift_ne_zero : M.drift ≠ 0 := M.drift_pos.ne'

/-- Canonical `Nonempty` witness `⟨0, M.numAgents_pos⟩` for agent indices `Fin M.numAgents`. -/
def PriceImpactMarket.agentZero : Fin M.numAgents := ⟨0, M.numAgents_pos⟩

/-- Definitional unfolding for `PriceImpactMarket.agentZero`. -/
theorem PriceImpactMarket.agentZero_def : M.agentZero = ⟨0, M.numAgents_pos⟩ := rfl

/-- Underlying natural index of `PriceImpactMarket.agentZero` is `0`. -/
@[simp] theorem PriceImpactMarket.agentZero_val : (M.agentZero : ℕ) = 0 := rfl

end MarketProps

/-- Extended real Lebesgue integral `∫⁻ f⁺ - ∫⁻ f⁻` over `P`, matching Bochner expectation when `f`
is `P`-integrable while assigning exact extended values (`±∞`) whenever at least one of `∫⁻ f⁺`
and `∫⁻ f⁻` is finite (which holds everywhere here: CARA utilities are nonpositive, power CRRA
utilities have constant sign on `(0, ∞)`, and admissible logarithmic CRRA strategies satisfy
`∫⁻ U⁺ < ⊤`). -/
def erealIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (f ω) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, ENNReal.ofReal (-f ω) ∂P : ℝ≥0∞) : EReal)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».erealIntegral`. -/
theorem erealIntegral_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) :
    erealIntegral P f = ((∫⁻ ω, ENNReal.ofReal (f ω) ∂P : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, ENNReal.ofReal (-f ω) ∂P : ℝ≥0∞) : EReal) := rfl

/-- On Bochner-integrable real random variables, `erealIntegral` equals `∫ ω, f ω ∂P`. -/
theorem erealIntegral_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f P) :
    erealIntegral P f = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have hf_fin : ∫⁻ ω, ENNReal.ofReal ‖f ω‖ ∂P < ⊤ :=
    (hasFiniteIntegral_iff_norm f).mp hf.hasFiniteIntegral
  have hp_fin : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self (f ω)).trans_eq (Real.norm_eq_abs _).symm)) hf_fin).ne
  have hn_fin : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      ((neg_le_abs (f ω)).trans_eq (Real.norm_eq_abs _).symm)) hf_fin).ne
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hp_fin, EReal.coe_ennreal_toReal hn_fin]

/-- On everywhere-nonpositive functions, `erealIntegral` simplifies to `-(∫⁻ ofReal (-f))`. -/
theorem erealIntegral_eq_neg_lintegral_of_nonpos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ} (hf : ∀ ω, f ω ≤ 0) :
    erealIntegral P f = -((∫⁻ ω, ENNReal.ofReal (-f ω) ∂P : ℝ≥0∞) : EReal) := by
  have hzero : (fun ω ↦ ENNReal.ofReal (f ω)) = fun _ ↦ 0 :=
    funext fun ω ↦ ENNReal.ofReal_of_nonpos (hf ω)
  rw [erealIntegral_def, hzero, lintegral_zero, EReal.coe_ennreal_zero, zero_sub]

/-- On everywhere-nonnegative functions, `erealIntegral` simplifies to `∫⁻ ofReal f`. -/
theorem erealIntegral_eq_lintegral_of_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    erealIntegral P f = ((∫⁻ ω, ENNReal.ofReal (f ω) ∂P : ℝ≥0∞) : EReal) := by
  have hzero : (fun ω ↦ ENNReal.ofReal (-f ω)) = fun _ ↦ 0 :=
    funext fun ω ↦ ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hf ω))
  rw [erealIntegral_def, hzero, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]

/-- Admissible strategies `𝒜` of predictable processes locally square-integrable in time almost
surely under `M.prob`. -/
def IsAdmissibleStrategy {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) : Prop :=
  LocallyBrownianIntegrable M.filtration M.prob π

/-- Definitional characterization of `Papers.«arxiv-2303.18161».IsAdmissibleStrategy`. -/
@[simp, grind =]
theorem isAdmissibleStrategy_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleStrategy M π ↔ LocallyBrownianIntegrable M.filtration M.prob π := Iff.rfl

/-- Constant deterministic strategies belong to `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_const {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (c : ℝ) : IsAdmissibleStrategy M (fun _ _ ↦ c) := by
  have := M.isProbabilityMeasure
  rw [isAdmissibleStrategy_iff, locallyBrownianIntegrable_const_iff]
  exact stronglyMeasurable_const

/-- Admissible strategies are closed under pointwise addition. -/
theorem IsAdmissibleStrategy.add {Ω : Type*} [MeasurableSpace Ω] {M : PriceImpactMarket Ω}
    {π₁ π₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsAdmissibleStrategy M π₁) (h₂ : IsAdmissibleStrategy M π₂) :
    IsAdmissibleStrategy M (π₁ + π₂) :=
  LocallyBrownianIntegrable.add h₁ h₂

/-- Admissible strategies are closed under pointwise subtraction. -/
theorem IsAdmissibleStrategy.sub {Ω : Type*} [MeasurableSpace Ω] {M : PriceImpactMarket Ω}
    {π₁ π₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsAdmissibleStrategy M π₁) (h₂ : IsAdmissibleStrategy M π₂) :
    IsAdmissibleStrategy M (π₁ - π₂) :=
  LocallyBrownianIntegrable.sub h₁ h₂

/-- Admissible strategies are closed under scalar multiplication. -/
theorem IsAdmissibleStrategy.const_mul {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (c : ℝ) (h : IsAdmissibleStrategy M π) :
    IsAdmissibleStrategy M (fun t ω ↦ c * π t ω) :=
  LocallyBrownianIntegrable.const_mul h c

/-- Uniformly bounded predictable strategies on `(0, M.horizon]`. -/
def IsBoundedStrategy {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable M.filtration π ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Ioc 0 M.horizon, ∀ ω, |π s ω| ≤ K

/-- Definitional characterization of `Papers.«arxiv-2303.18161».IsBoundedStrategy`. -/
@[simp, grind =]
theorem isBoundedStrategy_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) :
    IsBoundedStrategy M π ↔ IsStronglyPredictable M.filtration π ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Ioc 0 M.horizon, ∀ ω, |π s ω| ≤ K := Iff.rfl

/-- Constant deterministic strategies are bounded. -/
theorem isBoundedStrategy_const {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (c : ℝ) : IsBoundedStrategy M (fun _ _ ↦ c) :=
  ⟨stronglyMeasurable_const, |c|, abs_nonneg c, fun _ _ _ ↦ le_rfl⟩

/-- Uniformly bounded predictable strategies on all of `ℝ≥0 × Ω`, automatically lying in both
`IsBoundedStrategy` and `IsAdmissibleStrategy`. -/
def IsGlobalBoundedStrategy {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable M.filtration π ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ s ω, |π s ω| ≤ K

/-- Definitional characterization of `Papers.«arxiv-2303.18161».IsGlobalBoundedStrategy`. -/
@[simp, grind =]
theorem isGlobalBoundedStrategy_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) :
    IsGlobalBoundedStrategy M π ↔ IsStronglyPredictable M.filtration π ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s ω, |π s ω| ≤ K := Iff.rfl

/-- Constant strategies are globally bounded. -/
theorem isGlobalBoundedStrategy_const {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (c : ℝ) : IsGlobalBoundedStrategy M (fun _ _ ↦ c) :=
  ⟨stronglyMeasurable_const, |c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩

/-- Globally bounded predictable strategies are bounded on `(0, M.horizon]`. -/
theorem IsGlobalBoundedStrategy.isBoundedStrategy {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (h : IsGlobalBoundedStrategy M π) :
    IsBoundedStrategy M π :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, fun s _ ω ↦ h.2.choose_spec.2 s ω⟩

/-- Globally bounded predictable strategies are admissible (`LocallyBrownianIntegrable`). -/
theorem IsGlobalBoundedStrategy.isAdmissibleStrategy {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (h : IsGlobalBoundedStrategy M π) :
    IsAdmissibleStrategy M π := by
  have := M.isProbabilityMeasure
  obtain ⟨hp, K, _, hbdd⟩ := h
  refine ⟨hp, .of_forall fun ω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound
    (((hp.mono M.filtration.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) K
    (.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hbdd s ω)

/-- Admissible strategies in `𝒜` whose horizon quadratic variation `∫_0^T π_s^2 ds` has finite
exponential moments of all orders `c ∈ ℝ`. This purely intrinsic subclass is closed under linear
combinations and constant shifts, includes all bounded admissible strategies, and ensures Novikov's
criterion across the CARA and CRRA Girsanov verification proofs (ruling out doubling
strategies). -/
def IsExpQuadVarAdmissible {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissibleStrategy M π ∧
    ∀ c : ℝ, Integrable (fun ω ↦ Real.exp (c * itoQuadVar π M.horizon ω)) M.prob

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible`. -/
theorem isExpQuadVarAdmissible_def {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) :
    IsExpQuadVarAdmissible M π ↔
      IsAdmissibleStrategy M π ∧
        ∀ c : ℝ, Integrable (fun ω ↦ Real.exp (c * itoQuadVar π M.horizon ω)) M.prob := Iff.rfl

/-- Definitional characterization of `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible`. -/
@[simp, grind =]
theorem isExpQuadVarAdmissible_iff {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : ℝ≥0 → Ω → ℝ) :
    IsExpQuadVarAdmissible M π ↔
      IsAdmissibleStrategy M π ∧
        ∀ c : ℝ, Integrable (fun ω ↦ Real.exp (c * itoQuadVar π M.horizon ω)) M.prob := Iff.rfl

/-- Every `IsExpQuadVarAdmissible` strategy lies in `IsAdmissibleStrategy`. -/
theorem IsExpQuadVarAdmissible.isAdmissibleStrategy {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (h : IsExpQuadVarAdmissible M π) :
    IsAdmissibleStrategy M π := h.1

/-- Constant deterministic strategies lie in `IsExpQuadVarAdmissible`. -/
theorem isExpQuadVarAdmissible_const {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (c : ℝ) : IsExpQuadVarAdmissible M (fun _ _ ↦ c) := by
  have := M.isProbabilityMeasure
  refine ⟨isAdmissibleStrategy_const M c, fun r ↦ ?_⟩
  have hqv : (fun ω : Ω ↦ Real.exp (r * itoQuadVar (fun _ (_ : Ω) ↦ c) M.horizon ω)) =
      fun _ ↦ Real.exp (r * (c ^ 2 * (M.horizon : ℝ))) := by
    ext ω
    rw [itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal]
    congr 1
    ring
  rw [hqv]
  exact integrable_const _

/-- Arithmetic mean strategy `π̄_t = (1 / n) ∑_{j=1}^n π^j_t`. -/
def meanStrategy {Ω : Type*} {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ j : Fin n, π j t ω) / n

/-- Definitional unfolding lemma for `Papers.«arxiv-2303.18161».meanStrategy`. -/
theorem meanStrategy_def {Ω : Type*} {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) :
    meanStrategy π = fun t ω ↦ (∑ j : Fin n, π j t ω) / n := rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2303.18161».meanStrategy`. -/
@[simp, grind =]
theorem meanStrategy_apply {Ω : Type*} {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    meanStrategy π t ω = (∑ j : Fin n, π j t ω) / n := rfl

/-- Evaluation of `meanStrategy` on constant deterministic strategies. -/
theorem meanStrategy_const {Ω : Type*} {n : ℕ} (c : Fin n → ℝ) (t : ℝ≥0) (ω : Ω) :
    meanStrategy (fun j _ _ ↦ c j) t ω = (∑ j : Fin n, c j) / n := by
  simp [meanStrategy_apply]

/-- Sum of other investors' strategies `∑_{j ≠ i} π^j_t`. -/
def otherStrategySum {Ω : Type*} {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, π j t ω

/-- Definitional unfolding lemma for `Papers.«arxiv-2303.18161».otherStrategySum`. -/
theorem otherStrategySum_def {Ω : Type*} {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) :
    otherStrategySum π i = fun t ω ↦ ∑ j ∈ Finset.univ.erase i, π j t ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».otherStrategySum`. -/
@[simp, grind =]
theorem otherStrategySum_apply {Ω : Type*} {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n)
    (t : ℝ≥0) (ω : Ω) :
    otherStrategySum π i t ω = ∑ j ∈ Finset.univ.erase i, π j t ω := rfl

/-- Stock price process `(S_t)_{t ≥ 0}` solving `dS_t = S_t ((μ + α π̄_t) dt + σ dW_t)`,
`S_0 = 1`. -/
def stockPrice {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (∫ s in Set.Ioc 0 t, (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) *
    M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ M.volatility) t ω

/-- Definitional unfolding lemma for `Papers.«arxiv-2303.18161».stockPrice`. -/
theorem stockPrice_def {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    stockPrice M π = fun t ω ↦
      Real.exp (∫ s in Set.Ioc 0 t, (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) *
        M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ M.volatility) t ω := rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2303.18161».stockPrice`. -/
@[simp, grind =]
theorem stockPrice_apply {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stockPrice M π t ω =
      Real.exp (∫ s in Set.Ioc 0 t, (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) *
        M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ M.volatility) t ω := rfl

/-- The stock price process is strictly positive everywhere. -/
theorem stockPrice_pos {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stockPrice M π t ω := by
  rw [stockPrice_apply]
  exact mul_pos (Real.exp_pos _) (M.isFilteredPreBrownian.stochasticExp_pos _ t ω)

/-- `stockPrice M π 0 = 1` almost surely. -/
theorem stockPrice_zero_ae_eq {Ω : Type*} [MeasurableSpace Ω] (M : PriceImpactMarket Ω)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    stockPrice M π 0 =ᵐ[M.prob] 1 := by
  have := M.isProbabilityMeasure
  have hvol : LocallyBrownianIntegrable M.filtration M.prob
      (fun _ _ ↦ M.volatility : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  filter_upwards [M.isFilteredPreBrownian.stochasticExp_zero_time_ae_eq
    M.ae_continuous_brownian hvol] with ω hω
  rw [stockPrice_apply, hω]
  simp

end MarketCore

/-! ### 2. CARA Linear Price Impact (`Section 3`) -/

section CaraPure

variable {Ω : Type*}

/-- Mean of other investors' strategies `π̄^{-i}_t = (1 / n) ∑_{j ≠ i} π^j_t`. -/
def caraAuxOtherMean {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, π j t ω) / n

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxOtherMean`. -/
theorem caraAuxOtherMean_def {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) :
    caraAuxOtherMean π i = fun t ω ↦ (∑ j ∈ Finset.univ.erase i, π j t ω) / n := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraAuxOtherMean`. -/
@[simp, grind =]
theorem caraAuxOtherMean_apply {n : ℕ} (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (t : ℝ≥0) (ω : Ω) :
    caraAuxOtherMean π i t ω = (∑ j ∈ Finset.univ.erase i, π j t ω) / n := rfl

/-- Auxiliary strategy `φ^i_t = π^i_t - (θ_i / n) ∑_{j ≠ i} π^j_t`. -/
def caraAuxStrategy {n : ℕ} (Prm : RelativeInvestorParams n) (π : Fin n → ℝ≥0 → Ω → ℝ)
    (i : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  π i t ω - (Prm.concernWeight i / n) * ∑ j ∈ Finset.univ.erase i, π j t ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxStrategy`. -/
theorem caraAuxStrategy_def {n : ℕ} (Prm : RelativeInvestorParams n) (π : Fin n → ℝ≥0 → Ω → ℝ)
    (i : Fin n) :
    caraAuxStrategy Prm π i = fun t ω ↦
      π i t ω - (Prm.concernWeight i / n) * ∑ j ∈ Finset.univ.erase i, π j t ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraAuxStrategy`. -/
@[simp, grind =]
theorem caraAuxStrategy_apply {n : ℕ} (Prm : RelativeInvestorParams n)
    (π : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (t : ℝ≥0) (ω : Ω) :
    caraAuxStrategy Prm π i t ω =
      π i t ω - (Prm.concernWeight i / n) * ∑ j ∈ Finset.univ.erase i, π j t ω := rfl

end CaraPure

section CaraLinearDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Agent `i`'s CARA wealth process `(X_t^{i,π^i})_{t ≥ 0}`. -/
def caraWealth (M : PriceImpactMarket Ω) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.initCapital i +
    (∫ s in Set.Ioc 0 t, π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) +
    M.volatility * M.isFilteredPreBrownian.localItoIntegral (π i) t ω

/-- Definitional unfolding lemma for `Papers.«arxiv-2303.18161».caraWealth`. -/
theorem caraWealth_def (M : PriceImpactMarket Ω) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) :
    caraWealth M π i = fun t ω ↦ M.initCapital i +
      (∫ s in Set.Ioc 0 t, π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) +
      M.volatility * M.isFilteredPreBrownian.localItoIntegral (π i) t ω := rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2303.18161».caraWealth`. -/
@[simp, grind =]
theorem caraWealth_apply (M : PriceImpactMarket Ω) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) :
    caraWealth M π i t ω = M.initCapital i +
      (∫ s in Set.Ioc 0 t, π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) +
      M.volatility * M.isFilteredPreBrownian.localItoIntegral (π i) t ω := rfl

/-- Relative terminal wealth `X_T^{i,π^i} - (θ_i / n) ∑_{j ≠ i} X_T^{j,π^j}`. -/
def caraRelativeTerminalWealth (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (ω : Ω) : ℝ :=
  caraWealth M π i M.horizon ω -
    (Prm.concernWeight i / M.numAgents) *
      ∑ j ∈ Finset.univ.erase i, caraWealth M π j M.horizon ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraRelativeTerminalWealth`. -/
theorem caraRelativeTerminalWealth_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) :
    caraRelativeTerminalWealth M Prm π i = fun ω ↦ caraWealth M π i M.horizon ω -
      (Prm.concernWeight i / M.numAgents) *
        ∑ j ∈ Finset.univ.erase i, caraWealth M π j M.horizon ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraRelativeTerminalWealth`. -/
@[simp, grind =]
theorem caraRelativeTerminalWealth_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (ω : Ω) :
    caraRelativeTerminalWealth M Prm π i ω = caraWealth M π i M.horizon ω -
      (Prm.concernWeight i / M.numAgents) *
        ∑ j ∈ Finset.univ.erase i, caraWealth M π j M.horizon ω := rfl

/-- CARA terminal disutility `exp (-δ_i⁻¹ (X_T^{i,π^i} - (θ_i / n) ∑_{j ≠ i} X_T^{j,π^j}))`. -/
def caraDisutility (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) : ℝ :=
  Real.exp (-(1 / Prm.riskTolerance i) * caraRelativeTerminalWealth M Prm π i ω)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraDisutility`. -/
theorem caraDisutility_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) :
    caraDisutility M Prm π i = fun ω ↦
      Real.exp (-(1 / Prm.riskTolerance i) * caraRelativeTerminalWealth M Prm π i ω) := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraDisutility`. -/
@[simp, grind =]
theorem caraDisutility_apply (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    caraDisutility M Prm π i ω =
      Real.exp (-(1 / Prm.riskTolerance i) * caraRelativeTerminalWealth M Prm π i ω) := rfl

/-- `caraDisutility` is strictly positive everywhere. -/
theorem caraDisutility_pos (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    0 < caraDisutility M Prm π i ω :=
  Real.exp_pos _

/-- CARA terminal utility `-exp (-δ_i⁻¹ (X_T^{i,π^i} - (θ_i / n) ∑_{j ≠ i} X_T^{j,π^j}))`. -/
def caraUtility (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) : ℝ :=
  -caraDisutility M Prm π i ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraUtility`. -/
theorem caraUtility_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) :
    caraUtility M Prm π i = fun ω ↦ -caraDisutility M Prm π i ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraUtility`. -/
@[simp, grind =]
theorem caraUtility_apply (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    caraUtility M Prm π i ω = -caraDisutility M Prm π i ω := rfl

/-- Extended-real expected CARA objective, avoiding Bochner zero-totalization on non-integrable
strategies. -/
def caraObjective (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) : EReal :=
  erealIntegral M.prob (caraUtility M Prm π i)

/-- Expression of `caraObjective` directly in terms of `erealIntegral`. -/
theorem caraObjective_eq_erealIntegral (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    caraObjective M Prm i π = erealIntegral M.prob (caraUtility M Prm π i) := rfl

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraObjective`. -/
theorem caraObjective_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    caraObjective M Prm i π = -((∫⁻ ω, ENNReal.ofReal (caraDisutility M Prm π i ω) ∂M.prob :
      ℝ≥0∞) : EReal) := by
  rw [caraObjective_eq_erealIntegral, erealIntegral_eq_neg_lintegral_of_nonpos]
  · simp [caraUtility_apply]
  · intro ω; rw [caraUtility_apply]; exact neg_nonpos.mpr (caraDisutility_pos M Prm π i ω).le

/-- Bochner-integral CARA objective `∫ -exp (...) dℙ` (coincides with `caraObjective` when
`caraUtility` is `M.prob`-integrable). -/
def caraBochnerObjective (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, caraUtility M Prm π i ω ∂M.prob

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraBochnerObjective`. -/
theorem caraBochnerObjective_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    caraBochnerObjective M Prm i π = ∫ ω, caraUtility M Prm π i ω ∂M.prob := rfl

/-- When `caraUtility` is `M.prob`-integrable, `caraObjective` equals `caraBochnerObjective`. -/
theorem caraObjective_eq_of_integrable (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (hi : Integrable (caraUtility M Prm π i) M.prob) :
    caraObjective M Prm i π = ((caraBochnerObjective M Prm i π : ℝ) : EReal) :=
  erealIntegral_eq_integral hi

/-- Auxiliary initial wealth `y₀^i = x₀^i - (θ_i / n) ∑_{j ≠ i} x₀^j`. -/
def caraAuxInitialCapital (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) : ℝ :=
  M.initCapital i - (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, M.initCapital j

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxInitialCapital`. -/
theorem caraAuxInitialCapital_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) :
    caraAuxInitialCapital M Prm i = M.initCapital i -
      (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, M.initCapital j := rfl

/-- Corrected drift `μ̃^{-i}_t = μ + α ((n + θ_i) / n) π̄^{-i}_t`. -/
def caraAuxDrift (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
    caraAuxOtherMean π i t ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxDrift`. -/
theorem caraAuxDrift_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) :
    caraAuxDrift M Prm π i = fun t ω ↦ M.drift + M.impact *
      ((M.numAgents + Prm.concernWeight i) / M.numAgents) * caraAuxOtherMean π i t ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraAuxDrift`. -/
@[simp, grind =]
theorem caraAuxDrift_apply (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) :
    caraAuxDrift M Prm π i t ω =
      M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
        caraAuxOtherMean π i t ω := rfl

/-- Auxiliary wealth `Y_t^{i,φ}` for the reduced single-investor linear CARA problem. -/
def caraAuxWealth (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents)
    (φ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  caraAuxInitialCapital M Prm i +
    (∫ s in Set.Ioc 0 t,
      φ s ω * (caraAuxDrift M Prm other i s ω + (M.impact / M.numAgents) * φ s ω) ∂nnvolume) +
    M.volatility * M.isFilteredPreBrownian.localItoIntegral φ t ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxWealth`. -/
theorem caraAuxWealth_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) :
    caraAuxWealth M Prm other i φ = fun t ω ↦ caraAuxInitialCapital M Prm i +
      (∫ s in Set.Ioc 0 t,
        φ s ω * (caraAuxDrift M Prm other i s ω + (M.impact / M.numAgents) * φ s ω) ∂nnvolume) +
      M.volatility * M.isFilteredPreBrownian.localItoIntegral φ t ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraAuxWealth`. -/
@[simp, grind =]
theorem caraAuxWealth_apply (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents)
    (φ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    caraAuxWealth M Prm other i φ t ω = caraAuxInitialCapital M Prm i +
      (∫ s in Set.Ioc 0 t,
        φ s ω * (caraAuxDrift M Prm other i s ω + (M.impact / M.numAgents) * φ s ω) ∂nnvolume) +
      M.volatility * M.isFilteredPreBrownian.localItoIntegral φ t ω := rfl

/-- Auxiliary CARA disutility `exp (-δ_i⁻¹ Y_T^{i,φ})`. -/
def caraAuxDisutility (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents)
    (φ : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(1 / Prm.riskTolerance i) * caraAuxWealth M Prm other i φ M.horizon ω)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxDisutility`. -/
theorem caraAuxDisutility_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) :
    caraAuxDisutility M Prm other i φ = fun ω ↦
      Real.exp (-(1 / Prm.riskTolerance i) * caraAuxWealth M Prm other i φ M.horizon ω) := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraAuxDisutility`. -/
@[simp, grind =]
theorem caraAuxDisutility_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    caraAuxDisutility M Prm other i φ ω =
      Real.exp (-(1 / Prm.riskTolerance i) * caraAuxWealth M Prm other i φ M.horizon ω) := rfl

/-- `caraAuxDisutility` is strictly positive everywhere. -/
theorem caraAuxDisutility_pos (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 < caraAuxDisutility M Prm other i φ ω := Real.exp_pos _

/-- Auxiliary extended-real objective for the reduced single-investor CARA problem. -/
def caraAuxObjective (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) : EReal :=
  -((∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob : ℝ≥0∞) : EReal)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxObjective`. -/
theorem caraAuxObjective_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) :
    caraAuxObjective M Prm other i φ =
      -((∫⁻ ω, ENNReal.ofReal (caraAuxDisutility M Prm other i φ ω) ∂M.prob : ℝ≥0∞) : EReal) :=
  rfl

/-- Expression of `caraAuxObjective` via `erealIntegral`. -/
theorem caraAuxObjective_eq_erealIntegral (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) :
    caraAuxObjective M Prm other i φ =
      erealIntegral M.prob (fun ω ↦ -caraAuxDisutility M Prm other i φ ω) := by
  rw [caraAuxObjective_def, erealIntegral_eq_neg_lintegral_of_nonpos]
  · simp only [neg_neg]
  · intro ω; exact neg_nonpos.mpr (caraAuxDisutility_pos M Prm other i φ ω).le

/-- Auxiliary Bochner objective for the reduced single-investor CARA problem. -/
def caraAuxBochnerObjective (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, -caraAuxDisutility M Prm other i φ ω ∂M.prob

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxBochnerObjective`. -/
theorem caraAuxBochnerObjective_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ) :
    caraAuxBochnerObjective M Prm other i φ =
      ∫ ω, -caraAuxDisutility M Prm other i φ ω ∂M.prob := rfl

/-- When auxiliary disutility is `M.prob`-integrable, `caraAuxObjective` agrees with
`caraAuxBochnerObjective`. -/
theorem caraAuxObjective_eq_of_integrable (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (other : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (φ : ℝ≥0 → Ω → ℝ)
    (hi : Integrable (fun ω ↦ caraAuxDisutility M Prm other i φ ω) M.prob) :
    caraAuxObjective M Prm other i φ = ((caraAuxBochnerObjective M Prm other i φ : ℝ) : EReal) := by
  rw [caraAuxObjective_eq_erealIntegral, caraAuxBochnerObjective_def]
  exact erealIntegral_eq_integral hi.neg

/-- Optimal constant auxiliary strategy `φ^{i,*} = n δ_i μ̃^{-i} / (n σ² - 2 δ_i α)`. -/
def caraAuxOptStrategy (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (muTilde : ℝ) (i : Fin M.numAgents) : ℝ :=
  M.numAgents * Prm.riskTolerance i * muTilde /
    (M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAuxOptStrategy`. -/
theorem caraAuxOptStrategy_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (muTilde : ℝ) (i : Fin M.numAgents) :
    caraAuxOptStrategy M Prm muTilde i = M.numAgents * Prm.riskTolerance i * muTilde /
      (M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact) := rfl

/-- Normalized concern sum `θ̂ = ∑_{j=1}^n θ_j / (n + θ_j)`. -/
def caraHatTheta {n : ℕ} (Prm : RelativeInvestorParams n) : ℝ :=
  ∑ j : Fin n, Prm.concernWeight j / (n + Prm.concernWeight j)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraHatTheta`. -/
theorem caraHatTheta_def {n : ℕ} (Prm : RelativeInvestorParams n) :
    caraHatTheta Prm = ∑ j : Fin n, Prm.concernWeight j / (n + Prm.concernWeight j) := rfl

/-- Coefficient sum `ŝ(α) = θ̂ + ∑_{j=1}^n n α δ_j / ((n + θ_j)(n σ² - δ_j α))`. -/
def caraHatS (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) : ℝ :=
  (∑ j : Fin n, (n * α * Prm.riskTolerance j) /
    ((n + Prm.concernWeight j) * (n * σ ^ 2 - Prm.riskTolerance j * α))) + caraHatTheta Prm

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraHatS`. -/
theorem caraHatS_def (n : ℕ) (σ : ℝ) (Prm : RelativeInvestorParams n) (α : ℝ) :
    caraHatS n σ Prm α = (∑ j : Fin n, (n * α * Prm.riskTolerance j) /
      ((n + Prm.concernWeight j) * (n * σ ^ 2 - Prm.riskTolerance j * α))) +
      caraHatTheta Prm := rfl

/-- Stability upper bound `α_max = n σ² / (2 δ_max)` where `δ_max = max_{1 ≤ j ≤ n} δ_j`. -/
def caraAlphaMax (n : ℕ) (hn : 0 < n) (σ : ℝ) (Prm : RelativeInvestorParams n) : ℝ :=
  (n * σ ^ 2) / (2 * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Prm.riskTolerance)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraAlphaMax`. -/
theorem caraAlphaMax_def (n : ℕ) (hn : 0 < n) (σ : ℝ) (Prm : RelativeInvestorParams n) :
    caraAlphaMax n hn σ Prm =
      (n * σ ^ 2) / (2 * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Prm.riskTolerance) := rfl

/-- Positivity of `caraAlphaMax` whenever `σ ≠ 0`. -/
theorem caraAlphaMax_pos (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0)
    (Prm : RelativeInvestorParams n) : 0 < caraAlphaMax n hn σ Prm := by
  rw [caraAlphaMax_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsup : 0 < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Prm.riskTolerance :=
    lt_of_lt_of_le (Prm.riskTolerance_pos ⟨0, hn⟩) (Finset.le_sup' _ (Finset.mem_univ _))
  positivity

/-- Determinant nondegeneracy condition `1 - θ̂ ≠ ∑ n α δ_j / ((n + θ_j)(n σ² - δ_j α))`. -/
def caraEquilibriumExistsCond (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) : Prop :=
  1 - caraHatTheta Prm ≠
    ∑ j : Fin M.numAgents,
      (M.numAgents * M.impact * Prm.riskTolerance j) /
        ((M.numAgents + Prm.concernWeight j) *
          (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))

/-- Definitional characterization of `Papers.«arxiv-2303.18161».caraEquilibriumExistsCond`. -/
theorem caraEquilibriumExistsCond_iff (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) :
    caraEquilibriumExistsCond M Prm ↔
      1 - caraHatTheta Prm ≠ ∑ j : Fin M.numAgents,
        (M.numAgents * M.impact * Prm.riskTolerance j) /
          ((M.numAgents + Prm.concernWeight j) *
            (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) := Iff.rfl

/-- Closed-form constant CARA Nash equilibrium entry `π^{i,*}`. -/
def caraOptimalStrategy (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) : ℝ :=
  let n : ℝ := M.numAgents
  let δi := Prm.riskTolerance i
  let θi := Prm.concernWeight i
  let denom := 1 - caraHatTheta Prm -
    ∑ j : Fin M.numAgents, (n * M.impact * Prm.riskTolerance j) /
      ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))
  let sumFirst := ∑ j : Fin M.numAgents,
    (n / (n + Prm.concernWeight j)) *
      ((n * Prm.riskTolerance j) / (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) *
      M.drift
  (n / (n + θi)) * ((n * δi * M.drift) / (n * M.volatility ^ 2 - δi * M.impact)) +
    (θi / (n + θi) + (n * M.impact * δi) / ((n + θi) * (n * M.volatility ^ 2 - δi * M.impact))) *
      (sumFirst / denom)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraOptimalStrategy`. -/
theorem caraOptimalStrategy_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) :
    caraOptimalStrategy M Prm i =
      let n : ℝ := M.numAgents
      let δi := Prm.riskTolerance i
      let θi := Prm.concernWeight i
      let denom := 1 - caraHatTheta Prm -
        ∑ j : Fin M.numAgents, (n * M.impact * Prm.riskTolerance j) /
          ((n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact))
      let sumFirst := ∑ j : Fin M.numAgents,
        (n / (n + Prm.concernWeight j)) *
          ((n * Prm.riskTolerance j) / (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact)) *
          M.drift
      (n / (n + θi)) * ((n * δi * M.drift) / (n * M.volatility ^ 2 - δi * M.impact)) +
        (θi / (n + θi) +
          (n * M.impact * δi) / ((n + θi) * (n * M.volatility ^ 2 - δi * M.impact))) *
          (sumFirst / denom) := rfl

/-- Constant Nash equilibrium strategy profile `(π^{1,*},...,π^{n,*})` as processes. -/
def caraOptimalProfile (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    Fin M.numAgents → ℝ≥0 → Ω → ℝ := fun i _ _ ↦ caraOptimalStrategy M Prm i

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraOptimalProfile`. -/
theorem caraOptimalProfile_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) :
    caraOptimalProfile M Prm = fun i _ _ ↦ caraOptimalStrategy M Prm i := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».caraOptimalProfile`. -/
@[simp, grind =]
theorem caraOptimalProfile_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) :
    caraOptimalProfile M Prm i t ω = caraOptimalStrategy M Prm i := rfl

/-- Equilibrium stock drift `μ + (α / n) ∑_{j=1}^n π^{j,*}`. -/
def caraEquilibriumDrift (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    ℝ :=
  M.drift + M.impact * ((∑ j : Fin M.numAgents, caraOptimalStrategy M Prm j) / M.numAgents)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».caraEquilibriumDrift`. -/
theorem caraEquilibriumDrift_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) :
    caraEquilibriumDrift M Prm = M.drift + M.impact *
      ((∑ j : Fin M.numAgents, caraOptimalStrategy M Prm j) / M.numAgents) := rfl

end CaraLinearDefs

/-! ### 3. CARA Nonlinear Price Impact (`Section 4`) -/

section NonlinearCaraDefs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Agent `i`'s wealth process `(X_t^{i,π^i})_{t ≥ 0}` with nonlinear price impact `g`. -/
def nonlinearCaraWealth (M : PriceImpactMarket Ω) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.initCapital i +
    (∫ s in Set.Ioc 0 t, π i s ω * (M.drift + g (meanStrategy π s ω)) ∂nnvolume) +
    M.volatility * M.isFilteredPreBrownian.localItoIntegral (π i) t ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearCaraWealth`. -/
theorem nonlinearCaraWealth_def (M : PriceImpactMarket Ω) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) :
    nonlinearCaraWealth M g π i = fun t ω ↦ M.initCapital i +
      (∫ s in Set.Ioc 0 t, π i s ω * (M.drift + g (meanStrategy π s ω)) ∂nnvolume) +
      M.volatility * M.isFilteredPreBrownian.localItoIntegral (π i) t ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».nonlinearCaraWealth`. -/
@[simp, grind =]
theorem nonlinearCaraWealth_apply (M : PriceImpactMarket Ω) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) :
    nonlinearCaraWealth M g π i t ω = M.initCapital i +
      (∫ s in Set.Ioc 0 t, π i s ω * (M.drift + g (meanStrategy π s ω)) ∂nnvolume) +
      M.volatility * M.isFilteredPreBrownian.localItoIntegral (π i) t ω := rfl

/-- Almost-sure pathwise drift integrability for `nonlinearCaraWealth` across all investors over
`(0, M.horizon]`. -/
def IsNonlinearCaraDriftIntegrable (M : PriceImpactMarket Ω)
    (g : ℝ → ℝ) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ j : Fin M.numAgents, ∀ᵐ ω ∂M.prob,
    IntegrableOn (fun s ↦ π j s ω * (M.drift + g (meanStrategy π s ω)))
      (Set.Ioc 0 M.horizon) nnvolume

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».IsNonlinearCaraDriftIntegrable`. -/
theorem isNonlinearCaraDriftIntegrable_def (M : PriceImpactMarket Ω) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    IsNonlinearCaraDriftIntegrable M g π ↔
      ∀ j : Fin M.numAgents, ∀ᵐ ω ∂M.prob,
        IntegrableOn (fun s ↦ π j s ω * (M.drift + g (meanStrategy π s ω)))
          (Set.Ioc 0 M.horizon) nnvolume := Iff.rfl

/-- Definitional characterization of `Papers.«arxiv-2303.18161».IsNonlinearCaraDriftIntegrable`. -/
@[simp, grind =]
theorem isNonlinearCaraDriftIntegrable_iff (M : PriceImpactMarket Ω) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    IsNonlinearCaraDriftIntegrable M g π ↔
      ∀ j : Fin M.numAgents, ∀ᵐ ω ∂M.prob,
        IntegrableOn (fun s ↦ π j s ω * (M.drift + g (meanStrategy π s ω)))
          (Set.Ioc 0 M.horizon) nnvolume := Iff.rfl

/-- Relative terminal wealth under nonlinear CARA price impact. -/
def nonlinearCaraRelativeTerminalWealth (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) : ℝ :=
  nonlinearCaraWealth M g π i M.horizon ω -
    (Prm.concernWeight i / M.numAgents) *
      ∑ j ∈ Finset.univ.erase i, nonlinearCaraWealth M g π j M.horizon ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearCaraRelativeTerminalWealth`. -/
theorem nonlinearCaraRelativeTerminalWealth_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) :
    nonlinearCaraRelativeTerminalWealth M Prm g π i = fun ω ↦
      nonlinearCaraWealth M g π i M.horizon ω -
        (Prm.concernWeight i / M.numAgents) *
          ∑ j ∈ Finset.univ.erase i, nonlinearCaraWealth M g π j M.horizon ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».nonlinearCaraRelativeTerminalWealth`. -/
@[simp, grind =]
theorem nonlinearCaraRelativeTerminalWealth_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    nonlinearCaraRelativeTerminalWealth M Prm g π i ω =
      nonlinearCaraWealth M g π i M.horizon ω -
        (Prm.concernWeight i / M.numAgents) *
          ∑ j ∈ Finset.univ.erase i, nonlinearCaraWealth M g π j M.horizon ω := rfl

/-- Nonlinear CARA terminal disutility. -/
def nonlinearCaraDisutility (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) : ℝ :=
  Real.exp (-(1 / Prm.riskTolerance i) * nonlinearCaraRelativeTerminalWealth M Prm g π i ω)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearCaraDisutility`. -/
theorem nonlinearCaraDisutility_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) :
    nonlinearCaraDisutility M Prm g π i = fun ω ↦
      Real.exp (-(1 / Prm.riskTolerance i) *
        nonlinearCaraRelativeTerminalWealth M Prm g π i ω) := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».nonlinearCaraDisutility`. -/
@[simp, grind =]
theorem nonlinearCaraDisutility_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    nonlinearCaraDisutility M Prm g π i ω =
      Real.exp (-(1 / Prm.riskTolerance i) *
        nonlinearCaraRelativeTerminalWealth M Prm g π i ω) := rfl

/-- `nonlinearCaraDisutility` is strictly positive everywhere. -/
theorem nonlinearCaraDisutility_pos (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    0 < nonlinearCaraDisutility M Prm g π i ω :=
  Real.exp_pos _

/-- Nonlinear CARA terminal utility. -/
def nonlinearCaraUtility (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) : ℝ :=
  -nonlinearCaraDisutility M Prm g π i ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearCaraUtility`. -/
theorem nonlinearCaraUtility_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) :
    nonlinearCaraUtility M Prm g π i = fun ω ↦ -nonlinearCaraDisutility M Prm g π i ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».nonlinearCaraUtility`. -/
@[simp, grind =]
theorem nonlinearCaraUtility_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    nonlinearCaraUtility M Prm g π i ω = -nonlinearCaraDisutility M Prm g π i ω := rfl

/-- Extended-real nonlinear CARA objective. -/
def nonlinearCaraObjective (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) : EReal :=
  erealIntegral M.prob (nonlinearCaraUtility M Prm g π i)

/-- Expression of `nonlinearCaraObjective` via `erealIntegral`. -/
theorem nonlinearCaraObjective_eq_erealIntegral (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    nonlinearCaraObjective M Prm g i π =
      erealIntegral M.prob (nonlinearCaraUtility M Prm g π i) := rfl

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearCaraObjective`. -/
theorem nonlinearCaraObjective_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    nonlinearCaraObjective M Prm g i π =
      -((∫⁻ ω, ENNReal.ofReal (nonlinearCaraDisutility M Prm g π i ω) ∂M.prob : ℝ≥0∞) :
        EReal) := by
  rw [nonlinearCaraObjective_eq_erealIntegral, erealIntegral_eq_neg_lintegral_of_nonpos]
  · simp [nonlinearCaraUtility_apply]
  · intro ω
    rw [nonlinearCaraUtility_apply]
    exact neg_nonpos.mpr (nonlinearCaraDisutility_pos M Prm g π i ω).le

/-- Bochner nonlinear CARA objective. -/
def nonlinearCaraBochnerObjective (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, nonlinearCaraUtility M Prm g π i ω ∂M.prob

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearCaraBochnerObjective`. -/
theorem nonlinearCaraBochnerObjective_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    nonlinearCaraBochnerObjective M Prm g i π =
      ∫ ω, nonlinearCaraUtility M Prm g π i ω ∂M.prob := rfl

/-- When nonlinear CARA terminal utility is integrable, `nonlinearCaraObjective` equals
`nonlinearCaraBochnerObjective`. -/
theorem nonlinearCaraObjective_eq_of_integrable (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (hi : Integrable (nonlinearCaraUtility M Prm g π i) M.prob) :
    nonlinearCaraObjective M Prm g i π =
      ((nonlinearCaraBochnerObjective M Prm g i π : ℝ) : EReal) :=
  erealIntegral_eq_integral hi

/-- Effective drift function `g̃(p) = g(p / n + (1 / n) ∑_{j ≠ i} π^j)`. -/
def nonlinearEffectiveImpact (n : ℕ) (g : ℝ → ℝ) (otherSum : ℝ) (p : ℝ) : ℝ :=
  g (p / n + otherSum / n)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearEffectiveImpact`. -/
theorem nonlinearEffectiveImpact_def (n : ℕ) (g : ℝ → ℝ) (otherSum : ℝ) :
    nonlinearEffectiveImpact n g otherSum = fun p ↦ g (p / n + otherSum / n) := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».nonlinearEffectiveImpact`. -/
@[simp, grind =]
theorem nonlinearEffectiveImpact_apply (n : ℕ) (g : ℝ → ℝ) (otherSum p : ℝ) :
    nonlinearEffectiveImpact n g otherSum p = g (p / n + otherSum / n) := rfl

/-- Pointwise auxiliary objective
`a ↦ (a - (θ_i / n) ∑_{j ≠ i} π^j)(μ + g̃(a)) - (σ² / (2 δ_i)) (a - (θ_i / n) ∑_{j ≠ i} π^j)^2`. -/
def nonlinearCaraAuxObj (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (g : ℝ → ℝ) (i : Fin M.numAgents) (otherSum : ℝ) (a : ℝ) : ℝ :=
  let φ := a - (Prm.concernWeight i / M.numAgents) * otherSum
  φ * (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum a) -
    (M.volatility ^ 2 / (2 * Prm.riskTolerance i)) * φ ^ 2

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».nonlinearCaraAuxObj`. -/
theorem nonlinearCaraAuxObj_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents) (otherSum : ℝ) :
    nonlinearCaraAuxObj M Prm g i otherSum = fun a ↦
      let φ := a - (Prm.concernWeight i / M.numAgents) * otherSum
      φ * (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum a) -
        (M.volatility ^ 2 / (2 * Prm.riskTolerance i)) * φ ^ 2 := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».nonlinearCaraAuxObj`. -/
@[simp, grind =]
theorem nonlinearCaraAuxObj_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (g : ℝ → ℝ) (i : Fin M.numAgents)
    (otherSum a : ℝ) :
    nonlinearCaraAuxObj M Prm g i otherSum a =
      let φ := a - (Prm.concernWeight i / M.numAgents) * otherSum
      φ * (M.drift + nonlinearEffectiveImpact M.numAgents g otherSum a) -
        (M.volatility ^ 2 / (2 * Prm.riskTolerance i)) * φ ^ 2 := rfl

/-- Signed-power price-impact function `g(x) = sgn(x) α |x|^γ`. -/
def signedPowerImpact (α γ x : ℝ) : ℝ :=
  if x < 0 then -α * (-x) ^ γ else α * x ^ γ

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».signedPowerImpact`. -/
theorem signedPowerImpact_def (α γ : ℝ) :
    signedPowerImpact α γ = fun x ↦ if x < 0 then -α * (-x) ^ γ else α * x ^ γ := rfl

/-- Evaluation of `signedPowerImpact` on negative arguments. -/
theorem signedPowerImpact_of_neg (α γ : ℝ) {x : ℝ} (hx : x < 0) :
    signedPowerImpact α γ x = -α * (-x) ^ γ := by simp [signedPowerImpact, hx]

/-- Evaluation of `signedPowerImpact` on nonnegative arguments. -/
theorem signedPowerImpact_of_nonneg (α γ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    signedPowerImpact α γ x = α * x ^ γ := by simp [signedPowerImpact, hx.not_gt]

/-- `signedPowerImpact` vanishes at `0` when `γ > 0`. -/
@[simp]
theorem signedPowerImpact_zero (α : ℝ) {γ : ℝ} (hγ : 0 < γ) : signedPowerImpact α γ 0 = 0 := by
  simp [signedPowerImpact, hγ.ne']

end NonlinearCaraDefs

/-! ### 4. CRRA Linear Price Impact (`Section 5`) -/

section CrraLinearDefs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- CRRA utility function `U_i : (0, ∞) → ℝ` with risk tolerance `δ`. -/
def crraUtility (δ x : ℝ) : ℝ :=
  if δ = 1 then Real.log x else (δ / (δ - 1)) * x ^ ((δ - 1) / δ)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraUtility`. -/
theorem crraUtility_def (δ : ℝ) :
    crraUtility δ = fun x ↦ if δ = 1 then Real.log x else (δ / (δ - 1)) * x ^ ((δ - 1) / δ) :=
  rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraUtility`. -/
@[simp, grind =]
theorem crraUtility_apply (δ x : ℝ) :
    crraUtility δ x = if δ = 1 then Real.log x else (δ / (δ - 1)) * x ^ ((δ - 1) / δ) := rfl

/-- Evaluation of `crraUtility` at `δ = 1`. -/
theorem crraUtility_one (x : ℝ) : crraUtility 1 x = Real.log x := by simp [crraUtility]

/-- Evaluation of `crraUtility` when `δ ≠ 1`. -/
theorem crraUtility_of_ne_one {δ : ℝ} (hδ : δ ≠ 1) (x : ℝ) :
    crraUtility δ x = (δ / (δ - 1)) * x ^ ((δ - 1) / δ) := by simp [crraUtility, hδ]

/-- CRRA wealth process solving
`dX_t^{i,π^i} = X_t^{i,π^i} π^i_t ((μ + α π̄_t) dt + σ dW_t)`, `X_0^{i,π^i} = x_0^i`. -/
def crraWealth (M : PriceImpactMarket Ω) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.initCapital i *
    Real.exp (∫ s in Set.Ioc 0 t,
      π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) *
    M.isFilteredPreBrownian.stochasticExp (fun s ω' ↦ M.volatility * π i s ω') t ω

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraWealth`. -/
theorem crraWealth_def (M : PriceImpactMarket Ω) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) :
    crraWealth M π i = fun t ω ↦ M.initCapital i *
      Real.exp (∫ s in Set.Ioc 0 t,
        π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) *
      M.isFilteredPreBrownian.stochasticExp (fun s ω' ↦ M.volatility * π i s ω') t ω := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraWealth`. -/
@[simp, grind =]
theorem crraWealth_apply (M : PriceImpactMarket Ω) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) :
    crraWealth M π i t ω = M.initCapital i *
      Real.exp (∫ s in Set.Ioc 0 t,
        π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume) *
      M.isFilteredPreBrownian.stochasticExp (fun s ω' ↦ M.volatility * π i s ω') t ω := rfl

/-- When `0 < M.initCapital i`, `crraWealth M π i t ω` is strictly positive everywhere. -/
theorem crraWealth_pos {M : PriceImpactMarket Ω} {i : Fin M.numAgents} (hx : 0 < M.initCapital i)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 < crraWealth M π i t ω := by
  rw [crraWealth_apply]
  exact mul_pos (mul_pos hx (Real.exp_pos _)) (M.isFilteredPreBrownian.stochasticExp_pos _ t ω)

/-- Multiplicative relative performance `X_T^{i,π^i} (∏_{j ≠ i} X_T^{j,π^j})^{-θ_i / n}`. -/
def crraRelativePerformance (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (ω : Ω) : ℝ :=
  crraWealth M π i M.horizon ω *
    (∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω) ^
      (-(Prm.concernWeight i / M.numAgents))

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraRelativePerformance`. -/
theorem crraRelativePerformance_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) :
    crraRelativePerformance M Prm π i = fun ω ↦ crraWealth M π i M.horizon ω *
      (∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω) ^
        (-(Prm.concernWeight i / M.numAgents)) := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraRelativePerformance`. -/
@[simp, grind =]
theorem crraRelativePerformance_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ)
    (i : Fin M.numAgents) (ω : Ω) :
    crraRelativePerformance M Prm π i ω = crraWealth M π i M.horizon ω *
      (∏ j ∈ Finset.univ.erase i, crraWealth M π j M.horizon ω) ^
        (-(Prm.concernWeight i / M.numAgents)) := rfl

/-- Positivity of `crraRelativePerformance` whenever all initial capitals are positive. -/
theorem crraRelativePerformance_pos {M : PriceImpactMarket Ω}
    (hx : ∀ j, 0 < M.initCapital j) (Prm : RelativeInvestorParams M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (i : Fin M.numAgents) (ω : Ω) :
    0 < crraRelativePerformance M Prm π i ω := by
  refine mul_pos (crraWealth_pos (hx i) π M.horizon ω) ?_
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ crraWealth_pos (hx j) π M.horizon ω) _

/-- Extended-real CRRA objective. -/
def crraObjective (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) : EReal :=
  erealIntegral M.prob fun ω ↦ crraUtility (Prm.riskTolerance i)
    (crraRelativePerformance M Prm π i ω)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraObjective`. -/
theorem crraObjective_def (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    crraObjective M Prm i π = erealIntegral M.prob fun ω ↦ crraUtility (Prm.riskTolerance i)
      (crraRelativePerformance M Prm π i ω) := rfl

/-- Bochner CRRA objective `∫ U_i(...) dℙ`. -/
def crraBochnerObjective (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, crraUtility (Prm.riskTolerance i) (crraRelativePerformance M Prm π i ω) ∂M.prob

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraBochnerObjective`. -/
theorem crraBochnerObjective_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) :
    crraBochnerObjective M Prm i π =
      ∫ ω, crraUtility (Prm.riskTolerance i) (crraRelativePerformance M Prm π i ω) ∂M.prob := rfl

/-- When CRRA terminal utility is integrable, `crraObjective` equals `crraBochnerObjective`. -/
theorem crraObjective_eq_of_integrable (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents)
    (π : Fin M.numAgents → ℝ≥0 → Ω → ℝ) (hi : Integrable (fun ω ↦
      crraUtility (Prm.riskTolerance i) (crraRelativePerformance M Prm π i ω)) M.prob) :
    crraObjective M Prm i π = ((crraBochnerObjective M Prm i π : ℝ) : EReal) :=
  erealIntegral_eq_integral hi

/-- Constant best-response fraction under CRRA utility for given other constants `c_j`. -/
def crraBestResponseConst (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) (otherSum : ℝ) : ℝ :=
  (M.numAgents * Prm.riskTolerance i * M.drift +
    (M.impact * Prm.riskTolerance i * (1 - Prm.concernWeight i / M.numAgents) -
      M.volatility ^ 2 * Prm.concernWeight i * (Prm.riskTolerance i - 1)) * otherSum) /
    (M.numAgents * M.volatility ^ 2 - 2 * M.impact * Prm.riskTolerance i)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraBestResponseConst`. -/
theorem crraBestResponseConst_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) (otherSum : ℝ) :
    crraBestResponseConst M Prm i otherSum =
      (M.numAgents * Prm.riskTolerance i * M.drift +
        (M.impact * Prm.riskTolerance i * (1 - Prm.concernWeight i / M.numAgents) -
          M.volatility ^ 2 * Prm.concernWeight i * (Prm.riskTolerance i - 1)) * otherSum) /
        (M.numAgents * M.volatility ^ 2 - 2 * M.impact * Prm.riskTolerance i) := rfl

/-- Denominator nonvanishing condition `(n + θ_i)(n σ² - δ_i α) - n θ_i δ_i σ² ≠ 0` for all `i`. -/
def crraDenomCond (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) : Prop :=
  ∀ i, (M.numAgents + Prm.concernWeight i) *
      (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact) -
    M.numAgents * Prm.concernWeight i * Prm.riskTolerance i * M.volatility ^ 2 ≠ 0

/-- Definitional characterization of `Papers.«arxiv-2303.18161».crraDenomCond`. -/
theorem crraDenomCond_iff (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    crraDenomCond M Prm ↔ ∀ i, (M.numAgents + Prm.concernWeight i) *
        (M.numAgents * M.volatility ^ 2 - Prm.riskTolerance i * M.impact) -
      M.numAgents * Prm.concernWeight i * Prm.riskTolerance i * M.volatility ^ 2 ≠ 0 := Iff.rfl

/-- Quadratic price-impact stability condition `n σ² - 2 δ_i α > 0` for all `i`. -/
def crraImpactBoundCond (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    Prop := ∀ i, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact

/-- Definitional characterization of `Papers.«arxiv-2303.18161».crraImpactBoundCond`. -/
theorem crraImpactBoundCond_iff (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) :
    crraImpactBoundCond M Prm ↔
      ∀ i, 0 < M.numAgents * M.volatility ^ 2 - 2 * Prm.riskTolerance i * M.impact := Iff.rfl

/-- Fixed-point determinant nonvanishing condition for the constant CRRA equilibrium system. -/
def crraMatrixDetCond (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    Prop :=
  1 - ∑ j : Fin M.numAgents,
    ((M.numAgents - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
      M.numAgents * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
    ((M.numAgents + Prm.concernWeight j) *
        (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) -
      M.numAgents * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) ≠ 0

/-- Definitional characterization of `Papers.«arxiv-2303.18161».crraMatrixDetCond`. -/
theorem crraMatrixDetCond_iff (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    crraMatrixDetCond M Prm ↔ 1 - ∑ j : Fin M.numAgents,
        ((M.numAgents - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
          M.numAgents * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) /
        ((M.numAgents + Prm.concernWeight j) *
            (M.numAgents * M.volatility ^ 2 - M.impact * Prm.riskTolerance j) -
          M.numAgents * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2) ≠ 0 := Iff.rfl

/-- Closed-form constant CRRA Nash equilibrium fraction `π^{i,*}`. -/
def crraOptimalStrategy (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    (i : Fin M.numAgents) : ℝ :=
  let n : ℝ := M.numAgents
  let δi := Prm.riskTolerance i
  let θi := Prm.concernWeight i
  let denom (j : Fin M.numAgents) : ℝ :=
    (n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
      n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2
  let det := 1 - ∑ j : Fin M.numAgents,
    ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
      n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) / denom j
  let totalFirst := ∑ j : Fin M.numAgents, (n ^ 2 * Prm.riskTolerance j * M.drift) / denom j
  (n ^ 2 * δi * M.drift) / denom i +
    (((n - θi) * M.impact * δi - n * θi * (δi - 1) * M.volatility ^ 2) / denom i) *
      (det⁻¹ * totalFirst)

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraOptimalStrategy`. -/
theorem crraOptimalStrategy_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) :
    crraOptimalStrategy M Prm i =
      let n : ℝ := M.numAgents
      let δi := Prm.riskTolerance i
      let θi := Prm.concernWeight i
      let denom (j : Fin M.numAgents) : ℝ :=
        (n + Prm.concernWeight j) * (n * M.volatility ^ 2 - Prm.riskTolerance j * M.impact) -
          n * Prm.concernWeight j * Prm.riskTolerance j * M.volatility ^ 2
      let det := 1 - ∑ j : Fin M.numAgents,
        ((n - Prm.concernWeight j) * M.impact * Prm.riskTolerance j -
          n * Prm.concernWeight j * (Prm.riskTolerance j - 1) * M.volatility ^ 2) / denom j
      let totalFirst := ∑ j : Fin M.numAgents, (n ^ 2 * Prm.riskTolerance j * M.drift) / denom j
      (n ^ 2 * δi * M.drift) / denom i +
        (((n - θi) * M.impact * δi - n * θi * (δi - 1) * M.volatility ^ 2) / denom i) *
          (det⁻¹ * totalFirst) := rfl

/-- Constant CRRA Nash equilibrium profile `(π^{1,*},...,π^{n,*})`. -/
def crraOptimalProfile (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents) :
    Fin M.numAgents → ℝ≥0 → Ω → ℝ := fun i _ _ ↦ crraOptimalStrategy M Prm i

/-- Definitional unfolding for `Papers.«arxiv-2303.18161».crraOptimalProfile`. -/
theorem crraOptimalProfile_def (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) :
    crraOptimalProfile M Prm = fun i _ _ ↦ crraOptimalStrategy M Prm i := rfl

/-- Pointwise evaluation for `Papers.«arxiv-2303.18161».crraOptimalProfile`. -/
@[simp, grind =]
theorem crraOptimalProfile_apply (M : PriceImpactMarket Ω)
    (Prm : RelativeInvestorParams M.numAgents) (i : Fin M.numAgents) (t : ℝ≥0) (ω : Ω) :
    crraOptimalProfile M Prm i t ω = crraOptimalStrategy M Prm i := rfl

end CrraLinearDefs

end Papers.arxiv_2303_18161

end
