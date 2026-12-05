module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Price, Colm Connaughton,
   "Distinguishing Risk Preferences using Repeated Gambles", arXiv:2308.07054 (v1),
   https://arxiv.org/abs/2308.07054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07054.RepeatedGambles
public import Papers.arxiv_2308_07054.UtilityDensity
import Mathlib.Analysis.Convex.Integral

/-!
# Indifference Thresholds, Agent Disagreement, and Informative Gambles

Formalizes Section 3.4 (`\label{sec21}`, Eq. `\label{eq171}`, lines 337–399) of Price and
Connaughton (`arXiv:2308.07054v1`) under standard Lean axioms:
- The indifference safe-payoff threshold `λ_T(x) = Ψ_γ(Ψ_η⁻¹(𝔼[Ψ_η(Ψ_γ⁻¹(Ψ_γ(x) + Π))])) - Ψ_γ(x)`
  solving Eq. `\label{eq171}`, together with uniqueness and strict preference characterizations
  (`prefersSafe` for `λ_T(x) < λ`, `prefersRisky` for `λ < λ_T(x)`).
- Characterization of pairwise agent disagreement `agentsDisagree` as `λ` lying strictly between
  the two agents' indifference thresholds, and strict agreement outside that interval.
- Jensen-inequality ordering of indifference thresholds on nonnegative transformed wealth
  (`γ ∈ [0, 1)`): `𝔼[Π] ≤ λ_T(x)` for less risk-averse agents (`η < γ`) and `λ_T(x) ≤ 𝔼[Π]` for
  more risk-averse agents (`γ < η`).
- Minimal half-width interval covering `[λ_q, λ_p] ⊆ [μ - c σ^2, μ + c σ^2]` and the coupled
  informative-gamble fixed-point system `(μ, c)` combining zero optimal-agent growth rate with
  minimal covering half-width at zero wealth.

## Main declarations
- `indifferenceThreshold`: indifference safe payoff `λ_T(x)` solving Eq. `\label{eq171}`.
- `safeUtilityChange_indifferenceThreshold_eq`, `indifferenceThreshold_eq_of_eq`: existence and
  uniqueness of the indifference threshold solution.
- `prefersSafe_iff_gt_indifferenceThreshold`, `prefersRisky_iff_lt_indifferenceThreshold`:
  threshold characterization of strict safe and risky preferences.
- `agentsDisagree`, `agentsDisagree_iff_between_indifferenceThreshold`: pairwise disagreement
  characterization between two Yeo-Johnson agents.
- `le_indifferenceThreshold_of_lt`, `indifferenceThreshold_le_of_gt`: Jensen ordering of
  indifference thresholds relative to `𝔼[Π]` on nonnegative transformed wealth.
- `halfWidthCovering`, `halfWidthCovering_iff_max_div_sq`: minimal symmetric interval covering.
- `IsInformativeGambleFixedPoint`, `isInformativeGambleFixedPoint_covering`: coupled fixed-point
  condition for `(μ, c)` and its interval-covering guarantee.

## Source correspondence
- Section 3.4 (`\label{sec21}`), lines 337–399, including Eq. `\label{eq171}` (line 346),
  Figure 2 (`\label{fig2}`), and Figure 4 (`\label{fig4}`).
-/

public section

namespace Papers.arxiv_2308_07054

open MeasureTheory ProbabilityTheory Set

/-! ### Indifference Threshold and Strict Preference Characterization -/

section IndifferenceThreshold

variable {Ω : Type*}

/-- The indifference safe-payoff threshold
`λ_T(x) = Ψ_γ(Ψ_η⁻¹(𝔼[Ψ_η(Ψ_γ⁻¹(Ψ_γ(x) + Π))])) - Ψ_γ(x)` solving Eq. `\label{eq171}` at
wealth `x` under dynamics `γ` for an agent with risk preference `η`. -/
noncomputable def indifferenceThreshold [MeasurableSpace Ω] (P : Measure Ω)
    (γ η x : ℝ) («Π» : Ω → ℝ) : ℝ :=
  yeoJohnson γ (yeoJohnsonInv η (∫ ω, riskyUtilityMap γ η x («Π» ω) ∂P)) - yeoJohnson γ x

/-- Definitional unfolding of `indifferenceThreshold`. -/
theorem indifferenceThreshold_def [MeasurableSpace Ω] (P : Measure Ω)
    (γ η x : ℝ) («Π» : Ω → ℝ) :
    indifferenceThreshold P γ η x «Π» =
      yeoJohnson γ (yeoJohnsonInv η (∫ ω, riskyUtilityMap γ η x («Π» ω) ∂P)) -
        yeoJohnson γ x := by
  unfold indifferenceThreshold
  rfl

private lemma safeUtilityChange_eq_yjComposite_sub (γ η x lam : ℝ) :
    safeUtilityChange γ η x lam = yjComposite γ η (yeoJohnson γ x + lam) - yeoJohnson η x := by
  rw [safeUtilityChange_def, yjStep_def, yjComposite_def]

private lemma strictMono_safeUtilityChange {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η x : ℝ) :
    StrictMono (safeUtilityChange γ η x) := by
  intro a b hab
  rw [safeUtilityChange_eq_yjComposite_sub, safeUtilityChange_eq_yjComposite_sub]
  exact sub_lt_sub_right (yjComposite_strictMono hγ η (add_lt_add_right hab _)) _

private lemma riskyExpectedUtilityChange_eq_integral_sub [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η x : ℝ} {«Π» : Ω → ℝ}
    (hint : Integrable (fun ω ↦ riskyUtilityMap γ η x («Π» ω)) P) :
    riskyExpectedUtilityChange P γ η x «Π» =
      (∫ ω, riskyUtilityMap γ η x («Π» ω) ∂P) - yeoJohnson η x := by
  rw [riskyExpectedUtilityChange_def]
  have hcongr : (fun ω ↦ yeoJohnson η (yjStep γ x («Π» ω)) - yeoJohnson η x) =
      fun ω ↦ riskyUtilityMap γ η x («Π» ω) - yeoJohnson η x := by
    ext ω
    rw [yjStep_def, riskyUtilityMap_apply]
  rw [hcongr, integral_sub hint (integrable_const (yeoJohnson η x)), integral_const]
  simp

/-- At `lam = indifferenceThreshold P γ η x «Π»`, the safe utility change equals the expected
risky utility change (`\label{eq171}`). -/
theorem safeUtilityChange_indifferenceThreshold_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1)
    (x : ℝ) {«Π» : Ω → ℝ} (hint : Integrable (fun ω ↦ riskyUtilityMap γ η x («Π» ω)) P) :
    safeUtilityChange γ η x (indifferenceThreshold P γ η x «Π») =
      riskyExpectedUtilityChange P γ η x «Π» := by
  rw [safeUtilityChange_def, indifferenceThreshold_def, yjStep_def, add_sub_cancel,
    yeoJohnsonInv_yeoJohnson hγ, yeoJohnson_yeoJohnsonInv hη,
    riskyExpectedUtilityChange_eq_integral_sub hint]

/-- Uniqueness of the indifference threshold: any safe payoff `lam` equalizing safe and expected
risky utility changes coincides with `indifferenceThreshold P γ η x «Π»`. -/
theorem indifferenceThreshold_eq_of_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1)
    {x lam : ℝ} {«Π» : Ω → ℝ} (hint : Integrable (fun ω ↦ riskyUtilityMap γ η x («Π» ω)) P)
    (heq : safeUtilityChange γ η x lam = riskyExpectedUtilityChange P γ η x «Π») :
    lam = indifferenceThreshold P γ η x «Π» := by
  apply (strictMono_safeUtilityChange hγ η x).injective
  rw [heq, safeUtilityChange_indifferenceThreshold_eq hγ hη x hint]

/-- An agent strictly prefers the safe option if and only if
`indifferenceThreshold P γ η x «Π» < lam`. -/
theorem prefersSafe_iff_gt_indifferenceThreshold [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1)
    (x lam : ℝ) {«Π» : Ω → ℝ} (hint : Integrable (fun ω ↦ riskyUtilityMap γ η x («Π» ω)) P) :
    prefersSafe P γ η x lam «Π» ↔ indifferenceThreshold P γ η x «Π» < lam := by
  rw [prefersSafe_def, ← safeUtilityChange_indifferenceThreshold_eq hγ hη x hint]
  exact (strictMono_safeUtilityChange hγ η x).lt_iff_lt

/-- An agent strictly prefers the risky option if and only if
`lam < indifferenceThreshold P γ η x «Π»`. -/
theorem prefersRisky_iff_lt_indifferenceThreshold [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (hη : η ∈ Icc (-1 : ℝ) 1)
    (x lam : ℝ) {«Π» : Ω → ℝ} (hint : Integrable (fun ω ↦ riskyUtilityMap γ η x («Π» ω)) P) :
    prefersRisky P γ η x lam «Π» ↔ lam < indifferenceThreshold P γ η x «Π» := by
  rw [prefersRisky_def, ← safeUtilityChange_indifferenceThreshold_eq hγ hη x hint]
  exact (strictMono_safeUtilityChange hγ η x).lt_iff_lt

/-- For the growth-rate maximizing agent (`η = γ ∈ [-1, 1]`), the indifference threshold equals
the expected risky payoff `𝔼[Π]` independently of wealth `x`. -/
theorem indifferenceThreshold_self [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (x : ℝ)
    {«Π» : Ω → ℝ} (hint : Integrable «Π» P) :
    indifferenceThreshold P γ γ x «Π» = ∫ ω, «Π» ω ∂P := by
  rw [indifferenceThreshold_def, yeoJohnson_yeoJohnsonInv hγ]
  have hcongr : (fun ω ↦ riskyUtilityMap γ γ x («Π» ω)) = fun ω ↦ yeoJohnson γ x + «Π» ω := by
    ext ω
    exact riskyUtilityMap_self hγ x («Π» ω)
  rw [hcongr, integral_add (integrable_const (yeoJohnson γ x)) hint, integral_const]
  simp

end IndifferenceThreshold

/-! ### Pairwise Agent Disagreement and Agreement Regions -/

section Disagreement

variable {Ω : Type*}

/-- Two agents with risk preferences `η₁` and `η₂` disagree on the safe payoff `lam` and risky
payoff `Π` at wealth `x` under dynamics `γ` when one strictly prefers the safe option while the
other strictly prefers the risky option. -/
def agentsDisagree [MeasurableSpace Ω] (P : Measure Ω) (γ η₁ η₂ x lam : ℝ) («Π» : Ω → ℝ) : Prop :=
  (prefersSafe P γ η₁ x lam «Π» ∧ prefersRisky P γ η₂ x lam «Π») ∨
    (prefersRisky P γ η₁ x lam «Π» ∧ prefersSafe P γ η₂ x lam «Π»)

/-- Definitional unfolding of `agentsDisagree`. -/
theorem agentsDisagree_def [MeasurableSpace Ω] (P : Measure Ω) (γ η₁ η₂ x lam : ℝ)
    («Π» : Ω → ℝ) :
    agentsDisagree P γ η₁ η₂ x lam «Π» =
      ((prefersSafe P γ η₁ x lam «Π» ∧ prefersRisky P γ η₂ x lam «Π») ∨
        (prefersRisky P γ η₁ x lam «Π» ∧ prefersSafe P γ η₂ x lam «Π»)) := by
  unfold agentsDisagree
  rfl

/-- Two agents with `γ, η₁, η₂ ∈ [-1, 1]` disagree if and only if `lam` lies strictly between
their respective indifference thresholds `indifferenceThreshold P γ η₁ x «Π»` and
`indifferenceThreshold P γ η₂ x «Π»`. -/
theorem agentsDisagree_iff_between_indifferenceThreshold [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η₁ η₂ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1)
    (hη₁ : η₁ ∈ Icc (-1 : ℝ) 1) (hη₂ : η₂ ∈ Icc (-1 : ℝ) 1) (x lam : ℝ) {«Π» : Ω → ℝ}
    (hint₁ : Integrable (fun ω ↦ riskyUtilityMap γ η₁ x («Π» ω)) P)
    (hint₂ : Integrable (fun ω ↦ riskyUtilityMap γ η₂ x («Π» ω)) P) :
    agentsDisagree P γ η₁ η₂ x lam «Π» ↔
      min (indifferenceThreshold P γ η₁ x «Π») (indifferenceThreshold P γ η₂ x «Π») < lam ∧
        lam < max (indifferenceThreshold P γ η₁ x «Π») (indifferenceThreshold P γ η₂ x «Π») := by
  rw [agentsDisagree_def,
    prefersSafe_iff_gt_indifferenceThreshold hγ hη₁ x lam hint₁,
    prefersRisky_iff_lt_indifferenceThreshold hγ hη₂ x lam hint₂,
    prefersRisky_iff_lt_indifferenceThreshold hγ hη₁ x lam hint₁,
    prefersSafe_iff_gt_indifferenceThreshold hγ hη₂ x lam hint₂]
  set t₁ := indifferenceThreshold P γ η₁ x «Π»
  set t₂ := indifferenceThreshold P γ η₂ x «Π»
  rcases le_total t₁ t₂ with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2⟩
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h2, h1⟩

/-- Below the smaller of the two indifference thresholds, both agents strictly prefer the risky
option (and therefore agree). -/
theorem agentsAgree_of_lt_min_indifferenceThreshold [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η₁ η₂ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1)
    (hη₁ : η₁ ∈ Icc (-1 : ℝ) 1) (hη₂ : η₂ ∈ Icc (-1 : ℝ) 1) (x lam : ℝ) {«Π» : Ω → ℝ}
    (hint₁ : Integrable (fun ω ↦ riskyUtilityMap γ η₁ x («Π» ω)) P)
    (hint₂ : Integrable (fun ω ↦ riskyUtilityMap γ η₂ x («Π» ω)) P)
    (hlam : lam < min (indifferenceThreshold P γ η₁ x «Π») (indifferenceThreshold P γ η₂ x «Π»)) :
    prefersRisky P γ η₁ x lam «Π» ∧ prefersRisky P γ η₂ x lam «Π» := by
  rw [lt_min_iff] at hlam
  exact ⟨(prefersRisky_iff_lt_indifferenceThreshold hγ hη₁ x lam hint₁).mpr hlam.1,
    (prefersRisky_iff_lt_indifferenceThreshold hγ hη₂ x lam hint₂).mpr hlam.2⟩

/-- Above the larger of the two indifference thresholds, both agents strictly prefer the safe
option (and therefore agree). -/
theorem agentsAgree_of_gt_max_indifferenceThreshold [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η₁ η₂ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1)
    (hη₁ : η₁ ∈ Icc (-1 : ℝ) 1) (hη₂ : η₂ ∈ Icc (-1 : ℝ) 1) (x lam : ℝ) {«Π» : Ω → ℝ}
    (hint₁ : Integrable (fun ω ↦ riskyUtilityMap γ η₁ x («Π» ω)) P)
    (hint₂ : Integrable (fun ω ↦ riskyUtilityMap γ η₂ x («Π» ω)) P)
    (hlam : max (indifferenceThreshold P γ η₁ x «Π») (indifferenceThreshold P γ η₂ x «Π») < lam) :
    prefersSafe P γ η₁ x lam «Π» ∧ prefersSafe P γ η₂ x lam «Π» := by
  rw [max_lt_iff] at hlam
  exact ⟨(prefersSafe_iff_gt_indifferenceThreshold hγ hη₁ x lam hint₁).mpr hlam.1,
    (prefersSafe_iff_gt_indifferenceThreshold hγ hη₂ x lam hint₂).mpr hlam.2⟩

end Disagreement

/-! ### Jensen Ordering of Indifference Thresholds on Nonnegative Wealth -/

section JensenOrdering

variable {Ω : Type*}

private lemma integral_yjComposite_shift_eq [MeasurableSpace Ω] (P : Measure Ω)
    (γ η x : ℝ) («Π» : Ω → ℝ) :
    ∫ ω, yjComposite γ η (yeoJohnson γ x + «Π» ω) ∂P =
      ∫ ω, riskyUtilityMap γ η x («Π» ω) ∂P := by
  congr 1
  ext ω
  rw [yjComposite_def, riskyUtilityMap_apply]

private lemma monotone_yeoJohnsonInv {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) :
    Monotone (yeoJohnsonInv η) := by
  intro a b hab
  by_contra hlt
  push Not at hlt
  have h1 := yeoJohnson_strictMono η hlt
  rw [yeoJohnson_yeoJohnsonInv hη, yeoJohnson_yeoJohnsonInv hη] at h1
  linarith

/-- For `γ ∈ [0, 1)` and `η ∈ [-1, 1]` with `η < γ`, strict convexity of `Ψ_η ∘ Ψ_γ⁻¹` on
`[0, ∞)` implies `𝔼[Π] ≤ indifferenceThreshold P γ η x «Π»` whenever `Ψ_γ(x) + Π ≥ 0` a.s. -/
theorem le_indifferenceThreshold_of_lt [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1)
    (hη : η ∈ Icc (-1 : ℝ) 1) (hηγ : η < γ) {x : ℝ} {«Π» : Ω → ℝ}
    (hpi_int : Integrable «Π» P) (hint : Integrable (fun ω ↦ riskyUtilityMap γ η x («Π» ω)) P)
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ yeoJohnson γ x + «Π» ω) :
    ∫ ω, «Π» ω ∂P ≤ indifferenceThreshold P γ η x «Π» := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  let U : Ω → ℝ := fun ω ↦ yeoJohnson γ x + «Π» ω
  have hU_int : Integrable U P := (integrable_const (yeoJohnson γ x)).add hpi_int
  have hU_mean : ∫ ω, U ω ∂P = yeoJohnson γ x + ∫ ω, «Π» ω ∂P := by
    simp [U, integral_add (integrable_const (yeoJohnson γ x)) hpi_int]
  have hcomp_int : Integrable (fun ω ↦ yjComposite γ η (U ω)) P := by
    have heq : (fun ω ↦ yjComposite γ η (U ω)) = fun ω ↦ riskyUtilityMap γ η x («Π» ω) := by
      ext ω
      rw [yjComposite_def, riskyUtilityMap_apply]
    rwa [heq]
  have hcont : ContinuousOn (yjComposite γ η) (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_yjComposite hγ_Icc η u).continuousAt)
      |>.continuousOn
  have hjensen := (strictConvexOn_yjComposite_Ici hγ hηγ).convexOn.map_integral_le
    hcont isClosed_Ici hnonneg hU_int hcomp_int
  rw [hU_mean, yjComposite_def, integral_yjComposite_shift_eq] at hjensen
  have hstep1 := monotone_yeoJohnsonInv hη hjensen
  rw [yeoJohnsonInv_yeoJohnson hη] at hstep1
  have hstep2 := (yeoJohnson_strictMono γ).monotone hstep1
  rw [yeoJohnson_yeoJohnsonInv hγ_Icc] at hstep2
  rw [indifferenceThreshold_def]
  linarith

/-- For `γ ∈ [0, 1)` and `η ∈ [-1, 1]` with `γ < η`, strict concavity of `Ψ_η ∘ Ψ_γ⁻¹` on
`[0, ∞)` implies `indifferenceThreshold P γ η x «Π» ≤ 𝔼[Π]` whenever `Ψ_γ(x) + Π ≥ 0` a.s. -/
theorem indifferenceThreshold_le_of_gt [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ η : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1)
    (hη : η ∈ Icc (-1 : ℝ) 1) (hγη : γ < η) {x : ℝ} {«Π» : Ω → ℝ}
    (hpi_int : Integrable «Π» P) (hint : Integrable (fun ω ↦ riskyUtilityMap γ η x («Π» ω)) P)
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ yeoJohnson γ x + «Π» ω) :
    indifferenceThreshold P γ η x «Π» ≤ ∫ ω, «Π» ω ∂P := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  let U : Ω → ℝ := fun ω ↦ yeoJohnson γ x + «Π» ω
  have hU_int : Integrable U P := (integrable_const (yeoJohnson γ x)).add hpi_int
  have hU_mean : ∫ ω, U ω ∂P = yeoJohnson γ x + ∫ ω, «Π» ω ∂P := by
    simp [U, integral_add (integrable_const (yeoJohnson γ x)) hpi_int]
  have hcomp_int : Integrable (fun ω ↦ yjComposite γ η (U ω)) P := by
    have heq : (fun ω ↦ yjComposite γ η (U ω)) = fun ω ↦ riskyUtilityMap γ η x («Π» ω) := by
      ext ω
      rw [yjComposite_def, riskyUtilityMap_apply]
    rwa [heq]
  have hcont : ContinuousOn (yjComposite γ η) (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_yjComposite hγ_Icc η u).continuousAt)
      |>.continuousOn
  have hjensen := (strictConcaveOn_yjComposite_Ici hγ hγη).concaveOn.le_map_integral
    hcont isClosed_Ici hnonneg hU_int hcomp_int
  rw [hU_mean, yjComposite_def, integral_yjComposite_shift_eq] at hjensen
  have hstep1 := monotone_yeoJohnsonInv hη hjensen
  rw [yeoJohnsonInv_yeoJohnson hη] at hstep1
  have hstep2 := (yeoJohnson_strictMono γ).monotone hstep1
  rw [yeoJohnson_yeoJohnsonInv hγ_Icc] at hstep2
  rw [indifferenceThreshold_def]
  linarith

end JensenOrdering

/-! ### Minimal Interval Covering Half-Width and Informative Gamble Fixed Points -/

section InformativeGamble

variable {Ω : Type*}

/-- Symmetric interval covering `[lam_q, lam_p] ⊆ [μ - c σ^2, μ + c σ^2]`. -/
def halfWidthCovering (μ σ lam_q lam_p c : ℝ) : Prop :=
  Set.Icc lam_q lam_p ⊆ Set.Icc (μ - c * σ ^ 2) (μ + c * σ ^ 2)

/-- Definitional unfolding of `halfWidthCovering`. -/
theorem halfWidthCovering_def (μ σ lam_q lam_p c : ℝ) :
    halfWidthCovering μ σ lam_q lam_p c =
      (Set.Icc lam_q lam_p ⊆ Set.Icc (μ - c * σ ^ 2) (μ + c * σ ^ 2)) := by
  unfold halfWidthCovering
  rfl

/-- For `0 < σ` and `lam_q ≤ lam_p`, the symmetric interval `[μ - c σ^2, μ + c σ^2]` covers
`[lam_q, lam_p]` if and only if `c ≥ max(μ - lam_q, lam_p - μ) / σ^2`. -/
theorem halfWidthCovering_iff_max_div_sq {μ σ lam_q lam_p c : ℝ}
    (hσ : 0 < σ) (hlam : lam_q ≤ lam_p) :
    halfWidthCovering μ σ lam_q lam_p c ↔ max (μ - lam_q) (lam_p - μ) / σ ^ 2 ≤ c := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [halfWidthCovering_def, Set.Icc_subset_Icc_iff hlam, div_le_iff₀ hσ2, max_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Coupled informative-gamble fixed-point condition (`\label{sec21}`, lines 367–398): `(μ, c)`
simultaneously sets the growth-rate maximizing agent's expected growth rate to zero and sets `c`
to the minimal covering half-width at zero wealth for the extreme agents `η_p` and `η_q`. -/
def IsInformativeGambleFixedPoint [MeasurableSpace Ω] (P : Measure Ω)
    (γ η_p η_q σ μ c : ℝ) (Z₀ : Ω → ℝ) : Prop :=
  optimalAgentGrowthRate μ σ c = 0 ∧
    c = max (μ - indifferenceThreshold P γ η_q 0 (fun ω ↦ μ + σ * Z₀ ω))
      (indifferenceThreshold P γ η_p 0 (fun ω ↦ μ + σ * Z₀ ω) - μ) / σ ^ 2

/-- Definitional unfolding of `IsInformativeGambleFixedPoint`. -/
theorem isInformativeGambleFixedPoint_def [MeasurableSpace Ω] (P : Measure Ω)
    (γ η_p η_q σ μ c : ℝ) (Z₀ : Ω → ℝ) :
    IsInformativeGambleFixedPoint P γ η_p η_q σ μ c Z₀ =
      (optimalAgentGrowthRate μ σ c = 0 ∧
        c = max (μ - indifferenceThreshold P γ η_q 0 (fun ω ↦ μ + σ * Z₀ ω))
          (indifferenceThreshold P γ η_p 0 (fun ω ↦ μ + σ * Z₀ ω) - μ) / σ ^ 2) := by
  unfold IsInformativeGambleFixedPoint
  rfl

/-- At any informative-gamble fixed point with `0 < σ` and `lam_q ≤ lam_p`, the half-width `c` is
nonnegative, `μ = -(c * σ^2) / 4`, and `[μ - c σ^2, μ + c σ^2]` covers `[lam_q, lam_p]`. -/
theorem isInformativeGambleFixedPoint_covering [MeasurableSpace Ω] {P : Measure Ω}
    {γ η_p η_q σ μ c : ℝ} {Z₀ : Ω → ℝ}
    (hfp : IsInformativeGambleFixedPoint P γ η_p η_q σ μ c Z₀)
    (hσ : 0 < σ)
    (hlam : indifferenceThreshold P γ η_q 0 (fun ω ↦ μ + σ * Z₀ ω) ≤
      indifferenceThreshold P γ η_p 0 (fun ω ↦ μ + σ * Z₀ ω)) :
    0 ≤ c ∧ μ = -(c * σ ^ 2) / 4 ∧
      halfWidthCovering μ σ
        (indifferenceThreshold P γ η_q 0 (fun ω ↦ μ + σ * Z₀ ω))
        (indifferenceThreshold P γ η_p 0 (fun ω ↦ μ + σ * Z₀ ω)) c := by
  rcases hfp with ⟨hgrowth, hc⟩
  set lam_q := indifferenceThreshold P γ η_q 0 (fun ω ↦ μ + σ * Z₀ ω)
  set lam_p := indifferenceThreshold P γ η_p 0 (fun ω ↦ μ + σ * Z₀ ω)
  have hmax_nonneg : 0 ≤ max (μ - lam_q) (lam_p - μ) := by
    linarith [le_max_left (μ - lam_q) (lam_p - μ), le_max_right (μ - lam_q) (lam_p - μ)]
  have hc_nonneg : 0 ≤ c := by
    rw [hc]
    exact div_nonneg hmax_nonneg (sq_nonneg σ)
  refine ⟨hc_nonneg, (optimalAgentGrowthRate_eq_zero_iff μ σ c).mp hgrowth, ?_⟩
  exact (halfWidthCovering_iff_max_div_sq hσ hlam).mpr (le_of_eq hc.symm)

end InformativeGamble

end Papers.arxiv_2308_07054
