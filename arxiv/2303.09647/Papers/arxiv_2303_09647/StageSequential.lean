module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ubl, Benjamin D. Robinson, Matthew
   T. Hale, "Anomaly Search Over Many Sequences With Switching Costs", arXiv:2303.09647 (v1),
   https://arxiv.org/abs/2303.09647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09647.Defs

import PaperLib.Statistics.Sequential.LikelihoodRatioTest
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Process.StoppedValue

/-!
# Single-Stage Sequential Probability Ratio Bounds, Wald Identities, and Overshoot Bounds

Single-stage sequential analysis on canonical `MeasureTheory.Measure`, `MeasureTheory.llr`, and
`InformationTheory.klDiv` carriers for Matthew Ubl, Benjamin D. Robinson, and Matthew T. Hale,
*Anomaly Search Over Many Sequences With Switching Costs* (`arXiv:2303.09647v1`), proved under
standard Lean axioms:

* **Stopping time and exit events (`[γL, γU)`)**: pointwise characterizations of
  `stageStoppingTime`, strict positivity when `γL ≤ 0 < γU`, disjointness and finite-horizon
  partition of `stageTargetEvent` and `stageNominalEvent`, `prefixFiltration` stopping-time
  structure, stopped and ambient measurability, and complementary probability identities for
  `1 - stageFPR` and `1 - stageFNR`.
* **Exponential termination and finite moments**: domination of `stageStoppingTime` by
  `logSprtStoppingTime` on `(γL - 1, γU)`, yielding finite `ℝ≥0∞` expectation, almost-sure
  termination, and finite moments of all orders for i.i.d. observations whose log-likelihood
  ratio is not almost surely zero (including automatic non-degeneracy when `μ₀ ≠ μ₁`).
* **Likelihood-ratio change of measure and SPRT threshold inequalities**: exact finite-horizon
  Radon–Nikodym product change of measure on `prefixFiltration`, universal Wald error bounds
  relating `stageFPR`, `stageFNR`, `γL`, and `γU`, logarithmic threshold bounds, and single-law
  and prior-weighted conditional expectation inequalities.
* **Single-stage Wald identities and Brownian-motion stopping-time approximation**: exact target
  and nominal stopped expectations `(klDiv μ₁ μ₀).toReal * E₁[t̂]` and
  `-(klDiv μ₀ μ₁).toReal * E₀[t̂]`, exact prior-weighted stopping-time decomposition, and exact
  overshoot remainder decomposition and error bounds relative to `bmStageStoppingTimeApprox`.
* **Threshold overshoot bounds**: pointwise, set-integral, and conditional-expectation bounds on
  terminal threshold overshoots `Λ_{t̂} - γU` and `γL - Λ_{t̂}` in terms of the final increment
  `llr μ₁ μ₀ (X_{t̂ - 1})`.

## Source correspondence

* Single-stage sequential procedure: `main.tex` lines 214–218.
* Stage error rates and SPRT threshold inequalities (Eqs. 3–6): `main.tex` lines 234–261
  (`[label=eq:gl-approx]`, `[label=eq:gu-approx]`, `[label=eq:gu-ineq]`, `[label=eq:gl-ineq]`).
* Single-stage Wald identities and Eqs. (7)–(8): `main.tex` lines 272–286
  (`[label=eqn:alphagamma]`).
* Threshold overshoot bounds for close distributions: `main.tex` lines 391–400.
-/

public section

namespace Papers.arxiv_2303_09647

open Filter Function MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-! ### Stage stopping time and exit-event properties -/

section StoppingAndEvents

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

private lemma stageIncrement_eq_fun (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) :
    stageIncrement μ₀ μ₁ X = fun k ↦ llr μ₁ μ₀ ∘ X k := by
  ext k ω; exact stageIncrement_def μ₀ μ₁ X k ω

private lemma stageIncrement_apply_eq (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (k : ℕ) :
    stageIncrement μ₀ μ₁ X k = llr μ₁ μ₀ ∘ X k := by
  ext ω; exact stageIncrement_def μ₀ μ₁ X k ω

/-- Functional identity expressing `stageStatistic` as `partialSumProcess` of `stageIncrement`. -/
theorem stageStatistic_eq_partialSumProcess (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) :
    stageStatistic μ₀ μ₁ X = partialSumProcess (stageIncrement μ₀ μ₁ X) := by
  ext n ω; exact stageStatistic_def μ₀ μ₁ X n ω

/-- `stageStoppingTime` is at most `n` iff `stageStatistic` exits `[γL, γU)` at some `k ≤ n`. -/
theorem stageStoppingTime_le_iff {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    {γL γU : ℝ} {n : ℕ} {ω : Ω} :
    stageStoppingTime μ₀ μ₁ X γL γU ω ≤ n ↔
      ∃ k ≤ n, stageStatistic μ₀ μ₁ X k ω ∉ Set.Ico γL γU := by
  rw [stageStoppingTime_def]
  refine ⟨fun h ↦ ?_, fun ⟨k, hkn, hk⟩ ↦
    (sInf_le (show (k : WithTop ℕ) ∈ (Nat.cast : ℕ → WithTop ℕ) ''
      {m : ℕ | stageStatistic μ₀ μ₁ X m ω ∉ Set.Ico γL γU} from ⟨k, hk, rfl⟩)).trans
      (WithTop.coe_le_coe.mpr hkn)⟩
  by_contra! hall
  have hgt : ((n + 1 : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {m : ℕ | stageStatistic μ₀ μ₁ X m ω ∉ Set.Ico γL γU}) := by
    refine le_sInf ?_; rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hmn ↦ hm (hall m hmn)))
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))) (hgt.trans h)

/-- `stageStoppingTime` equals `⊤` iff `stageStatistic` stays inside `[γL, γU)` for all `n`. -/
theorem stageStoppingTime_eq_top_iff {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} {ω : Ω} :
    stageStoppingTime μ₀ μ₁ X γL γU ω = ⊤ ↔ ∀ n, stageStatistic μ₀ μ₁ X n ω ∈ Set.Ico γL γU := by
  rw [congrFun (stageStoppingTime_eq_hittingAfter μ₀ μ₁ X γL γU) ω, hittingAfter_eq_top_iff]; simp

/-- On finite-stopping trajectories, the stopped stage statistic lies outside `[γL, γU)`. -/
theorem stoppedValue_stageStatistic_notMem_Ico_of_ne_top {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    {γL γU : ℝ} {ω : Ω} (h : stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤) :
    stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∉ Set.Ico γL γU := by
  rw [stageStoppingTime_eq_hittingAfter] at h ⊢; exact hittingAfter_mem_set_of_ne_top h

/-- Strictly prior to `stageStoppingTime`, the cumulative statistic remains inside `[γL, γU)`. -/
theorem mem_Ico_of_lt_stageStoppingTime {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    {γL γU : ℝ} {k : ℕ} {ω : Ω} (hk : (k : WithTop ℕ) < stageStoppingTime μ₀ μ₁ X γL γU ω) :
    stageStatistic μ₀ μ₁ X k ω ∈ Set.Ico γL γU := by
  rw [congrFun (stageStoppingTime_eq_hittingAfter μ₀ μ₁ X γL γU) ω] at hk
  exact not_not.mp (notMem_of_lt_hittingAfter hk (Nat.zero_le k))

/-- When `γL ≤ 0 < γU`, `Λ_0 = 0 ∈ [γL, γU)`, so at least one observation is always taken. -/
theorem one_le_stageStoppingTime {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU) (ω : Ω) :
    (1 : WithTop ℕ) ≤ stageStoppingTime μ₀ μ₁ X γL γU ω := by
  rw [stageStoppingTime_def]; refine le_sInf ?_; rintro _ ⟨m, hm, rfl⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (by simp [hL, hU])
  exact WithTop.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr hm0)

/-- When `γL ≤ γU`, the target and nominal terminal events are disjoint. -/
theorem disjoint_stageTargetEvent_stageNominalEvent {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    {γL γU : ℝ} (hLU : γL ≤ γU) :
    Disjoint (stageTargetEvent μ₀ μ₁ X γL γU) (stageNominalEvent μ₀ μ₁ X γL γU) :=
  Set.disjoint_left.mpr fun _ hT hN ↦
    (lt_of_lt_of_le (mem_stageNominalEvent_iff.mp hN).2
      (hLU.trans (mem_stageTargetEvent_iff.mp hT).2)).false

/-- The target and nominal terminal events partition the event of finite stopping. -/
theorem stageTargetEvent_union_stageNominalEvent
    (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) :
    stageTargetEvent μ₀ μ₁ X γL γU ∪ stageNominalEvent μ₀ μ₁ X γL γU =
      {ω | stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤} := by
  ext ω; simp only [mem_union, mem_stageTargetEvent_iff, mem_stageNominalEvent_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hfin ↦ ?_⟩
  have hnot := stoppedValue_stageStatistic_notMem_Ico_of_ne_top hfin
  rw [mem_Ico, not_and_or, not_le, not_lt] at hnot
  exact hnot.elim (fun hlt ↦ Or.inr ⟨hfin, hlt⟩) (fun hge ↦ Or.inl ⟨hfin, hge⟩)

section Measurability

variable {mΩ : MeasurableSpace Ω}

private lemma measurable_stageIncrement (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (k : ℕ) : Measurable (stageIncrement μ₀ μ₁ X k) := by
  rw [stageIncrement_apply_eq]; exact (measurable_llr μ₁ μ₀).comp (hX k)

/-- `stageStatistic` is strongly adapted to `prefixFiltration X hX`. -/
theorem stronglyAdapted_stageStatistic (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) :
    StronglyAdapted (prefixFiltration X hX) (stageStatistic μ₀ μ₁ X) := by
  rw [stageStatistic_eq_partialSumProcess]
  refine stronglyAdapted_partialSumProcess fun k ↦ ?_
  rw [stageIncrement_apply_eq]
  exact ((measurable_llr μ₁ μ₀).comp
    (measurable_prefixFiltration_succ X hX k)).stronglyMeasurable

/-- At every time `n`, `stageStatistic μ₀ μ₁ X n` is measurable when each `X k` is measurable. -/
theorem measurable_stageStatistic (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (n : ℕ) : Measurable (stageStatistic μ₀ μ₁ X n) :=
  ((stronglyAdapted_stageStatistic μ₀ μ₁ hX n).measurable).mono
    ((prefixFiltration X hX).le n) le_rfl

/-- `stageStoppingTime` is a stopping time with respect to `prefixFiltration X hX`. -/
theorem isStoppingTime_stageStoppingTime (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (γL γU : ℝ) :
    IsStoppingTime (prefixFiltration X hX) (stageStoppingTime μ₀ μ₁ X γL γU) := by
  rw [stageStoppingTime_eq_hittingAfter]
  exact (stronglyAdapted_stageStatistic μ₀ μ₁ hX).adapted.isStoppingTime_hittingAfter
    measurableSet_Ico.compl

/-- `stageStoppingTime` is ambient-measurable when each `X n` is measurable. -/
theorem measurable_stageStoppingTime (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (γL γU : ℝ) : Measurable (stageStoppingTime μ₀ μ₁ X γL γU) :=
  (isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).measurable'

/-- `stageTargetEvent` is measurable in the stopped σ-algebra of `stageStoppingTime`. -/
theorem measurableSet_stageTargetEvent_stopped (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (γL γU : ℝ) :
    MeasurableSet[(isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).measurableSpace]
      (stageTargetEvent μ₀ μ₁ X γL γU) := by
  let hτ := isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU
  rw [stageTargetEvent_def]
  exact (((measurableSet_singleton (⊤ : WithTop ℕ)).compl).preimage hτ.measurable).inter
    (measurableSet_Ici.preimage
      (Adapted.measurable_stoppedValue (stronglyAdapted_stageStatistic μ₀ μ₁ hX).adapted hτ))

/-- `stageNominalEvent` is measurable in the stopped σ-algebra of `stageStoppingTime`. -/
theorem measurableSet_stageNominalEvent_stopped (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (γL γU : ℝ) :
    MeasurableSet[(isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).measurableSpace]
      (stageNominalEvent μ₀ μ₁ X γL γU) := by
  let hτ := isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU
  rw [stageNominalEvent_def]
  exact (((measurableSet_singleton (⊤ : WithTop ℕ)).compl).preimage hτ.measurable).inter
    (measurableSet_Iio.preimage
      (Adapted.measurable_stoppedValue (stronglyAdapted_stageStatistic μ₀ μ₁ hX).adapted hτ))

/-- `stageTargetEvent` is measurable in the ambient σ-algebra when each `X n` is measurable. -/
theorem measurableSet_stageTargetEvent (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (γL γU : ℝ) : MeasurableSet (stageTargetEvent μ₀ μ₁ X γL γU) :=
  (isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).measurableSpace_le _
    (measurableSet_stageTargetEvent_stopped μ₀ μ₁ hX γL γU)

/-- `stageNominalEvent` is measurable in the ambient σ-algebra when each `X n` is measurable. -/
theorem measurableSet_stageNominalEvent (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (γL γU : ℝ) : MeasurableSet (stageNominalEvent μ₀ μ₁ X γL γU) :=
  (isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).measurableSpace_le _
    (measurableSet_stageNominalEvent_stopped μ₀ μ₁ hX γL γU)

/-- Under any probability measure `P` and `γL ≤ γU`, the target and nominal probabilities sum to
at most `1`. -/
theorem measureReal_stageTargetEvent_add_nominal_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    {γL γU : ℝ} (hLU : γL ≤ γU) :
    P.real (stageTargetEvent μ₀ μ₁ X γL γU) + P.real (stageNominalEvent μ₀ μ₁ X γL γU) ≤ 1 := by
  rw [← measureReal_union (disjoint_stageTargetEvent_stageNominalEvent hLU)
    (measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU)]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Under `P`-almost-sure stopping and `γL ≤ γU`, the target and nominal probabilities sum to
`1`. -/
theorem measureReal_stageTargetEvent_add_nominal_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    {γL γU : ℝ} (hLU : γL ≤ γU) (hfin : ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤) :
    P.real (stageTargetEvent μ₀ μ₁ X γL γU) + P.real (stageNominalEvent μ₀ μ₁ X γL γU) = 1 := by
  rw [← measureReal_union (disjoint_stageTargetEvent_stageNominalEvent hLU)
      (measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU), stageTargetEvent_union_stageNominalEvent]
  have huniv : P {ω | stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤} = 1 :=
    (prob_compl_eq_zero_iff
      (isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).measurableSet_eq_top.compl).mp
      (ae_iff.mp hfin)
  simp [measureReal_def, huniv]

/-- Under `P₀`-almost-sure termination and `γL ≤ γU`, `1 - stageFPR` equals the nominal-decision
probability under `P₀`. -/
theorem one_sub_stageFPR_eq {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {μ₀ μ₁ : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hLU : γL ≤ γU)
    (hfin : ∀ᵐ ω ∂P₀, stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤) :
    1 - stageFPR P₀ μ₀ μ₁ X γL γU = P₀.real (stageNominalEvent μ₀ μ₁ X γL γU) := by
  rw [stageFPR_def]; linarith [measureReal_stageTargetEvent_add_nominal_eq_one P₀ μ₀ μ₁ hX hLU hfin]

/-- Under `P₁`-almost-sure termination and `γL ≤ γU`, `1 - stageFNR` equals the target-decision
probability under `P₁`. -/
theorem one_sub_stageFNR_eq {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {μ₀ μ₁ : Measure 𝒳}
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hLU : γL ≤ γU)
    (hfin : ∀ᵐ ω ∂P₁, stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤) :
    1 - stageFNR P₁ μ₀ μ₁ X γL γU = P₁.real (stageTargetEvent μ₀ μ₁ X γL γU) := by
  rw [stageFNR_def]; linarith [measureReal_stageTargetEvent_add_nominal_eq_one P₁ μ₀ μ₁ hX hLU hfin]

end Measurability

end StoppingAndEvents

/-! ### Exponential termination and finite moments of `stageStoppingTime` -/

section ExponentialTermination

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

private lemma iIndepFun_stageIncrement {P : Measure Ω} (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hindep : iIndepFun X P) : iIndepFun (stageIncrement μ₀ μ₁ X) P := by
  rw [stageIncrement_eq_fun]
  exact hindep.comp (fun _ ↦ llr μ₁ μ₀) (fun _ ↦ measurable_llr μ₁ μ₀)

private lemma identDistrib_stageIncrement {P : Measure Ω} (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (k : ℕ) :
    IdentDistrib (stageIncrement μ₀ μ₁ X k) (stageIncrement μ₀ μ₁ X 0) P P := by
  rw [stageIncrement_apply_eq, stageIncrement_apply_eq]
  exact (hident k).comp (measurable_llr μ₁ μ₀)

private lemma stageStoppingTime_le_logSprtStoppingTime (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    stageStoppingTime μ₀ μ₁ X γL γU ω ≤
      logSprtStoppingTime (stageStatistic μ₀ μ₁ X) (γL - 1) γU ω := by
  rw [stageStoppingTime_def, logSprtStoppingTime_def]
  exact sInf_le_sInf (Set.image_mono fun _ hn hmem ↦ hn ⟨by linarith [hmem.1], hmem.2⟩)

/-- Finite `ℝ≥0∞` expectation of `stageStoppingTime` for i.i.d. observations whose single-step
log-likelihood ratio is not almost surely zero. -/
theorem lintegral_stageStoppingTime_lt_top {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hZ0 : P.real {ω | llr μ₁ μ₀ (X 0 ω) = 0} < 1)
    {γL γU : ℝ} (hLU : γL ≤ γU) :
    ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P < ⊤ := by
  have hZ0' : P.real {ω | stageIncrement μ₀ μ₁ X 0 ω = 0} < 1 := by
    simpa only [stageIncrement_apply] using hZ0
  have hdom : ∀ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ≤
      ENat.toENNReal (logSprtStoppingTime (partialSumProcess (stageIncrement μ₀ μ₁ X))
        (γL - 1) γU ω) := fun ω ↦ by
    rw [← stageStatistic_eq_partialSumProcess]
    exact ENat.toENNReal_mono (stageStoppingTime_le_logSprtStoppingTime μ₀ μ₁ X γL γU ω)
  exact (lintegral_mono hdom).trans_lt (lintegral_logSprtStoppingTime_lt_top
    (measurable_stageIncrement μ₀ μ₁ hX) (iIndepFun_stageIncrement μ₀ μ₁ hindep)
    (identDistrib_stageIncrement μ₀ μ₁ hident) hZ0' (by linarith))

/-- Non-infinite `ℝ≥0∞` expectation companion to `lintegral_stageStoppingTime_lt_top`. -/
theorem lintegral_stageStoppingTime_ne_top {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hZ0 : P.real {ω | llr μ₁ μ₀ (X 0 ω) = 0} < 1)
    {γL γU : ℝ} (hLU : γL ≤ γU) :
    ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P ≠ ⊤ :=
  (lintegral_stageStoppingTime_lt_top hX hindep hident hZ0 hLU).ne

/-- Almost-sure termination of `stageStoppingTime` for i.i.d. non-degenerate observations. -/
theorem ae_ne_top_stageStoppingTime {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hZ0 : P.real {ω | llr μ₁ μ₀ (X 0 ω) = 0} < 1)
    {γL γU : ℝ} (hLU : γL ≤ γU) : ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ :=
  (isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_stageStoppingTime_ne_top hX hindep hident hZ0 hLU)

/-- Finite moments of all polynomial orders `p : ℕ` for `stageStoppingTime` under i.i.d.
non-degenerate observations. -/
theorem integrable_untopA_stageStoppingTime_pow {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hZ0 : P.real {ω | llr μ₁ μ₀ (X 0 ω) = 0} < 1)
    {γL γU : ℝ} (hLU : γL ≤ γU) (p : ℕ) :
    Integrable (fun ω ↦ (((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ)) ^ p) P := by
  have hZ0' : P.real {ω | stageIncrement μ₀ μ₁ X 0 ω = 0} < 1 := by
    simpa only [stageIncrement_apply] using hZ0
  have hab : γL - 1 < γU := by linarith
  have hint := integrable_untopA_logSprtStoppingTime_pow (measurable_stageIncrement μ₀ μ₁ hX)
    (iIndepFun_stageIncrement μ₀ μ₁ hindep) (identDistrib_stageIncrement μ₀ μ₁ hident) hZ0' hab p
  have hmeas : Measurable (fun ω ↦ (((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ)) ^ p) :=
    (measurable_from_nat.comp (measurable_stageStoppingTime μ₀ μ₁ hX γL γU).untopA).pow_const p
  refine hint.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ne_top_logSprtStoppingTime (measurable_stageIncrement μ₀ μ₁ hX)
    (iIndepFun_stageIncrement μ₀ μ₁ hindep) (identDistrib_stageIncrement μ₀ μ₁ hident) hZ0' hab]
    with ω hσ_fin
  rw [← stageStatistic_eq_partialSumProcess] at hσ_fin
  have hle := stageStoppingTime_le_logSprtStoppingTime μ₀ μ₁ X γL γU ω
  have hτ_fin : stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ := ne_top_of_le_ne_top hσ_fin hle
  lift stageStoppingTime μ₀ μ₁ X γL γU ω to ℕ using hτ_fin with a ha
  lift logSprtStoppingTime (stageStatistic μ₀ μ₁ X) (γL - 1) γU ω to ℕ using hσ_fin with b hb
  rw [← stageStatistic_eq_partialSumProcess, ← hb, Real.norm_of_nonneg (by positivity)]
  have hab_nat : a ≤ b := WithTop.coe_le_coe.mp hle
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hab_nat) p

/-- Bochner integrability of `(stageStoppingTime μ₀ μ₁ X γL γU ω).untopA` as a real variable. -/
theorem integrable_untopA_stageStoppingTime {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hZ0 : P.real {ω | llr μ₁ μ₀ (X 0 ω) = 0} < 1)
    {γL γU : ℝ} (hLU : γL ≤ γU) :
    Integrable (fun ω ↦ ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ)) P := by
  simpa using integrable_untopA_stageStoppingTime_pow hX hindep hident hZ0 hLU 1

/-- When distinct probability measures satisfy `μ₁ ≪ μ₀`, `llr μ₁ μ₀` cannot vanish `μ₁`-a.e. -/
theorem measureReal_llr_eq_zero_lt_one_target {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (h10 : μ₁ ≪ μ₀) (hne : μ₀ ≠ μ₁) :
    μ₁.real {x | llr μ₁ μ₀ x = 0} < 1 := by
  have hle : μ₁.real {x | llr μ₁ μ₀ x = 0} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hmeas : MeasurableSet {x | llr μ₁ μ₀ x = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage (measurable_llr μ₁ μ₀)
  have hprob : μ₁ {x | llr μ₁ μ₀ x = 0} = 1 := by
    rw [measureReal_def] at heq
    exact (ENNReal.toReal_eq_one_iff _).mp heq
  have hae : llr μ₁ μ₀ =ᵐ[μ₁] 0 := by
    rw [Filter.EventuallyEq, ae_iff]; exact (prob_compl_eq_zero_iff hmeas).mpr hprob
  have hint : Integrable (llr μ₁ μ₀) μ₁ := (integrable_zero _ _ _).congr hae.symm
  have hkl : klDiv μ₁ μ₀ = 0 := by
    rw [klDiv_of_ac_of_integrable h10 hint, integral_congr_ae hae]; simp
  exact (klDiv_eq_zero_iff.mp hkl).symm

/-- When distinct probability measures satisfy `μ₀ ≪ μ₁`, `llr μ₁ μ₀` cannot vanish `μ₀`-a.e. -/
theorem measureReal_llr_eq_zero_lt_one_nominal {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (h01 : μ₀ ≪ μ₁) (hne : μ₀ ≠ μ₁) :
    μ₀.real {x | llr μ₁ μ₀ x = 0} < 1 := by
  have hae_set : ({x : 𝒳 | llr μ₁ μ₀ x = 0} : Set 𝒳) =ᵐ[μ₀] {x : 𝒳 | llr μ₀ μ₁ x = 0} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [neg_llr h01] with x hx
    rw [Pi.neg_apply] at hx; rw [← hx, neg_eq_zero]
  rw [measureReal_def, measure_congr hae_set, ← measureReal_def]
  exact measureReal_llr_eq_zero_lt_one_target h01 hne.symm

end ExponentialTermination

/-! ### Likelihood-ratio change of measure and SPRT threshold bounds -/

section SPRTBounds

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

private lemma ae_comp_of_map_eq {P : Measure Ω} {μ : Measure 𝒳} {Y : Ω → 𝒳}
    (hY : Measurable Y) (hmap : P.map Y = μ) {p : 𝒳 → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ ω ∂P, p (Y ω) :=
  QuasiMeasurePreserving.ae ⟨hY.aemeasurable, hmap.absolutelyContinuous⟩ hp

private noncomputable def rnProductProcess (μ ν : Measure 𝒳) (X : ℕ → Ω → 𝒳)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.range n, (μ.rnDeriv ν (X j ω)).toReal

private lemma stronglyAdapted_rnProductProcess (μ ν : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) :
    StronglyAdapted (prefixFiltration X hX) (rnProductProcess μ ν X) := fun n ↦
  (Finset.measurable_prod (Finset.range n) fun _ hj ↦
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal.comp
      (measurable_prefixFiltration_of_lt X hX (Finset.mem_range.mp hj))).stronglyMeasurable

private lemma rnProductProcess_nonneg (μ ν : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    0 ≤ rnProductProcess μ ν X n ω :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma prefixFiltration_le_comap_fin {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    prefixFiltration X hX n ≤
      MeasurableSpace.comap (fun ω (i : Fin n) ↦ X i.1 ω) inferInstance := by
  rw [prefixFiltration_def]; refine iSup₂_le fun k hk ↦ ?_
  let i : Fin n := ⟨k, hk⟩
  have hcomp : X k = (fun y : Fin n → 𝒳 ↦ y i) ∘ (fun ω (j : Fin n) ↦ X j.1 ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

private lemma setIntegral_rnProductProcess_eq_measureReal
    {μ ν : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P_μ P_ν : Measure Ω}
    (hμν : μ ≪ ν) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep_ν : iIndepFun X P_ν) (hmap_ν : ∀ n, P_ν.map (X n) = ν)
    (hindep_μ : iIndepFun X P_μ) (hmap_μ : ∀ n, P_μ.map (X n) = μ)
    (n : ℕ) {F : Set Ω} (hF : MeasurableSet[prefixFiltration X hX n] F) :
    ∫ ω in F, rnProductProcess μ ν X n ω ∂P_ν = P_μ.real F := by
  let Φ : Ω → (Fin n → 𝒳) := fun ω i ↦ X i.1 ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hX i.1
  obtain ⟨S, hS, rfl⟩ := prefixFiltration_le_comap_fin hX n F hF
  have hmapΦ_ν : P_ν.map Φ = Measure.pi (fun _ : Fin n ↦ ν) :=
    ((hindep_ν.precomp (Fin.val_injective (n := n))).map_fun_eq_pi_map
      (fun i : Fin n ↦ (hX i.1).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i : Fin n ↦ hmap_ν i.1))
  have hmapΦ_μ : P_μ.map Φ = Measure.pi (fun _ : Fin n ↦ μ) :=
    ((hindep_μ.precomp (Fin.val_injective (n := n))).map_fun_eq_pi_map
      (fun i : Fin n ↦ (hX i.1).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i : Fin n ↦ hmap_μ i.1))
  let g : (Fin n → 𝒳) → ℝ := fun y ↦ ∏ i : Fin n, (μ.rnDeriv ν (y i)).toReal
  have hg_meas : Measurable g := Finset.measurable_prod Finset.univ fun i _ ↦
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal.comp (measurable_pi_apply i)
  have hprod_eq (ω : Ω) : rnProductProcess μ ν X n ω = g (Φ ω) :=
    (Fin.prod_univ_eq_prod_range (fun j ↦ (μ.rnDeriv ν (X j ω)).toReal) n).symm
  have hae_fin : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ ν),
      ENNReal.ofReal (g y) = ∏ i : Fin n, μ.rnDeriv ν (y i) := by
    have hall : ∀ i : Fin n, ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ ν), μ.rnDeriv ν (y i) < ⊤ :=
      fun i ↦ QuasiMeasurePreserving.ae
        (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving
        (Measure.rnDeriv_lt_top μ ν)
    filter_upwards [ae_all_iff.mpr hall] with y hy
    simp only [g]; rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (hy i).ne
  have hlint : ∫⁻ ω in Φ ⁻¹' S, ENNReal.ofReal (rnProductProcess μ ν X n ω) ∂P_ν =
      P_μ (Φ ⁻¹' S) := by
    simp_rw [hprod_eq]
    rw [← setLIntegral_map hS hg_meas.ennreal_ofReal hΦ_meas, hmapΦ_ν,
      setLIntegral_congr_fun_ae hS (hae_fin.mono fun _ h _ ↦ h), ← withDensity_apply _ hS]
    have hwd : (fun _ : Fin n ↦ ν.withDensity (μ.rnDeriv ν)) = (fun _ : Fin n ↦ μ) :=
      funext fun _ ↦ Measure.withDensity_rnDeriv_eq μ ν hμν
    let (i : Fin n) : SigmaFinite (ν.withDensity (μ.rnDeriv ν)) := by
      rw [Measure.withDensity_rnDeriv_eq μ ν hμν]; infer_instance
    rw [← TauCeti.pi_withDensity (fun _ : Fin n ↦ ν) (fun _ ↦ Measure.measurable_rnDeriv μ ν),
      hwd, ← hmapΦ_μ, Measure.map_apply hΦ_meas hS]
  have hnn : 0 ≤ᵐ[P_ν.restrict (Φ ⁻¹' S)] rnProductProcess μ ν X n :=
    Filter.Eventually.of_forall (rnProductProcess_nonneg μ ν X n)
  have hmeas_rn : AEStronglyMeasurable (rnProductProcess μ ν X n) (P_ν.restrict (Φ ⁻¹' S)) :=
    (((stronglyAdapted_rnProductProcess μ ν hX n).measurable).mono
      ((prefixFiltration X hX).le n) le_rfl).stronglyMeasurable.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas_rn, hlint, measureReal_def]

/-- Under mutual absolute continuity `μ₁ ≪ μ₀` and `μ₀ ≪ μ₁`, `exp (Λ_n)` integrates over every
`prefixFiltration X hX n`-measurable event `F` under `P₀` to `P₁.real F`. -/
theorem setIntegral_exp_stageStatistic_eq_measureReal
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω}
    (h10 : μ₁ ≪ μ₀) (h01 : μ₀ ≪ μ₁) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁)
    (n : ℕ) {F : Set Ω} (hF : MeasurableSet[prefixFiltration X hX n] F) :
    ∫ ω in F, Real.exp (stageStatistic μ₀ μ₁ X n ω) ∂P₀ = P₁.real F := by
  have hae_step (j : ℕ) : ∀ᵐ ω ∂P₀,
      Real.exp (llr μ₁ μ₀ (X j ω)) = (μ₁.rnDeriv μ₀ (X j ω)).toReal :=
    ae_comp_of_map_eq (hX j) (hmap₀ j) (exp_llr_of_ac' μ₁ μ₀ h01)
  have hae_prod :
      (fun ω ↦ Real.exp (stageStatistic μ₀ μ₁ X n ω)) =ᵐ[P₀] rnProductProcess μ₁ μ₀ X n := by
    filter_upwards [ae_all_iff.mpr hae_step] with ω hω
    rw [stageStatistic_eq_sum_range, Real.exp_sum]; exact Finset.prod_congr rfl fun j _ ↦ hω j
  rw [setIntegral_congr_ae ((prefixFiltration X hX).le n F hF) (hae_prod.mono fun _ h _ ↦ h)]
  exact setIntegral_rnProductProcess_eq_measureReal h10 hX hindep₀ hmap₀ hindep₁ hmap₁ n hF

private lemma rnProductProcess_le_exp_stageStatistic_ae
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {P₀ : Measure Ω} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hmap₀ : ∀ n, P₀.map (X n) = μ₀) (n : ℕ) :
    rnProductProcess μ₁ μ₀ X n ≤ᵐ[P₀] fun ω ↦ Real.exp (stageStatistic μ₀ μ₁ X n ω) := by
  have hstep (j : ℕ) : ∀ᵐ ω ∂P₀,
      (μ₁.rnDeriv μ₀ (X j ω)).toReal ≤ Real.exp (llr μ₁ μ₀ (X j ω)) := by
    have hexp : ∀ᵐ x ∂μ₀, Real.exp (llr μ₁ μ₀ x) =
        if μ₁.rnDeriv μ₀ x = 0 then 1 else (μ₁.rnDeriv μ₀ x).toReal := exp_llr μ₁ μ₀
    filter_upwards [ae_comp_of_map_eq (hX j) (hmap₀ j) hexp] with ω hω
    rw [hω]; split_ifs with hz <;> simp [hz]
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  rw [stageStatistic_eq_sum_range, Real.exp_sum]
  change ∏ j ∈ Finset.range n, (μ₁.rnDeriv μ₀ (X j ω)).toReal ≤ _
  gcongr with j
  exact hω j

private lemma rnProductProcess_le_exp_neg_stageStatistic_ae
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₁ : Measure Ω} (h01 : μ₀ ≪ μ₁) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hmap₁ : ∀ n, P₁.map (X n) = μ₁) (n : ℕ) :
    rnProductProcess μ₀ μ₁ X n ≤ᵐ[P₁] fun ω ↦ Real.exp (-stageStatistic μ₀ μ₁ X n ω) := by
  have hμ₁_step : ∀ᵐ x ∂μ₁, (μ₀.rnDeriv μ₁ x).toReal ≤ Real.exp (-llr μ₁ μ₀ x) := by
    let B : Set 𝒳 := {x | ¬ (μ₀.rnDeriv μ₁ x).toReal ≤ Real.exp (-llr μ₁ μ₀ x)}
    have hB_meas : MeasurableSet B := by
      have heq : B = {x | Real.exp (-llr μ₁ μ₀ x) < (μ₀.rnDeriv μ₁ x).toReal} := by
        ext x; simp [B, not_le]
      rw [heq]
      exact measurableSet_lt (measurable_llr μ₁ μ₀).neg.exp
        (Measure.measurable_rnDeriv μ₀ μ₁).ennreal_toReal
    have hB_μ₀ : μ₀ B = 0 := by
      have hae₀ : ∀ᵐ x ∂μ₀, Real.exp (-llr μ₁ μ₀ x) = (μ₀.rnDeriv μ₁ x).toReal :=
        exp_neg_llr' (μ := μ₁) (ν := μ₀) h01
      refine measure_mono_null (fun x (hx : x ∈ B) ↦ ?_) (ae_iff.mp hae₀)
      intro heq; exact hx heq.ge
    have hB_μ₁ : μ₁ B = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq μ₀ μ₁ h01, withDensity_apply _ hB_meas,
        lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ₀ μ₁)] at hB_μ₀
      have hsub : B ⊆ {x | ¬ μ₀.rnDeriv μ₁ x = 0} := fun x hx hz ↦
        hx (by simp [hz, Real.exp_nonneg])
      simpa [Measure.restrict_apply_self] using measure_mono_null hsub (ae_iff.mp hB_μ₀)
    exact ae_iff.mpr hB_μ₁
  have hstep (j : ℕ) : ∀ᵐ ω ∂P₁,
      (μ₀.rnDeriv μ₁ (X j ω)).toReal ≤ Real.exp (-llr μ₁ μ₀ (X j ω)) :=
    ae_comp_of_map_eq (hX j) (hmap₁ j) hμ₁_step
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  rw [stageStatistic_eq_sum_range, ← Finset.sum_neg_distrib, Real.exp_sum]
  change ∏ j ∈ Finset.range n, (μ₀.rnDeriv μ₁ (X j ω)).toReal ≤ _
  gcongr with j
  exact hω j

/-- Universal SPRT lower-threshold bound without almost-sure termination: under `μ₁ ≪ μ₀`,
`stageFNR ≤ exp γL * P₀(stageNominalEvent)`. -/
theorem stageFNR_le_exp_mul_nominal_prob
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h10 : μ₁ ≪ μ₀) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁) (γL γU : ℝ) :
    stageFNR P₁ μ₀ μ₁ X γL γU ≤ Real.exp γL * P₀.real (stageNominalEvent μ₀ μ₁ X γL γU) := by
  let τ := stageStoppingTime μ₀ μ₁ X γL γU
  let E := stageNominalEvent μ₀ μ₁ X γL γU
  have hτ := isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU
  have hE_stop := measurableSet_stageNominalEvent_stopped μ₀ μ₁ hX γL γU
  have hE_meas := measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU
  have hsub : E ⊆ {ω | τ ω ≠ ⊤} := fun _ hω ↦ (mem_stageNominalEvent_iff.mp hω).1
  have hset := setIntegral_stoppedValue_eq_measureReal
    (stronglyAdapted_rnProductProcess μ₁ μ₀ hX)
    (fun n ↦ Filter.Eventually.of_forall (rnProductProcess_nonneg μ₁ μ₀ X n))
    (fun n F hF ↦ setIntegral_rnProductProcess_eq_measureReal h10 hX hindep₀ hmap₀ hindep₁ hmap₁
      n hF) hτ hE_stop
  rw [Set.inter_eq_left.mpr hsub] at hset
  have hae_le : ∀ᵐ ω ∂P₀, ω ∈ E →
      stoppedValue (rnProductProcess μ₁ μ₀ X) τ ω ≤ Real.exp γL := by
    filter_upwards [ae_all_iff.mpr
      (rnProductProcess_le_exp_stageStatistic_ae (μ₁ := μ₁) hX hmap₀)] with ω hω hmem
    obtain ⟨hfin, hlt⟩ := mem_stageNominalEvent_iff.mp hmem
    lift τ ω to ℕ using hfin with m hm
    rw [stoppedValue_of_eq hm.symm]
    rw [stoppedValue_of_eq hm.symm] at hlt
    exact (hω m).trans (Real.exp_le_exp.mpr hlt.le)
  rw [stageFNR_def, ← hset.2]
  calc ∫ ω in E, stoppedValue (rnProductProcess μ₁ μ₀ X) τ ω ∂P₀
      ≤ ∫ _ in E, Real.exp γL ∂P₀ :=
        setIntegral_mono_ae_restrict hset.1 (integrableOn_const (measure_ne_top P₀ E))
          ((ae_restrict_iff' hE_meas).mpr hae_le)
    _ = Real.exp γL * P₀.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Universal SPRT lower-threshold bound relating `stageFNR` and `1 - stageFPR`: when `μ₁ ≪ μ₀`
and `γL ≤ γU`, `stageFNR ≤ exp γL * (1 - stageFPR)`. -/
theorem stageFNR_le_exp_mul_one_sub_stageFPR
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h10 : μ₁ ≪ μ₀) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁) {γL γU : ℝ} (hLU : γL ≤ γU) :
    stageFNR P₁ μ₀ μ₁ X γL γU ≤ Real.exp γL * (1 - stageFPR P₀ μ₀ μ₁ X γL γU) := by
  have hnom : P₀.real (stageNominalEvent μ₀ μ₁ X γL γU) ≤ 1 - stageFPR P₀ μ₀ μ₁ X γL γU := by
    rw [stageFPR_def]; linarith [measureReal_stageTargetEvent_add_nominal_le_one P₀ μ₀ μ₁ hX hLU]
  exact (stageFNR_le_exp_mul_nominal_prob h10 hX hindep₀ hmap₀ hindep₁ hmap₁ γL γU).trans
    (mul_le_mul_of_nonneg_left hnom (Real.exp_nonneg γL))

/-- Logarithmic lower-threshold inequality `log (β / (1 - α)) ≤ γL` when `0 < β`. -/
theorem log_stageFNR_div_one_sub_stageFPR_le
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h10 : μ₁ ≪ μ₀) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁)
    {γL γU : ℝ} (hLU : γL ≤ γU) (hβ : 0 < stageFNR P₁ μ₀ μ₁ X γL γU) :
    Real.log (stageFNR P₁ μ₀ μ₁ X γL γU / (1 - stageFPR P₀ μ₀ μ₁ X γL γU)) ≤ γL := by
  have hle := stageFNR_le_exp_mul_one_sub_stageFPR h10 hX hindep₀ hmap₀ hindep₁ hmap₁ hLU
  have hden : 0 < 1 - stageFPR P₀ μ₀ μ₁ X γL γU :=
    pos_of_mul_pos_right (hβ.trans_le hle) (Real.exp_nonneg γL)
  rw [Real.log_le_iff_le_exp (div_pos hβ hden)]; exact (div_le_iff₀ hden).mpr hle

/-- Universal SPRT upper-threshold bound without almost-sure termination: under `μ₀ ≪ μ₁`,
`exp γU * stageFPR ≤ P₁(stageTargetEvent)`. -/
theorem exp_mul_stageFPR_le_target_prob
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h01 : μ₀ ≪ μ₁) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁) (γL γU : ℝ) :
    Real.exp γU * stageFPR P₀ μ₀ μ₁ X γL γU ≤ P₁.real (stageTargetEvent μ₀ μ₁ X γL γU) := by
  let τ := stageStoppingTime μ₀ μ₁ X γL γU
  let E := stageTargetEvent μ₀ μ₁ X γL γU
  have hτ := isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU
  have hE_stop := measurableSet_stageTargetEvent_stopped μ₀ μ₁ hX γL γU
  have hE_meas := measurableSet_stageTargetEvent μ₀ μ₁ hX γL γU
  have hsub : E ⊆ {ω | τ ω ≠ ⊤} := fun _ hω ↦ (mem_stageTargetEvent_iff.mp hω).1
  have hset := setIntegral_stoppedValue_eq_measureReal
    (stronglyAdapted_rnProductProcess μ₀ μ₁ hX)
    (fun n ↦ Filter.Eventually.of_forall (rnProductProcess_nonneg μ₀ μ₁ X n))
    (fun n F hF ↦ setIntegral_rnProductProcess_eq_measureReal h01 hX hindep₁ hmap₁ hindep₀ hmap₀
      n hF) hτ hE_stop
  rw [Set.inter_eq_left.mpr hsub] at hset
  have hae_le : ∀ᵐ ω ∂P₁, ω ∈ E →
      stoppedValue (rnProductProcess μ₀ μ₁ X) τ ω ≤ Real.exp (-γU) := by
    filter_upwards [ae_all_iff.mpr (rnProductProcess_le_exp_neg_stageStatistic_ae h01 hX hmap₁)]
      with ω hω hmem
    obtain ⟨hfin, hge⟩ := mem_stageTargetEvent_iff.mp hmem
    lift τ ω to ℕ using hfin with m hm
    rw [stoppedValue_of_eq hm.symm]
    rw [stoppedValue_of_eq hm.symm] at hge
    exact (hω m).trans (Real.exp_le_exp.mpr (neg_le_neg hge))
  have hle_neg : stageFPR P₀ μ₀ μ₁ X γL γU ≤ Real.exp (-γU) * P₁.real E := by
    rw [stageFPR_def, ← hset.2]
    calc ∫ ω in E, stoppedValue (rnProductProcess μ₀ μ₁ X) τ ω ∂P₁
        ≤ ∫ _ in E, Real.exp (-γU) ∂P₁ :=
          setIntegral_mono_ae_restrict hset.1 (integrableOn_const (measure_ne_top P₁ E))
            ((ae_restrict_iff' hE_meas).mpr hae_le)
      _ = Real.exp (-γU) * P₁.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc Real.exp γU * stageFPR P₀ μ₀ μ₁ X γL γU
      ≤ Real.exp γU * (Real.exp (-γU) * P₁.real E) :=
        mul_le_mul_of_nonneg_left hle_neg (Real.exp_nonneg γU)
    _ = P₁.real E := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Universal SPRT upper-threshold bound relating `stageFPR` and `1 - stageFNR`: when `μ₀ ≪ μ₁`
and `γL ≤ γU`, `exp γU * stageFPR ≤ 1 - stageFNR`. -/
theorem exp_mul_stageFPR_le_one_sub_stageFNR
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h01 : μ₀ ≪ μ₁) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁) {γL γU : ℝ} (hLU : γL ≤ γU) :
    Real.exp γU * stageFPR P₀ μ₀ μ₁ X γL γU ≤ 1 - stageFNR P₁ μ₀ μ₁ X γL γU := by
  have htar : P₁.real (stageTargetEvent μ₀ μ₁ X γL γU) ≤ 1 - stageFNR P₁ μ₀ μ₁ X γL γU := by
    rw [stageFNR_def]; linarith [measureReal_stageTargetEvent_add_nominal_le_one P₁ μ₀ μ₁ hX hLU]
  exact (exp_mul_stageFPR_le_target_prob h01 hX hindep₀ hmap₀ hindep₁ hmap₁ γL γU).trans htar

/-- Logarithmic upper-threshold inequality `γU ≤ log ((1 - β) / α)` when `0 < α`. -/
theorem le_log_one_sub_stageFNR_div_stageFPR
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h01 : μ₀ ≪ μ₁) {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁)
    {γL γU : ℝ} (hLU : γL ≤ γU) (hα : 0 < stageFPR P₀ μ₀ μ₁ X γL γU) :
    γU ≤ Real.log ((1 - stageFNR P₁ μ₀ μ₁ X γL γU) / stageFPR P₀ μ₀ μ₁ X γL γU) := by
  have hle := exp_mul_stageFPR_le_one_sub_stageFNR h01 hX hindep₀ hmap₀ hindep₁ hmap₁ hLU
  have hdiv : Real.exp γU ≤ (1 - stageFNR P₁ μ₀ μ₁ X γL γU) / stageFPR P₀ μ₀ μ₁ X γL γU :=
    (le_div_iff₀ hα).mpr hle
  exact (Real.le_log_iff_exp_le ((Real.exp_pos γU).trans_le hdiv)).mpr hdiv

/-- Set-integral lower bound on `stageTargetEvent`. -/
theorem mul_measureReal_le_setIntegral_stageTargetEvent
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ}
    (hint : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageTargetEvent μ₀ μ₁ X γL γU) P) :
    γU * P.real (stageTargetEvent μ₀ μ₁ X γL γU) ≤
      ∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P := by
  have hconst : γU * P.real (stageTargetEvent μ₀ μ₁ X γL γU) =
      ∫ _ in stageTargetEvent μ₀ μ₁ X γL γU, γU ∂P := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hconst]
  exact setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) hint
    (measurableSet_stageTargetEvent μ₀ μ₁ hX γL γU) fun _ hω ↦ (mem_stageTargetEvent_iff.mp hω).2

/-- Conditional expectation lower bound on `stageTargetEvent`. -/
theorem le_condExp_stageTargetEvent
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ}
    (hint : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageTargetEvent μ₀ μ₁ X γL γU) P) (hpos : 0 < P.real (stageTargetEvent μ₀ μ₁ X γL γU)) :
    γU ≤ (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
      stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P) /
        P.real (stageTargetEvent μ₀ μ₁ X γL γU) :=
  (le_div_iff₀ hpos).mpr (mul_measureReal_le_setIntegral_stageTargetEvent hX hint)

/-- Set-integral upper bound on `stageNominalEvent`. -/
theorem setIntegral_stageNominalEvent_le_mul_measureReal
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ}
    (hint : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageNominalEvent μ₀ μ₁ X γL γU) P) :
    ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
      stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P ≤
        γL * P.real (stageNominalEvent μ₀ μ₁ X γL γU) := by
  have hconst : γL * P.real (stageNominalEvent μ₀ μ₁ X γL γU) =
      ∫ _ in stageNominalEvent μ₀ μ₁ X γL γU, γL ∂P := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hconst]
  exact setIntegral_mono_on hint (integrableOn_const (measure_ne_top P _))
    (measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU)
    fun _ hω ↦ (mem_stageNominalEvent_iff.mp hω).2.le

/-- Conditional expectation upper bound on `stageNominalEvent`. -/
theorem condExp_stageNominalEvent_le
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ}
    (hint : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageNominalEvent μ₀ μ₁ X γL γU) P) (hpos : 0 < P.real (stageNominalEvent μ₀ μ₁ X γL γU)) :
    (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
      stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P) /
        P.real (stageNominalEvent μ₀ μ₁ X γL γU) ≤ γL :=
  (div_le_iff₀ hpos).mpr (setIntegral_stageNominalEvent_le_mul_measureReal hX hint)

/-- Prior-weighted conditional expectation lower bound on `stageTargetEvent`. -/
theorem le_priorCondExp_stageTargetEvent
    {P₀ P₁ : Measure Ω} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    {π γL γU : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hint₀ : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageTargetEvent μ₀ μ₁ X γL γU) P₀)
    (hint₁ : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageTargetEvent μ₀ μ₁ X γL γU) P₁)
    (hpos : 0 < priorExpectation π (P₀.real (stageTargetEvent μ₀ μ₁ X γL γU))
      (P₁.real (stageTargetEvent μ₀ μ₁ X γL γU))) :
    γU ≤ priorExpectation π
      (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₀)
      (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₁) /
      priorExpectation π (P₀.real (stageTargetEvent μ₀ μ₁ X γL γU))
        (P₁.real (stageTargetEvent μ₀ μ₁ X γL γU)) := by
  refine (le_div_iff₀ hpos).mpr ?_
  have h0 := mul_measureReal_le_setIntegral_stageTargetEvent hX hint₀
  have h1 := mul_measureReal_le_setIntegral_stageTargetEvent hX hint₁
  rw [priorExpectation_def, priorExpectation_def]; nlinarith

/-- Prior-weighted conditional expectation upper bound on `stageNominalEvent`. -/
theorem priorCondExp_stageNominalEvent_le
    {P₀ P₁ : Measure Ω} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    {π γL γU : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hint₀ : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageNominalEvent μ₀ μ₁ X γL γU) P₀)
    (hint₁ : IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      (stageNominalEvent μ₀ μ₁ X γL γU) P₁)
    (hpos : 0 < priorExpectation π (P₀.real (stageNominalEvent μ₀ μ₁ X γL γU))
      (P₁.real (stageNominalEvent μ₀ μ₁ X γL γU))) :
    priorExpectation π
      (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₀)
      (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₁) /
      priorExpectation π (P₀.real (stageNominalEvent μ₀ μ₁ X γL γU))
        (P₁.real (stageNominalEvent μ₀ μ₁ X γL γU)) ≤ γL := by
  refine (div_le_iff₀ hpos).mpr ?_
  have h0 := setIntegral_stageNominalEvent_le_mul_measureReal hX hint₀
  have h1 := setIntegral_stageNominalEvent_le_mul_measureReal hX hint₁
  rw [priorExpectation_def, priorExpectation_def]; nlinarith

end SPRTBounds

/-! ### Single-stage Wald identities and Brownian-motion stopping-time approximation -/

section StageWald

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

private lemma integral_untopA_eq_toReal_lintegral {P : Measure Ω}
    {τ : Ω → WithTop ℕ} (hτ_meas : Measurable τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, ((τ ω).untopA : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hmeas_enn : Measurable (fun ω ↦ ENat.toENNReal (τ ω)) :=
    (measurable_of_countable _).comp hτ_meas
  have hae_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    filter_upwards [ae_lt_top hmeas_enn hτ_int] with ω hω htop
    exact hω.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)
  have hae_eq :
      (fun ω ↦ ENNReal.ofReal ((τ ω).untopA : ℝ)) =ᵐ[P] fun ω ↦ ENat.toENNReal (τ ω) := by
    filter_upwards [hae_fin] with ω hfin
    lift τ ω to ℕ using hfin with n
    change ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞)
    exact ENNReal.ofReal_natCast n
  have hmeas_real : Measurable (fun ω ↦ ((τ ω).untopA : ℝ)) :=
    measurable_from_nat.comp hτ_meas.untopA
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hmeas_real.aestronglyMeasurable, lintegral_congr_ae hae_eq]

private lemma isStoppingTime_stageStoppingTime_increment (μ₀ μ₁ : Measure 𝒳) {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (γL γU : ℝ) :
    IsStoppingTime
      (prefixFiltration (stageIncrement μ₀ μ₁ X) (measurable_stageIncrement μ₀ μ₁ hX))
      (stageStoppingTime μ₀ μ₁ X γL γU) := by
  rw [stageStoppingTime_eq_hittingAfter, stageStatistic_eq_partialSumProcess]
  exact (stronglyAdapted_partialSumProcess fun k ↦
    (measurable_prefixFiltration_succ (stageIncrement μ₀ μ₁ X)
      (measurable_stageIncrement μ₀ μ₁ hX) k).stronglyMeasurable
      ).adapted.isStoppingTime_hittingAfter measurableSet_Ico.compl

private lemma identDistrib_of_map_eq {P : Measure Ω} {μ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, P.map (X n) = μ) (k : ℕ) :
    IdentDistrib (X k) (X 0) P P :=
  { aemeasurable_fst := (hX k).aemeasurable
    aemeasurable_snd := (hX 0).aemeasurable
    map_eq := (hmap k).trans (hmap 0).symm }

/-- Under probability measures with `klDiv μ₁ μ₀ ≠ ⊤`,
`∫ x, llr μ₁ μ₀ x ∂μ₁ = (klDiv μ₁ μ₀).toReal`. -/
theorem integral_llr_target {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤) :
    ∫ x, llr μ₁ μ₀ x ∂μ₁ = (klDiv μ₁ μ₀).toReal := by
  obtain ⟨h10, hint⟩ := klDiv_ne_top_iff.mp hkl₁
  have h := toReal_klDiv h10 hint
  simp only [probReal_univ, add_sub_cancel_right] at h; exact h.symm

/-- Under probability measures with `klDiv μ₀ μ₁ ≠ ⊤`,
`∫ x, llr μ₁ μ₀ x ∂μ₀ = -(klDiv μ₀ μ₁).toReal`. -/
theorem integral_llr_nominal {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤) :
    ∫ x, llr μ₁ μ₀ x ∂μ₀ = -(klDiv μ₀ μ₁).toReal := by
  have h01 : μ₀ ≪ μ₁ := (klDiv_ne_top_iff.mp hkl₀).1
  rw [integral_congr_ae (neg_llr h01).symm]
  change ∫ x, -llr μ₀ μ₁ x ∂μ₀ = -(klDiv μ₀ μ₁).toReal
  rw [integral_neg, integral_llr_target hkl₀]

/-- Bochner integrability of the stopped cumulative statistic under the target law `P₁`. -/
theorem integrable_stoppedValue_stageStatistic_target
    {μ₀ μ₁ : Measure 𝒳}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁] (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁) {γL γU : ℝ}
    (hτ_int : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₁ ≠ ⊤) :
    Integrable (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU)) P₁ := by
  have hint_llr : Integrable (llr μ₁ μ₀) (P₁.map (X 0)) := hmap₁ 0 ▸ (klDiv_ne_top_iff.mp hkl₁).2
  have hZ0_int : Integrable (stageIncrement μ₀ μ₁ X 0) P₁ := by
    rw [stageIncrement_apply_eq]; exact hint_llr.comp_measurable (hX 0)
  rw [stageStatistic_eq_partialSumProcess]
  exact integrable_stoppedValue_partialSumProcess_of_iIndepFun
    (measurable_stageIncrement μ₀ μ₁ hX) (iIndepFun_stageIncrement μ₀ μ₁ hindep₁)
    (identDistrib_stageIncrement μ₀ μ₁ (identDistrib_of_map_eq hX hmap₁)) hZ0_int
    (isStoppingTime_stageStoppingTime_increment μ₀ μ₁ hX γL γU) hτ_int

/-- Single-stage Wald identity under the target law `P₁`:
`E₁[Λ_{t̂}] = (klDiv μ₁ μ₀).toReal * E₁[t̂]`. -/
theorem integral_stoppedValue_stageStatistic_target
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁] (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁) {γL γU : ℝ}
    (hτ_int : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₁ ≠ ⊤) :
    ∫ ω, stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₁ =
      (klDiv μ₁ μ₀).toReal * ∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₁ := by
  have hint_llr : Integrable (llr μ₁ μ₀) (P₁.map (X 0)) := hmap₁ 0 ▸ (klDiv_ne_top_iff.mp hkl₁).2
  have hZ0_int : Integrable (stageIncrement μ₀ μ₁ X 0) P₁ := by
    rw [stageIncrement_apply_eq]; exact hint_llr.comp_measurable (hX 0)
  have hmean : ∫ ω, stageIncrement μ₀ μ₁ X 0 ω ∂P₁ = (klDiv μ₁ μ₀).toReal := by
    simp_rw [stageIncrement_apply]
    rw [← integral_map (hX 0).aemeasurable (stronglyMeasurable_llr μ₁ μ₀).aestronglyMeasurable,
      hmap₁ 0, integral_llr_target hkl₁]
  rw [stageStatistic_eq_partialSumProcess,
    integral_stoppedValue_partialSumProcess_of_iIndepFun
      (measurable_stageIncrement μ₀ μ₁ hX) (iIndepFun_stageIncrement μ₀ μ₁ hindep₁)
      (identDistrib_stageIncrement μ₀ μ₁ (identDistrib_of_map_eq hX hmap₁)) hZ0_int
      (isStoppingTime_stageStoppingTime_increment μ₀ μ₁ hX γL γU) hτ_int,
    hmean, integral_untopA_eq_toReal_lintegral (measurable_stageStoppingTime μ₀ μ₁ hX γL γU) hτ_int]

/-- Bochner integrability of the stopped cumulative statistic under the nominal law `P₀`. -/
theorem integrable_stoppedValue_stageStatistic_nominal
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀) {γL γU : ℝ}
    (hτ_int : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₀ ≠ ⊤) :
    Integrable (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU)) P₀ := by
  obtain ⟨h01, hint₀⟩ := klDiv_ne_top_iff.mp hkl₀
  have hint_μ₀ : Integrable (llr μ₁ μ₀) μ₀ := hint₀.neg.congr (neg_llr h01)
  have hint_llr : Integrable (llr μ₁ μ₀) (P₀.map (X 0)) := hmap₀ 0 ▸ hint_μ₀
  have hZ0_int : Integrable (stageIncrement μ₀ μ₁ X 0) P₀ := by
    rw [stageIncrement_apply_eq]; exact hint_llr.comp_measurable (hX 0)
  rw [stageStatistic_eq_partialSumProcess]
  exact integrable_stoppedValue_partialSumProcess_of_iIndepFun
    (measurable_stageIncrement μ₀ μ₁ hX) (iIndepFun_stageIncrement μ₀ μ₁ hindep₀)
    (identDistrib_stageIncrement μ₀ μ₁ (identDistrib_of_map_eq hX hmap₀)) hZ0_int
    (isStoppingTime_stageStoppingTime_increment μ₀ μ₁ hX γL γU) hτ_int

/-- Single-stage Wald identity under the nominal law `P₀`:
`E₀[Λ_{t̂}] = -(klDiv μ₀ μ₁).toReal * E₀[t̂]`. -/
theorem integral_stoppedValue_stageStatistic_nominal
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀) {γL γU : ℝ}
    (hτ_int : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₀ ≠ ⊤) :
    ∫ ω, stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₀ =
      -(klDiv μ₀ μ₁).toReal * ∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₀ := by
  obtain ⟨h01, hint₀⟩ := klDiv_ne_top_iff.mp hkl₀
  have hint_μ₀ : Integrable (llr μ₁ μ₀) μ₀ := hint₀.neg.congr (neg_llr h01)
  have hint_llr : Integrable (llr μ₁ μ₀) (P₀.map (X 0)) := hmap₀ 0 ▸ hint_μ₀
  have hZ0_int : Integrable (stageIncrement μ₀ μ₁ X 0) P₀ := by
    rw [stageIncrement_apply_eq]; exact hint_llr.comp_measurable (hX 0)
  have hmean : ∫ ω, stageIncrement μ₀ μ₁ X 0 ω ∂P₀ = -(klDiv μ₀ μ₁).toReal := by
    simp_rw [stageIncrement_apply]
    rw [← integral_map (hX 0).aemeasurable (stronglyMeasurable_llr μ₁ μ₀).aestronglyMeasurable,
      hmap₀ 0, integral_llr_nominal hkl₀]
  rw [stageStatistic_eq_partialSumProcess,
    integral_stoppedValue_partialSumProcess_of_iIndepFun
      (measurable_stageIncrement μ₀ μ₁ hX) (iIndepFun_stageIncrement μ₀ μ₁ hindep₀)
      (identDistrib_stageIncrement μ₀ μ₁ (identDistrib_of_map_eq hX hmap₀)) hZ0_int
      (isStoppingTime_stageStoppingTime_increment μ₀ μ₁ hX γL γU) hτ_int,
    hmean, integral_untopA_eq_toReal_lintegral (measurable_stageStoppingTime μ₀ μ₁ hX γL γU) hτ_int]

private lemma toReal_klDiv_pos {μ ν : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne : μ ≠ ν) (hfin : klDiv μ ν ≠ ⊤) : 0 < (klDiv μ ν).toReal :=
  ENNReal.toReal_pos (klDiv_eq_zero_iff.not.mpr hne) hfin

/-- Exact prior-weighted expected stage stopping time expressed in terms of nominal and target
stopped log-likelihood expectations and KL divergences. -/
theorem priorExpectation_stageStoppingTime_eq
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤) (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁) (π : ℝ) {γL γU : ℝ}
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₀ ≠ ⊤)
    (hτ₁ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₁ ≠ ⊤) :
    priorExpectation π (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₀)
      (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₁) =
      (1 - π) * ((∫ ω, stoppedValue (stageStatistic μ₀ μ₁ X)
          (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₀) / (-(klDiv μ₀ μ₁).toReal)) +
        π * ((∫ ω, stoppedValue (stageStatistic μ₀ μ₁ X)
          (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P₁) / (klDiv μ₁ μ₀).toReal) := by
  have hD₀ : (klDiv μ₀ μ₁).toReal ≠ 0 := (toReal_klDiv_pos hne hkl₀).ne'
  have hD₁ : (klDiv μ₁ μ₀).toReal ≠ 0 := (toReal_klDiv_pos hne.symm hkl₁).ne'
  rw [integral_stoppedValue_stageStatistic_nominal hkl₀ hX hindep₀ hmap₀ hτ₀,
    integral_stoppedValue_stageStatistic_target hkl₁ hX hindep₁ hmap₁ hτ₁, priorExpectation_def]
  field_simp; ring

/-- Partition of `∫ stoppedValue ∂P` into target-event and nominal-event set integrals under
`P`-almost-sure termination. -/
theorem integral_stoppedValue_eq_add_setIntegral
    {P : Measure Ω} {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hLU : γL ≤ γU)
    (hfin : ∀ᵐ ω ∂P, stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤)
    (hint : Integrable (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
      P) :
    ∫ ω, stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P =
      (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P) +
      (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P) := by
  rw [← setIntegral_union (disjoint_stageTargetEvent_stageNominalEvent hLU)
      (measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU) hint.integrableOn hint.integrableOn,
    stageTargetEvent_union_stageNominalEvent]
  have hae_univ : ({ω | stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤} : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [hfin] with ω hω; simp [hω]
  rw [setIntegral_congr_set hae_univ, setIntegral_univ]

/-- Exact overshoot remainder identity relating `priorExpectation` of `stageStoppingTime` to the
Brownian-motion approximation `bmStageStoppingTimeApprox` (`eqn:alphagamma`, `main.tex` lines
280–286). -/
theorem priorExpectation_stageStoppingTime_sub_bmApprox_eq
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤) (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁)
    (π : ℝ) {γL γU : ℝ} (hLU : γL ≤ γU)
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₀ ≠ ⊤)
    (hτ₁ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₁ ≠ ⊤) :
    priorExpectation π (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₀)
        (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₁) -
      bmStageStoppingTimeApprox π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal
        (stageFPR P₀ μ₀ μ₁ X γL γU) (stageFNR P₁ μ₀ μ₁ X γL γU) γL γU =
      (1 - π) * (((∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (γL - stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P₀) -
          (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
            (stoppedValue (stageStatistic μ₀ μ₁ X)
              (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P₀)) /
          (klDiv μ₀ μ₁).toReal) +
        π * (((∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          (stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P₁) -
          (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
            (γL - stoppedValue (stageStatistic μ₀ μ₁ X)
              (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P₁)) /
          (klDiv μ₁ μ₀).toReal) := by
  have hfin₀ :=
    (isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).ae_ne_top_of_lintegral_toENNReal_ne_top hτ₀
  have hfin₁ :=
    (isStoppingTime_stageStoppingTime μ₀ μ₁ hX γL γU).ae_ne_top_of_lintegral_toENNReal_ne_top hτ₁
  have hint₀ := integrable_stoppedValue_stageStatistic_nominal hkl₀ hX hindep₀ hmap₀ hτ₀
  have hint₁ := integrable_stoppedValue_stageStatistic_target hkl₁ hX hindep₁ hmap₁ hτ₁
  have hD₀ : (klDiv μ₀ μ₁).toReal ≠ 0 := (toReal_klDiv_pos hne hkl₀).ne'
  have hD₁ : (klDiv μ₁ μ₀).toReal ≠ 0 := (toReal_klDiv_pos hne.symm hkl₁).ne'
  have hsubT : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      Integrable (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU)) P →
      ∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P =
        (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P) -
          P.real (stageTargetEvent μ₀ μ₁ X γL γU) * γU := by
    intro P _ hint
    rw [integral_sub hint.integrableOn
        (integrableOn_const (hs := measure_ne_top P _) (hC := ENNReal.coe_ne_top)),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hsubN : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      Integrable (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU)) P →
      ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P =
        P.real (stageNominalEvent μ₀ μ₁ X γL γU) * γL -
          ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
            stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∂P := by
    intro P _ hint
    rw [integral_sub (integrableOn_const (hs := measure_ne_top P _) (hC := ENNReal.coe_ne_top))
        hint.integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
  rw [priorExpectation_stageStoppingTime_eq hne hkl₀ hkl₁ hX hindep₀ hmap₀
      hindep₁ hmap₁ π hτ₀ hτ₁,
    bmStageStoppingTimeApprox_def,
    integral_stoppedValue_eq_add_setIntegral hX hLU hfin₀ hint₀,
    integral_stoppedValue_eq_add_setIntegral hX hLU hfin₁ hint₁,
    hsubT P₀ hint₀, hsubN P₀ hint₀, hsubT P₁ hint₁, hsubN P₁ hint₁,
    ← one_sub_stageFPR_eq hX hLU hfin₀, ← one_sub_stageFNR_eq hX hLU hfin₁,
    ← stageFPR_def, ← stageFNR_def]
  field_simp
  ring

/-- Non-vacuous approximation bound between `priorExpectation` of `stageStoppingTime` and
`bmStageStoppingTimeApprox` when threshold overshoots are `≤ δ` almost everywhere on the exit
events (`eqn:alphagamma`, `main.tex` lines 280–286). -/
theorem abs_priorExpectation_stageStoppingTime_sub_bmApprox_le
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤) (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁)
    {π γL γU δ : ℝ} (hπ : π ∈ Set.Icc 0 1) (hLU : γL ≤ γU) (hδ : 0 ≤ δ)
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₀ ≠ ⊤)
    (hτ₁ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₁ ≠ ⊤)
    (hU₀ : ∀ᵐ ω ∂P₀.restrict (stageTargetEvent μ₀ μ₁ X γL γU),
      stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU ≤ δ)
    (hL₀ : ∀ᵐ ω ∂P₀.restrict (stageNominalEvent μ₀ μ₁ X γL γU),
      γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ≤ δ)
    (hU₁ : ∀ᵐ ω ∂P₁.restrict (stageTargetEvent μ₀ μ₁ X γL γU),
      stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU ≤ δ)
    (hL₁ : ∀ᵐ ω ∂P₁.restrict (stageNominalEvent μ₀ μ₁ X γL γU),
      γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ≤ δ) :
    |priorExpectation π (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₀)
        (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₁) -
      bmStageStoppingTimeApprox π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal
        (stageFPR P₀ μ₀ μ₁ X γL γU) (stageFNR P₁ μ₀ μ₁ X γL γU) γL γU| ≤
      ((1 - π) / (klDiv μ₀ μ₁).toReal + π / (klDiv μ₁ μ₀).toReal) * δ := by
  have hint₀ := integrable_stoppedValue_stageStatistic_nominal hkl₀ hX hindep₀ hmap₀ hτ₀
  have hint₁ := integrable_stoppedValue_stageStatistic_target hkl₁ hX hindep₁ hmap₁ hτ₁
  have hD₀ : 0 < (klDiv μ₀ μ₁).toReal := toReal_klDiv_pos hne hkl₀
  have hD₁ : 0 < (klDiv μ₁ μ₀).toReal := toReal_klDiv_pos hne.symm hkl₁
  have hboundT : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      Integrable (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU)) P →
      (∀ᵐ ω ∂P.restrict (stageTargetEvent μ₀ μ₁ X γL γU),
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU ≤ δ) →
      0 ≤ (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          (stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P) ∧
        (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          (stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P) ≤ δ := by
    intro P _ hint hU
    have hmeasT := measurableSet_stageTargetEvent μ₀ μ₁ hX γL γU
    refine ⟨setIntegral_nonneg hmeasT fun ω hω ↦
      sub_nonneg.mpr (mem_stageTargetEvent_iff.mp hω).2, ?_⟩
    have hint_sub : Integrable
        (fun ω ↦ stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU)
        (P.restrict (stageTargetEvent μ₀ μ₁ X γL γU)) :=
      hint.integrableOn.sub
        (integrableOn_const (hs := measure_ne_top P _) (hC := ENNReal.coe_ne_top))
    have hint_δ : Integrable (fun _ : Ω ↦ δ) (P.restrict (stageTargetEvent μ₀ μ₁ X γL γU)) :=
      integrableOn_const (hs := measure_ne_top P _) (hC := ENNReal.coe_ne_top)
    calc
      ∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P
        ≤ ∫ _ in stageTargetEvent μ₀ μ₁ X γL γU, δ ∂P := integral_mono_ae hint_sub hint_δ hU
      _ = P.real (stageTargetEvent μ₀ μ₁ X γL γU) * δ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right measureReal_le_one hδ
      _ = δ := one_mul δ
  have hboundN : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      Integrable (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU)) P →
      (∀ᵐ ω ∂P.restrict (stageNominalEvent μ₀ μ₁ X γL γU),
        γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ≤ δ) →
      0 ≤ (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (γL - stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P) ∧
        (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (γL - stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P) ≤ δ := by
    intro P _ hint hL
    have hmeasN := measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU
    refine ⟨setIntegral_nonneg hmeasN fun ω hω ↦
      sub_nonneg.mpr (mem_stageNominalEvent_iff.mp hω).2.le, ?_⟩
    have hint_sub : Integrable
        (fun ω ↦ γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω)
        (P.restrict (stageNominalEvent μ₀ μ₁ X γL γU)) :=
      (integrableOn_const (hs := measure_ne_top P _) (hC := ENNReal.coe_ne_top)).sub
        hint.integrableOn
    have hint_δ : Integrable (fun _ : Ω ↦ δ) (P.restrict (stageNominalEvent μ₀ μ₁ X γL γU)) :=
      integrableOn_const (hs := measure_ne_top P _) (hC := ENNReal.coe_ne_top)
    calc
      ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P
        ≤ ∫ _ in stageNominalEvent μ₀ μ₁ X γL γU, δ ∂P := integral_mono_ae hint_sub hint_δ hL
      _ = P.real (stageNominalEvent μ₀ μ₁ X γL γU) * δ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right measureReal_le_one hδ
      _ = δ := one_mul δ
  obtain ⟨hT0_nn, hT0_le⟩ := hboundT P₀ hint₀ hU₀
  obtain ⟨hN0_nn, hN0_le⟩ := hboundN P₀ hint₀ hL₀
  obtain ⟨hT1_nn, hT1_le⟩ := hboundT P₁ hint₁ hU₁
  obtain ⟨hN1_nn, hN1_le⟩ := hboundN P₁ hint₁ hL₁
  have habs₀ :
      |(∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (γL - stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P₀) -
        (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          (stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P₀)| ≤ δ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have habs₁ :
      |(∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          (stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P₁) -
        (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (γL - stoppedValue (stageStatistic μ₀ μ₁ X)
            (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P₁)| ≤ δ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [priorExpectation_stageStoppingTime_sub_bmApprox_eq hne hkl₀ hkl₁ hX hindep₀ hmap₀
    hindep₁ hmap₁ π hLU hτ₀ hτ₁]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg (sub_nonneg.mpr hπ.2),
    abs_of_nonneg hπ.1, abs_of_pos hD₀, abs_of_pos hD₁]
  have ht0 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right habs₀ hD₀.le)
    (sub_nonneg.mpr hπ.2)
  have ht1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right habs₁ hD₁.le) hπ.1
  calc
    (1 - π) * (|_ - _| / (klDiv μ₀ μ₁).toReal) + π * (|_ - _| / (klDiv μ₁ μ₀).toReal)
      ≤ (1 - π) * (δ / (klDiv μ₀ μ₁).toReal) + π * (δ / (klDiv μ₁ μ₀).toReal) :=
        add_le_add ht0 ht1
    _ = ((1 - π) / (klDiv μ₀ μ₁).toReal + π / (klDiv μ₁ μ₀).toReal) * δ := by ring

end StageWald

/-! ### Terminal threshold overshoot bounds -/

section OvershootBounds

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

/-- On any finite-stopping trajectory with `γL ≤ 0 < γU`, the stopped statistic decomposes into
the penultimate statistic at `(stageStoppingTime ...).untopA - 1` (which belongs to `[γL, γU)`)
plus the final log-likelihood increment. -/
theorem stoppedValue_stageStatistic_eq_prev_add_llr
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    {ω : Ω} (hfin : stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤) :
    stageStatistic μ₀ μ₁ X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω ∈ Set.Ico γL γU ∧
    stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω =
      stageStatistic μ₀ μ₁ X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω +
        llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) := by
  have h1 := one_le_stageStoppingTime (μ₀ := μ₀) (μ₁ := μ₁) (X := X) hL hU ω
  lift stageStoppingTime μ₀ μ₁ X γL γU ω to ℕ using hfin with n hn
  have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp h1
  have hlt : ((n - 1 : ℕ) : WithTop ℕ) < stageStoppingTime μ₀ μ₁ X γL γU ω := by
    rw [← hn]; exact WithTop.coe_lt_coe.mpr (Nat.sub_lt hn1 Nat.zero_lt_one)
  refine ⟨mem_Ico_of_lt_stageStoppingTime hlt, ?_⟩
  rw [stoppedValue_of_eq hn.symm]
  change stageStatistic μ₀ μ₁ X n ω =
    stageStatistic μ₀ μ₁ X (n - 1) ω + llr μ₁ μ₀ (X (n - 1) ω)
  conv_lhs => rw [← Nat.sub_add_cancel hn1]
  exact stageStatistic_succ μ₀ μ₁ X (n - 1) ω

/-- Pointwise upper-threshold overshoot bounds on `stageTargetEvent`: when `γL ≤ 0 < γU`,
`0 ≤ Λ_{t̂} - γU < llr μ₁ μ₀ (X_{t̂ - 1})`. -/
theorem overshoot_stageTargetEvent_bounds
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    {ω : Ω} (hω : ω ∈ stageTargetEvent μ₀ μ₁ X γL γU) :
    0 ≤ stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU ∧
      stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU <
        llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) := by
  obtain ⟨hfin, hge⟩ := mem_stageTargetEvent_iff.mp hω
  obtain ⟨hprev, hdecomp⟩ := stoppedValue_stageStatistic_eq_prev_add_llr hL hU hfin
  exact ⟨sub_nonneg.mpr hge, by linarith [hprev.2]⟩

/-- Weak pointwise upper-threshold overshoot bound on `stageTargetEvent`. -/
theorem overshoot_stageTargetEvent_le
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    {ω : Ω} (hω : ω ∈ stageTargetEvent μ₀ μ₁ X γL γU) :
    stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU ≤
      llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) :=
  (overshoot_stageTargetEvent_bounds hL hU hω).2.le

/-- Pointwise lower-threshold overshoot bounds on `stageNominalEvent`: when `γL ≤ 0 < γU`,
`0 < γL - Λ_{t̂} ≤ -llr μ₁ μ₀ (X_{t̂ - 1})`. -/
theorem overshoot_stageNominalEvent_bounds
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    {ω : Ω} (hω : ω ∈ stageNominalEvent μ₀ μ₁ X γL γU) :
    0 < γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ∧
      γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ≤
        -llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) := by
  obtain ⟨hfin, hlt⟩ := mem_stageNominalEvent_iff.mp hω
  obtain ⟨hprev, hdecomp⟩ := stoppedValue_stageStatistic_eq_prev_add_llr hL hU hfin
  exact ⟨sub_pos.mpr hlt, by linarith [hprev.1]⟩

/-- Weak pointwise lower-threshold overshoot nonnegativity on `stageNominalEvent`. -/
theorem overshoot_stageNominalEvent_nonneg
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    {ω : Ω} (hω : ω ∈ stageNominalEvent μ₀ μ₁ X γL γU) :
    0 ≤ γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω :=
  (overshoot_stageNominalEvent_bounds hL hU hω).1.le

/-- Set-integral upper-threshold overshoot bounds on `stageTargetEvent`. -/
theorem setIntegral_overshoot_stageTargetEvent_bounds
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    (hint_sv :
      IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
        (stageTargetEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageTargetEvent μ₀ μ₁ X γL γU) P) :
    0 ≤ ∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P ∧
      ∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P ≤
        ∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) ∂P := by
  have hmeas := measurableSet_stageTargetEvent μ₀ μ₁ hX γL γU
  have hint_sub : IntegrableOn
      (fun ω ↦ stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU)
      (stageTargetEvent μ₀ μ₁ X γL γU) P :=
    hint_sv.sub
      (integrableOn_const (C := γU) (hs := measure_ne_top P _) (hC := ENNReal.coe_ne_top))
  exact ⟨setIntegral_nonneg hmeas fun _ hω ↦ (overshoot_stageTargetEvent_bounds hL hU hω).1,
    setIntegral_mono_on hint_sub hint_inc hmeas fun _ hω ↦ overshoot_stageTargetEvent_le hL hU hω⟩

/-- Conditional-expectation upper-threshold overshoot bounds on `stageTargetEvent`. -/
theorem condExp_overshoot_stageTargetEvent_bounds
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    (hint_sv :
      IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
        (stageTargetEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageTargetEvent μ₀ μ₁ X γL γU) P)
    (hpos : 0 < P.real (stageTargetEvent μ₀ μ₁ X γL γU)) :
    0 ≤ (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P) /
          P.real (stageTargetEvent μ₀ μ₁ X γL γU) ∧
      (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
        (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU) ∂P) /
          P.real (stageTargetEvent μ₀ μ₁ X γL γU) ≤
        (∫ ω in stageTargetEvent μ₀ μ₁ X γL γU,
          llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω) ∂P) /
          P.real (stageTargetEvent μ₀ μ₁ X γL γU) := by
  obtain ⟨hnn, hle⟩ := setIntegral_overshoot_stageTargetEvent_bounds hX hL hU hint_sv hint_inc
  exact ⟨div_nonneg hnn hpos.le, div_le_div_of_nonneg_right hle hpos.le⟩

/-- Set-integral lower-threshold overshoot bounds on `stageNominalEvent`. -/
theorem setIntegral_overshoot_stageNominalEvent_bounds
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    (hint_sv :
      IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
        (stageNominalEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageNominalEvent μ₀ μ₁ X γL γU) P) :
    0 ≤ ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P ∧
      ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P ≤
        ∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (-llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω)) ∂P := by
  have hmeas := measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU
  have hint_sub : IntegrableOn
      (fun ω ↦ γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω)
      (stageNominalEvent μ₀ μ₁ X γL γU) P :=
    (integrableOn_const (C := γL) (hs := measure_ne_top P _)
      (hC := ENNReal.coe_ne_top)).sub hint_sv
  exact ⟨setIntegral_nonneg hmeas fun _ hω ↦ overshoot_stageNominalEvent_nonneg hL hU hω,
    setIntegral_mono_on hint_sub hint_inc.neg hmeas fun _ hω ↦
      (overshoot_stageNominalEvent_bounds hL hU hω).2⟩

/-- Conditional-expectation lower-threshold overshoot bounds on `stageNominalEvent`. -/
theorem condExp_overshoot_stageNominalEvent_bounds
    {P : Measure Ω} [IsFiniteMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳}
    (hX : ∀ n, Measurable (X n)) {γL γU : ℝ} (hL : γL ≤ 0) (hU : 0 < γU)
    (hint_sv :
      IntegrableOn (stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU))
        (stageNominalEvent μ₀ μ₁ X γL γU) P)
    (hint_inc : IntegrableOn
      (fun ω ↦ llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω))
      (stageNominalEvent μ₀ μ₁ X γL γU) P)
    (hpos : 0 < P.real (stageNominalEvent μ₀ μ₁ X γL γU)) :
    0 ≤ (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P) /
          P.real (stageNominalEvent μ₀ μ₁ X γL γU) ∧
      (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
        (γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω) ∂P) /
          P.real (stageNominalEvent μ₀ μ₁ X γL γU) ≤
        (∫ ω in stageNominalEvent μ₀ μ₁ X γL γU,
          (-llr μ₁ μ₀ (X ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA - 1) ω)) ∂P) /
          P.real (stageNominalEvent μ₀ μ₁ X γL γU) := by
  obtain ⟨hnn, hle⟩ := setIntegral_overshoot_stageNominalEvent_bounds hX hL hU hint_sv hint_inc
  exact ⟨div_nonneg hnn hpos.le, div_le_div_of_nonneg_right hle hpos.le⟩

/-- Quantitative Brownian-motion stage stopping-time approximation bound under a uniform LLR
increment bound `∀ x, |llr μ₁ μ₀ x| ≤ M` (`eqn:alphagamma`, `main.tex` lines 280–286). -/
theorem abs_priorExpectation_stageStoppingTime_sub_bmApprox_le_of_llr_bound
    {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hne : μ₀ ≠ μ₁) (hkl₀ : klDiv μ₀ μ₁ ≠ ⊤) (hkl₁ : klDiv μ₁ μ₀ ≠ ⊤)
    {X : ℕ → Ω → 𝒳} (hX : ∀ n, Measurable (X n))
    (hindep₀ : iIndepFun X P₀) (hmap₀ : ∀ n, P₀.map (X n) = μ₀)
    (hindep₁ : iIndepFun X P₁) (hmap₁ : ∀ n, P₁.map (X n) = μ₁)
    {π γL γU M : ℝ} (hπ : π ∈ Set.Icc 0 1) (hL : γL ≤ 0) (hU : 0 < γU)
    (hM : ∀ x, |llr μ₁ μ₀ x| ≤ M)
    (hτ₀ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₀ ≠ ⊤)
    (hτ₁ : ∫⁻ ω, ENat.toENNReal (stageStoppingTime μ₀ μ₁ X γL γU ω) ∂P₁ ≠ ⊤) :
    |priorExpectation π (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₀)
        (∫ ω, ((stageStoppingTime μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P₁) -
      bmStageStoppingTimeApprox π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal
        (stageFPR P₀ μ₀ μ₁ X γL γU) (stageFNR P₁ μ₀ μ₁ X γL γU) γL γU| ≤
      ((1 - π) / (klDiv μ₀ μ₁).toReal + π / (klDiv μ₁ μ₀).toReal) * M := by
  have hω_ne : (Set.univ : Set Ω).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have h1 := measure_univ (μ := P₀)
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀, -⟩ := hω_ne
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (X 0 ω₀))
  have hU_ae : ∀ (P : Measure Ω),
      ∀ᵐ ω ∂P.restrict (stageTargetEvent μ₀ μ₁ X γL γU),
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω - γU ≤ M := by
    intro P
    refine (ae_restrict_mem (measurableSet_stageTargetEvent μ₀ μ₁ hX γL γU)).mono fun ω hω ↦ ?_
    exact (overshoot_stageTargetEvent_le hL hU hω).trans ((le_abs_self _).trans (hM _))
  have hL_ae : ∀ (P : Measure Ω),
      ∀ᵐ ω ∂P.restrict (stageNominalEvent μ₀ μ₁ X γL γU),
        γL - stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω ≤ M := by
    intro P
    refine (ae_restrict_mem (measurableSet_stageNominalEvent μ₀ μ₁ hX γL γU)).mono fun ω hω ↦ ?_
    exact (overshoot_stageNominalEvent_bounds hL hU hω).2.trans ((neg_le_abs _).trans (hM _))
  exact abs_priorExpectation_stageStoppingTime_sub_bmApprox_le hne hkl₀ hkl₁ hX hindep₀ hmap₀
    hindep₁ hmap₁ hπ (hL.trans hU.le) hM_nn hτ₀ hτ₁
    (hU_ae P₀) (hL_ae P₀) (hU_ae P₁) (hL_ae P₁)

end OvershootBounds

end Papers.arxiv_2303_09647
