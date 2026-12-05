module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.Mediation
public import Papers.arxiv_2304_04374.Defs

/-!
# Partial Identification of Mediation Effects with an Unobserved Mediator (`arXiv:2304.04374v1`)

This module formalizes the Section 4 hidden-mediator setup and
Subsection 4.1 partial identification of natural indirect and direct effects (,
`main.tex` lines 406--506 and Appendix lines 973--1001) of *Partial Identification of Causal
Effects Using Proxy Variables* (`arXiv:2304.04374v1`) by AmirEmad Ghassami, Yunshu Zhang, Ilya
Shpitser, and Eric Tchetgen Tchetgen under standard Lean axioms.

## Main declarations

- Section 4 setup: `composedPotentialOutcome`,
  `mediatorOnlyPotentialOutcome`, `IsHiddenMediatorModel`, and its positivity/consistency lemmas.
- Mediation parameters and `PaperLib.Statistics.Causal.Mediation` bridges:
  `crossPotentialOutcomeMean`, `naturalIndirectEffect`, `naturalDirectEffect`,
  `averageTreatmentEffect_eq_naturalIndirectEffect_add_naturalDirectEffect`,
  `naturalDirectEffect_eq_avgNaturalDirectEffect`,
  `naturalIndirectEffect_eq_avgNaturalIndirectEffect`, and
  `averageTreatmentEffect_composed_eq_avgTotalMediationEffect`.
- Unconfoundedness, mediation formula, and proxy bridge identification:
  `IsMediationPairwiseUnconfounded`, `IsMediationSequentialIgnorability`,
  `condProbEvent_potentialMediator_eq_obs`, `crossPotentialOutcomeMean_eq_mediationFormula`,
  `crossPotentialOutcomeMean_self_eq_gFormula`, `IsMediatorOutcomeProxy`,
  `IsMediatorBridgeFunction`, `HasMediatorBridgeFunction`,
  `condExpEvent_mediatorBridge_eq_given_arm`, `condExpEvent_obs_eq_condExpEvent_mediatorBridge`,
  `crossPotentialOutcomeMean_eq_sum_mediatorBridge`, `condExpEvent_mediatorBridge_ratio_bounds`.
- Partial identification bounds ( and NIE/NDE corollaries):
  `mediationProxyLowerBound`, `mediationProxyUpperBound`,
  `mediationProxyLowerBound_le_crossPotentialOutcomeMean`,
  `crossPotentialOutcomeMean_le_mediationProxyUpperBound`,
  `mediationProxy_crossPotentialOutcomeMean_bounds`,
  `mediationProxy_naturalIndirectEffect_bounds`, `mediationProxy_naturalDirectEffect_bounds`.

## Formalization Notes

- Verbatim Assumption  (`IsMediationPairwiseUnconfounded`) states
  $Y^{(a, m)} \perp\!\!\!\perp A \mid X$, $M^{(a)} \perp\!\!\!\perp A \mid X$, and
  $Y^{(a, m)} \perp\!\!\!\perp M^{(a')} \mid X$. Deriving the mediation formula (Appendix line
  977) and Theorem  additionally requires within-arm conditional
  independence $Y^{(a, m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$
  (`IsMediationSequentialIgnorability`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2304_04374

public section

section HiddenMediatorSetup

variable {Ω ℳ 𝒲 𝒳 : Type*}

/-- Composed single-index potential outcome $Y^{(a)} := Y^{(a, M^{(a)})}$ obtained by substituting
the potential mediator $M^{(a)}$ into $Y^{(a, m)}$. -/
def composedPotentialOutcome (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ)
    (a : Bool) (ω : Ω) : ℝ := Ymed a (Mpot a ω) ω
/-- Definitional unfolding of `composedPotentialOutcome`. -/
theorem composedPotentialOutcome_def (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ)
    (a : Bool) (ω : Ω) : composedPotentialOutcome Ymed Mpot a ω = Ymed a (Mpot a ω) ω := by rfl
/-- Evaluation of `composedPotentialOutcome` at sample point `ω`. -/
@[simp, grind =] theorem composedPotentialOutcome_apply (Ymed : Bool → ℳ → Ω → ℝ)
    (Mpot : Bool → Ω → ℳ) (a : Bool) (ω : Ω) :
    composedPotentialOutcome Ymed Mpot a ω = Ymed a (Mpot a ω) ω := by rfl

/-- Mediator-intervened potential outcome $Y^{(m)} := Y^{(A, m)}$ keeping treatment at its observed
value $A(\omega)$ and setting the mediator to $m$. -/
def mediatorOnlyPotentialOutcome (Ymed : Bool → ℳ → Ω → ℝ) (A : Ω → Bool)
    (m : ℳ) (ω : Ω) : ℝ := Ymed (A ω) m ω
/-- Definitional unfolding of `mediatorOnlyPotentialOutcome`. -/
theorem mediatorOnlyPotentialOutcome_def (Ymed : Bool → ℳ → Ω → ℝ) (A : Ω → Bool)
    (m : ℳ) (ω : Ω) : mediatorOnlyPotentialOutcome Ymed A m ω = Ymed (A ω) m ω := by rfl
/-- Evaluation of `mediatorOnlyPotentialOutcome` at sample point `ω`. -/
@[simp, grind =] theorem mediatorOnlyPotentialOutcome_apply (Ymed : Bool → ℳ → Ω → ℝ)
    (A : Ω → Bool) (m : ℳ) (ω : Ω) :
    mediatorOnlyPotentialOutcome Ymed A m ω = Ymed (A ω) m ω := by rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} {Ymed : Bool → ℳ → Ω → ℝ} {Y : Ω → ℝ}
  {Mpot : Bool → Ω → ℳ} {M : Ω → ℳ} {A : Ω → Bool} {X : Ω → 𝒳}

/-- Positivity and consistency conditions for causal models with an unobserved mediator $M$. -/
@[ext]
structure IsHiddenMediatorModel (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ) (Y : Ω → ℝ)
    (Mpot : Bool → Ω → ℳ) (M : Ω → ℳ) (A : Ω → Bool) (X : Ω → 𝒳) : Prop where
  /-- Strict mediator positivity $p(M = m \mid A = a, X = x) > 0$ on non-null $(A = a, X = x)$. -/
  positivity_mediator : ∀ (m : ℳ) (a : Bool) (x : 𝒳),
    μ {ω | A ω = a ∧ X ω = x} ≠ 0 → 0 < condProbEvent μ {ω | M ω = m} {ω | A ω = a ∧ X ω = x}
  /-- Strict treatment positivity $p(A = a \mid X = x) > 0$ on non-null $X = x$ strata. -/
  positivity_treatment : ∀ (a : Bool) (x : 𝒳),
    μ {ω | X ω = x} ≠ 0 → 0 < condProbEvent μ {ω | A ω = a} {ω | X ω = x}
  /-- Mediator consistency: $A(\omega) = a \implies M^{(a)}(\omega) = M(\omega)$. -/
  consistency_mediator : ∀ (ω : Ω) (a : Bool), A ω = a → Mpot a ω = M ω
  /-- Outcome consistency: $A(\omega) = a \land M(\omega) = m \implies
  Y^{(a, m)}(\omega) = Y(\omega)$. -/
  consistency_outcome : ∀ (ω : Ω) (a : Bool) (m : ℳ), A ω = a → M ω = m → Ymed a m ω = Y ω

/-- Under `IsHiddenMediatorModel`, $A(\omega) = a$ implies
$Y^{(a, M^{(a)})}(\omega) = Y(\omega)$. -/
theorem IsHiddenMediatorModel.composedPotentialOutcome_eq
    (h : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (ω : Ω) (a : Bool) (ha : A ω = a) :
    composedPotentialOutcome Ymed Mpot a ω = Y ω := by
  rw [composedPotentialOutcome_def, h.consistency_mediator ω a ha]
  exact h.consistency_outcome ω a (M ω) ha rfl
/-- Under `IsHiddenMediatorModel`, $M(\omega) = m \implies Y^{(m)}(\omega) = Y(\omega)$. -/
theorem IsHiddenMediatorModel.mediatorOnlyPotentialOutcome_eq
    (h : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (ω : Ω) (m : ℳ) (hm : M ω = m) :
    mediatorOnlyPotentialOutcome Ymed A m ω = Y ω := by
  rw [mediatorOnlyPotentialOutcome_def]; exact h.consistency_outcome ω (A ω) m rfl hm
/-- Under `IsHiddenMediatorModel`, any non-null covariate stratum $\mu\{X = x\} \ne 0$ has
non-null treatment-covariate stratum $\mu\{A = a \land X = x\} \ne 0$. -/
theorem IsHiddenMediatorModel.measure_arm_inter_ne_zero
    (h : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (a : Bool) (x : 𝒳)
    (hx : MeasurableSet {ω | X ω = x}) (hμx : μ {ω | X ω = x} ≠ 0) :
    μ {ω | A ω = a ∧ X ω = x} ≠ 0 := by
  intro hzero
  have hpos := h.positivity_treatment a x hμx
  have hinter : {ω | X ω = x} ∩ {ω | A ω = a} = {ω | A ω = a ∧ X ω = x} := by
    ext ω; simp [and_comm]
  rw [condProbEvent_eq_div μ hx, hinter, measureReal_def, hzero, ENNReal.toReal_zero,
    zero_div] at hpos
  exact lt_irrefl 0 hpos
/-- Under `IsHiddenMediatorModel`, any non-null covariate stratum $\mu\{X = x\} \ne 0$ has
strictly positive mediator conditional probability $p(M = m \mid A = a, X = x) > 0$. -/
theorem IsHiddenMediatorModel.condProbEvent_mediator_pos
    (h : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (m : ℳ) (a : Bool) (x : 𝒳)
    (hx : MeasurableSet {ω | X ω = x}) (hμx : μ {ω | X ω = x} ≠ 0) :
    0 < condProbEvent μ {ω | M ω = m} {ω | A ω = a ∧ X ω = x} :=
  h.positivity_mediator m a x (h.measure_arm_inter_ne_zero a x hx hμx)
/-- Under `IsHiddenMediatorModel`, any non-null covariate stratum $\mu\{X = x\} \ne 0$ has
non-null joint stratum $\mu\{A = a \land X = x \land M = m\} \ne 0$. -/
theorem IsHiddenMediatorModel.measure_arm_cov_med_ne_zero
    (h : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (m : ℳ) (a : Bool) (x : 𝒳)
    (hA : Measurable A) (hx : MeasurableSet {ω | X ω = x}) (hμx : μ {ω | X ω = x} ≠ 0) :
    μ {ω | A ω = a ∧ X ω = x ∧ M ω = m} ≠ 0 := by
  intro hzero
  have hpos := h.condProbEvent_mediator_pos m a x hx hμx
  have hinter : {ω | A ω = a ∧ X ω = x} ∩ {ω | M ω = m} =
      {ω | A ω = a ∧ X ω = x ∧ M ω = m} := by ext ω; simp [and_assoc]
  have hs : MeasurableSet {ω | A ω = a ∧ X ω = x} := (hA (measurableSet_singleton a)).inter hx
  rw [condProbEvent_eq_div μ hs, hinter, measureReal_def, hzero, ENNReal.toReal_zero,
    zero_div] at hpos
  exact lt_irrefl 0 hpos
/-- Under `IsHiddenMediatorModel`, any non-null covariate stratum $\mu\{X = x\} \ne 0$ has
strictly positive conditional treatment probability $p(A = a \mid X = x, M = m) > 0$. -/
theorem IsHiddenMediatorModel.condProbEvent_treatment_given_mediator_pos [IsFiniteMeasure μ]
    (h : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (m : ℳ) (a : Bool) (x : 𝒳)
    (hA : Measurable A) (hx : MeasurableSet {ω | X ω = x}) (hm : MeasurableSet {ω | M ω = m})
    (hμx : μ {ω | X ω = x} ≠ 0) :
    0 < condProbEvent μ {ω | A ω = a} {ω | X ω = x ∧ M ω = m} := by
  have hne := h.measure_arm_cov_med_ne_zero m a x hA hx hμx
  have hxm_ne : μ {ω | X ω = x ∧ M ω = m} ≠ 0 :=
    fun hzero ↦ hne (measure_mono_null (fun _ hω ↦ hω.2) hzero)
  have hinter : {ω | X ω = x ∧ M ω = m} ∩ {ω | A ω = a} =
      {ω | A ω = a ∧ X ω = x ∧ M ω = m} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hxm : MeasurableSet {ω | X ω = x ∧ M ω = m} := hx.inter hm
  rw [condProbEvent_eq_div μ hxm, hinter]
  exact div_pos (ENNReal.toReal_pos hne (measure_ne_top μ _))
    (ENNReal.toReal_pos hxm_ne (measure_ne_top μ _))

end HiddenMediatorSetup

section MediationAnalysis

variable {Ω ℳ 𝒲 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ymed : Bool → ℳ → Ω → ℝ} {Y : Ω → ℝ} {Mpot : Bool → Ω → ℳ} {M : Ω → ℳ}
  {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳}

/-- Cross-world potential outcome mean $\mathbb{E}_\mu[Y^{(a, M^{(a')})}] :=
\int Y^{(a, M^{(a')}(\omega))}(\omega)\,d\mu(\omega)$. -/
noncomputable def crossPotentialOutcomeMean (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ)
    (Mpot : Bool → Ω → ℳ) (a a' : Bool) : ℝ := ∫ ω, Ymed a (Mpot a' ω) ω ∂μ
/-- Definitional unfolding of `crossPotentialOutcomeMean`. -/
theorem crossPotentialOutcomeMean_def (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ)
    (Mpot : Bool → Ω → ℳ) (a a' : Bool) :
    crossPotentialOutcomeMean μ Ymed Mpot a a' = ∫ ω, Ymed a (Mpot a' ω) ω ∂μ := by rfl
/-- Same-arm `crossPotentialOutcomeMean` coincides with `marginalPotentialOutcomeMean` of
`composedPotentialOutcome`. -/
@[simp, grind =] theorem crossPotentialOutcomeMean_self_eq_marginalPotentialOutcomeMean
    (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) (a : Bool) :
    crossPotentialOutcomeMean μ Ymed Mpot a a =
      marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a := by
  simp only [crossPotentialOutcomeMean_def, marginalPotentialOutcomeMean_def,
    composedPotentialOutcome_apply]
/-- Natural indirect effect (NIE) $\mathbb{E}[Y^{(1, M^{(1)})}] - \mathbb{E}[Y^{(1, M^{(0)})}]$. -/
noncomputable def naturalIndirectEffect (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ)
    (Mpot : Bool → Ω → ℳ) : ℝ :=
  crossPotentialOutcomeMean μ Ymed Mpot true true - crossPotentialOutcomeMean μ Ymed Mpot true false
/-- Definitional unfolding of `naturalIndirectEffect`. -/
theorem naturalIndirectEffect_def (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) :
    Papers.arxiv_2304_04374.naturalIndirectEffect μ Ymed Mpot =
      crossPotentialOutcomeMean μ Ymed Mpot true true -
        crossPotentialOutcomeMean μ Ymed Mpot true false := by rfl
/-- Natural direct effect (NDE) $\mathbb{E}[Y^{(1, M^{(0)})}] - \mathbb{E}[Y^{(0, M^{(0)})}]$. -/
noncomputable def naturalDirectEffect (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ)
    (Mpot : Bool → Ω → ℳ) : ℝ :=
  crossPotentialOutcomeMean μ Ymed Mpot true false -
    crossPotentialOutcomeMean μ Ymed Mpot false false
/-- Definitional unfolding of `naturalDirectEffect`. -/
theorem naturalDirectEffect_def (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) :
    Papers.arxiv_2304_04374.naturalDirectEffect μ Ymed Mpot =
      crossPotentialOutcomeMean μ Ymed Mpot true false -
        crossPotentialOutcomeMean μ Ymed Mpot false false := by rfl
/-- Decomposition of the average treatment effect into natural indirect and direct effects:
$\mathbb{E}[Y^{(1)}] - \mathbb{E}[Y^{(0)}] = \mathrm{NIE} + \mathrm{NDE}$. -/
theorem averageTreatmentEffect_eq_naturalIndirectEffect_add_naturalDirectEffect
    (μ : Measure Ω) (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) :
    averageTreatmentEffect μ (composedPotentialOutcome Ymed Mpot) =
      Papers.arxiv_2304_04374.naturalIndirectEffect μ Ymed Mpot +
        Papers.arxiv_2304_04374.naturalDirectEffect μ Ymed Mpot := by
  simp only [averageTreatmentEffect_def, Papers.arxiv_2304_04374.naturalIndirectEffect_def,
    Papers.arxiv_2304_04374.naturalDirectEffect_def,
    crossPotentialOutcomeMean_self_eq_marginalPotentialOutcomeMean]; ring
/-- Agreement of `naturalDirectEffect` with `ProbabilityTheory.avgNaturalDirectEffect` at
control mediator baseline `false` for Bochner-integrable counterfactual arms. -/
theorem naturalDirectEffect_eq_avgNaturalDirectEffect
    (h₁₀ : Integrable (fun ω ↦ Ymed true (Mpot false ω) ω) μ)
    (h₀₀ : Integrable (fun ω ↦ Ymed false (Mpot false ω) ω) μ) :
    Papers.arxiv_2304_04374.naturalDirectEffect μ Ymed Mpot =
      ProbabilityTheory.avgNaturalDirectEffect Ymed Mpot false μ := by
  rw [Papers.arxiv_2304_04374.naturalDirectEffect_def, crossPotentialOutcomeMean_def,
    crossPotentialOutcomeMean_def, ProbabilityTheory.avgNaturalDirectEffect_eq_sub h₀₀ h₁₀]
/-- Agreement of `naturalIndirectEffect` with `ProbabilityTheory.avgNaturalIndirectEffect` at
treated direct arm `true` for Bochner-integrable counterfactual arms. -/
theorem naturalIndirectEffect_eq_avgNaturalIndirectEffect
    (h₁₁ : Integrable (fun ω ↦ Ymed true (Mpot true ω) ω) μ)
    (h₁₀ : Integrable (fun ω ↦ Ymed true (Mpot false ω) ω) μ) :
    Papers.arxiv_2304_04374.naturalIndirectEffect μ Ymed Mpot =
      ProbabilityTheory.avgNaturalIndirectEffect Ymed Mpot true μ := by
  rw [Papers.arxiv_2304_04374.naturalIndirectEffect_def, crossPotentialOutcomeMean_def,
    crossPotentialOutcomeMean_def, ProbabilityTheory.avgNaturalIndirectEffect_eq_sub h₁₀ h₁₁]
/-- Agreement of `averageTreatmentEffect` on `composedPotentialOutcome` with
`ProbabilityTheory.avgTotalMediationEffect` for Bochner-integrable composed arms. -/
theorem averageTreatmentEffect_composed_eq_avgTotalMediationEffect
    (h₁ : Integrable (composedPotentialOutcome Ymed Mpot true) μ)
    (h₀ : Integrable (composedPotentialOutcome Ymed Mpot false) μ) :
    averageTreatmentEffect μ (composedPotentialOutcome Ymed Mpot) =
      ProbabilityTheory.avgTotalMediationEffect Ymed Mpot μ := by
  have h₁' : Integrable (fun ω ↦ Ymed true (Mpot true ω) ω) μ :=
    h₁.congr (Filter.Eventually.of_forall fun ω ↦ composedPotentialOutcome_apply Ymed Mpot true ω)
  have h₀' : Integrable (fun ω ↦ Ymed false (Mpot false ω) ω) μ :=
    h₀.congr (Filter.Eventually.of_forall fun ω ↦ composedPotentialOutcome_apply Ymed Mpot false ω)
  rw [averageTreatmentEffect_def, marginalPotentialOutcomeMean_def,
    marginalPotentialOutcomeMean_def, ProbabilityTheory.avgTotalMediationEffect_eq_sub h₀' h₁']
  simp only [composedPotentialOutcome_apply]

/-- Pairwise conditional independence conditions for mediation analysis:
(i) $Y^{(a, m)} \perp\!\!\!\perp A \mid X$, (ii) $M^{(a)} \perp\!\!\!\perp A \mid X$, and
(iii) $Y^{(a, m)} \perp\!\!\!\perp M^{(a')} \mid X$. -/
@[ext]
structure IsMediationPairwiseUnconfounded [MeasurableSpace ℳ] (μ : Measure Ω)
    (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) (A : Ω → Bool) (X : Ω → 𝒳) : Prop where
  /-- (i) $Y^{(a, m)} \perp\!\!\!\perp A \mid X$ for all $a, m$. -/
  condIndep_outcome_treatment : ∀ (a : Bool) (m : ℳ), CondIndepGiven μ (Ymed a m) A X
  /-- (ii) $M^{(a)} \perp\!\!\!\perp A \mid X$ for all $a$. -/
  condIndep_mediator_treatment : ∀ a : Bool, CondIndepGiven μ (Mpot a) A X
  /-- (iii) $Y^{(a, m)} \perp\!\!\!\perp M^{(a')} \mid X$ for all $a, a', m$. -/
  condIndep_outcome_mediator : ∀ (a a' : Bool) (m : ℳ), CondIndepGiven μ (Ymed a m) (Mpot a') X

/-- Sequential ignorability for causal mediation analysis, augmenting
`IsMediationPairwiseUnconfounded` with within-arm conditional independence
$Y^{(a, m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$. -/
@[ext]
structure IsMediationSequentialIgnorability [MeasurableSpace ℳ] (μ : Measure Ω)
    (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) (A : Ω → Bool) (X : Ω → 𝒳) : Prop
    extends IsMediationPairwiseUnconfounded μ Ymed Mpot A X where
  /-- Within-arm conditional independence $Y^{(a, m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$ for
  each treatment arm $a$ and mediator value $m$. -/
  condIndep_outcome_mediator_given_treatment : ∀ (a : Bool) (m : ℳ),
    CondIndepGiven μ (Ymed a m) (Mpot a) (fun ω ↦ (A ω, X ω))

omit [MeasurableSpace Ω] in
private theorem set_pair_eq_inter₂ {α β : Type*} (U : Ω → α) (V : Ω → β) (a : α) (b : β) :
    {ω | (U ω, V ω) = (a, b)} = {ω | U ω = a ∧ V ω = b} := by ext ω; simp

private theorem integrable_crossPotentialOutcome [MeasurableSpace ℳ]
    [MeasurableSingletonClass ℳ] [Finite ℳ] (a a' : Bool)
    (hMpot_meas : Measurable (Mpot a')) (hYmed_int : ∀ m, Integrable (Ymed a m) μ) :
    Integrable (fun ω ↦ Ymed a (Mpot a' ω) ω) μ := by
  classical
  cases nonempty_fintype ℳ
  have hsum : (fun ω ↦ Ymed a (Mpot a' ω) ω) =
      fun ω ↦ ∑ m : ℳ, ({ω' | Mpot a' ω' = m}.indicator (Ymed a m)) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun m _ ↦
    (hYmed_int m).indicator (hMpot_meas (measurableSet_singleton m))

/-- Under `IsHiddenMediatorModel` and $M^{(a')} \perp\!\!\!\perp A \mid X$, the counterfactual
mediator distribution $p(M^{(a')} = m \mid X = x)$ coincides with $p(M = m \mid A = a', X = x)$
on non-null $X = x$ strata. -/
theorem condProbEvent_potentialMediator_eq_obs [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] {a' : Bool}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (hCI : CondIndepGiven μ (Mpot a') A X)
    (m : ℳ) (x : 𝒳) (hA : Measurable A) (hx : MeasurableSet {ω | X ω = x})
    (hμx : μ {ω | X ω = x} ≠ 0) :
    condProbEvent μ {ω | Mpot a' ω = m} {ω | X ω = x} =
      condProbEvent μ {ω | M ω = m} {ω | A ω = a' ∧ X ω = x} := by
  have h1 := condProbEvent_eq_of_condIndepGiven hCI hA x hx
    (measurableSet_singleton m) (measurableSet_singleton a')
    (hModel.positivity_treatment a' x hμx).ne'
  have hinter : {ω | X ω = x} ∩ A ⁻¹' {a'} = {ω | A ω = a' ∧ X ω = x} := by
    ext ω; simp [and_comm]
  rw [hinter] at h1
  have hcongr : {ω | A ω = a' ∧ X ω = x} ∩ (Mpot a' ⁻¹' {m}) =
      {ω | A ω = a' ∧ X ω = x} ∩ {ω | M ω = m} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨hax, hm⟩ ↦ ⟨hax, (hModel.consistency_mediator ω a' hax.1).symm.trans hm⟩,
      fun ⟨hax, hm⟩ ↦ ⟨hax, (hModel.consistency_mediator ω a' hax.1).trans hm⟩⟩
  have hs : MeasurableSet {ω | A ω = a' ∧ X ω = x} := (hA (measurableSet_singleton a')).inter hx
  exact h1.symm.trans (by rw [condProbEvent_eq_div μ hs, condProbEvent_eq_div μ hs, hcongr])

/-- Mediation formula identifying $\mathbb{E}[Y^{(a, M^{(a')})}] = \sum_x (\sum_m \mathbb{E}[Y \mid
A = a, X = x, M = m] p(M = m \mid A = a', X = x)) p(X = x)$ under `IsHiddenMediatorModel` and
`IsMediationSequentialIgnorability`. -/
theorem crossPotentialOutcomeMean_eq_mediationFormula [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [Fintype ℳ] [Fintype 𝒳]
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X) (a a' : Bool)
    (hA : Measurable A) (hMpot_meas : ∀ b, Measurable (Mpot b))
    (hYmed_meas : ∀ m, Measurable (Ymed a m)) (hYmed_int : ∀ m, Integrable (Ymed a m) μ)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hM : ∀ m, MeasurableSet {ω | M ω = m}) :
    crossPotentialOutcomeMean μ Ymed Mpot a a' =
      ∑ x : 𝒳, (∑ m : ℳ, condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ M ω = m} *
        condProbEvent μ {ω | M ω = m} {ω | A ω = a' ∧ X ω = x}) * μ.real {ω | X ω = x} := by
  have hMpot_set : ∀ b m, MeasurableSet {ω | Mpot b ω = m} :=
    fun b m ↦ hMpot_meas b (measurableSet_singleton m)
  have hXM : ∀ p : 𝒳 × ℳ, MeasurableSet {ω | (X ω, Mpot a' ω) = p} := fun ⟨x, m⟩ ↦ by
    rw [set_pair_eq_inter₂]; exact (hX x).inter (hMpot_set a' m)
  rw [crossPotentialOutcomeMean_def,
    integral_eq_sum_fibers (fun ω ↦ (X ω, Mpot a' ω)) hXM
      (integrable_crossPotentialOutcome a a' (hMpot_meas a') hYmed_int), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [set_pair_eq_inter₂]
  have hcongr : ∫ ω in {ω | X ω = x ∧ Mpot a' ω = m}, Ymed a (Mpot a' ω) ω ∂μ =
      ∫ ω in {ω | X ω = x ∧ Mpot a' ω = m}, Ymed a m ω ∂μ :=
    setIntegral_congr_fun ((hX x).inter (hMpot_set a' m)) fun ω hω ↦ by rw [hω.2]
  have hinter_xm : {ω | X ω = x} ∩ {ω | Mpot a' ω = m} = {ω | X ω = x ∧ Mpot a' ω = m} := by
    ext ω; simp
  rw [hcongr, ← condExpEvent_mul_measureReal (Ymed a m), ← hinter_xm,
    ← condProbEvent_mul_measureReal μ {ω | Mpot a' ω = m} (hX x), ← mul_assoc]
  by_cases hμx : μ {ω | X ω = x} = 0
  · simp [measureReal_def, hμx]
  · congr 1
    have hprob_m := condProbEvent_potentialMediator_eq_obs hModel
      (hSeq.condIndep_mediator_treatment a') m x hA (hX x) hμx
    rw [hprob_m]; congr 1
    have hpos_m_a' : condProbEvent μ (Mpot a' ⁻¹' {m}) {ω | X ω = x} ≠ 0 := by
      change condProbEvent μ {ω | Mpot a' ω = m} {ω | X ω = x} ≠ 0
      rw [hprob_m]; exact (hModel.condProbEvent_mediator_pos m a' x (hX x) hμx).ne'
    have hstep1 := condExpEvent_eq_of_condIndepGiven (hSeq.condIndep_outcome_mediator a a' m)
      (hYmed_meas m) (hMpot_meas a') x (hX x) (measurableSet_singleton m) hpos_m_a'
    have hstep2 := condExpEvent_eq_of_condIndepGiven (hSeq.condIndep_outcome_treatment a m)
      (hYmed_meas m) hA x (hX x) (measurableSet_singleton a)
      (hModel.positivity_treatment a x hμx).ne'
    have hinter_ax : {ω | X ω = x} ∩ A ⁻¹' {a} = {ω | A ω = a ∧ X ω = x} := by
      ext ω; simp [and_comm]
    rw [hinter_ax] at hstep2
    have hs_ax : MeasurableSet {ω | A ω = a ∧ X ω = x} :=
      (hA (measurableSet_singleton a)).inter (hX x)
    have hAX : MeasurableSet {ω | (A ω, X ω) = (a, x)} := by rw [set_pair_eq_inter₂]; exact hs_ax
    have hcongr_ma : {ω | A ω = a ∧ X ω = x} ∩ (Mpot a ⁻¹' {m}) =
        {ω | A ω = a ∧ X ω = x} ∩ {ω | M ω = m} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨hax, hm⟩ ↦ ⟨hax, (hModel.consistency_mediator ω a hax.1).symm.trans hm⟩,
        fun ⟨hax, hm⟩ ↦ ⟨hax, (hModel.consistency_mediator ω a hax.1).trans hm⟩⟩
    have hpos_m_a : condProbEvent μ (Mpot a ⁻¹' {m}) {ω | (A ω, X ω) = (a, x)} ≠ 0 := by
      rw [set_pair_eq_inter₂, condProbEvent_eq_div μ hs_ax, hcongr_ma,
        ← condProbEvent_eq_div μ hs_ax]
      exact (hModel.condProbEvent_mediator_pos m a x (hX x) hμx).ne'
    have hstep3 := condExpEvent_eq_of_condIndepGiven
      (hSeq.condIndep_outcome_mediator_given_treatment a m)
      (hYmed_meas m) (hMpot_meas a) (a, x) hAX (measurableSet_singleton m) hpos_m_a
    have hinter_axm : {ω | (A ω, X ω) = (a, x)} ∩ (Mpot a ⁻¹' {m}) =
        {ω | A ω = a ∧ X ω = x ∧ M ω = m} := by
      rw [set_pair_eq_inter₂, hcongr_ma]; ext ω; simp [and_assoc]
    rw [hinter_axm, set_pair_eq_inter₂] at hstep3
    have hs_axm : MeasurableSet {ω | A ω = a ∧ X ω = x ∧ M ω = m} :=
      (hA (measurableSet_singleton a)).inter ((hX x).inter (hM m))
    exact hstep1.trans (hstep2.symm.trans (hstep3.symm.trans
      (condExpEvent_congr_on hs_axm fun ω hω ↦ hModel.consistency_outcome ω a m hω.1 hω.2.2)))

/-- Point identification of the same-arm potential outcome mean
$\mathbb{E}[Y^{(a, M^{(a)})}] = \sum_{x \in \mathcal{X}} \mathbb{E}[Y \mid A = a, X = x] p(X = x)$
under `IsHiddenMediatorModel` and `IsMediationSequentialIgnorability`. -/
theorem crossPotentialOutcomeMean_self_eq_gFormula [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [Finite ℳ] [Fintype 𝒳]
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X) (a : Bool) (hA : Measurable A)
    (hMpot_meas : ∀ b, Measurable (Mpot b)) (hYmed_meas : ∀ m, Measurable (Ymed a m))
    (hYmed_int : ∀ m, Integrable (Ymed a m) μ)
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hM : ∀ m, MeasurableSet {ω | M ω = m}) :
    crossPotentialOutcomeMean μ Ymed Mpot a a =
      ∑ x : 𝒳, condExpEvent μ Y {ω | A ω = a ∧ X ω = x} * μ.real {ω | X ω = x} := by
  cases nonempty_fintype ℳ
  rw [crossPotentialOutcomeMean_eq_mediationFormula hModel hSeq a a hA hMpot_meas hYmed_meas
    hYmed_int hX hM]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * μ.real {ω | X ω = x}) ?_
  have hs : MeasurableSet {ω | A ω = a ∧ X ω = x} := (hA (measurableSet_singleton a)).inter (hX x)
  rw [condExpEvent_eq_sum_fibers M hM hs (hY_int x)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinter : {ω | A ω = a ∧ X ω = x} ∩ {ω | M ω = m} =
      {ω | A ω = a ∧ X ω = x ∧ M ω = m} := by ext ω; simp [and_assoc]
  rw [hinter]

/-- Mediator proxy conditional independence condition $W \perp\!\!\!\perp A \mid (X, M)$. -/
def IsMediatorOutcomeProxy [MeasurableSpace 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) : Prop :=
  CondIndepGiven μ W A (fun ω ↦ (X ω, M ω))
/-- Definitional unfolding of `IsMediatorOutcomeProxy`. -/
theorem isMediatorOutcomeProxy_def [MeasurableSpace 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) :
    IsMediatorOutcomeProxy μ W A X M = CondIndepGiven μ W A (fun ω ↦ (X ω, M ω)) := by rfl
/-- Characterization of `IsMediatorOutcomeProxy` via `CondIndepGiven`. -/
@[simp, grind =] theorem isMediatorOutcomeProxy_iff [MeasurableSpace 𝒲] :
    IsMediatorOutcomeProxy μ W A X M ↔ CondIndepGiven μ W A (fun ω ↦ (X ω, M ω)) := Iff.rfl

/-- Non-negative mediator bridge function $h(W, X)$ satisfying
$\mathbb{E}[Y \mid A = 1, X = x, M = m] = \mathbb{E}[h(W, X) \mid X = x, M = m]$. -/
def IsMediatorBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) (h : 𝒲 → 𝒳 → ℝ) : Prop :=
  (∀ w x, 0 ≤ h w x) ∧ ∀ x m, condExpEvent μ Y {ω | A ω = true ∧ X ω = x ∧ M ω = m} =
    condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | X ω = x ∧ M ω = m}
/-- Definitional unfolding of `IsMediatorBridgeFunction`. -/
theorem isMediatorBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) (h : 𝒲 → 𝒳 → ℝ) :
    IsMediatorBridgeFunction μ Y W A X M h = ((∀ w x, 0 ≤ h w x) ∧
      ∀ x m, condExpEvent μ Y {ω | A ω = true ∧ X ω = x ∧ M ω = m} =
        condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | X ω = x ∧ M ω = m}) := by rfl
/-- Characterization of `IsMediatorBridgeFunction`. -/
@[simp, grind =] theorem isMediatorBridgeFunction_iff {h : 𝒲 → 𝒳 → ℝ} :
    IsMediatorBridgeFunction μ Y W A X M h ↔ (∀ w x, 0 ≤ h w x) ∧
      ∀ x m, condExpEvent μ Y {ω | A ω = true ∧ X ω = x ∧ M ω = m} =
        condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | X ω = x ∧ M ω = m} := Iff.rfl
/-- Existence of a non-negative mediator bridge function. -/
def HasMediatorBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) : Prop :=
  ∃ h : 𝒲 → 𝒳 → ℝ, IsMediatorBridgeFunction μ Y W A X M h
/-- Definitional unfolding of `HasMediatorBridgeFunction`. -/
theorem hasMediatorBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) :
    HasMediatorBridgeFunction μ Y W A X M =
      ∃ h : 𝒲 → 𝒳 → ℝ, IsMediatorBridgeFunction μ Y W A X M h := by rfl
/-- Characterization of `HasMediatorBridgeFunction`. -/
@[simp, grind =] theorem hasMediatorBridgeFunction_iff :
    HasMediatorBridgeFunction μ Y W A X M ↔
      ∃ h : 𝒲 → 𝒳 → ℝ, IsMediatorBridgeFunction μ Y W A X M h := Iff.rfl
/-- Under `IsHiddenMediatorModel` and `IsMediatorOutcomeProxy` ($W \perp\!\!\!\perp A \mid X, M$),
conditioning on $A = b$ can be added to $\mathbb{E}[h(W, X) \mid X = x, M = m]$ on any non-null
$X = x$ stratum. -/
theorem condExpEvent_mediatorBridge_eq_given_arm [IsFiniteMeasure μ]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲] [Finite 𝒲]
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M) (h : 𝒲 → 𝒳 → ℝ) (b : Bool) (x : 𝒳) (m : ℳ)
    (hA : Measurable A) (hW : ∀ w, MeasurableSet {ω | W ω = w})
    (hX : ∀ x', MeasurableSet {ω | X ω = x'}) (hM : ∀ m', MeasurableSet {ω | M ω = m'})
    (hμx : μ {ω | X ω = x} ≠ 0) :
    condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | X ω = x ∧ M ω = m} =
      condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = b ∧ X ω = x ∧ M ω = m} := by
  cases nonempty_fintype 𝒲
  have hs_xm : MeasurableSet {ω | X ω = x ∧ M ω = m} := (hX x).inter (hM m)
  have hs_bxm : MeasurableSet {ω | A ω = b ∧ X ω = x ∧ M ω = m} :=
    (hA (measurableSet_singleton b)).inter hs_xm
  rw [condExpEvent_congr_on hs_xm (g := fun ω ↦ h (W ω) x) (fun _ hω ↦ by rw [hω.1]),
    condExpEvent_congr_on hs_bxm (g := fun ω ↦ h (W ω) x) (fun _ hω ↦ by rw [hω.2.1]),
    condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w x),
    condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w x)]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (h w x * ·) ?_
  have hXM : MeasurableSet {ω | (X ω, M ω) = (x, m)} := by rw [set_pair_eq_inter₂]; exact hs_xm
  have hpos_b : condProbEvent μ (A ⁻¹' {b}) {ω | (X ω, M ω) = (x, m)} ≠ 0 := by
    rw [set_pair_eq_inter₂]
    exact (hModel.condProbEvent_treatment_given_mediator_pos m b x hA (hX x) (hM m) hμx).ne'
  have hw := condProbEvent_eq_of_condIndepGiven (isMediatorOutcomeProxy_iff.mp hProxy) hA (x, m)
    hXM (measurableSet_singleton w) (measurableSet_singleton b) hpos_b
  have hinter : {ω | (X ω, M ω) = (x, m)} ∩ A ⁻¹' {b} =
      {ω | A ω = b ∧ X ω = x ∧ M ω = m} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_preimage,
      Set.mem_singleton_iff]; tauto
  rw [hinter, set_pair_eq_inter₂] at hw; exact hw.symm
/-- Conditional expectation identity $\mathbb{E}[Y \mid A = 1, X = x] =
\mathbb{E}[h(W, X) \mid A = 1, X = x]$ on non-null $X = x$ strata under `IsHiddenMediatorModel`,
`IsMediatorOutcomeProxy`, and `IsMediatorBridgeFunction`. -/
theorem condExpEvent_obs_eq_condExpEvent_mediatorBridge [IsFiniteMeasure μ]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲] [Finite 𝒲] [Finite 𝒳] [Finite ℳ]
    {h : 𝒲 → 𝒳 → ℝ} (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M) (hBridge : IsMediatorBridgeFunction μ Y W A X M h)
    (x : 𝒳) (hA : Measurable A) (hY_int : Integrable Y (μ[|{ω | A ω = true ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x', MeasurableSet {ω | X ω = x'})
    (hM : ∀ m, MeasurableSet {ω | M ω = m}) (hμx : μ {ω | X ω = x} ≠ 0) :
    condExpEvent μ Y {ω | A ω = true ∧ X ω = x} =
      condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = true ∧ X ω = x} := by
  cases nonempty_fintype 𝒲; cases nonempty_fintype ℳ
  have hs : MeasurableSet {ω | A ω = true ∧ X ω = x} :=
    (hA (measurableSet_singleton true)).inter (hX x)
  have hWX : ∀ p : 𝒲 × 𝒳, MeasurableSet {ω | (W ω, X ω) = p} := fun ⟨w, x'⟩ ↦ by
    rw [set_pair_eq_inter₂]; exact (hW w).inter (hX x')
  rw [condExpEvent_eq_sum_fibers M hM hs hY_int,
    condExpEvent_eq_sum_fibers M hM hs
      (integrable_comp_of_finite (fun ω ↦ (W ω, X ω)) hWX (fun p ↦ h p.1 p.2))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinter : {ω | A ω = true ∧ X ω = x} ∩ {ω | M ω = m} =
      {ω | A ω = true ∧ X ω = x ∧ M ω = m} := by ext ω; simp [and_assoc]
  rw [hinter, (isMediatorBridgeFunction_iff.mp hBridge).2 x m,
    condExpEvent_mediatorBridge_eq_given_arm hModel hProxy h true x m hA hW hX hM hμx]
/-- Bridge identification of the cross-world potential outcome mean
$\mathbb{E}[Y^{(1, M^{(0)})}] = \sum_x \mathbb{E}[h(W, X) \mid A = 0, X = x] p(X = x)$
under `IsHiddenMediatorModel`, `IsMediationSequentialIgnorability`, `IsMediatorOutcomeProxy`,
and `IsMediatorBridgeFunction`. -/
theorem crossPotentialOutcomeMean_eq_sum_mediatorBridge [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Finite 𝒲] [Fintype 𝒳] [Finite ℳ] {h : 𝒲 → 𝒳 → ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M) (hBridge : IsMediatorBridgeFunction μ Y W A X M h)
    (hA : Measurable A) (hMpot_meas : ∀ b, Measurable (Mpot b))
    (hYmed_meas : ∀ m, Measurable (Ymed true m)) (hYmed_int : ∀ m, Integrable (Ymed true m) μ)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hM : ∀ m, MeasurableSet {ω | M ω = m}) :
    crossPotentialOutcomeMean μ Ymed Mpot true false =
      ∑ x : 𝒳, condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = false ∧ X ω = x} *
        μ.real {ω | X ω = x} := by
  cases nonempty_fintype 𝒲; cases nonempty_fintype ℳ
  have hWX : ∀ p : 𝒲 × 𝒳, MeasurableSet {ω | (W ω, X ω) = p} := fun ⟨w, x'⟩ ↦ by
    rw [set_pair_eq_inter₂]; exact (hW w).inter (hX x')
  rw [crossPotentialOutcomeMean_eq_mediationFormula hModel hSeq true false hA hMpot_meas
    hYmed_meas hYmed_int hX hM]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hμx : μ {ω | X ω = x} = 0
  · simp [measureReal_def, hμx]
  · congr 1
    have hs : MeasurableSet {ω | A ω = false ∧ X ω = x} :=
      (hA (measurableSet_singleton false)).inter (hX x)
    rw [condExpEvent_eq_sum_fibers M hM hs
      (integrable_comp_of_finite (fun ω ↦ (W ω, X ω)) hWX (fun p ↦ h p.1 p.2))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinter : {ω | A ω = false ∧ X ω = x} ∩ {ω | M ω = m} =
        {ω | A ω = false ∧ X ω = x ∧ M ω = m} := by ext ω; simp [and_assoc]
    rw [hinter, (isMediatorBridgeFunction_iff.mp hBridge).2 x m,
      condExpEvent_mediatorBridge_eq_given_arm hModel hProxy h false x m hA hW hX hM hμx]

private theorem condExpEvent_mediatorBridge_stratum_eq_sum (μ : Measure Ω) [Fintype 𝒲]
    (h : 𝒲 → 𝒳 → ℝ) (b : Bool) (x : 𝒳) (hA : Measurable A)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x', MeasurableSet {ω | X ω = x'}) :
    condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = b ∧ X ω = x} =
      ∑ w : 𝒲, h w x * condProbEvent μ {ω | W ω = w} {ω | A ω = b ∧ X ω = x} := by
  have hs : MeasurableSet {ω | A ω = b ∧ X ω = x} := (hA (measurableSet_singleton b)).inter (hX x)
  rw [condExpEvent_congr_on hs (g := fun ω ↦ h (W ω) x) (fun _ hω ↦ by rw [hω.2]),
    condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w x)]
/-- Stratum-wise lower and upper bounds relating $\mathbb{E}[h(W, X) \mid A = 1 - b, X = x]$ to
$\mathbb{E}[h(W, X) \mid A = b, X = x]$ via `outcomeProxyMinRatio` and `outcomeProxyMaxRatio`
for any non-negative bridge function $h$. -/
theorem condExpEvent_mediatorBridge_ratio_bounds [Fintype 𝒲] [Nonempty 𝒲]
    (h : 𝒲 → 𝒳 → ℝ) (hh : ∀ w x, 0 ≤ h w x) (b : Bool) (x : 𝒳) (hA : Measurable A)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x', MeasurableSet {ω | X ω = x'})
    (hposW : ∀ w, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = b ∧ X ω = x}) :
    outcomeProxyMinRatio μ W A X b x *
        condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = b ∧ X ω = x} ≤
      condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = !b ∧ X ω = x} ∧
    condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = !b ∧ X ω = x} ≤
      outcomeProxyMaxRatio μ W A X b x *
        condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | A ω = b ∧ X ω = x} := by
  rw [condExpEvent_mediatorBridge_stratum_eq_sum μ h b x hA hW hX,
    condExpEvent_mediatorBridge_stratum_eq_sum μ h (!b) x hA hW hX,
    Finset.mul_sum, Finset.mul_sum]
  have hcancel : ∀ w : 𝒲, (condProbEvent μ {ω | W ω = w} {ω | A ω = !b ∧ X ω = x} /
      condProbEvent μ {ω | W ω = w} {ω | A ω = b ∧ X ω = x}) *
      (h w x * condProbEvent μ {ω | W ω = w} {ω | A ω = b ∧ X ω = x}) =
      h w x * condProbEvent μ {ω | W ω = w} {ω | A ω = !b ∧ X ω = x} := fun w ↦ by
    rw [mul_left_comm, div_mul_cancel₀ _ (hposW w).ne']
  refine ⟨Finset.sum_le_sum fun w _ ↦ ?_, Finset.sum_le_sum fun w _ ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun w' ↦ condProbEvent μ {ω | W ω = w'} {ω | A ω = !b ∧ X ω = x} /
        condProbEvent μ {ω | W ω = w'} {ω | A ω = b ∧ X ω = x}) (Finset.mem_univ w))
      (mul_nonneg (hh w x) (hposW w).le)
    simpa only [outcomeProxyMinRatio_def, mul_assoc, hcancel w] using hmul
  · have hmul := mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun w' ↦ condProbEvent μ {ω | W ω = w'} {ω | A ω = !b ∧ X ω = x} /
        condProbEvent μ {ω | W ω = w'} {ω | A ω = b ∧ X ω = x}) (Finset.mem_univ w))
      (mul_nonneg (hh w x) (hposW w).le)
    simpa only [outcomeProxyMaxRatio_def, mul_assoc, hcancel w] using hmul

/-- Lower bound on $\mathbb{E}[Y^{(1, M^{(0)})}]$ using a mediator proxy $W$. -/
noncomputable def mediationProxyLowerBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (yMin : ℝ) : ℝ :=
  max yMin (∫ ω, outcomeProxyMinRatio μ W A X true (X ω) *
    condExpEvent μ Y {ω' | A ω' = true ∧ X ω' = X ω} ∂μ)
/-- Definitional unfolding of `mediationProxyLowerBound`. -/
theorem mediationProxyLowerBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (yMin : ℝ) :
    mediationProxyLowerBound μ Y W A X yMin =
      max yMin (∫ ω, outcomeProxyMinRatio μ W A X true (X ω) *
        condExpEvent μ Y {ω' | A ω' = true ∧ X ω' = X ω} ∂μ) := by rfl
/-- Upper bound on $\mathbb{E}[Y^{(1, M^{(0)})}]$ using a mediator proxy $W$. -/
noncomputable def mediationProxyUpperBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (yMax : ℝ) : ℝ :=
  min yMax (∫ ω, outcomeProxyMaxRatio μ W A X true (X ω) *
    condExpEvent μ Y {ω' | A ω' = true ∧ X ω' = X ω} ∂μ)
/-- Definitional unfolding of `mediationProxyUpperBound`. -/
theorem mediationProxyUpperBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (yMax : ℝ) :
    mediationProxyUpperBound μ Y W A X yMax =
      min yMax (∫ ω, outcomeProxyMaxRatio μ W A X true (X ω) *
        condExpEvent μ Y {ω' | A ω' = true ∧ X ω' = X ω} ∂μ) := by rfl

section MediationBounds

variable [IsProbabilityMeasure μ] [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ]
  [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] [Finite ℳ]

/-- `mediationProxyLowerBound` bounds $\mathbb{E}[Y^{(1, M^{(0)})}]$ from below under
`IsHiddenMediatorModel`, `IsMediationSequentialIgnorability`, `IsMediatorOutcomeProxy`, and
`HasMediatorBridgeFunction`. -/
theorem mediationProxyLowerBound_le_crossPotentialOutcomeMean [Finite 𝒳] {yMin : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hHasBridge : HasMediatorBridgeFunction μ Y W A X M) (hA : Measurable A)
    (hMpot_meas : ∀ b, Measurable (Mpot b)) (hYmed_meas : ∀ m, Measurable (Ymed true m))
    (hYmed_int : ∀ m, Integrable (Ymed true m) μ)
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = true ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hM : ∀ m, MeasurableSet {ω | M ω = m}) (hyMin : ∀ m ω, yMin ≤ Ymed true m ω)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = true ∧ X ω = x}) :
    mediationProxyLowerBound μ Y W A X yMin ≤
      crossPotentialOutcomeMean μ Ymed Mpot true false := by
  cases nonempty_fintype 𝒳; rcases hasMediatorBridgeFunction_iff.mp hHasBridge with ⟨h, hBridge⟩
  rw [mediationProxyLowerBound_def]; refine max_le ?_ ?_
  · rw [crossPotentialOutcomeMean_def, (by simp : yMin = ∫ _, yMin ∂μ)]
    exact integral_mono (integrable_const yMin)
      (integrable_crossPotentialOutcome true false (hMpot_meas false) hYmed_int)
      fun ω ↦ hyMin (Mpot false ω) ω
  · rw [crossPotentialOutcomeMean_eq_sum_mediatorBridge hModel hSeq hProxy hBridge hA hMpot_meas
      hYmed_meas hYmed_int hW hX hM, integral_comp_eq_sum X hX (fun x ↦
      outcomeProxyMinRatio μ W A X true x * condExpEvent μ Y {ω' | A ω' = true ∧ X ω' = x})]
    refine Finset.sum_le_sum fun x _ ↦ ?_; by_cases hμx : μ {ω | X ω = x} = 0
    · simp [measureReal_def, hμx]
    · rw [condExpEvent_obs_eq_condExpEvent_mediatorBridge hModel hProxy hBridge x hA (hY_int x)
        hW hX hM hμx]
      exact mul_le_mul_of_nonneg_right (condExpEvent_mediatorBridge_ratio_bounds h
        (isMediatorBridgeFunction_iff.mp hBridge).1 true x hA hW hX (hposW · x)).1
        measureReal_nonneg
/-- `mediationProxyUpperBound` bounds $\mathbb{E}[Y^{(1, M^{(0)})}]$ from above under
`IsHiddenMediatorModel`, `IsMediationSequentialIgnorability`, `IsMediatorOutcomeProxy`, and
`HasMediatorBridgeFunction`. -/
theorem crossPotentialOutcomeMean_le_mediationProxyUpperBound [Finite 𝒳] {yMax : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hHasBridge : HasMediatorBridgeFunction μ Y W A X M) (hA : Measurable A)
    (hMpot_meas : ∀ b, Measurable (Mpot b)) (hYmed_meas : ∀ m, Measurable (Ymed true m))
    (hYmed_int : ∀ m, Integrable (Ymed true m) μ)
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = true ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hM : ∀ m, MeasurableSet {ω | M ω = m}) (hyMax : ∀ m ω, Ymed true m ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = true ∧ X ω = x}) :
    crossPotentialOutcomeMean μ Ymed Mpot true false ≤
      mediationProxyUpperBound μ Y W A X yMax := by
  cases nonempty_fintype 𝒳; rcases hasMediatorBridgeFunction_iff.mp hHasBridge with ⟨h, hBridge⟩
  rw [mediationProxyUpperBound_def]; refine le_min ?_ ?_
  · rw [crossPotentialOutcomeMean_def, (by simp : yMax = ∫ _, yMax ∂μ)]
    exact integral_mono (integrable_crossPotentialOutcome true false (hMpot_meas false) hYmed_int)
      (integrable_const yMax) fun ω ↦ hyMax (Mpot false ω) ω
  · rw [crossPotentialOutcomeMean_eq_sum_mediatorBridge hModel hSeq hProxy hBridge hA hMpot_meas
      hYmed_meas hYmed_int hW hX hM, integral_comp_eq_sum X hX (fun x ↦
      outcomeProxyMaxRatio μ W A X true x * condExpEvent μ Y {ω' | A ω' = true ∧ X ω' = x})]
    refine Finset.sum_le_sum fun x _ ↦ ?_; by_cases hμx : μ {ω | X ω = x} = 0
    · simp [measureReal_def, hμx]
    · rw [condExpEvent_obs_eq_condExpEvent_mediatorBridge hModel hProxy hBridge x hA (hY_int x)
        hW hX hM hμx]
      exact mul_le_mul_of_nonneg_right (condExpEvent_mediatorBridge_ratio_bounds h
        (isMediatorBridgeFunction_iff.mp hBridge).1 true x hA hW hX (hposW · x)).2
        measureReal_nonneg
/-- Two-sided partial identification bounds for the cross-world mediation parameter
$\mathbb{E}[Y^{(1, M^{(0)})}]$ using a mediator proxy $W$. -/
theorem mediationProxy_crossPotentialOutcomeMean_bounds [Finite 𝒳] {yMin yMax : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hHasBridge : HasMediatorBridgeFunction μ Y W A X M) (hA : Measurable A)
    (hMpot_meas : ∀ b, Measurable (Mpot b)) (hYmed_meas : ∀ m, Measurable (Ymed true m))
    (hYmed_int : ∀ m, Integrable (Ymed true m) μ)
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = true ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hM : ∀ m, MeasurableSet {ω | M ω = m}) (hyMin : ∀ m ω, yMin ≤ Ymed true m ω)
    (hyMax : ∀ m ω, Ymed true m ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = true ∧ X ω = x}) :
    mediationProxyLowerBound μ Y W A X yMin ≤ crossPotentialOutcomeMean μ Ymed Mpot true false ∧
      crossPotentialOutcomeMean μ Ymed Mpot true false ≤
        mediationProxyUpperBound μ Y W A X yMax :=
  ⟨mediationProxyLowerBound_le_crossPotentialOutcomeMean hModel hSeq hProxy hHasBridge hA
      hMpot_meas hYmed_meas hYmed_int hY_int hW hX hM hyMin hposW,
    crossPotentialOutcomeMean_le_mediationProxyUpperBound hModel hSeq hProxy hHasBridge hA
      hMpot_meas hYmed_meas hYmed_int hY_int hW hX hM hyMax hposW⟩
/-- Two-sided partial identification bounds for the natural indirect effect (NIE) combining
point identification of $\mathbb{E}[Y^{(1, M^{(1)})}]$ via the g-formula with the mediator-proxy
bounds on $\mathbb{E}[Y^{(1, M^{(0)})}]$. -/
theorem mediationProxy_naturalIndirectEffect_bounds [Fintype 𝒳] {yMin yMax : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hHasBridge : HasMediatorBridgeFunction μ Y W A X M) (hA : Measurable A)
    (hMpot_meas : ∀ b, Measurable (Mpot b)) (hYmed_meas : ∀ m, Measurable (Ymed true m))
    (hYmed_int : ∀ m, Integrable (Ymed true m) μ)
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = true ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hM : ∀ m, MeasurableSet {ω | M ω = m}) (hyMin : ∀ m ω, yMin ≤ Ymed true m ω)
    (hyMax : ∀ m ω, Ymed true m ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = true ∧ X ω = x}) :
    (∑ x : 𝒳, condExpEvent μ Y {ω | A ω = true ∧ X ω = x} * μ.real {ω | X ω = x}) -
        mediationProxyUpperBound μ Y W A X yMax ≤
      Papers.arxiv_2304_04374.naturalIndirectEffect μ Ymed Mpot ∧
    Papers.arxiv_2304_04374.naturalIndirectEffect μ Ymed Mpot ≤
      (∑ x : 𝒳, condExpEvent μ Y {ω | A ω = true ∧ X ω = x} * μ.real {ω | X ω = x}) -
        mediationProxyLowerBound μ Y W A X yMin := by
  have h11 := crossPotentialOutcomeMean_self_eq_gFormula hModel hSeq true hA hMpot_meas
    hYmed_meas hYmed_int hY_int hX hM
  have h10 := mediationProxy_crossPotentialOutcomeMean_bounds hModel hSeq hProxy hHasBridge hA
    hMpot_meas hYmed_meas hYmed_int hY_int hW hX hM hyMin hyMax hposW
  rw [Papers.arxiv_2304_04374.naturalIndirectEffect_def, h11]
  exact ⟨sub_le_sub_left h10.2 _, sub_le_sub_left h10.1 _⟩
/-- Two-sided partial identification bounds for the natural direct effect (NDE) combining
the mediator-proxy bounds on $\mathbb{E}[Y^{(1, M^{(0)})}]$ with point identification of
$\mathbb{E}[Y^{(0, M^{(0)})}]$ via the g-formula. -/
theorem mediationProxy_naturalDirectEffect_bounds [Fintype 𝒳] {yMin yMax : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hSeq : IsMediationSequentialIgnorability μ Ymed Mpot A X)
    (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hHasBridge : HasMediatorBridgeFunction μ Y W A X M) (hA : Measurable A)
    (hMpot_meas : ∀ b, Measurable (Mpot b)) (hYmed_meas : ∀ a m, Measurable (Ymed a m))
    (hYmed_int : ∀ a m, Integrable (Ymed a m) μ)
    (hY_int : ∀ a x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hM : ∀ m, MeasurableSet {ω | M ω = m}) (hyMin : ∀ m ω, yMin ≤ Ymed true m ω)
    (hyMax : ∀ m ω, Ymed true m ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = true ∧ X ω = x}) :
    mediationProxyLowerBound μ Y W A X yMin -
        (∑ x : 𝒳, condExpEvent μ Y {ω | A ω = false ∧ X ω = x} * μ.real {ω | X ω = x}) ≤
      Papers.arxiv_2304_04374.naturalDirectEffect μ Ymed Mpot ∧
    Papers.arxiv_2304_04374.naturalDirectEffect μ Ymed Mpot ≤
      mediationProxyUpperBound μ Y W A X yMax -
        (∑ x : 𝒳, condExpEvent μ Y {ω | A ω = false ∧ X ω = x} * μ.real {ω | X ω = x}) := by
  have h00 := crossPotentialOutcomeMean_self_eq_gFormula hModel hSeq false hA hMpot_meas
    (hYmed_meas false) (hYmed_int false) (hY_int false) hX hM
  have h10 := mediationProxy_crossPotentialOutcomeMean_bounds hModel hSeq hProxy hHasBridge hA
    hMpot_meas (hYmed_meas true) (hYmed_int true) (hY_int true) hW hX hM hyMin hyMax hposW
  rw [Papers.arxiv_2304_04374.naturalDirectEffect_def, h00]
  exact ⟨sub_le_sub_right h10.1 _, sub_le_sub_right h10.2 _⟩

end MediationBounds

end MediationAnalysis

end
end Papers.arxiv_2304_04374
