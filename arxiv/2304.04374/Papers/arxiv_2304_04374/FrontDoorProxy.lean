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

public import Papers.arxiv_2304_04374.MediationProxy

/-!
# Partial Identification of ATE in the Front-Door Model (`arXiv:2304.04374v1`)

This module formalizes Subsection 4.2 (, , and
, `main.tex` lines 508--585 and Appendix lines 1004--1033) of *Partial
Identification of Causal Effects Using Proxy Variables* (`arXiv:2304.04374v1`) by AmirEmad
Ghassami, Yunshu Zhang, Ilya Shpitser, and Eric Tchetgen Tchetgen under standard Lean axioms.

## Main declarations

- Front-door unconfoundedness and bridge function predicates: `IsFrontDoorPairwiseUnconfounded`,
  `IsFrontDoorUnconfounded`,
  `IsFrontDoorBridgeFunction`, `HasFrontDoorBridgeFunction`.
- Front-door and bridge representations of $\mathbb{E}[Y^{(A=a)}]$:
  `marginalPotentialOutcomeMean_eq_frontDoorFormula`,
  `marginalPotentialOutcomeMean_eq_sum_frontDoorBridge`.
- Partial identification bounds ( and ATE corollary):
  `frontDoorProxyLowerBound`, `frontDoorProxyUpperBound`,
  `frontDoorProxyLowerBound_le_marginalPotentialOutcomeMean`,
  `marginalPotentialOutcomeMean_le_frontDoorProxyUpperBound`,
  `frontDoorProxy_marginalPotentialOutcomeMean_bounds`,
  `frontDoorProxy_averageTreatmentEffect_bounds`.

## Formalization Notes

- Verbatim Assumption  (`IsFrontDoorPairwiseUnconfounded`) states
  $M^{(a)} \perp\!\!\!\perp A \mid X$, $Y^{(m)} \perp\!\!\!\perp M \mid (A, X)$, and
  $Y^{(a, m)} = Y^{(m)}$. Deriving the front-door decomposition (Appendix line 1009) and
  Theorem  additionally requires cross-world conditional independence
  $Y^{(m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$ (`IsFrontDoorUnconfounded`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2304_04374

public section

section FrontDoorModel

variable {Ω ℳ 𝒲 𝒳 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ymed : Bool → ℳ → Ω → ℝ} {Y : Ω → ℝ} {Mpot : Bool → Ω → ℳ} {M : Ω → ℳ}
  {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳}

/-- Pairwise conditional independence and no-direct-effect conditions for the front-door model:
(i) $M^{(a)} \perp\!\!\!\perp A \mid X$, (ii) $Y^{(m)} \perp\!\!\!\perp M \mid (A, X)$, and
no direct effect $Y^{(a, m)} = Y^{(m)}$. -/
@[ext]
structure IsFrontDoorPairwiseUnconfounded [MeasurableSpace ℳ] (μ : Measure Ω)
    (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) (M : Ω → ℳ)
    (A : Ω → Bool) (X : Ω → 𝒳) : Prop where
  /-- (i) $M^{(a)} \perp\!\!\!\perp A \mid X$ for all $a$. -/
  condIndep_mediator_treatment : ∀ a : Bool, CondIndepGiven μ (Mpot a) A X
  /-- (ii) $Y^{(m)} \perp\!\!\!\perp M \mid (A, X)$ for all $m$. -/
  condIndep_outcome_obsMediator : ∀ m : ℳ,
    CondIndepGiven μ (mediatorOnlyPotentialOutcome Ymed A m) M (fun ω ↦ (A ω, X ω))
  /-- Absence of direct treatment effect on outcome: $Y^{(a, m)} = Y^{(m)}$. -/
  no_direct_effect : ∀ (a : Bool) (m : ℳ) (ω : Ω),
    Ymed a m ω = mediatorOnlyPotentialOutcome Ymed A m ω

/-- Front-door unconfoundedness augmenting `IsFrontDoorPairwiseUnconfounded` with cross-world
mediator conditional independence $Y^{(m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$. -/
@[ext]
structure IsFrontDoorUnconfounded [MeasurableSpace ℳ] (μ : Measure Ω)
    (Ymed : Bool → ℳ → Ω → ℝ) (Mpot : Bool → Ω → ℳ) (M : Ω → ℳ)
    (A : Ω → Bool) (X : Ω → 𝒳) : Prop
    extends IsFrontDoorPairwiseUnconfounded μ Ymed Mpot M A X where
  /-- Cross-world conditional independence $Y^{(m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$. -/
  condIndep_outcome_counterfactual_mediator : ∀ (a : Bool) (m : ℳ),
    CondIndepGiven μ (mediatorOnlyPotentialOutcome Ymed A m) (Mpot a) (fun ω ↦ (A ω, X ω))

/-- Non-negative front-door bridge function $h(W, A, X)$ satisfying
$\mathbb{E}[Y \mid A = a, X = x, M = m] = \mathbb{E}[h(W, a, X) \mid A = a, X = x, M = m]$. -/
def IsFrontDoorBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) (h : 𝒲 → Bool → 𝒳 → ℝ) : Prop :=
  IsOutcomeBridgeFunction μ Y W A X M h

/-- Definitional unfolding of `IsFrontDoorBridgeFunction`. -/
theorem isFrontDoorBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) (h : 𝒲 → Bool → 𝒳 → ℝ) :
    IsFrontDoorBridgeFunction μ Y W A X M h = IsOutcomeBridgeFunction μ Y W A X M h := by rfl

/-- Characterization of `IsFrontDoorBridgeFunction`. -/
@[simp, grind =] theorem isFrontDoorBridgeFunction_iff {h : 𝒲 → Bool → 𝒳 → ℝ} :
    IsFrontDoorBridgeFunction μ Y W A X M h ↔ (∀ w a x, 0 ≤ h w a x) ∧
      ∀ a x m, condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ M ω = m} =
        condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ M ω = m} := by
  rw [isFrontDoorBridgeFunction_def, isOutcomeBridgeFunction_iff]

/-- Existence of a non-negative front-door bridge function. -/
def HasFrontDoorBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) : Prop :=
  ∃ h : 𝒲 → Bool → 𝒳 → ℝ, IsFrontDoorBridgeFunction μ Y W A X M h

/-- Definitional unfolding of `HasFrontDoorBridgeFunction`. -/
theorem hasFrontDoorBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (M : Ω → ℳ) :
    HasFrontDoorBridgeFunction μ Y W A X M =
      ∃ h : 𝒲 → Bool → 𝒳 → ℝ, IsFrontDoorBridgeFunction μ Y W A X M h := by rfl

/-- Characterization of `HasFrontDoorBridgeFunction`. -/
@[simp, grind =] theorem hasFrontDoorBridgeFunction_iff :
    HasFrontDoorBridgeFunction μ Y W A X M ↔
      ∃ h : 𝒲 → Bool → 𝒳 → ℝ, IsFrontDoorBridgeFunction μ Y W A X M h := Iff.rfl

omit [MeasurableSpace Ω] in
private theorem set_pair_eq_inter {α β : Type*} (U : Ω → α) (V : Ω → β) (a : α) (b : β) :
    {ω | (U ω, V ω) = (a, b)} = {ω | U ω = a ∧ V ω = b} := by ext ω; simp

private theorem marginalPotentialOutcomeMean_eq_indicator_add_setIntegral
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (a : Bool) (hA : Measurable A)
    (hYa_int : Integrable (composedPotentialOutcome Ymed Mpot a) μ) :
    marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a =
      (∫ ω, {ω' | A ω' = a}.indicator Y ω ∂μ) +
        (∫ ω in {ω | A ω = !a}, composedPotentialOutcome Ymed Mpot a ω ∂μ) := by
  have hA_set : ∀ b, MeasurableSet {ω | A ω = b} := fun b ↦ hA (measurableSet_singleton b)
  rw [marginalPotentialOutcomeMean_def, integral_eq_sum_fibers A hA_set hYa_int]
  have hsum_bool : (∑ b : Bool, ∫ ω in {ω | A ω = b}, composedPotentialOutcome Ymed Mpot a ω ∂μ) =
      (∫ ω in {ω | A ω = a}, composedPotentialOutcome Ymed Mpot a ω ∂μ) +
        (∫ ω in {ω | A ω = !a}, composedPotentialOutcome Ymed Mpot a ω ∂μ) := by
    cases a <;> simp [add_comm]
  rw [hsum_bool, integral_indicator (hA_set a)]; congr 1
  exact setIntegral_congr_fun (hA_set a) fun ω hω ↦ hModel.composedPotentialOutcome_eq ω a hω

/-- Front-door decomposition of the marginal potential outcome mean $\mathbb{E}[Y^{(A=a)}]$ into
the observed arm integral $\mathbb{E}[I(A=a)Y]$ and the counterfactual front-door sum. -/
theorem marginalPotentialOutcomeMean_eq_frontDoorFormula [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [Fintype ℳ] [Fintype 𝒳]
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X)
    (hFD : IsFrontDoorUnconfounded μ Ymed Mpot M A X) (a : Bool) (hA : Measurable A)
    (hMpot_meas : Measurable (Mpot a)) (hM_meas : Measurable M)
    (hYmed_meas : ∀ m, Measurable (mediatorOnlyPotentialOutcome Ymed A m))
    (hYa_int : Integrable (composedPotentialOutcome Ymed Mpot a) μ)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a =
      (∫ ω, {ω' | A ω' = a}.indicator Y ω ∂μ) +
        ∑ x : 𝒳, (∑ m : ℳ, condExpEvent μ Y {ω | A ω = !a ∧ X ω = x ∧ M ω = m} *
          condProbEvent μ {ω | M ω = m} {ω | A ω = a ∧ X ω = x}) *
            μ.real {ω | A ω = !a ∧ X ω = x} := by
  have hA_set : ∀ b, MeasurableSet {ω | A ω = b} := fun b ↦ hA (measurableSet_singleton b)
  rw [marginalPotentialOutcomeMean_eq_indicator_add_setIntegral hModel a hA hYa_int]; congr 1
  have hMpot_set : ∀ m, MeasurableSet {ω | Mpot a ω = m} :=
    fun m ↦ hMpot_meas (measurableSet_singleton m)
  have hM_set : ∀ m, MeasurableSet {ω | M ω = m} := fun m ↦ hM_meas (measurableSet_singleton m)
  have hXM : ∀ p : 𝒳 × ℳ, MeasurableSet {ω | (X ω, Mpot a ω) = p} := fun ⟨x, m⟩ ↦ by
    rw [set_pair_eq_inter]; exact (hX x).inter (hMpot_set m)
  rw [setIntegral_eq_sum_fibers (fun ω ↦ (X ω, Mpot a ω)) hXM (hA_set (!a)) hYa_int.integrableOn,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinter_axm : {ω | A ω = !a} ∩ {ω | (X ω, Mpot a ω) = (x, m)} =
      {ω | A ω = !a ∧ X ω = x} ∩ {ω | Mpot a ω = m} := by ext ω; simp [and_assoc]
  rw [hinter_axm]
  have hs_nax : MeasurableSet {ω | A ω = !a ∧ X ω = x} := (hA_set (!a)).inter (hX x)
  have hcongr_ym : ∫ ω in {ω | A ω = !a ∧ X ω = x} ∩ {ω | Mpot a ω = m},
        composedPotentialOutcome Ymed Mpot a ω ∂μ =
      ∫ ω in {ω | A ω = !a ∧ X ω = x} ∩ {ω | Mpot a ω = m},
        mediatorOnlyPotentialOutcome Ymed A m ω ∂μ :=
    setIntegral_congr_fun (hs_nax.inter (hMpot_set m)) fun ω hω ↦ by
      rw [composedPotentialOutcome_def, hω.2, hFD.no_direct_effect a m ω]
  rw [hcongr_ym, ← condExpEvent_mul_measureReal (mediatorOnlyPotentialOutcome Ymed A m),
    ← condProbEvent_mul_measureReal μ {ω | Mpot a ω = m} hs_nax, ← mul_assoc]
  by_cases hμ_nax : μ {ω | A ω = !a ∧ X ω = x} = 0
  · simp [measureReal_def, hμ_nax]
  · congr 1
    have hμx : μ {ω | X ω = x} ≠ 0 :=
      fun hzero ↦ hμ_nax (measure_mono_null (fun _ hω ↦ hω.2) hzero)
    have hprob_na := condProbEvent_eq_of_condIndepGiven
      (hFD.condIndep_mediator_treatment a) hA x (hX x)
      (measurableSet_singleton m) (measurableSet_singleton (!a))
      (hModel.positivity_treatment (!a) x hμx).ne'
    have hinter_nax : {ω | X ω = x} ∩ A ⁻¹' {!a} = {ω | A ω = !a ∧ X ω = x} := by
      ext ω; simp [and_comm]
    rw [hinter_nax] at hprob_na
    have hprob_eq : condProbEvent μ {ω | Mpot a ω = m} {ω | A ω = !a ∧ X ω = x} =
        condProbEvent μ {ω | M ω = m} {ω | A ω = a ∧ X ω = x} :=
      hprob_na.trans (condProbEvent_potentialMediator_eq_obs hModel
        (hFD.condIndep_mediator_treatment a) m x hA (hX x) hμx)
    rw [hprob_eq]; congr 1
    have hNAX : MeasurableSet {ω | (A ω, X ω) = (!a, x)} := by
      rw [set_pair_eq_inter]; exact hs_nax
    have hpos_mpot : condProbEvent μ (Mpot a ⁻¹' {m}) {ω | (A ω, X ω) = (!a, x)} ≠ 0 := by
      rw [set_pair_eq_inter]
      change condProbEvent μ {ω | Mpot a ω = m} {ω | A ω = !a ∧ X ω = x} ≠ 0
      rw [hprob_eq]; exact (hModel.condProbEvent_mediator_pos m a x (hX x) hμx).ne'
    have hstep1 := condExpEvent_eq_of_condIndepGiven
      (hFD.condIndep_outcome_counterfactual_mediator a m)
      (hYmed_meas m) hMpot_meas (!a, x) hNAX (measurableSet_singleton m) hpos_mpot
    have hpos_m_na : condProbEvent μ (M ⁻¹' {m}) {ω | (A ω, X ω) = (!a, x)} ≠ 0 := by
      rw [set_pair_eq_inter]; exact (hModel.condProbEvent_mediator_pos m (!a) x (hX x) hμx).ne'
    have hstep2 := condExpEvent_eq_of_condIndepGiven (hFD.condIndep_outcome_obsMediator m)
      (hYmed_meas m) hM_meas (!a, x) hNAX (measurableSet_singleton m) hpos_m_na
    rw [set_pair_eq_inter] at hstep1 hstep2
    have hinter_m : {ω | A ω = !a ∧ X ω = x} ∩ (M ⁻¹' {m}) =
        {ω | A ω = !a ∧ X ω = x ∧ M ω = m} := by ext ω; simp [and_assoc]
    rw [hinter_m] at hstep2
    have hs_naxm : MeasurableSet {ω | A ω = !a ∧ X ω = x ∧ M ω = m} :=
      (hA_set (!a)).inter ((hX x).inter (hM_set m))
    exact hstep1.trans (hstep2.symm.trans
      (condExpEvent_congr_on hs_naxm fun ω hω ↦ hModel.mediatorOnlyPotentialOutcome_eq ω m hω.2.2))

/-- Front-door bridge representation of the marginal potential outcome mean
$\mathbb{E}[Y^{(A=a)}] = \mathbb{E}[I(A=a)Y] + \sum_x \mathbb{E}[h(W, 1-a, X) \mid A = a, X = x]
\mu.\mathrm{real}\{A = 1-a \land X = x\}$ under `IsHiddenMediatorModel`, `IsMediatorOutcomeProxy`,
`IsFrontDoorUnconfounded`, and `IsFrontDoorBridgeFunction`. -/
theorem marginalPotentialOutcomeMean_eq_sum_frontDoorBridge [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Finite 𝒲] [Fintype 𝒳] [Finite ℳ] {h : 𝒲 → Bool → 𝒳 → ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hFD : IsFrontDoorUnconfounded μ Ymed Mpot M A X)
    (hBridge : IsFrontDoorBridgeFunction μ Y W A X M h) (a : Bool) (hA : Measurable A)
    (hMpot_meas : Measurable (Mpot a)) (hM_meas : Measurable M)
    (hYmed_meas : ∀ m, Measurable (mediatorOnlyPotentialOutcome Ymed A m))
    (hYa_int : Integrable (composedPotentialOutcome Ymed Mpot a) μ)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a =
      (∫ ω, {ω' | A ω' = a}.indicator Y ω ∂μ) +
        ∑ x : 𝒳, condExpEvent μ (fun ω ↦ h (W ω) (!a) (X ω)) {ω | A ω = a ∧ X ω = x} *
          μ.real {ω | A ω = !a ∧ X ω = x} := by
  cases nonempty_fintype 𝒲; cases nonempty_fintype ℳ
  have hM : ∀ m, MeasurableSet {ω | M ω = m} := fun m ↦ hM_meas (measurableSet_singleton m)
  have hWX : ∀ p : 𝒲 × 𝒳, MeasurableSet {ω | (W ω, X ω) = p} := fun ⟨w, x'⟩ ↦ by
    rw [set_pair_eq_inter]; exact (hW w).inter (hX x')
  rw [marginalPotentialOutcomeMean_eq_frontDoorFormula hModel hFD a hA hMpot_meas hM_meas
    hYmed_meas hYa_int hX]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hμ_nax : μ {ω | A ω = !a ∧ X ω = x} = 0
  · simp [measureReal_def, hμ_nax]
  · congr 1
    have hμx : μ {ω | X ω = x} ≠ 0 :=
      fun hzero ↦ hμ_nax (measure_mono_null (fun _ hω ↦ hω.2) hzero)
    have hs_ax : MeasurableSet {ω | A ω = a ∧ X ω = x} :=
      (hA (measurableSet_singleton a)).inter (hX x)
    rw [condExpEvent_eq_sum_fibers M hM hs_ax
      (integrable_comp_of_finite (fun ω ↦ (W ω, X ω)) hWX (fun p ↦ h p.1 (!a) p.2))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hinter : {ω | A ω = a ∧ X ω = x} ∩ {ω | M ω = m} =
        {ω | A ω = a ∧ X ω = x ∧ M ω = m} := by ext ω; simp [and_assoc]
    rw [hinter, (isFrontDoorBridgeFunction_iff.mp hBridge).2 (!a) x m]; congr 1
    rw [← condExpEvent_mediatorBridge_eq_given_arm hModel hProxy (fun w x' ↦ h w (!a) x')
      (!a) x m hA hW hX hM hμx,
      ← condExpEvent_mediatorBridge_eq_given_arm hModel hProxy (fun w x' ↦ h w (!a) x')
      a x m hA hW hX hM hμx]

/-- Lower bound on $\mathbb{E}[Y^{(A=a)}]$ in the front-door model with an unobserved mediator and
proxy $W$. -/
noncomputable def frontDoorProxyLowerBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) : ℝ :=
  (∫ ω, {ω' | A ω' = a}.indicator Y ω ∂μ) +
    max (yMin * μ.real {ω | A ω = !a})
      (∫ ω, {ω' | A ω' = !a}.indicator
        (fun ω' ↦ outcomeProxyMinRatio μ W A X (!a) (X ω') * Y ω') ω ∂μ)

/-- Definitional unfolding of `frontDoorProxyLowerBound`. -/
theorem frontDoorProxyLowerBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) :
    frontDoorProxyLowerBound μ Y W A X a yMin =
      (∫ ω, {ω' | A ω' = a}.indicator Y ω ∂μ) +
        max (yMin * μ.real {ω | A ω = !a})
          (∫ ω, {ω' | A ω' = !a}.indicator
            (fun ω' ↦ outcomeProxyMinRatio μ W A X (!a) (X ω') * Y ω') ω ∂μ) := by rfl

/-- Upper bound on $\mathbb{E}[Y^{(A=a)}]$ in the front-door model with an unobserved mediator and
proxy $W$. -/
noncomputable def frontDoorProxyUpperBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) : ℝ :=
  (∫ ω, {ω' | A ω' = a}.indicator Y ω ∂μ) +
    min (yMax * μ.real {ω | A ω = !a})
      (∫ ω, {ω' | A ω' = !a}.indicator
        (fun ω' ↦ outcomeProxyMaxRatio μ W A X (!a) (X ω') * Y ω') ω ∂μ)

/-- Definitional unfolding of `frontDoorProxyUpperBound`. -/
theorem frontDoorProxyUpperBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) :
    frontDoorProxyUpperBound μ Y W A X a yMax =
      (∫ ω, {ω' | A ω' = a}.indicator Y ω ∂μ) +
        min (yMax * μ.real {ω | A ω = !a})
          (∫ ω, {ω' | A ω' = !a}.indicator
            (fun ω' ↦ outcomeProxyMaxRatio μ W A X (!a) (X ω') * Y ω') ω ∂μ) := by rfl

private theorem integral_indicator_mul_eq_sum [IsFiniteMeasure μ] [Fintype 𝒳]
    (r : 𝒳 → ℝ) (b : Bool) (hA : Measurable A) (hY : Integrable Y μ)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    (∫ ω, {ω' | A ω' = b}.indicator (fun ω' ↦ r (X ω') * Y ω') ω ∂μ) =
      ∑ x : 𝒳, (r x * condExpEvent μ Y {ω | A ω = b ∧ X ω = x}) *
        μ.real {ω | A ω = b ∧ X ω = x} := by
  classical
  have hs : ∀ x, MeasurableSet {ω | A ω = b ∧ X ω = x} :=
    fun x ↦ (hA (measurableSet_singleton b)).inter (hX x)
  have hsum : (fun ω ↦ {ω' | A ω' = b}.indicator (fun ω' ↦ r (X ω') * Y ω') ω) =
      fun ω ↦ ∑ x : 𝒳, {ω' | A ω' = b ∧ X ω' = x}.indicator (fun ω' ↦ r x * Y ω') ω := by
    ext ω; by_cases hb : A ω = b <;> simp [hb, Set.indicator_apply]
  rw [hsum, integral_finsetSum Finset.univ fun x _ ↦ (hY.const_mul (r x)).indicator (hs x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator (hs x), integral_const_mul,
    ← condExpEvent_mul_measureReal Y {ω | A ω = b ∧ X ω = x}]; ring

/-- `frontDoorProxyLowerBound` bounds $\mathbb{E}[Y^{(A=a)}]$ from below under
`IsHiddenMediatorModel`, `IsMediatorOutcomeProxy`, `IsFrontDoorUnconfounded`, and
`HasFrontDoorBridgeFunction`. -/
theorem frontDoorProxyLowerBound_le_marginalPotentialOutcomeMean [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite ℳ] {yMin : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hFD : IsFrontDoorUnconfounded μ Ymed Mpot M A X)
    (hHasBridge : HasFrontDoorBridgeFunction μ Y W A X M) (a : Bool) (hA : Measurable A)
    (hMpot_meas : Measurable (Mpot a)) (hM_meas : Measurable M)
    (hYmed_meas : ∀ m, Measurable (mediatorOnlyPotentialOutcome Ymed A m))
    (hYa_int : Integrable (composedPotentialOutcome Ymed Mpot a) μ) (hY_int : Integrable Y μ)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hyMin : ∀ ω, yMin ≤ composedPotentialOutcome Ymed Mpot a ω)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x}) :
    frontDoorProxyLowerBound μ Y W A X a yMin ≤
      marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a := by
  cases nonempty_fintype 𝒳; rcases hasFrontDoorBridgeFunction_iff.mp hHasBridge with ⟨h, hBridge⟩
  have hM : ∀ m, MeasurableSet {ω | M ω = m} := fun m ↦ hM_meas (measurableSet_singleton m)
  have hsplit := marginalPotentialOutcomeMean_eq_indicator_add_setIntegral hModel a hA hYa_int
  rw [frontDoorProxyLowerBound_def, hsplit]; refine add_le_add le_rfl (max_le ?_ ?_)
  · rw [(by rw [setIntegral_const, smul_eq_mul, mul_comm] :
      yMin * μ.real {ω | A ω = !a} = ∫ _ in {ω | A ω = !a}, yMin ∂μ)]
    exact integral_mono (integrable_const yMin) hYa_int.integrableOn hyMin
  · have hcf_eq : (∫ ω in {ω | A ω = !a}, composedPotentialOutcome Ymed Mpot a ω ∂μ) =
        ∑ x : 𝒳, condExpEvent μ (fun ω ↦ h (W ω) (!a) (X ω)) {ω | A ω = a ∧ X ω = x} *
          μ.real {ω | A ω = !a ∧ X ω = x} := by
      linarith [hsplit, marginalPotentialOutcomeMean_eq_sum_frontDoorBridge hModel hProxy hFD
        hBridge a hA hMpot_meas hM_meas hYmed_meas hYa_int hW hX]
    rw [hcf_eq, integral_indicator_mul_eq_sum (outcomeProxyMinRatio μ W A X (!a)) (!a) hA hY_int hX]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hOutBridge : IsOutcomeBridgeFunction μ Y W A X M h := by
      rwa [← isFrontDoorBridgeFunction_def]
    rw [condExpEvent_eq_condExpEvent_outcomeBridge hOutBridge (!a) x hA
      (integrable_cond hY_int _) hW hX hM]
    simpa only [Bool.not_not] using (condExpEvent_mediatorBridge_ratio_bounds
      (fun w x' ↦ h w (!a) x') (fun w x' ↦ (isFrontDoorBridgeFunction_iff.mp hBridge).1 w (!a) x')
      (!a) x hA hW hX (hposW · x)).1

/-- `frontDoorProxyUpperBound` bounds $\mathbb{E}[Y^{(A=a)}]$ from above under
`IsHiddenMediatorModel`, `IsMediatorOutcomeProxy`, `IsFrontDoorUnconfounded`, and
`HasFrontDoorBridgeFunction`. -/
theorem marginalPotentialOutcomeMean_le_frontDoorProxyUpperBound [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite ℳ] {yMax : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hFD : IsFrontDoorUnconfounded μ Ymed Mpot M A X)
    (hHasBridge : HasFrontDoorBridgeFunction μ Y W A X M) (a : Bool) (hA : Measurable A)
    (hMpot_meas : Measurable (Mpot a)) (hM_meas : Measurable M)
    (hYmed_meas : ∀ m, Measurable (mediatorOnlyPotentialOutcome Ymed A m))
    (hYa_int : Integrable (composedPotentialOutcome Ymed Mpot a) μ) (hY_int : Integrable Y μ)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hyMax : ∀ ω, composedPotentialOutcome Ymed Mpot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x}) :
    marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a ≤
      frontDoorProxyUpperBound μ Y W A X a yMax := by
  cases nonempty_fintype 𝒳; rcases hasFrontDoorBridgeFunction_iff.mp hHasBridge with ⟨h, hBridge⟩
  have hM : ∀ m, MeasurableSet {ω | M ω = m} := fun m ↦ hM_meas (measurableSet_singleton m)
  have hsplit := marginalPotentialOutcomeMean_eq_indicator_add_setIntegral hModel a hA hYa_int
  rw [frontDoorProxyUpperBound_def, hsplit]; refine add_le_add le_rfl (le_min ?_ ?_)
  · rw [(by rw [setIntegral_const, smul_eq_mul, mul_comm] :
      yMax * μ.real {ω | A ω = !a} = ∫ _ in {ω | A ω = !a}, yMax ∂μ)]
    exact integral_mono hYa_int.integrableOn (integrable_const yMax) hyMax
  · have hcf_eq : (∫ ω in {ω | A ω = !a}, composedPotentialOutcome Ymed Mpot a ω ∂μ) =
        ∑ x : 𝒳, condExpEvent μ (fun ω ↦ h (W ω) (!a) (X ω)) {ω | A ω = a ∧ X ω = x} *
          μ.real {ω | A ω = !a ∧ X ω = x} := by
      linarith [hsplit, marginalPotentialOutcomeMean_eq_sum_frontDoorBridge hModel hProxy hFD
        hBridge a hA hMpot_meas hM_meas hYmed_meas hYa_int hW hX]
    rw [hcf_eq, integral_indicator_mul_eq_sum (outcomeProxyMaxRatio μ W A X (!a)) (!a) hA hY_int hX]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hOutBridge : IsOutcomeBridgeFunction μ Y W A X M h := by
      rwa [← isFrontDoorBridgeFunction_def]
    rw [condExpEvent_eq_condExpEvent_outcomeBridge hOutBridge (!a) x hA
      (integrable_cond hY_int _) hW hX hM]
    simpa only [Bool.not_not] using (condExpEvent_mediatorBridge_ratio_bounds
      (fun w x' ↦ h w (!a) x') (fun w x' ↦ (isFrontDoorBridgeFunction_iff.mp hBridge).1 w (!a) x')
      (!a) x hA hW hX (hposW · x)).2

/-- Two-sided partial identification bounds for the marginal potential outcome mean
$\mathbb{E}[Y^{(A=a)}]$ in the front-door model with an unobserved mediator and proxy $W$. -/
theorem frontDoorProxy_marginalPotentialOutcomeMean_bounds [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite ℳ] {yMin yMax : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hFD : IsFrontDoorUnconfounded μ Ymed Mpot M A X)
    (hHasBridge : HasFrontDoorBridgeFunction μ Y W A X M) (a : Bool) (hA : Measurable A)
    (hMpot_meas : Measurable (Mpot a)) (hM_meas : Measurable M)
    (hYmed_meas : ∀ m, Measurable (mediatorOnlyPotentialOutcome Ymed A m))
    (hYa_int : Integrable (composedPotentialOutcome Ymed Mpot a) μ) (hY_int : Integrable Y μ)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hyMin : ∀ ω, yMin ≤ composedPotentialOutcome Ymed Mpot a ω)
    (hyMax : ∀ ω, composedPotentialOutcome Ymed Mpot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x}) :
    frontDoorProxyLowerBound μ Y W A X a yMin ≤
        marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a ∧
      marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a ≤
        frontDoorProxyUpperBound μ Y W A X a yMax :=
  ⟨frontDoorProxyLowerBound_le_marginalPotentialOutcomeMean hModel hProxy hFD hHasBridge a
      hA hMpot_meas hM_meas hYmed_meas hYa_int hY_int hW hX hyMin hposW,
    marginalPotentialOutcomeMean_le_frontDoorProxyUpperBound hModel hProxy hFD hHasBridge a
      hA hMpot_meas hM_meas hYmed_meas hYa_int hY_int hW hX hyMax hposW⟩

/-- Two-sided partial identification bounds for the average treatment effect
$\mathbb{E}[Y^{(A=1)}] - \mathbb{E}[Y^{(A=0)}]$ in the front-door model with an unobserved
mediator and proxy $W$, combining the front-door potential outcome mean bounds at arms
$a = 1$ and $a = 0$. -/
theorem frontDoorProxy_averageTreatmentEffect_bounds [IsFiniteMeasure μ]
    [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite ℳ] {yMin yMax : ℝ}
    (hModel : IsHiddenMediatorModel μ Ymed Y Mpot M A X) (hProxy : IsMediatorOutcomeProxy μ W A X M)
    (hFD : IsFrontDoorUnconfounded μ Ymed Mpot M A X)
    (hHasBridge : HasFrontDoorBridgeFunction μ Y W A X M) (hA : Measurable A)
    (hMpot_meas : ∀ a, Measurable (Mpot a)) (hM_meas : Measurable M)
    (hYmed_meas : ∀ m, Measurable (mediatorOnlyPotentialOutcome Ymed A m))
    (hYa_int : ∀ a, Integrable (composedPotentialOutcome Ymed Mpot a) μ) (hY_int : Integrable Y μ)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hyMin : ∀ a ω, yMin ≤ composedPotentialOutcome Ymed Mpot a ω)
    (hyMax : ∀ a ω, composedPotentialOutcome Ymed Mpot a ω ≤ yMax)
    (hposW : ∀ a w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    frontDoorProxyLowerBound μ Y W A X true yMin - frontDoorProxyUpperBound μ Y W A X false yMax ≤
        averageTreatmentEffect μ (composedPotentialOutcome Ymed Mpot) ∧
      averageTreatmentEffect μ (composedPotentialOutcome Ymed Mpot) ≤
        frontDoorProxyUpperBound μ Y W A X true yMax -
          frontDoorProxyLowerBound μ Y W A X false yMin := by
  have h1 := frontDoorProxy_marginalPotentialOutcomeMean_bounds hModel hProxy hFD hHasBridge true
    hA (hMpot_meas true) hM_meas hYmed_meas (hYa_int true) hY_int hW hX (hyMin true) (hyMax true)
    (hposW false)
  have h0 := frontDoorProxy_marginalPotentialOutcomeMean_bounds hModel hProxy hFD hHasBridge false
    hA (hMpot_meas false) hM_meas hYmed_meas (hYa_int false) hY_int hW hX (hyMin false)
    (hyMax false) (hposW true)
  rw [averageTreatmentEffect_def]
  exact ⟨sub_le_sub h1.1 h0.2, sub_le_sub h1.2 h0.1⟩

end FrontDoorModel

end
end Papers.arxiv_2304_04374
