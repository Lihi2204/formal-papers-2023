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

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Independence.Integration

/-!
# Shared Causal Inference Primitives and Model Definitions (`arXiv:2304.04374v1`)

This module defines the event-conditioned probability, expectation, and conditional-independence
primitives, finite-fiber partition identities, causal target parameters, and proximal / hidden-
mediator model structures shared across the formalization of *Partial Identification of Causal
Effects Using Proxy Variables* (`arXiv:2304.04374v1`) by AmirEmad Ghassami, Yunshu Zhang, Ilya
Shpitser, and Eric Tchetgen Tchetgen under standard Lean axioms.

## Main declarations

- Event-conditioned primitives: `condProbEvent`, `condExpEvent`, `CondIndepGiven`,
  `condProbEvent_eq_div`, `condProbEvent_mul_measureReal`, `condExpEvent_eq_div`,
  `condExpEvent_mul_measureReal`, `condProbEvent_eq_of_condIndepGiven`,
  `condExpEvent_eq_of_condIndepGiven`.
- Finite-fiber partitions: `measureReal_eq_sum_fibers`, `setIntegral_eq_sum_fibers`,
  `integral_eq_sum_fibers`, `condExpEvent_eq_sum_fibers`, `integrable_comp_of_finite`,
  `integral_comp_eq_sum`, `condExpEvent_comp_eq_sum`, `integrable_cond`.
- Causal target parameters (Section 2): `condPotentialOutcomeMean`,
  `marginalPotentialOutcomeMean`, `effectOnTreated`, `averageTreatmentEffect`,
  `averageTreatmentEffect_eq_avgTreatmentEffect`, `marginalPotentialOutcomeMean_eq_add`.
- Proximal causal inference shared primitives (Sections 2--4): `IsOutcomeConfoundingProxy`,
  `IsOutcomeBridgeFunction`, `HasOutcomeBridgeFunction`, `IsLatentExchangeableModel`,
  `condPotentialOutcomeMean_self_eq`, `marginalPotentialOutcomeMean_eq_add_obs`,
  `condPotentialOutcomeMean_eq_sum_latent`, `condExpEvent_eq_condExpEvent_outcomeBridge`,
  `outcomeProxyMinRatio`, `outcomeProxyMaxRatio`.

## Source correspondence

- Section 2 (, lines 97--169): target causal parameters and
  Assumptions --.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2304_04374

public section

section EventConditionedPrimitives

variable {Ω α β γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Real-valued conditional probability $p_\mu(t \mid s) := (\mu[|s]).\mathrm{real}(t)$ of event
`t` given conditioning event `s`. -/
noncomputable def condProbEvent (μ : Measure Ω) (t s : Set Ω) : ℝ := (μ[|s]).real t

/-- Definitional unfolding of `condProbEvent`. -/
theorem condProbEvent_def (μ : Measure Ω) (t s : Set Ω) :
    condProbEvent μ t s = (μ[|s]).real t := by rfl

/-- Ratio formula $p_\mu(t \mid s) = \mu.\mathrm{real}(s \cap t) / \mu.\mathrm{real}(s)$ for a
measurable conditioning event `s`. -/
theorem condProbEvent_eq_div (μ : Measure Ω) {t s : Set Ω} (hs : MeasurableSet s) :
    condProbEvent μ t s = μ.real (s ∩ t) / μ.real s := by
  rw [condProbEvent_def, measureReal_def, cond_apply hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]

/-- Product identity $p_\mu(t \mid s) \cdot \mu.\mathrm{real}(s) = \mu.\mathrm{real}(s \cap t)$ on
a finite measure space. -/
theorem condProbEvent_mul_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] (t : Set Ω)
    {s : Set Ω} (hs : MeasurableSet s) : condProbEvent μ t s * μ.real s = μ.real (s ∩ t) := by
  have h := congrArg ENNReal.toReal (cond_mul_eq_inter hs t μ)
  simpa only [ENNReal.toReal_mul, condProbEvent_def, measureReal_def] using h

/-- Nonnegativity $0 \le p_\mu(t \mid s)$ of conditional event probabilities. -/
theorem condProbEvent_nonneg (μ : Measure Ω) (t s : Set Ω) : 0 ≤ condProbEvent μ t s :=
  measureReal_nonneg

/-- Upper bound $p_\mu(t \mid s) \le 1$ of conditional event probabilities. -/
theorem condProbEvent_le_one (μ : Measure Ω) (t s : Set Ω) : condProbEvent μ t s ≤ 1 :=
  measureReal_le_one

/-- Full-event normalization $p_\mu(\Omega \mid s) = 1$ when $\mu(s) \ne 0$. -/
theorem condProbEvent_univ [IsFiniteMeasure μ] {s : Set Ω} (hcs : μ s ≠ 0) :
    condProbEvent μ Set.univ s = 1 := by
  have : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hcs; exact probReal_univ

/-- Conditioning on `Set.univ` under a probability measure recovers `μ.real t`. -/
@[simp, grind =] theorem condProbEvent_univ_right [IsProbabilityMeasure μ] (t : Set Ω) :
    condProbEvent μ t Set.univ = μ.real t := by rw [condProbEvent_def, cond_univ]

/-- Iterated conditioning identity $p_{\mu[|s]}(t \mid u) = p_\mu(t \mid s \cap u)$. -/
theorem condProbEvent_cond [IsFiniteMeasure μ] (t : Set Ω) {s u : Set Ω}
    (hs : MeasurableSet s) (hu : MeasurableSet u) :
    condProbEvent (μ[|s]) t u = condProbEvent μ t (s ∩ u) := by
  rw [condProbEvent_def, cond_cond_eq_cond_inter hs hu μ, ← condProbEvent_def]

/-- Chain rule $p_\mu(t \mid s \cap u) \cdot p_\mu(u \mid s) = p_\mu(u \cap t \mid s)$. -/
theorem condProbEvent_inter_mul [IsFiniteMeasure μ] (t : Set Ω) {s u : Set Ω}
    (hs : MeasurableSet s) (hu : MeasurableSet u) :
    condProbEvent μ t (s ∩ u) * condProbEvent μ u s = condProbEvent μ (u ∩ t) s := by
  rw [← condProbEvent_cond t hs hu]; exact condProbEvent_mul_measureReal (μ[|s]) t hu

/-- Event-conditioned expectation $\mathbb{E}_\mu[f \mid s] := \int \omega, f(\omega)\,d\mu[|s]$. -/
noncomputable def condExpEvent (μ : Measure Ω) (f : Ω → ℝ) (s : Set Ω) : ℝ := ∫ ω, f ω ∂(μ[|s])

/-- Definitional unfolding of `condExpEvent`. -/
theorem condExpEvent_def (μ : Measure Ω) (f : Ω → ℝ) (s : Set Ω) :
    condExpEvent μ f s = ∫ ω, f ω ∂(μ[|s]) := by rfl

/-- Ratio formula $\mathbb{E}_\mu[f \mid s] = (\int_s f\,d\mu) / \mu.\mathrm{real}(s)$. -/
theorem condExpEvent_eq_div (μ : Measure Ω) (f : Ω → ℝ) (s : Set Ω) :
    condExpEvent μ f s = (∫ ω in s, f ω ∂μ) / μ.real s := by
  rw [condExpEvent_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def]

/-- Product identity $\mathbb{E}_\mu[f \mid s] \cdot \mu.\mathrm{real}(s) = \int_s f\,d\mu$. -/
theorem condExpEvent_mul_measureReal [IsFiniteMeasure μ] (f : Ω → ℝ) (s : Set Ω) :
    condExpEvent μ f s * μ.real s = ∫ ω in s, f ω ∂μ := by
  by_cases hμs : μ s = 0
  · simp [measureReal_def, hμs, Measure.restrict_eq_zero.mpr hμs]
  · have hreal : μ.real s ≠ 0 := by
      rw [measureReal_def]; exact (ENNReal.toReal_pos hμs (measure_ne_top μ s)).ne'
    rw [condExpEvent_eq_div, div_mul_cancel₀ _ hreal]

/-- Iterated conditioning identity
$\mathbb{E}_{\mu[|s]}[f \mid t] = \mathbb{E}_\mu[f \mid s \cap t]$. -/
theorem condExpEvent_cond [IsFiniteMeasure μ] (f : Ω → ℝ) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    condExpEvent (μ[|s]) f t = condExpEvent μ f (s ∩ t) := by
  rw [condExpEvent_def, cond_cond_eq_cond_inter hs ht μ, ← condExpEvent_def]

/-- Conditioning on `Set.univ` under a probability measure recovers the marginal integral. -/
@[simp, grind =] theorem condExpEvent_univ [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    condExpEvent μ f Set.univ = ∫ ω, f ω ∂μ := by rw [condExpEvent_def, cond_univ]

/-- Expectation of a constant on a non-null conditioning event. -/
theorem condExpEvent_const [IsFiniteMeasure μ] (c : ℝ) {s : Set Ω} (hcs : μ s ≠ 0) :
    condExpEvent μ (fun _ ↦ c) s = c := by
  have : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hcs; simp [condExpEvent_def]

/-- Congruence of `condExpEvent` when `f` and `g` agree on a measurable conditioning set `s`. -/
theorem condExpEvent_congr_on {f g : Ω → ℝ} {s : Set Ω} (hs : MeasurableSet s)
    (hfg : ∀ ω ∈ s, f ω = g ω) : condExpEvent μ f s = condExpEvent μ g s :=
  integral_congr_ae (ae_cond_of_forall_mem hs hfg)

/-- Monotonicity of `condExpEvent` from pointwise inequality on a measurable set `s`. -/
theorem condExpEvent_mono {f g : Ω → ℝ} {s : Set Ω} (hs : MeasurableSet s)
    (hf : Integrable f (μ[|s])) (hg : Integrable g (μ[|s])) (hfg : ∀ ω ∈ s, f ω ≤ g ω) :
    condExpEvent μ f s ≤ condExpEvent μ g s :=
  integral_mono_ae hf hg (ae_cond_of_forall_mem hs hfg)

/-- Range bounds $y_{\min} \le \mathbb{E}_\mu[f \mid s] \le y_{\max}$ when $f(\omega) \in
[y_{\min}, y_{\max}]$ for all $\omega \in s$ and $\mu(s) \ne 0$. -/
theorem condExpEvent_bounds_of_mem_Icc [IsFiniteMeasure μ] {f : Ω → ℝ} {s : Set Ω}
    {yMin yMax : ℝ} (hs : MeasurableSet s) (hcs : μ s ≠ 0) (hf : Integrable f (μ[|s]))
    (hbd : ∀ ω ∈ s, f ω ∈ Set.Icc yMin yMax) :
    yMin ≤ condExpEvent μ f s ∧ condExpEvent μ f s ≤ yMax := by
  have : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hcs
  refine ⟨?_, ?_⟩
  · rw [← condExpEvent_const (μ := μ) yMin hcs]
    exact condExpEvent_mono hs (integrable_const yMin) hf fun ω hω ↦ (hbd ω hω).1
  · rw [← condExpEvent_const (μ := μ) yMax hcs]
    exact condExpEvent_mono hs hf (integrable_const yMax) fun ω hω ↦ (hbd ω hω).2

/-- Conditioning preserves Bochner integrability with respect to any event `s`. -/
theorem integrable_cond {f : Ω → ℝ} (hf : Integrable f μ) (s : Set Ω) :
    Integrable f (μ[|s]) := by
  by_cases hs : μ s = 0
  · rw [cond_eq_zero_of_meas_eq_zero hs]; exact integrable_zero_measure
  · exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hs)

/-- Event-level conditional independence $V_1 \perp\!\!\!\perp V_2 \mid C$ under `μ`, holding
fiberwise under the conditioned measure $\mu[|\{\omega \mid C(\omega) = c\}]$ for every $c$. -/
def CondIndepGiven [MeasurableSpace α] [MeasurableSpace β] (μ : Measure Ω)
    (V₁ : Ω → α) (V₂ : Ω → β) (C : Ω → γ) : Prop :=
  ∀ c : γ, ProbabilityTheory.IndepFun V₁ V₂ (μ[|{ω | C ω = c}])

/-- Definitional unfolding of `CondIndepGiven`. -/
theorem condIndepGiven_def [MeasurableSpace α] [MeasurableSpace β] (μ : Measure Ω)
    (V₁ : Ω → α) (V₂ : Ω → β) (C : Ω → γ) :
    CondIndepGiven μ V₁ V₂ C = ∀ c : γ, ProbabilityTheory.IndepFun V₁ V₂ (μ[|{ω | C ω = c}]) := by
  rfl

/-- Characterization of `CondIndepGiven` via fiberwise `IndepFun`. -/
@[simp, grind =] theorem condIndepGiven_iff [MeasurableSpace α] [MeasurableSpace β]
    {V₁ : Ω → α} {V₂ : Ω → β} {C : Ω → γ} :
    CondIndepGiven μ V₁ V₂ C ↔ ∀ c : γ, ProbabilityTheory.IndepFun V₁ V₂ (μ[|{ω | C ω = c}]) :=
  Iff.rfl

/-- Symmetry of `CondIndepGiven`. -/
theorem CondIndepGiven.symm [MeasurableSpace α] [MeasurableSpace β]
    {V₁ : Ω → α} {V₂ : Ω → β} {C : Ω → γ} (h : CondIndepGiven μ V₁ V₂ C) :
    CondIndepGiven μ V₂ V₁ C := fun c ↦ (h c).symm

/-- Post-composition of `CondIndepGiven` with measurable maps. -/
theorem CondIndepGiven.comp {α' β' : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace α'] [MeasurableSpace β'] {V₁ : Ω → α} {V₂ : Ω → β} {C : Ω → γ}
    (h : CondIndepGiven μ V₁ V₂ C) {φ : α → α'} {ψ : β → β'}
    (hφ : Measurable φ) (hψ : Measurable ψ) : CondIndepGiven μ (φ ∘ V₁) (ψ ∘ V₂) C :=
  fun c ↦ (h c).comp hφ hψ

/-- Factorization $p(V_1 \in s_1 \cap V_2 \in s_2 \mid C = c) =
p(V_1 \in s_1 \mid C = c) p(V_2 \in s_2 \mid C = c)$ under `CondIndepGiven`. -/
theorem condProbEvent_inter_eq_mul_of_condIndepGiven [MeasurableSpace α] [MeasurableSpace β]
    {V₁ : Ω → α} {V₂ : Ω → β} {C : Ω → γ} (hCI : CondIndepGiven μ V₁ V₂ C) (c : γ)
    {s₁ : Set α} {s₂ : Set β} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) :
    condProbEvent μ (V₁ ⁻¹' s₁ ∩ V₂ ⁻¹' s₂) {ω | C ω = c} =
      condProbEvent μ (V₁ ⁻¹' s₁) {ω | C ω = c} * condProbEvent μ (V₂ ⁻¹' s₂) {ω | C ω = c} := by
  have h := congrArg ENNReal.toReal ((hCI c).measure_inter_preimage_eq_mul _ _ hs₁ hs₂)
  simpa only [ENNReal.toReal_mul, condProbEvent_def, measureReal_def] using h

/-- Conditioning on `{ω | V₂ ω ∈ s₂}` can be dropped from `condProbEvent` when
$V_1 \perp\!\!\!\perp V_2 \mid C$ and $p(V_2 \in s_2 \mid C = c) \ne 0$. -/
theorem condProbEvent_eq_of_condIndepGiven [MeasurableSpace α] [MeasurableSpace β]
    [IsFiniteMeasure μ] {V₁ : Ω → α} {V₂ : Ω → β} {C : Ω → γ}
    (hCI : CondIndepGiven μ V₁ V₂ C) (hV₂ : Measurable V₂) (c : γ)
    (hc : MeasurableSet {ω | C ω = c}) {s₁ : Set α} {s₂ : Set β}
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (hpos : condProbEvent μ (V₂ ⁻¹' s₂) {ω | C ω = c} ≠ 0) :
    condProbEvent μ (V₁ ⁻¹' s₁) ({ω | C ω = c} ∩ V₂ ⁻¹' s₂) =
      condProbEvent μ (V₁ ⁻¹' s₁) {ω | C ω = c} := by
  rw [← condProbEvent_cond _ hc (hV₂ hs₂), condProbEvent_eq_div _ (hV₂ hs₂), Set.inter_comm]
  change condProbEvent μ (V₁ ⁻¹' s₁ ∩ V₂ ⁻¹' s₂) {ω | C ω = c} /
    condProbEvent μ (V₂ ⁻¹' s₂) {ω | C ω = c} = _
  rw [condProbEvent_inter_eq_mul_of_condIndepGiven hCI c hs₁ hs₂, mul_div_cancel_right₀ _ hpos]

/-- Conditioning on `{ω | V₂ ω ∈ s₂}` can be dropped from `condExpEvent` of `g ∘ V₁` when
$V_1 \perp\!\!\!\perp V_2 \mid C$ and $p(V_2 \in s_2 \mid C = c) \ne 0$. -/
theorem condExpEvent_comp_eq_of_condIndepGiven [MeasurableSpace α] [MeasurableSpace β]
    [IsFiniteMeasure μ] {V₁ : Ω → α} {V₂ : Ω → β} {C : Ω → γ}
    (hCI : CondIndepGiven μ V₁ V₂ C) (hV₁ : Measurable V₁) (hV₂ : Measurable V₂)
    {g : α → ℝ} (hg : Measurable g) (c : γ) (hc : MeasurableSet {ω | C ω = c})
    {s₂ : Set β} (hs₂ : MeasurableSet s₂)
    (hpos : condProbEvent μ (V₂ ⁻¹' s₂) {ω | C ω = c} ≠ 0) :
    condExpEvent μ (fun ω ↦ g (V₁ ω)) ({ω | C ω = c} ∩ V₂ ⁻¹' s₂) =
      condExpEvent μ (fun ω ↦ g (V₁ ω)) {ω | C ω = c} := by
  rw [← condExpEvent_cond _ hc (hV₂ hs₂), condExpEvent_eq_div]
  have hS : MeasurableSet[MeasurableSpace.comap V₂ inferInstance] (V₂ ⁻¹' s₂) := ⟨s₂, hs₂, rfl⟩
  have hind : Indep (MeasurableSpace.comap V₂ inferInstance)
      (MeasurableSpace.comap V₁ inferInstance) (μ[|{ω | C ω = c}]) := (hCI c).symm
  rw [Indep.setIntegral_eq_mul hV₂.comap_le hind hV₁.aemeasurable hS
    hg.stronglyMeasurable.aestronglyMeasurable]
  change (condProbEvent μ (V₂ ⁻¹' s₂) {ω | C ω = c} *
      condExpEvent μ (fun ω ↦ g (V₁ ω)) {ω | C ω = c}) /
    condProbEvent μ (V₂ ⁻¹' s₂) {ω | C ω = c} = _
  exact mul_div_cancel_left₀ _ hpos

/-- Conditioning on `{ω | V₂ ω ∈ s₂}` can be dropped from `condExpEvent` of a real-valued
random variable `V₁` when $V_1 \perp\!\!\!\perp V_2 \mid C$ and
$p(V_2 \in s_2 \mid C = c) \ne 0$. -/
theorem condExpEvent_eq_of_condIndepGiven [MeasurableSpace β] [IsFiniteMeasure μ]
    {V₁ : Ω → ℝ} {V₂ : Ω → β} {C : Ω → γ}
    (hCI : CondIndepGiven μ V₁ V₂ C) (hV₁ : Measurable V₁) (hV₂ : Measurable V₂)
    (c : γ) (hc : MeasurableSet {ω | C ω = c}) {s₂ : Set β} (hs₂ : MeasurableSet s₂)
    (hpos : condProbEvent μ (V₂ ⁻¹' s₂) {ω | C ω = c} ≠ 0) :
    condExpEvent μ V₁ ({ω | C ω = c} ∩ V₂ ⁻¹' s₂) = condExpEvent μ V₁ {ω | C ω = c} :=
  condExpEvent_comp_eq_of_condIndepGiven hCI hV₁ hV₂ measurable_id c hc hs₂ hpos

end EventConditionedPrimitives

section FiniteFiberPartitions

variable {Ω α : Type*} [Fintype α]

private theorem biUnion_fibers_inter (V : Ω → α) (s : Set Ω) :
    (⋃ a ∈ (Finset.univ : Finset α), s ∩ {ω | V ω = a}) = s := by ext ω; simp

private theorem pairwiseDisjoint_fibers_inter (V : Ω → α) (s : Set Ω) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset α)) (fun a ↦ s ∩ {ω | V ω = a}) := by
  intro a₁ _ a₂ _ hne; rw [Function.onFun, Set.disjoint_left]
  exact fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

variable [MeasurableSpace Ω]

/-- Law of total probability for `μ.real s` partitioned across the fibers of `V : Ω → α`. -/
theorem measureReal_eq_sum_fibers {μ : Measure Ω} [IsFiniteMeasure μ] (V : Ω → α)
    (hV : ∀ a : α, MeasurableSet {ω | V ω = a}) {s : Set Ω} (hs : MeasurableSet s) :
    μ.real s = ∑ a : α, μ.real (s ∩ {ω | V ω = a}) := by
  conv_lhs => rw [← biUnion_fibers_inter V s]
  exact measureReal_biUnion_finset (pairwiseDisjoint_fibers_inter V s) fun a _ ↦ hs.inter (hV a)

/-- Set integral partitioned across the finite fibers of `V : Ω → α`. -/
theorem setIntegral_eq_sum_fibers {μ : Measure Ω} (V : Ω → α)
    (hV : ∀ a : α, MeasurableSet {ω | V ω = a}) {f : Ω → ℝ} {s : Set Ω}
    (hs : MeasurableSet s) (hf : IntegrableOn f s μ) :
    ∫ ω in s, f ω ∂μ = ∑ a : α, ∫ ω in s ∩ {ω | V ω = a}, f ω ∂μ := by
  conv_lhs => rw [← biUnion_fibers_inter V s]
  exact integral_biUnion_finset Finset.univ (fun a _ ↦ hs.inter (hV a))
    (pairwiseDisjoint_fibers_inter V s) (fun a _ ↦ hf.mono_set Set.inter_subset_left)

/-- Full integral partitioned across the finite fibers of `V : Ω → α`. -/
theorem integral_eq_sum_fibers {μ : Measure Ω} (V : Ω → α)
    (hV : ∀ a : α, MeasurableSet {ω | V ω = a}) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ = ∑ a : α, ∫ ω in {ω | V ω = a}, f ω ∂μ := by
  have h := setIntegral_eq_sum_fibers V hV MeasurableSet.univ (integrableOn_univ.mpr hf)
  simpa only [Measure.restrict_univ, Set.univ_inter] using h

/-- Law of total expectation for `condExpEvent` partitioned across the finite fibers of `V`. -/
theorem condExpEvent_eq_sum_fibers {μ : Measure Ω} [IsFiniteMeasure μ] (V : Ω → α)
    (hV : ∀ a : α, MeasurableSet {ω | V ω = a}) {f : Ω → ℝ} {s : Set Ω}
    (hs : MeasurableSet s) (hf : Integrable f (μ[|s])) :
    condExpEvent μ f s =
      ∑ a : α, condExpEvent μ f (s ∩ {ω | V ω = a}) * condProbEvent μ {ω | V ω = a} s := by
  rw [condExpEvent_def, integral_eq_sum_fibers V hV hf]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← condExpEvent_mul_measureReal f {ω | V ω = a}, condExpEvent_cond f hs (hV a),
    condProbEvent_def]

/-- Any function factored through a finite-codomain random variable with measurable fibers is
Bochner integrable with respect to any finite measure. -/
theorem integrable_comp_of_finite {β : Type*} [Finite β]
    {μ : Measure Ω} [IsFiniteMeasure μ] (V : Ω → β)
    (hV : ∀ b : β, MeasurableSet {ω | V ω = b}) (g : β → ℝ) :
    Integrable (fun ω ↦ g (V ω)) μ := by
  classical
  cases nonempty_fintype β
  have hsum : (fun ω ↦ g (V ω)) =
      fun ω ↦ ∑ b : β, ({ω' | V ω' = b}.indicator (fun _ ↦ g b)) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun b _ ↦
    (integrable_const (μ := μ) (g b)).indicator (hV b)

/-- Integral of `g ∘ V` expanded as a finite sum over the fibers of `V`. -/
theorem integral_comp_eq_sum {μ : Measure Ω} [IsFiniteMeasure μ] (V : Ω → α)
    (hV : ∀ a : α, MeasurableSet {ω | V ω = a}) (g : α → ℝ) :
    ∫ ω, g (V ω) ∂μ = ∑ a : α, g a * μ.real {ω | V ω = a} := by
  rw [integral_eq_sum_fibers V hV (integrable_comp_of_finite V hV g)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcongr : ∫ ω in {ω | V ω = a}, g (V ω) ∂μ = ∫ _ in {ω | V ω = a}, g a ∂μ :=
    setIntegral_congr_fun (hV a) fun ω hω ↦ by rw [Set.mem_ofPred_eq.mp hω]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]

/-- Conditional expectation of `g ∘ V` given `s` expanded as a finite sum over fibers of `V`. -/
theorem condExpEvent_comp_eq_sum (μ : Measure Ω) (V : Ω → α)
    (hV : ∀ a : α, MeasurableSet {ω | V ω = a}) (g : α → ℝ) (s : Set Ω) :
    condExpEvent μ (fun ω ↦ g (V ω)) s =
      ∑ a : α, g a * condProbEvent μ {ω | V ω = a} s := by
  rw [condExpEvent_def, integral_comp_eq_sum V hV g]; rfl

end FiniteFiberPartitions

section CausalTargetParameters

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional potential outcome mean $\mathbb{E}_\mu[Y^{(A=a)} \mid A = a']$. -/
noncomputable def condPotentialOutcomeMean (μ : Measure Ω) (Ypot : Bool → Ω → ℝ)
    (A : Ω → Bool) (a a' : Bool) : ℝ := condExpEvent μ (Ypot a) {ω | A ω = a'}

/-- Definitional unfolding of `condPotentialOutcomeMean`. -/
theorem condPotentialOutcomeMean_def (μ : Measure Ω) (Ypot : Bool → Ω → ℝ)
    (A : Ω → Bool) (a a' : Bool) :
    condPotentialOutcomeMean μ Ypot A a a' = condExpEvent μ (Ypot a) {ω | A ω = a'} := by rfl

/-- Marginal potential outcome mean $\mathbb{E}_\mu[Y^{(A=a)}] := \int Y^{(A=a)}\,d\mu$. -/
noncomputable def marginalPotentialOutcomeMean (μ : Measure Ω) (Ypot : Bool → Ω → ℝ)
    (a : Bool) : ℝ := ∫ ω, Ypot a ω ∂μ

/-- Definitional unfolding of `marginalPotentialOutcomeMean`. -/
theorem marginalPotentialOutcomeMean_def (μ : Measure Ω) (Ypot : Bool → Ω → ℝ) (a : Bool) :
    marginalPotentialOutcomeMean μ Ypot a = ∫ ω, Ypot a ω ∂μ := by rfl

/-- Effect of the treatment on the treated
$\theta_{\mathrm{ETT}} := \mathbb{E}[Y^{(A=1)} \mid A = 1] - \mathbb{E}[Y^{(A=0)} \mid A = 1]$. -/
noncomputable def effectOnTreated (μ : Measure Ω) (Ypot : Bool → Ω → ℝ) (A : Ω → Bool) : ℝ :=
  condPotentialOutcomeMean μ Ypot A true true - condPotentialOutcomeMean μ Ypot A false true

/-- Definitional unfolding of `effectOnTreated`. -/
theorem effectOnTreated_def (μ : Measure Ω) (Ypot : Bool → Ω → ℝ) (A : Ω → Bool) :
    effectOnTreated μ Ypot A =
      condPotentialOutcomeMean μ Ypot A true true -
        condPotentialOutcomeMean μ Ypot A false true := by rfl

/-- Average treatment effect $\theta_{\mathrm{ATE}} := \mathbb{E}[Y^{(A=1)}] -
\mathbb{E}[Y^{(A=0)}]$. -/
noncomputable def averageTreatmentEffect (μ : Measure Ω) (Ypot : Bool → Ω → ℝ) : ℝ :=
  marginalPotentialOutcomeMean μ Ypot true - marginalPotentialOutcomeMean μ Ypot false

/-- Definitional unfolding of `averageTreatmentEffect`. -/
theorem averageTreatmentEffect_def (μ : Measure Ω) (Ypot : Bool → Ω → ℝ) :
    averageTreatmentEffect μ Ypot =
      marginalPotentialOutcomeMean μ Ypot true - marginalPotentialOutcomeMean μ Ypot false := by
  rfl

/-- Agreement of `averageTreatmentEffect` with `ProbabilityTheory.avgTreatmentEffect` when both
potential outcome arms are Bochner integrable. -/
theorem averageTreatmentEffect_eq_avgTreatmentEffect {μ : Measure Ω} {Ypot : Bool → Ω → ℝ}
    (hY₀ : Integrable (Ypot false) μ) (hY₁ : Integrable (Ypot true) μ) :
    averageTreatmentEffect μ Ypot = ProbabilityTheory.avgTreatmentEffect Ypot μ :=
  (ProbabilityTheory.avgTreatmentEffect_eq_sub hY₀ hY₁).symm

/-- Law of total expectation decomposition of the marginal potential outcome mean across
treatment arms $\{A = 1 - a\}$ and $\{A = a\}$ (Appendix line 873). -/
theorem marginalPotentialOutcomeMean_eq_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ypot : Bool → Ω → ℝ} {A : Ω → Bool} (a : Bool) (hA : Measurable A)
    (hYa : Integrable (Ypot a) μ) :
    marginalPotentialOutcomeMean μ Ypot a =
      condPotentialOutcomeMean μ Ypot A a (!a) * μ.real {ω | A ω = !a} +
        condPotentialOutcomeMean μ Ypot A a a * μ.real {ω | A ω = a} := by
  rw [marginalPotentialOutcomeMean_def, condPotentialOutcomeMean_def, condPotentialOutcomeMean_def,
    condExpEvent_mul_measureReal, condExpEvent_mul_measureReal,
    integral_eq_sum_fibers A (fun b ↦ hA (measurableSet_singleton b)) hYa]
  cases a <;> simp [add_comm]

end CausalTargetParameters

section ProximalModelPrimitives

variable {Ω 𝒲 𝒳 𝒰 : Type*} [MeasurableSpace Ω]

/-- Outcome confounding proxy condition $W \perp\!\!\!\perp A \mid (X, U)$. -/
def IsOutcomeConfoundingProxy [MeasurableSpace 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) : Prop :=
  CondIndepGiven μ W A (fun ω ↦ (X ω, U ω))

/-- Definitional unfolding of `IsOutcomeConfoundingProxy`. -/
theorem isOutcomeConfoundingProxy_def [MeasurableSpace 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) :
    IsOutcomeConfoundingProxy μ W A X U = CondIndepGiven μ W A (fun ω ↦ (X ω, U ω)) := by rfl

/-- Characterization of `IsOutcomeConfoundingProxy` via `CondIndepGiven`. -/
@[simp, grind =] theorem isOutcomeConfoundingProxy_iff [MeasurableSpace 𝒲]
    {μ : Measure Ω} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} :
    IsOutcomeConfoundingProxy μ W A X U ↔ CondIndepGiven μ W A (fun ω ↦ (X ω, U ω)) := Iff.rfl

/-- Non-negative outcome confounding bridge function $h(W, A, X)$ satisfying
$\mathbb{E}[Y \mid A = a, X = x, U = u] = \mathbb{E}[h(W, a, X) \mid A = a, X = x, U = u]$. -/
def IsOutcomeBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) (h : 𝒲 → Bool → 𝒳 → ℝ) : Prop :=
  (∀ w a x, 0 ≤ h w a x) ∧
    ∀ a x u,
      condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
        condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u}

/-- Definitional unfolding of `IsOutcomeBridgeFunction`. -/
theorem isOutcomeBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) (h : 𝒲 → Bool → 𝒳 → ℝ) :
    IsOutcomeBridgeFunction μ Y W A X U h =
      ((∀ w a x, 0 ≤ h w a x) ∧
        ∀ a x u,
          condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
            condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u}) := by rfl

/-- Characterization of `IsOutcomeBridgeFunction`. -/
@[simp, grind =] theorem isOutcomeBridgeFunction_iff {μ : Measure Ω} {Y : Ω → ℝ}
    {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} {h : 𝒲 → Bool → 𝒳 → ℝ} :
    IsOutcomeBridgeFunction μ Y W A X U h ↔
      (∀ w a x, 0 ≤ h w a x) ∧
        ∀ a x u,
          condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
            condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} := Iff.rfl

/-- Existence of a non-negative outcome confounding bridge function. -/
def HasOutcomeBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) : Prop :=
  ∃ h : 𝒲 → Bool → 𝒳 → ℝ, IsOutcomeBridgeFunction μ Y W A X U h

/-- Definitional unfolding of `HasOutcomeBridgeFunction`. -/
theorem hasOutcomeBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) :
    HasOutcomeBridgeFunction μ Y W A X U =
      ∃ h : 𝒲 → Bool → 𝒳 → ℝ, IsOutcomeBridgeFunction μ Y W A X U h := by rfl

/-- Characterization of `HasOutcomeBridgeFunction`. -/
@[simp, grind =] theorem hasOutcomeBridgeFunction_iff {μ : Measure Ω} {Y : Ω → ℝ}
    {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} :
    HasOutcomeBridgeFunction μ Y W A X U ↔
      ∃ h : 𝒲 → Bool → 𝒳 → ℝ, IsOutcomeBridgeFunction μ Y W A X U h := Iff.rfl

/-- Latent conditional exchangeability, positivity, and consistency conditions on potential
outcomes $Y^{(A=a)}$, observed outcome $Y$, treatment $A$, observed confounders $X$, and latent
confounders $U$. -/
@[ext]
structure IsLatentExchangeableModel (μ : Measure Ω) (Ypot : Bool → Ω → ℝ) (Y : Ω → ℝ)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) : Prop where
  /-- Conditional independence $Y^{(A=a)} \perp\!\!\!\perp A \mid (X, U)$ for each arm $a$. -/
  condIndep_outcome : ∀ a : Bool, CondIndepGiven μ (Ypot a) A (fun ω ↦ (X ω, U ω))
  /-- Strict positivity $p(A = a \mid X = x, U = u) > 0$ on non-null $(X, U)$ strata. -/
  positivity : ∀ (a : Bool) (x : 𝒳) (u : 𝒰),
    μ {ω | X ω = x ∧ U ω = u} ≠ 0 →
      0 < condProbEvent μ {ω | A ω = a} {ω | X ω = x ∧ U ω = u}
  /-- Consistency: $A(\omega) = a \implies Y^{(A=a)}(\omega) = Y(\omega)$. -/
  consistency : ∀ (ω : Ω) (a : Bool), A ω = a → Ypot a ω = Y ω

/-- Under consistency, the observed-arm potential outcome mean $\mathbb{E}[Y^{(A=a)} \mid A = a]$
equals the observed conditional mean $\mathbb{E}[Y \mid A = a]$. -/
theorem condPotentialOutcomeMean_self_eq {μ : Measure Ω} {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ}
    {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A) :
    condPotentialOutcomeMean μ Ypot A a a = condExpEvent μ Y {ω | A ω = a} :=
  condExpEvent_congr_on (hA (measurableSet_singleton a)) fun ω hω ↦ hModel.consistency ω a hω

/-- Decomposition of the marginal potential outcome mean into the counterfactual conditional mean
and the observed arm mean (Appendix line 873). -/
theorem marginalPotentialOutcomeMean_eq_add_obs {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hYa : Integrable (Ypot a) μ) :
    marginalPotentialOutcomeMean μ Ypot a =
      condPotentialOutcomeMean μ Ypot A a (!a) * μ.real {ω | A ω = !a} +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} := by
  rw [marginalPotentialOutcomeMean_eq_add a hA hYa, condPotentialOutcomeMean_self_eq hModel a hA]

omit [MeasurableSpace Ω] in
private theorem set_arm_inter_pair_eq (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰)
    (b : Bool) (x : 𝒳) (u : 𝒰) :
    {ω | A ω = b} ∩ {ω | (X ω, U ω) = (x, u)} = {ω | A ω = b ∧ X ω = x ∧ U ω = u} := by ext ω; simp

omit [MeasurableSpace Ω] in
private theorem set_pair_inter_arm_eq (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰)
    (b : Bool) (x : 𝒳) (u : 𝒰) :
    {ω | (X ω, U ω) = (x, u)} ∩ A ⁻¹' {b} = {ω | A ω = b ∧ X ω = x ∧ U ω = u} := by
  ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_preimage,
    Set.mem_singleton_iff]; tauto

omit [MeasurableSpace Ω] in
private theorem set_pair_eq_inter (X : Ω → 𝒳) (U : Ω → 𝒰) (x : 𝒳) (u : 𝒰) :
    {ω | (X ω, U ω) = (x, u)} = {ω | X ω = x ∧ U ω = u} := by ext ω; simp

/-- Latent confounder expansion of the counterfactual conditional potential outcome mean
$\mathbb{E}[Y^{(A=a)} \mid A = 1-a] = \sum_{x, u} \mathbb{E}[Y \mid A = a, X = x, U = u]
p(X = x, U = u \mid A = 1-a)$ under Assumption
(Appendix lines 834--836, 897--898, and 937). -/
theorem condPotentialOutcomeMean_eq_sum_latent {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype 𝒳] [Fintype 𝒰] {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {A : Ω → Bool} {X : Ω → 𝒳}
    {U : Ω → 𝒰} (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool)
    (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condPotentialOutcomeMean μ Ypot A a (!a) =
      ∑ x : 𝒳, ∑ u : 𝒰, condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} *
        condProbEvent μ {ω | X ω = x ∧ U ω = u} {ω | A ω = !a} := by
  have hXU : ∀ p : 𝒳 × 𝒰, MeasurableSet {ω | (X ω, U ω) = p} := fun ⟨x, u⟩ ↦ by
    rw [set_pair_eq_inter]; exact (hX x).inter (hU u)
  have hA_na : MeasurableSet {ω | A ω = !a} := hA (measurableSet_singleton (!a))
  have hA_a : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  rw [condPotentialOutcomeMean_def,
    condExpEvent_eq_sum_fibers (fun ω ↦ (X ω, U ω)) hXU hA_na hYa_int, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [set_arm_inter_pair_eq, set_pair_eq_inter]
  by_cases hprob : condProbEvent μ {ω | X ω = x ∧ U ω = u} {ω | A ω = !a} = 0
  · simp [hprob]
  · have hμ_inter : μ ({ω | A ω = !a} ∩ {ω | X ω = x ∧ U ω = u}) ≠ 0 := fun hzero ↦ hprob (by
      rw [condProbEvent_eq_div μ hA_na, measureReal_def, hzero, ENNReal.toReal_zero, zero_div])
    have hμ_xu : μ {ω | X ω = x ∧ U ω = u} ≠ 0 :=
      fun hzero ↦ hμ_inter (measure_mono_null Set.inter_subset_right hzero)
    have hpos_a : condProbEvent μ (A ⁻¹' {a}) {ω | (X ω, U ω) = (x, u)} ≠ 0 := by
      rw [set_pair_eq_inter]; exact (hModel.positivity a x u hμ_xu).ne'
    have hpos_na : condProbEvent μ (A ⁻¹' {!a}) {ω | (X ω, U ω) = (x, u)} ≠ 0 := by
      rw [set_pair_eq_inter]; exact (hModel.positivity (!a) x u hμ_xu).ne'
    have h1 := condExpEvent_eq_of_condIndepGiven (hModel.condIndep_outcome a) hYa_meas hA (x, u)
      (hXU (x, u)) (measurableSet_singleton (!a)) hpos_na
    have h2 := condExpEvent_eq_of_condIndepGiven (hModel.condIndep_outcome a) hYa_meas hA (x, u)
      (hXU (x, u)) (measurableSet_singleton a) hpos_a
    rw [set_pair_inter_arm_eq] at h1 h2
    have h3 : condExpEvent μ (Ypot a) {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
        condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} :=
      condExpEvent_congr_on (hA_a.inter ((hX x).inter (hU u)))
        fun ω hω ↦ hModel.consistency ω a hω.1
    rw [h1, ← h2, h3]

/-- Conditional expectation identity $\mathbb{E}[Y \mid A = a, X = x] =
\mathbb{E}[h(W, a, X) \mid A = a, X = x]$ implied by Assumption
(Appendix line 854). -/
theorem condExpEvent_eq_condExpEvent_outcomeBridge {μ : Measure Ω} [IsFiniteMeasure μ]
    [Finite 𝒲] [Finite 𝒳] [Finite 𝒰] {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳}
    {U : Ω → 𝒰} {h : 𝒲 → Bool → 𝒳 → ℝ} (hBridge : IsOutcomeBridgeFunction μ Y W A X U h)
    (a : Bool) (x : 𝒳) (hA : Measurable A) (hY_int : Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w})
    (hX : ∀ x', MeasurableSet {ω | X ω = x'}) (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condExpEvent μ Y {ω | A ω = a ∧ X ω = x} =
      condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x} := by
  cases nonempty_fintype 𝒰
  have hs : MeasurableSet {ω | A ω = a ∧ X ω = x} := (hA (measurableSet_singleton a)).inter (hX x)
  have hWX : ∀ p : 𝒲 × 𝒳, MeasurableSet {ω | (W ω, X ω) = p} := fun ⟨w, x'⟩ ↦ by
    rw [set_pair_eq_inter]; exact (hW w).inter (hX x')
  rw [condExpEvent_eq_sum_fibers U hU hs hY_int,
    condExpEvent_eq_sum_fibers U hU hs
      (integrable_comp_of_finite (fun ω ↦ (W ω, X ω)) hWX (fun p ↦ h p.1 a p.2))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinter : {ω | A ω = a ∧ X ω = x} ∩ {ω | U ω = u} =
      {ω | A ω = a ∧ X ω = x ∧ U ω = u} := by ext ω; simp [and_assoc]
  rw [hinter, hBridge.2 a x u]

/-- Minimum proxy probability ratio
$\min_{w \in \mathcal{W}} \frac{p(W = w \mid A = 1-a, X = x)}{p(W = w \mid A = a, X = x)}$
at covariate stratum $x$. -/
noncomputable def outcomeProxyMinRatio [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun w ↦
    condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
      condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}

/-- Definitional unfolding of `outcomeProxyMinRatio`. -/
theorem outcomeProxyMinRatio_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    outcomeProxyMinRatio μ W A X a x =
      Finset.univ.inf' Finset.univ_nonempty fun w ↦
        condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
          condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x} := by rfl

/-- Maximum proxy probability ratio
$\max_{w \in \mathcal{W}} \frac{p(W = w \mid A = 1-a, X = x)}{p(W = w \mid A = a, X = x)}$
at covariate stratum $x$. -/
noncomputable def outcomeProxyMaxRatio [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w ↦
    condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
      condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}

/-- Definitional unfolding of `outcomeProxyMaxRatio`. -/
theorem outcomeProxyMaxRatio_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    outcomeProxyMaxRatio μ W A X a x =
      Finset.univ.sup' Finset.univ_nonempty fun w ↦
        condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
          condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x} := by rfl

end ProximalModelPrimitives

end
end Papers.arxiv_2304_04374
