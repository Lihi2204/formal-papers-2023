module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose M. Peña, "On the Probability of
   Immunity", arXiv:2309.11942 (v2), https://arxiv.org/abs/2309.11942v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11942.Defs
public import PaperLib.Statistics.Causal.Mediation
public import PaperLib.Statistics.Causal.Intervention
public import PaperLib.Statistics.Causal.DSeparation

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-!
# Indirect Mediation, Causal DAGs $G$ and $H$, and Front-Door Identification

Formalizes the first half of Section 3 of Jose M. Peña, *On the Probability of Immunity*
(`arXiv:2309.11942v2`, `main.tex:237-297`), under standard Lean axioms: literature indirect
effects (`NIE`, `IIE`, `PIIE`, and VanderWeele et al.'s `NIE = IIE`), causal DAGs $G$ and $H$
with distribution equivalence, front-door identification in $H$, $G$-adjustment vs. front-door
equivalence, and total effect in $G$ as observational association. (Indirect benefit/harm bounds
and the non-vacuity witness live in `Papers.arxiv_2309_11942.IndirectImmunity`.)

## Main declarations

- `Papers.arxiv_2309_11942.originalMediationDigraph`,
  `Papers.arxiv_2309_11942.isAcyclic_originalMediationDigraph`,
  `Papers.arxiv_2309_11942.probYx_eq_condProb_of_indepFun`,
  `Papers.arxiv_2309_11942.probYxp_eq_condProb_of_indepFun`,
  `Papers.arxiv_2309_11942.naturalIndirectEffectExp`,
  `Papers.arxiv_2309_11942.nie_eq_avgNaturalIndirectEffect`,
  `Papers.arxiv_2309_11942.interventionalIndirectEffect`,
  `Papers.arxiv_2309_11942.interventionalIndirectEffectMeas`,
  `Papers.arxiv_2309_11942.interventionalIndirectEffectMeas_eq_interventionalIndirectEffect`,
  `Papers.arxiv_2309_11942.popInterventionIndirectEffect`,
  `Papers.arxiv_2309_11942.popInterventionIndirectEffect_eq_realizedOutcome`,
  `Papers.arxiv_2309_11942.nie_eq_iie_of_indepFun`, `Papers.arxiv_2309_11942.nie_eq_iie`
- `Papers.arxiv_2309_11942.mediatedGraphG`,
  `Papers.arxiv_2309_11942.isAcyclic_mediatedGraphG`,
  `Papers.arxiv_2309_11942.mediatedGraphG_isBackDoorSet_empty`,
  `Papers.arxiv_2309_11942.frontdoorGraphH`,
  `Papers.arxiv_2309_11942.isAcyclic_frontdoorGraphH`,
  `Papers.arxiv_2309_11942.gFactorizedProb`, `Papers.arxiv_2309_11942.hFactorizedProb`,
  `Papers.arxiv_2309_11942.exists_hFactorization_of_gFactorization`,
  `Papers.arxiv_2309_11942.exists_gFactorization_of_hFactorization`,
  `Papers.arxiv_2309_11942.exists_hMeasure_of_gMeasure`,
  `Papers.arxiv_2309_11942.exists_gMeasure_of_hMeasure`,
  `Papers.arxiv_2309_11942.discretePMFMeasure`,
  `Papers.arxiv_2309_11942.isProbabilityMeasure_discretePMFMeasure`,
  `Papers.arxiv_2309_11942.discreteMarkovKernel`,
  `Papers.arxiv_2309_11942.isMarkovKernel_discreteMarkovKernel`,
  `Papers.arxiv_2309_11942.isBayesianInverse_discrete`
- `Papers.arxiv_2309_11942.frontdoorProb`, `Papers.arxiv_2309_11942.frontdoorProb_nonneg`,
  `Papers.arxiv_2309_11942.frontdoorProb_true_add_false_eq`,
  `Papers.arxiv_2309_11942.liftOutcomeKernel`,
  `Papers.arxiv_2309_11942.liftOutcomeKernelG`,
  `Papers.arxiv_2309_11942.q_interventional_eq_frontdoorProb`,
  `Papers.arxiv_2309_11942.q_interventional_eq_frontdoorMeasure`,
  `Papers.arxiv_2309_11942.totalEffect_eq_frontdoor_sub`,
  `Papers.arxiv_2309_11942.gAdjustment_eq_frontdoorProb`,
  `Papers.arxiv_2309_11942.gAdjustmentMeasure_eq_frontdoorMeasure`,
  `Papers.arxiv_2309_11942.gAdjustment_sub_eq_frontdoorProb_sub`,
  `Papers.arxiv_2309_11942.condEventProb_eq_sum_of_gFactorization`,
  `Papers.arxiv_2309_11942.totalEffect_g_eq_association`,
  `Papers.arxiv_2309_11942.totalEffect_g_eq_association_of_gFactorization`

## Source correspondence

Source: `main.tex` (`arXiv:2309.11942v2`, Section 3).

- Original mediation DAG and unconfounded identification (`main.tex:239-250`):
  `originalMediationDigraph`, `isAcyclic_originalMediationDigraph`,
  `probYx_eq_condProb_of_indepFun`, `probYxp_eq_condProb_of_indepFun`.
- Literature indirect effects (`main.tex:252-264`): `naturalIndirectEffectExp`,
  `nie_eq_avgNaturalIndirectEffect`, `interventionalIndirectEffect`,
  `interventionalIndirectEffectMeas`, `popInterventionIndirectEffect`,
  `popInterventionIndirectEffect_eq_realizedOutcome`, `nie_eq_iie_of_indepFun`, `nie_eq_iie`.
- Graphs $G, H$, distribution equivalence, front-door criterion, $G$-adjustment, and total
  effect (`main.tex:266-297`): `mediatedGraphG`, `isAcyclic_mediatedGraphG`,
  `mediatedGraphG_isBackDoorSet_empty`, `frontdoorGraphH`, `isAcyclic_frontdoorGraphH`,
  `gFactorizedProb`, `hFactorizedProb`, `exists_hFactorization_of_gFactorization`,
  `exists_gFactorization_of_hFactorization`, `exists_hMeasure_of_gMeasure`,
  `exists_gMeasure_of_hMeasure`, `discretePMFMeasure`,
  `isProbabilityMeasure_discretePMFMeasure`, `discreteMarkovKernel`,
  `isMarkovKernel_discreteMarkovKernel`, `isBayesianInverse_discrete`, `frontdoorProb`,
  `frontdoorProb_nonneg`, `frontdoorProb_true_add_false_eq`, `liftOutcomeKernel`,
  `liftOutcomeKernelG`, `q_interventional_eq_frontdoorProb`,
  `q_interventional_eq_frontdoorMeasure`, `totalEffect_eq_frontdoor_sub`,
  `gAdjustment_eq_frontdoorProb`, `gAdjustmentMeasure_eq_frontdoorMeasure`,
  `gAdjustment_sub_eq_frontdoorProb_sub`, `condEventProb_eq_sum_of_gFactorization`,
  `totalEffect_g_eq_association`, `totalEffect_g_eq_association_of_gFactorization`.

## Formalization Notes

General measurable-space (possibly continuous) confounder `𝒰` and mediator `𝒵` theorems
(`interventionalIndirectEffectMeas`, `exists_hMeasure_of_gMeasure`, `exists_gMeasure_of_hMeasure`,
`q_interventional_eq_frontdoorMeasure`, `gAdjustmentMeasure_eq_frontdoorMeasure`) accompany the
categorical finite-sum formalization of Section 3.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2309_11942
public section

/-! ### 1. Original Causal Mediation DAG and Literature Indirect Effects -/
section OriginalMediationAndLiterature
variable {Ω 𝒵 : Type*} [MeasurableSpace Ω]

/-- Original mediation DAG on `Fin 3` (`0=X, 1=Z, 2=Y`) with `0→1`, `1→2`, `0→2`. -/
def originalMediationDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)
/-- Definitional equality for `originalMediationDigraph`. -/
theorem originalMediationDigraph_def : originalMediationDigraph =
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)⟩ := by
  simp only [originalMediationDigraph]
/-- Adjacency characterization for `originalMediationDigraph`. -/
@[simp, grind =] theorem originalMediationDigraph_adj (u v : Fin 3) :
    originalMediationDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) := by
  simp only [originalMediationDigraph]
/-- `originalMediationDigraph` is acyclic. -/
theorem isAcyclic_originalMediationDigraph : originalMediationDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩

private theorem probY_arm_eq_condProb_of_indepFun {μ : Measure Ω} {X : Ω → Bool}
    {Y : Bool → Ω → Bool} {Yobs : Ω → Bool} (a : Bool) (hInd : IndepFun X (Y a) μ)
    (hCons : Yobs = realizedOutcome X Y) (hPos : probObsX X a μ ≠ 0) :
    μ.real {ω | Y a ω = true} = condProb Yobs X true a μ := by
  have hs : {ω | X ω = a ∧ Yobs ω = true} = X ⁻¹' {a} ∩ Y a ⁻¹' {true} := by
    ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, hCons,
      realizedOutcome_apply]; exact ⟨fun ⟨x, y⟩ ↦ ⟨x, x ▸ y⟩, fun ⟨x, y⟩ ↦ ⟨x, x ▸ y⟩⟩
  have hm := hInd.measure_inter_preimage_eq_mul {a} {true} (measurableSet_singleton a)
    (measurableSet_singleton true)
  rw [condProb_def, probJoint_def, hs, show μ.real (X ⁻¹' {a} ∩ Y a ⁻¹' {true}) =
    probObsX X a μ * μ.real {ω | Y a ω = true} by rw [measureReal_def, hm, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, probObsX_def]; rfl, mul_div_cancel_left₀ _ hPos]
/-- Under independence $X \perp Y_x$, consistency (`Yobs = realizedOutcome X Y`), and
`probObsX X true μ ≠ 0`, the interventional probability identifies as $p(y_x) = p(y \mid x)$. -/
theorem probYx_eq_condProb_of_indepFun {μ : Measure Ω} {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} (hInd : IndepFun X (Y true) μ) (hCons : Yobs = realizedOutcome X Y)
    (hPos : probObsX X true μ ≠ 0) : probYx Y μ = condProb Yobs X true true μ :=
  probYx_def Y μ ▸ probY_arm_eq_condProb_of_indepFun true hInd hCons hPos
/-- Under independence $X \perp Y_{x'}$, consistency (`Yobs = realizedOutcome X Y`), and
`probObsX X false μ ≠ 0`, the interventional probability identifies as
$p(y_{x'}) = p(y \mid x')$. -/
theorem probYxp_eq_condProb_of_indepFun {μ : Measure Ω} {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} (hInd : IndepFun X (Y false) μ) (hCons : Yobs = realizedOutcome X Y)
    (hPos : probObsX X false μ ≠ 0) : probYxp Y μ = condProb Yobs X true false μ :=
  probYxp_def Y μ ▸ probY_arm_eq_condProb_of_indepFun false hInd hCons hPos

/-- Pearl (2001) average natural (pure) indirect effect
$\mathrm{NIE} = E[Y_{x', Z_x}] - E[Y_{x', Z_{x'}}]$. -/
noncomputable def naturalIndirectEffectExp (Y : Bool → 𝒵 → Ω → ℝ) (Z : Bool → Ω → 𝒵)
    (μ : Measure Ω) : ℝ := (∫ ω, Y false (Z true ω) ω ∂μ) - ∫ ω, Y false (Z false ω) ω ∂μ
/-- Definitional equality for `naturalIndirectEffectExp`. -/
theorem naturalIndirectEffectExp_def (Y : Bool → 𝒵 → Ω → ℝ) (Z : Bool → Ω → 𝒵) (μ : Measure Ω) :
    naturalIndirectEffectExp Y Z μ = (∫ ω, Y false (Z true ω) ω ∂μ) -
      ∫ ω, Y false (Z false ω) ω ∂μ := by simp only [naturalIndirectEffectExp]
/-- Under integrability of both nested counterfactual arms, `naturalIndirectEffectExp Y Z μ`
equals `avgNaturalIndirectEffect Y Z false μ`. -/
theorem nie_eq_avgNaturalIndirectEffect {μ : Measure Ω} {Y : Bool → 𝒵 → Ω → ℝ}
    {Z : Bool → Ω → 𝒵} (h₀ : Integrable (fun ω ↦ Y false (Z false ω) ω) μ)
    (h₁ : Integrable (fun ω ↦ Y false (Z true ω) ω) μ) :
    naturalIndirectEffectExp Y Z μ = avgNaturalIndirectEffect Y Z false μ := by
  rw [naturalIndirectEffectExp_def, avgNaturalIndirectEffect_eq_sub h₀ h₁]
/-- Geneletti (2007) interventional indirect effect on finite mediator space `𝒵`, given by
$\sum_z (\mu(Z_x = z) - \mu(Z_{x'} = z))\, E[Y_{x', z}]$. -/
noncomputable def interventionalIndirectEffect [Fintype 𝒵] (Y : Bool → 𝒵 → Ω → ℝ)
    (Z : Bool → Ω → 𝒵) (μ : Measure Ω) : ℝ :=
  ∑ z : 𝒵, (μ.real {ω | Z true ω = z} - μ.real {ω | Z false ω = z}) * ∫ ω, Y false z ω ∂μ
/-- Definitional equality for `interventionalIndirectEffect`. -/
theorem interventionalIndirectEffect_def [Fintype 𝒵] (Y : Bool → 𝒵 → Ω → ℝ)
    (Z : Bool → Ω → 𝒵) (μ : Measure Ω) : interventionalIndirectEffect Y Z μ = ∑ z : 𝒵,
      (μ.real {ω | Z true ω = z} - μ.real {ω | Z false ω = z}) * ∫ ω, Y false z ω ∂μ := by
  simp only [interventionalIndirectEffect]
/-- Geneletti (2007) interventional indirect effect on an arbitrary measurable mediator space
`𝒵`, given by $\int E[Y_{x', z}]\, d(\mu \circ Z_x^{-1})(z) - \int E[Y_{x', z}]\,
d(\mu \circ Z_{x'}^{-1})(z)$. -/
noncomputable def interventionalIndirectEffectMeas [MeasurableSpace 𝒵] (Y : Bool → 𝒵 → Ω → ℝ)
    (Z : Bool → Ω → 𝒵) (μ : Measure Ω) : ℝ :=
  (∫ z, (∫ ω, Y false z ω ∂μ) ∂(μ.map (Z true))) -
    ∫ z, (∫ ω, Y false z ω ∂μ) ∂(μ.map (Z false))
/-- Definitional equality for `interventionalIndirectEffectMeas`. -/
theorem interventionalIndirectEffectMeas_def [MeasurableSpace 𝒵] (Y : Bool → 𝒵 → Ω → ℝ)
    (Z : Bool → Ω → 𝒵) (μ : Measure Ω) : interventionalIndirectEffectMeas Y Z μ =
      (∫ z, (∫ ω, Y false z ω ∂μ) ∂(μ.map (Z true))) -
        ∫ z, (∫ ω, Y false z ω ∂μ) ∂(μ.map (Z false)) := by
  simp only [interventionalIndirectEffectMeas]
/-- On a finite discrete mediator space `𝒵` under a finite measure,
`interventionalIndirectEffectMeas` agrees with `interventionalIndirectEffect`. -/
theorem interventionalIndirectEffectMeas_eq_interventionalIndirectEffect [MeasurableSpace 𝒵]
    [Fintype 𝒵] [MeasurableSingletonClass 𝒵] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Bool → 𝒵 → Ω → ℝ} {Z : Bool → Ω → 𝒵} (hZ : ∀ t, Measurable (Z t)) :
    interventionalIndirectEffectMeas Y Z μ = interventionalIndirectEffect Y Z μ := by
  have hint (t : Bool) : IsFiniteMeasure (μ.map (Z t)) := Measure.isFiniteMeasure_map μ (Z t)
  rw [interventionalIndirectEffectMeas_def, interventionalIndirectEffect_def,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hr (t : Bool) : (μ.map (Z t)).real {z} = μ.real {ω | Z t ω = z} := by
    rw [Measure.real, Measure.real, Measure.map_apply (hZ t) (measurableSet_singleton z)]; rfl
  simp only [smul_eq_mul, hr]; ring
/-- Fulcher et al. (2020) population intervention indirect effect
$\mathrm{PIIE} = E[Y_{X, Z_X}] - E[Y_{X, Z_{x'}}]$. -/
noncomputable def popInterventionIndirectEffect (X : Ω → Bool) (Y : Bool → 𝒵 → Ω → ℝ)
    (Z : Bool → Ω → 𝒵) (μ : Measure Ω) : ℝ :=
  (∫ ω, Y (X ω) (Z (X ω) ω) ω ∂μ) - ∫ ω, Y (X ω) (Z false ω) ω ∂μ
/-- Definitional equality for `popInterventionIndirectEffect`. -/
theorem popInterventionIndirectEffect_def (X : Ω → Bool) (Y : Bool → 𝒵 → Ω → ℝ)
    (Z : Bool → Ω → 𝒵) (μ : Measure Ω) : popInterventionIndirectEffect X Y Z μ =
      (∫ ω, Y (X ω) (Z (X ω) ω) ω ∂μ) - ∫ ω, Y (X ω) (Z false ω) ω ∂μ := by
  simp only [popInterventionIndirectEffect]
/-- Realized-outcome form of `popInterventionIndirectEffect`. -/
theorem popInterventionIndirectEffect_eq_realizedOutcome (X : Ω → Bool) (Y : Bool → 𝒵 → Ω → ℝ)
    (Z : Bool → Ω → 𝒵) (μ : Measure Ω) : popInterventionIndirectEffect X Y Z μ =
      (∫ ω, realizedOutcome X (fun t ω' ↦ Y t (Z t ω') ω') ω ∂μ) -
        ∫ ω, realizedOutcome X (fun t ω' ↦ Y t (Z false ω') ω') ω ∂μ := by
  rw [popInterventionIndirectEffect_def]; simp only [realizedOutcome_apply]

private theorem nested_fun_eq_sum_indicator {Ω' : Type*} [Fintype 𝒵]
    (Y : Bool → 𝒵 → Ω' → ℝ) (Z : Bool → Ω' → 𝒵) (t : Bool) : (fun ω ↦ Y false (Z t ω) ω) =
      fun ω ↦ ∑ z : 𝒵, (Z t ⁻¹' {z}).indicator (fun ω' ↦ Y false z ω') ω := by
  ext ω; rw [Finset.sum_eq_single_of_mem (Z t ω) (Finset.mem_univ _) fun b _ hb ↦
    indicator_of_notMem (by simp [Ne.symm hb]) _, indicator_of_mem (by simp)]
private theorem integral_nested_arm_of_indepFun [MeasurableSpace 𝒵] [Fintype 𝒵]
    [MeasurableSingletonClass 𝒵] {μ : Measure Ω} {Y : Bool → 𝒵 → Ω → ℝ}
    {Z : Bool → Ω → 𝒵} (t : Bool) (hZ : Measurable (Z t)) (hYi : ∀ z, Integrable (Y false z) μ)
    (hInd : ∀ z, IndepFun (Z t) (fun ω ↦ Y false z ω) μ) :
    ∫ ω, Y false (Z t ω) ω ∂μ = ∑ z : 𝒵, μ.real {ω | Z t ω = z} * ∫ ω, Y false z ω ∂μ := by
  rw [nested_fun_eq_sum_indicator, integral_finsetSum Finset.univ fun z _ ↦
    (hYi z).indicator (hZ (measurableSet_singleton z))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_indicator (hZ (measurableSet_singleton z))]
  exact Indep.setIntegral_eq_smul (f := id) hZ.comap_le ((Indep_iff _ _ _).mpr
    ((IndepFun_iff _ _ _).mp (hInd z))) (hYi z).aemeasurable ⟨{z}, measurableSet_singleton z, rfl⟩
    (hYi z).aestronglyMeasurable.aestronglyMeasurable_id_map
/-- **VanderWeele et al. (2014) identity ($\mathrm{NIE} = \mathrm{IIE}$)**: on a finite mediator
space `𝒵`, if each `Z t` is measurable, each `Y false z` is integrable, and
$Z_t \perp Y_{x', z}$ for all `t` and `z`, then `naturalIndirectEffectExp Y Z μ` equals
`interventionalIndirectEffect Y Z μ`. -/
theorem nie_eq_iie_of_indepFun [MeasurableSpace 𝒵] [Fintype 𝒵] [MeasurableSingletonClass 𝒵]
    {μ : Measure Ω} {Y : Bool → 𝒵 → Ω → ℝ} {Z : Bool → Ω → 𝒵}
    (hZ : ∀ t, Measurable (Z t)) (hY_int : ∀ z, Integrable (Y false z) μ)
    (hInd : ∀ t : Bool, ∀ z : 𝒵, IndepFun (Z t) (fun ω ↦ Y false z ω) μ) :
    naturalIndirectEffectExp Y Z μ = interventionalIndirectEffect Y Z μ := by
  rw [naturalIndirectEffectExp_def, interventionalIndirectEffect_def,
    integral_nested_arm_of_indepFun true (hZ true) hY_int (hInd true),
    integral_nested_arm_of_indepFun false (hZ false) hY_int (hInd false), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **VanderWeele et al. (2014) identity ($\mathrm{NIE} = \mathrm{IIE}$)** under sequential
ignorability (`IsSequentialIgnorable`) on a standard Borel finite-measure space `Ω` with finite
mediator space `𝒵`. -/
theorem nie_eq_iie [StandardBorelSpace Ω] [MeasurableSpace 𝒵] [Fintype 𝒵]
    [MeasurableSingletonClass 𝒵] {X : Ω → Bool} {Z : Bool → Ω → 𝒵} {Y : Bool → 𝒵 → Ω → ℝ}
    {hX : Measurable X} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hSI : IsSequentialIgnorable X Z Y hX μ) (hZ : ∀ t, Measurable (Z t))
    (hY : ∀ t' z, Measurable (Y t' z)) (hY_int : ∀ t' z, Integrable (Y t' z) μ) :
    naturalIndirectEffectExp Y Z μ = interventionalIndirectEffect Y Z μ := by
  have hint t : Integrable (fun ω ↦ Y false (Z t ω) ω) μ := by
    rw [nested_fun_eq_sum_indicator]; exact integrable_finsetSum Finset.univ fun z _ ↦
      (hY_int false z).indicator (hZ t (measurableSet_singleton z))
  rw [nie_eq_avgNaturalIndirectEffect (hint false) (hint true),
    hSI.avgNaturalIndirectEffect_eq_sum hZ hY hY_int false, interventionalIndirectEffect_def]
  simp only [smul_eq_mul]
end OriginalMediationAndLiterature

/-! ### 2. Causal DAGs $G$ and $H$, Distribution Equivalence, and Front-Door Formula -/
section GraphsGHAndFrontDoor

/-- Refined mediation graph $G$ on `Fin 4` (`0=X, 1=U, 2=Z, 3=Y`): `0→2, 2→3, 0→1, 1→3`. -/
def mediatedGraphG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
/-- Definitional equality for `mediatedGraphG`. -/
theorem mediatedGraphG_def : mediatedGraphG = ⟨fun u v ↦
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3)⟩ := by
  simp only [mediatedGraphG]
/-- Adjacency characterization for `mediatedGraphG`. -/
@[simp, grind =] theorem mediatedGraphG_adj (u v : Fin 4) : mediatedGraphG.Adj u v ↔
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by
  simp only [mediatedGraphG]
/-- `mediatedGraphG` is acyclic. -/
theorem isAcyclic_mediatedGraphG : mediatedGraphG.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
/-- In $G$, `∅` is a back-door set for `(X, Y)` (`{0}` to `{3}`), as `0` has no incoming
edges and `mediatedGraphG` has only directed paths from $X$ to $Y$. -/
theorem mediatedGraphG_isBackDoorSet_empty : mediatedGraphG.IsBackDoorSet {0} {3} ∅ := by
  refine ⟨Set.empty_disjoint _, fun ⟨x, hx, y, hy, w, _⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  cases w with
  | consFwd h₁ _ => exact h₁.1 rfl
  | consBwd h₁ _ =>
    rcases h₁.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
/-- Reversed-confounder front-door graph $H$ on `Fin 4` (`0→2, 2→3, 1→0, 1→3`). -/
def frontdoorGraphH : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3)
/-- Definitional equality for `frontdoorGraphH`. -/
theorem frontdoorGraphH_def : frontdoorGraphH = ⟨fun u v ↦
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3)⟩ := by
  simp only [frontdoorGraphH]
/-- Adjacency characterization for `frontdoorGraphH`. -/
@[simp, grind =] theorem frontdoorGraphH_adj (u v : Fin 4) : frontdoorGraphH.Adj u v ↔
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) := by
  simp only [frontdoorGraphH]
/-- `frontdoorGraphH` is acyclic. -/
theorem isAcyclic_frontdoorGraphH : frontdoorGraphH.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.swap 0 1, ?_⟩
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

section FactorizedPMFs
variable {𝒰 𝒵 : Type*}
/-- Joint PMF factorizing along $G$: $p(x) p(u \mid x) p(z \mid x) p(y \mid u, z)$. -/
def gFactorizedProb (pX : Bool → ℝ) (pU_given_X : Bool → 𝒰 → ℝ) (pZ_given_X : Bool → 𝒵 → ℝ)
    (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ) (x : Bool) (u : 𝒰) (z : 𝒵) (y : Bool) : ℝ :=
  pX x * pU_given_X x u * pZ_given_X x z * pY_given_UZ u z y
/-- Definitional equality for `gFactorizedProb`. -/
theorem gFactorizedProb_def (pX : Bool → ℝ) (pU_given_X : Bool → 𝒰 → ℝ)
    (pZ_given_X : Bool → 𝒵 → ℝ) (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ) :
    gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ =
      fun x u z y ↦ pX x * pU_given_X x u * pZ_given_X x z * pY_given_UZ u z y := by
  funext x u z y; simp only [gFactorizedProb]
/-- Pointwise evaluation of `gFactorizedProb`. -/
@[simp, grind =] theorem gFactorizedProb_apply (pX : Bool → ℝ) (pU_given_X : Bool → 𝒰 → ℝ)
    (pZ_given_X : Bool → 𝒵 → ℝ) (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ) (x : Bool) (u : 𝒰) (z : 𝒵)
    (y : Bool) : gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y =
      pX x * pU_given_X x u * pZ_given_X x z * pY_given_UZ u z y := by simp only [gFactorizedProb]
/-- Joint PMF factorizing along $H$: $p(u) p(x \mid u) p(z \mid x) p(y \mid u, z)$. -/
def hFactorizedProb (pU : 𝒰 → ℝ) (pX_given_U : 𝒰 → Bool → ℝ) (pZ_given_X : Bool → 𝒵 → ℝ)
    (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ) (x : Bool) (u : 𝒰) (z : 𝒵) (y : Bool) : ℝ :=
  pU u * pX_given_U u x * pZ_given_X x z * pY_given_UZ u z y
/-- Definitional equality for `hFactorizedProb`. -/
theorem hFactorizedProb_def (pU : 𝒰 → ℝ) (pX_given_U : 𝒰 → Bool → ℝ) (pZ_given_X : Bool → 𝒵 → ℝ)
    (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ) : hFactorizedProb pU pX_given_U pZ_given_X pY_given_UZ =
      fun x u z y ↦ pU u * pX_given_U u x * pZ_given_X x z * pY_given_UZ u z y := by
  funext x u z y; simp only [hFactorizedProb]
/-- Pointwise evaluation of `hFactorizedProb`. -/
@[simp, grind =] theorem hFactorizedProb_apply (pU : 𝒰 → ℝ) (pX_given_U : 𝒰 → Bool → ℝ)
    (pZ_given_X : Bool → 𝒵 → ℝ) (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ) (x : Bool) (u : 𝒰) (z : 𝒵)
    (y : Bool) : hFactorizedProb pU pX_given_U pZ_given_X pY_given_UZ x u z y =
      pU u * pX_given_U u x * pZ_given_X x z * pY_given_UZ u z y := by simp only [hFactorizedProb]
end FactorizedPMFs

private theorem bayes_swap_pmf {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ}
    {k : α → β → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1)
    (hk_nn : ∀ a b, 0 ≤ k a b) (hk_sum : ∀ a, ∑ b : β, k a b = 1) :
    ∃ (q : β → ℝ) (r : β → α → ℝ), (∀ b, 0 ≤ q b) ∧ (∑ b : β, q b = 1) ∧
      (∀ b a, 0 ≤ r b a) ∧ (∀ b, ∑ a : α, r b a = 1) ∧ (∀ b a, q b * r b a = p a * k a b) := by
  classical
  have ⟨a₀⟩ : Nonempty α := by
    by_contra h; simp [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] at hp_sum
  let q : β → ℝ := fun b ↦ ∑ a : α, p a * k a b
  let r : β → α → ℝ := fun b a ↦ if q b = 0 then (if a = a₀ then 1 else 0) else p a * k a b / q b
  have hq b : 0 ≤ q b := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hp_nn a) (hk_nn a b)
  refine ⟨q, r, hq, ?_, fun b a ↦ ?_, fun b ↦ ?_, fun b a ↦ ?_⟩
  · simp only [q]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hk_sum, mul_one, hp_sum]
  · dsimp only [r]; split_ifs
    exacts [zero_le_one, le_rfl, div_nonneg (mul_nonneg (hp_nn a) (hk_nn a b)) (hq b)]
  · dsimp only [r]; split_ifs with h0; · simp
    · simp only [← Finset.sum_div]; exact div_self h0
  · dsimp only [r]; by_cases h0 : q b = 0
    · simp only [h0, ↓reduceIte, zero_mul]; exact ((Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
        mul_nonneg (hp_nn a') (hk_nn a' b)).mp h0 a (Finset.mem_univ a)).symm
    · simp only [h0, ↓reduceIte]; exact mul_div_cancel₀ _ h0
/-- **Distribution equivalence ($G \to H$)**: any $G$-factorized specification on finite `𝒰`
admits a normalized prior `pU` and conditional `pX_given_U` satisfying Bayes' rule and yielding
the exact same joint and `𝒰`-marginalized $H$-factorized probabilities. -/
theorem exists_hFactorization_of_gFactorization {𝒰 𝒵 : Type*} [Fintype 𝒰] (pX : Bool → ℝ)
    (pU_given_X : Bool → 𝒰 → ℝ) (pZ_given_X : Bool → 𝒵 → ℝ) (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ)
    (hpX_nn : ∀ x, 0 ≤ pX x) (hpX_sum : ∑ x : Bool, pX x = 1) (hpU_nn : ∀ x u, 0 ≤ pU_given_X x u)
    (hpU_sum : ∀ x, ∑ u : 𝒰, pU_given_X x u = 1) :
    ∃ (pU : 𝒰 → ℝ) (pX_given_U : 𝒰 → Bool → ℝ), (∀ u, 0 ≤ pU u) ∧ (∑ u : 𝒰, pU u = 1) ∧
      (∀ u x, 0 ≤ pX_given_U u x) ∧ (∀ u, ∑ x : Bool, pX_given_U u x = 1) ∧
      (∀ u x, pU u * pX_given_U u x = pX x * pU_given_X x u) ∧
      (∀ x u z y, hFactorizedProb pU pX_given_U pZ_given_X pY_given_UZ x u z y =
        gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y) ∧
      (∀ x z y, ∑ u : 𝒰, hFactorizedProb pU pX_given_U pZ_given_X pY_given_UZ x u z y =
        ∑ u : 𝒰, gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y) := by
  obtain ⟨pU, pXU, h1, h2, h3, h4, hb⟩ := bayes_swap_pmf hpX_nn hpX_sum hpU_nn hpU_sum
  have hj x u z y : hFactorizedProb pU pXU pZ_given_X pY_given_UZ x u z y =
      gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y := by simp [hb u x]
  exact ⟨pU, pXU, h1, h2, h3, h4, hb, hj, fun x z y ↦ Finset.sum_congr rfl fun u _ ↦ hj x u z y⟩
/-- **Distribution equivalence ($H \to G$)**: any $H$-factorized specification on finite `𝒰`
admits a normalized marginal `pX` and conditional `pU_given_X` satisfying Bayes' rule and
yielding the exact same joint and `𝒰`-marginalized $G$-factorized probabilities. -/
theorem exists_gFactorization_of_hFactorization {𝒰 𝒵 : Type*} [Fintype 𝒰] (pU : 𝒰 → ℝ)
    (pX_given_U : 𝒰 → Bool → ℝ) (pZ_given_X : Bool → 𝒵 → ℝ) (pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ)
    (hpU_nn : ∀ u, 0 ≤ pU u) (hpU_sum : ∑ u : 𝒰, pU u = 1) (hpXU_nn : ∀ u x, 0 ≤ pX_given_U u x)
    (hpXU_sum : ∀ u, ∑ x : Bool, pX_given_U u x = 1) :
    ∃ (pX : Bool → ℝ) (pU_given_X : Bool → 𝒰 → ℝ), (∀ x, 0 ≤ pX x) ∧ (∑ x : Bool, pX x = 1) ∧
      (∀ x u, 0 ≤ pU_given_X x u) ∧ (∀ x, ∑ u : 𝒰, pU_given_X x u = 1) ∧
      (∀ x u, pX x * pU_given_X x u = pU u * pX_given_U u x) ∧
      (∀ x u z y, gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y =
        hFactorizedProb pU pX_given_U pZ_given_X pY_given_UZ x u z y) ∧
      (∀ x z y, ∑ u : 𝒰, gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y =
        ∑ u : 𝒰, hFactorizedProb pU pX_given_U pZ_given_X pY_given_UZ x u z y) := by
  obtain ⟨pX, pUX, h1, h2, h3, h4, hb⟩ := bayes_swap_pmf hpU_nn hpU_sum hpXU_nn hpXU_sum
  have hj x u z y : gFactorizedProb pX pUX pZ_given_X pY_given_UZ x u z y =
      hFactorizedProb pU pX_given_U pZ_given_X pY_given_UZ x u z y := by simp [hb x u]
  exact ⟨pX, pUX, h1, h2, h3, h4, hb, hj, fun x z y ↦ Finset.sum_congr rfl fun u _ ↦ hj x u z y⟩

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
private theorem compProd_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsSFiniteKernel κ] (a : α) (b : β) : (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [show ({(a, b)} : Set (α × β)) = {a} ×ˢ {b} by ext ⟨_, _⟩; simp,
    Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' a (κ.measurable_coe (measurableSet_singleton b)), smul_eq_mul]
private theorem measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) : μ = ν := by
  classical
  ext s _; let t : Finset α := (toFinite s).toFinset
  have hd : (t : Set α).PairwiseDisjoint (fun a ↦ ({a} : Set α)) := fun _ _ _ _ ↦
    disjoint_singleton.mpr
  rw [show s = ⋃ a ∈ t, ({a} : Set α) by ext x; simp [t], measure_biUnion_finset hd
    fun _ _ ↦ measurableSet_singleton _, measure_biUnion_finset hd
    fun _ _ ↦ measurableSet_singleton _]; exact Finset.sum_congr rfl fun a _ ↦ h a

section DiscretePMF
variable {α : Type*} [Fintype α] [MeasurableSpace α]
/-- Discrete measure associated to a finite PMF `p : α → ℝ`. -/
noncomputable def discretePMFMeasure (p : α → ℝ) : Measure α :=
  ∑ a : α, ENNReal.ofReal (p a) • Measure.dirac a
/-- Definitional equality for `discretePMFMeasure`. -/
theorem discretePMFMeasure_def (p : α → ℝ) :
    discretePMFMeasure p = ∑ a : α, ENNReal.ofReal (p a) • Measure.dirac a := by
  simp only [discretePMFMeasure]
/-- Singleton evaluation for `discretePMFMeasure`. -/
@[simp, grind =] theorem discretePMFMeasure_singleton [MeasurableSingletonClass α] (p : α → ℝ)
    (a : α) : discretePMFMeasure p {a} = ENNReal.ofReal (p a) := by
  classical
  rw [discretePMFMeasure_def, measure_finset_sum_apply]
  exact (Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb ↦ by
    simp [Measure.dirac_apply' _ (measurableSet_singleton a), hb]).trans
    (by simp [Measure.dirac_apply' _ (measurableSet_singleton a)])
/-- `discretePMFMeasure p` is a probability measure when `p ≥ 0` and `∑ a, p a = 1`. -/
theorem isProbabilityMeasure_discretePMFMeasure {p : α → ℝ}
    (hnn : ∀ a, 0 ≤ p a) (hsum : ∑ a : α, p a = 1) :
    IsProbabilityMeasure (discretePMFMeasure p) := by
  constructor; rw [discretePMFMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnn a), hsum, ENNReal.ofReal_one]
variable {β : Type*} [Fintype β] [MeasurableSingletonClass α] [MeasurableSpace β]
/-- Discrete Markov kernel built from a conditional PMF `k : α → β → ℝ`. -/
noncomputable def discreteMarkovKernel (k : α → β → ℝ) : Kernel α β where
  toFun a := discretePMFMeasure (k a)
  measurable' := fun _ _ ↦ Set.Finite.measurableSet (toFinite _)
/-- Definitional equality for `discreteMarkovKernel`. -/
theorem discreteMarkovKernel_def (k : α → β → ℝ) :
    (discreteMarkovKernel k : α → Measure β) = fun a ↦ discretePMFMeasure (k a) := by
  simp only [discreteMarkovKernel]; rfl
/-- Pointwise evaluation for `discreteMarkovKernel`. -/
@[simp, grind =] theorem discreteMarkovKernel_apply (k : α → β → ℝ) (a : α) :
    discreteMarkovKernel k a = discretePMFMeasure (k a) := by rw [discreteMarkovKernel_def]
/-- `discreteMarkovKernel k` is Markov whenever each `k a` is nonnegative and sums to `1`. -/
theorem isMarkovKernel_discreteMarkovKernel {k : α → β → ℝ}
    (hnn : ∀ a b, 0 ≤ k a b) (hsum : ∀ a, ∑ b : β, k a b = 1) :
    IsMarkovKernel (discreteMarkovKernel k) :=
  ⟨fun a ↦ isProbabilityMeasure_discretePMFMeasure (hnn a) (hsum a)⟩
end DiscretePMF

/-- Discrete Bayes inversion `p(u) p(x | u) = p(x) p(u | x)` yields `IsBayesianInverse`. -/
theorem isBayesianInverse_discrete {𝒰 : Type*} [Fintype 𝒰] [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {pU : 𝒰 → ℝ} {pX : Bool → ℝ} {pX_given_U : 𝒰 → Bool → ℝ}
    {pU_given_X : Bool → 𝒰 → ℝ} (hpU_nn : ∀ u, 0 ≤ pU u) (hpX_nn : ∀ x, 0 ≤ pX x)
    (hpXU_nn : ∀ u x, 0 ≤ pX_given_U u x) (hpXU_sum : ∀ u, ∑ x : Bool, pX_given_U u x = 1)
    (hpUX_nn : ∀ x u, 0 ≤ pU_given_X x u) (hpUX_sum : ∀ x, ∑ u : 𝒰, pU_given_X x u = 1)
    (hpX_eq : ∀ x, (discreteMarkovKernel pX_given_U ∘ₘ discretePMFMeasure pU) {x} =
      ENNReal.ofReal (pX x)) (hbayes : ∀ u x, pU u * pX_given_U u x = pX x * pU_given_X x u) :
    IsBayesianInverse (discretePMFMeasure pU) (discreteMarkovKernel pX_given_U)
      (discreteMarkovKernel pU_given_X) := by
  have := isMarkovKernel_discreteMarkovKernel hpXU_nn hpXU_sum
  have := isMarkovKernel_discreteMarkovKernel hpUX_nn hpUX_sum
  rw [isBayesianInverse_iff]; refine measure_eq_of_singleton_eq fun ⟨x, u⟩ ↦ ?_
  rw [compProd_singleton, hpX_eq x, discreteMarkovKernel_apply, discretePMFMeasure_singleton,
    Measure.map_apply measurable_swap (measurableSet_singleton (x, u)), show Prod.swap ⁻¹'
      ({(x, u)} : Set (Bool × 𝒰)) = {(u, x)} by ext ⟨_, _⟩; simp [eq_comm, and_comm],
    compProd_singleton, discretePMFMeasure_singleton, discreteMarkovKernel_apply,
    discretePMFMeasure_singleton, ← ENNReal.ofReal_mul (hpX_nn x),
    ← ENNReal.ofReal_mul (hpU_nn u), hbayes u x]

section FrontDoorFormula
variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [Fintype 𝒵] (μ : Measure Ω)
  (X : Ω → Bool) (Z : Ω → 𝒵) (Yobs : Ω → Bool)
/-- Observational front-door formula
$\sum_z p(z \mid a) \sum_{\dot{x}} p(y \mid \dot{x}, z) p(\dot{x})$ for exposure value `a`.
-/
noncomputable def frontdoorProb (a : Bool) : ℝ :=
  ∑ z : 𝒵, condEventProb {ω | Z ω = z} {ω | X ω = a} μ * ∑ xdot : Bool,
    condEventProb {ω | Yobs ω = true} {ω | X ω = xdot ∧ Z ω = z} μ * probObsX X xdot μ
/-- Definitional equality for `frontdoorProb`. -/
theorem frontdoorProb_def : frontdoorProb μ X Z Yobs = fun a ↦
    ∑ z : 𝒵, condEventProb {ω | Z ω = z} {ω | X ω = a} μ * ∑ xdot : Bool,
      condEventProb {ω | Yobs ω = true} {ω | X ω = xdot ∧ Z ω = z} μ * probObsX X xdot μ := by
  funext a; simp only [frontdoorProb]
/-- Pointwise evaluation of `frontdoorProb`. -/
@[simp, grind =] theorem frontdoorProb_apply (a : Bool) : frontdoorProb μ X Z Yobs a =
    ∑ z : 𝒵, condEventProb {ω | Z ω = z} {ω | X ω = a} μ * ∑ xdot : Bool,
      condEventProb {ω | Yobs ω = true} {ω | X ω = xdot ∧ Z ω = z} μ * probObsX X xdot μ := by
  simp only [frontdoorProb]
/-- Nonnegativity of `frontdoorProb`. -/
theorem frontdoorProb_nonneg (a : Bool) : 0 ≤ frontdoorProb μ X Z Yobs a := by
  rw [frontdoorProb_apply]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (condEventProb_nonneg _ _ μ) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (condEventProb_nonneg _ _ μ) (probObsX_nonneg _ _ _))
/-- Expanded-sum form of `frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false`. -/
theorem frontdoorProb_true_add_false_eq :
    frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false = ∑ z : 𝒵,
      (condEventProb {ω | Z ω = z} {ω | X ω = true} μ +
        condEventProb {ω | Z ω = z} {ω | X ω = false} μ) * ∑ xdot : Bool,
          condEventProb {ω | Yobs ω = true} {ω | X ω = xdot ∧ Z ω = z} μ * probObsX X xdot μ := by
  rw [frontdoorProb_apply, frontdoorProb_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end FrontDoorFormula

/-- Lift an outcome kernel `κY : Kernel (𝒰 × 𝒵) Bool` along `((u, x), z) ↦ (u, z)`. -/
noncomputable def liftOutcomeKernel {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
    (κY : Kernel (𝒰 × 𝒵) Bool) : Kernel ((𝒰 × Bool) × 𝒵) Bool :=
  κY.comap (fun p : (𝒰 × Bool) × 𝒵 ↦ (p.1.1, p.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
/-- Definitional equality for `liftOutcomeKernel`. -/
theorem liftOutcomeKernel_def {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
    (κY : Kernel (𝒰 × 𝒵) Bool) : liftOutcomeKernel κY = κY.comap (fun p : (𝒰 × Bool) × 𝒵 ↦
      (p.1.1, p.2)) ((measurable_fst.comp measurable_fst).prodMk measurable_snd) := by
  simp only [liftOutcomeKernel]
/-- Pointwise evaluation for `liftOutcomeKernel`. -/
@[simp, grind =] theorem liftOutcomeKernel_apply {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒵] (κY : Kernel (𝒰 × 𝒵) Bool) (p : (𝒰 × Bool) × 𝒵) :
    liftOutcomeKernel κY p = κY (p.1.1, p.2) := by
  rw [liftOutcomeKernel_def, Kernel.comap_apply]

/-- Lift an outcome kernel `κY : Kernel (𝒰 × 𝒵) Bool` along `((x, u), z) ↦ (u, z)` for
DAG $G$. -/
noncomputable def liftOutcomeKernelG {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
    (κY : Kernel (𝒰 × 𝒵) Bool) : Kernel ((Bool × 𝒰) × 𝒵) Bool :=
  κY.comap (fun p : (Bool × 𝒰) × 𝒵 ↦ (p.1.2, p.2))
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
/-- Definitional equality for `liftOutcomeKernelG`. -/
theorem liftOutcomeKernelG_def {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
    (κY : Kernel (𝒰 × 𝒵) Bool) : liftOutcomeKernelG κY = κY.comap (fun p : (Bool × 𝒰) × 𝒵 ↦
      (p.1.2, p.2)) ((measurable_snd.comp measurable_fst).prodMk measurable_snd) := by
  simp only [liftOutcomeKernelG]
/-- Pointwise evaluation for `liftOutcomeKernelG`. -/
@[simp, grind =] theorem liftOutcomeKernelG_apply {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒵] (κY : Kernel (𝒰 × 𝒵) Bool) (p : (Bool × 𝒰) × 𝒵) :
    liftOutcomeKernelG κY p = κY (p.1.2, p.2) := by
  rw [liftOutcomeKernelG_def, Kernel.comap_apply]

private lemma condEventProb_pred {Ω : Type*} [MeasurableSpace Ω] (P Q : Ω → Prop)
    (μ : Measure Ω) : condEventProb {ω | P ω} {ω | Q ω} μ =
      μ.real {ω | P ω ∧ Q ω} / μ.real {ω | Q ω} := by rw [condEventProb_def]; rfl

private theorem obs_marginal_singletons_of_frontdoor {Ω 𝒰 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] {μ : Measure Ω}
    {X : Ω → Bool} {U : Ω → 𝒰} {Z : Ω → 𝒵} {Yobs : Ω → Bool} (hX : Measurable X)
    (hU : Measurable U) (hZ : Measurable Z) (hY : Measurable Yobs) {μU : Measure 𝒰}
    [IsProbabilityMeasure μU]
    {κX : Kernel 𝒰 Bool} [IsMarkovKernel κX] {κZ : Kernel Bool 𝒵} [IsMarkovKernel κZ]
    {κY : Kernel (𝒰 × 𝒵) Bool} [IsMarkovKernel κY] {π : Kernel Bool 𝒰} [IsMarkovKernel π]
    (hπ : IsBayesianInverse μU κX π) (hJoint : μ.map (fun ω ↦ (((U ω, X ω), Z ω), Yobs ω)) =
      ((μU ⊗ₘ κX) ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY) :
    (∀ x, probObsX X x μ = (κX ∘ₘ μU).real {x}) ∧
    (∀ x z, μ.real {ω | Z ω = z ∧ X ω = x} = (κX ∘ₘ μU).real {x} * (κZ x).real {z}) ∧
    (∀ x z, μ.real {ω | Yobs ω = true ∧ (X ω = x ∧ Z ω = z)} = (κX ∘ₘ μU).real {x} *
      (κZ x).real {z} * (obsFrontdoorOutcomeKernel π κY (x, z)).real {true}) := by
  let φ : Ω → (Bool × 𝒵) × Bool := fun ω ↦ ((X ω, Z ω), Yobs ω)
  have hφ : Measurable φ := (hX.prodMk hZ).prodMk hY
  have hproj : Measurable (fun p : ((𝒰 × Bool) × 𝒵) × Bool ↦ ((p.1.1.2, p.1.2), p.2)) :=
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hMap : μ.map φ = ((κX ∘ₘ μU) ⊗ₘ κZ) ⊗ₘ obsFrontdoorOutcomeKernel π κY := by
    change μ.map ((fun p : ((𝒰 × Bool) × 𝒵) × Bool ↦ ((p.1.1.2, p.1.2), p.2)) ∘
      (fun ω ↦ (((U ω, X ω), Z ω), Yobs ω))) = _
    rw [← Measure.map_map hproj (((hU.prodMk hX).prodMk hZ).prodMk hY), hJoint,
      liftOutcomeKernel_def]
    exact map_obs_marginal_frontdoor hπ κZ κY
  refine ⟨fun x ↦ ?_, fun x z ↦ ?_, fun x z ↦ ?_⟩
  · rw [probObsX_def, show {ω | X ω = x} = φ ⁻¹' (({x} ×ˢ univ) ×ˢ univ) by ext ω; simp [φ],
      Measure.real, ← Measure.map_apply hφ (((measurableSet_singleton x).prod .univ).prod .univ),
      hMap, Measure.compProd_apply_prod ((measurableSet_singleton x).prod .univ) .univ]
    simp_rw [measure_univ (μ := obsFrontdoorOutcomeKernel π κY _), setLIntegral_one]
    rw [Measure.compProd_apply_prod (measurableSet_singleton x) .univ]
    simp_rw [measure_univ (μ := κZ _), setLIntegral_one]; rfl
  · rw [Measure.real, show {ω | Z ω = z ∧ X ω = x} = φ ⁻¹' (({(x, z)} : Set (Bool × 𝒵)) ×ˢ univ)
      by ext ω; simp [φ, and_comm], ← Measure.map_apply hφ ((measurableSet_singleton (x, z)).prod
      .univ), hMap, Measure.compProd_apply_prod (measurableSet_singleton (x, z)) .univ]
    simp_rw [measure_univ (μ := obsFrontdoorOutcomeKernel π κY _), setLIntegral_one]
    rw [compProd_singleton, ENNReal.toReal_mul]; rfl
  · rw [Measure.real, show {ω | Yobs ω = true ∧ (X ω = x ∧ Z ω = z)} = φ ⁻¹' {((x, z), true)}
        by ext ω; simp [φ, and_comm], ← Measure.map_apply hφ (measurableSet_singleton _), hMap,
      compProd_singleton, compProd_singleton, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

private theorem latentFrontdoorLaw_real_eq_sum {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒵] [Fintype 𝒵] [MeasurableSingletonClass 𝒵] (μU : Measure 𝒰)
    [IsProbabilityMeasure μU] (κX : Kernel 𝒰 Bool) [IsMarkovKernel κX] (κZ : Kernel Bool 𝒵)
    [IsMarkovKernel κZ] (κY : Kernel (𝒰 × 𝒵) Bool) [IsMarkovKernel κY] (π : Kernel Bool 𝒰)
    [IsMarkovKernel π] (hπ : IsBayesianInverse μU κX π) (a : Bool) :
    (latentFrontdoorLaw μU κZ κY a).real {true} = ∑ z : 𝒵, (κZ a).real {z} *
      ∑ xdot : Bool, (obsFrontdoorOutcomeKernel π κY (xdot, z)).real {true} *
        (κX ∘ₘ μU).real {xdot} := by
  rw [← frontdoorMeasure_obsFrontdoorOutcomeKernel hπ κZ κY a, Measure.real,
    frontdoorMeasure_apply _ _ _ _ (measurableSet_singleton true)]
  simp_rw [lintegral_fintype, Measure.real]
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _), mul_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

section FrontDoorIdent
variable {Ω 𝒰 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
  [instFinZ : Fintype 𝒵] [instZ : MeasurableSingletonClass 𝒵] {μ : Measure Ω}
  {X : Ω → Bool} {U : Ω → 𝒰} {Z : Ω → 𝒵} {Yobs : Ω → Bool} (Y_H : Bool → Ω → Bool)
  (hX : Measurable X) (hU : Measurable U) (hZ : Measurable Z) (hY : Measurable Yobs)
  (hYa : ∀ a, Measurable (Y_H a)) {μU : Measure 𝒰} [instProbU : IsProbabilityMeasure μU]
  {κX : Kernel 𝒰 Bool} [instKX : IsMarkovKernel κX] {κZ : Kernel Bool 𝒵}
  [instKZ : IsMarkovKernel κZ] {κY : Kernel (𝒰 × 𝒵) Bool} [instKY : IsMarkovKernel κY]
  {π : Kernel Bool 𝒰} [instPi : IsMarkovKernel π] (hπ : IsBayesianInverse μU κX π)
  (hJoint : μ.map (fun ω ↦ (((U ω, X ω), Z ω), Yobs ω)) =
    ((μU ⊗ₘ κX) ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY)
include instFinZ instZ hX hU hZ hY hYa instProbU instKX instKZ instKY instPi hπ hJoint

/-- Front-door identification in $H$: when `(U, X, Z, Yobs)` has the Markov factorization of $H$
with probability measure `μU`, Markov kernels `κX, κZ, κY`, and Bayesian inverse `π` for
`(μU, κX)`, if `Y_H a` pushes `μ` forward to `latentFrontdoorLaw μU κZ κY a` and the positivity
hypotheses `hPosX` and `hPosXZ` hold on finite `𝒵`, then
`μ.real {ω | Y_H a ω = true} = frontdoorProb μ X Z Yobs a`. -/
theorem q_interventional_eq_frontdoorProb (a : Bool)
    (hInterv : μ.map (Y_H a) = latentFrontdoorLaw μU κZ κY a) (hPosX : probObsX X a μ ≠ 0)
    (hPosXZ : ∀ xdot : Bool, ∀ z : 𝒵, μ.real {ω | Z ω = z ∧ X ω = a} ≠ 0 →
      probObsX X xdot μ ≠ 0 → μ.real {ω | X ω = xdot ∧ Z ω = z} ≠ 0) :
    μ.real {ω | Y_H a ω = true} = frontdoorProb μ X Z Yobs a := by
  obtain ⟨hXeq, hZXeq, hYeq⟩ := obs_marginal_singletons_of_frontdoor hX hU hZ hY hπ hJoint
  rw [show μ.real {ω | Y_H a ω = true} = (latentFrontdoorLaw μU κZ κY a).real {true} by
      rw [Measure.real, Measure.real, ← hInterv,
        Measure.map_apply (hYa a) (measurableSet_singleton true)]; rfl,
    latentFrontdoorLaw_real_eq_sum μU κX κZ κY π hπ a, frontdoorProb_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [condEventProb_pred, hZXeq a z, ← probObsX_def, ← hXeq a, mul_div_cancel_left₀ _ hPosX]
  by_cases hz : (κZ a).real {z} = 0; · simp [hz]
  · congr 1; refine Finset.sum_congr rfl fun xdot _ ↦ ?_
    by_cases hx : probObsX X xdot μ = 0; · rw [hx, ← hXeq xdot, hx, mul_zero, mul_zero]
    · have hza : μ.real {ω | Z ω = z ∧ X ω = a} ≠ 0 :=
        by rw [hZXeq a z, ← hXeq a]; exact mul_ne_zero hPosX hz
      have hc : {ω | X ω = xdot ∧ Z ω = z} = {ω | Z ω = z ∧ X ω = xdot} := Set.ext fun _ ↦ and_comm
      have hkz : (κZ xdot).real {z} ≠ 0 :=
        fun h0 ↦ hPosXZ xdot z hza hx (by rw [hc, hZXeq xdot z, h0, mul_zero])
      rw [condEventProb_pred, hYeq xdot z, hc, hZXeq xdot z,
        mul_div_cancel_left₀ _ (mul_ne_zero (by rwa [← hXeq xdot]) hkz), hXeq xdot]

/-- Front-door total effect identity in $H$: under the front-door Markov factorization and
positivity hypotheses for both arms `a : Bool` on finite `𝒵`, `probYx Y_H μ - probYxp Y_H μ`
equals `frontdoorProb μ X Z Yobs true - frontdoorProb μ X Z Yobs false`. -/
theorem totalEffect_eq_frontdoor_sub
    (hInterv : ∀ a, μ.map (Y_H a) = latentFrontdoorLaw μU κZ κY a)
    (hPosX : ∀ a, probObsX X a μ ≠ 0) (hPosXZ : ∀ a xdot : Bool, ∀ z : 𝒵,
      μ.real {ω | Z ω = z ∧ X ω = a} ≠ 0 → probObsX X xdot μ ≠ 0 →
        μ.real {ω | X ω = xdot ∧ Z ω = z} ≠ 0) : probYx Y_H μ - probYxp Y_H μ =
      frontdoorProb μ X Z Yobs true - frontdoorProb μ X Z Yobs false := by
  rw [probYx_def, probYxp_def, q_interventional_eq_frontdoorProb Y_H hX hU hZ hY hYa hπ hJoint
      true (hInterv true) (hPosX true) (hPosXZ true), q_interventional_eq_frontdoorProb Y_H hX hU
      hZ hY hYa hπ hJoint false (hInterv false) (hPosX false) (hPosXZ false)]
end FrontDoorIdent

private lemma meas_and {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop}
    (hP : MeasurableSet {ω | P ω}) (hQ : MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | P ω ∧ Q ω} := hP.inter hQ

private theorem sum_fiber_eq' {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] {μ : Measure Ω}
    [IsFiniteMeasure μ] (P : Ω → Prop) (f : Ω → α) (hP : MeasurableSet {ω | P ω})
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (Q : α → Ω → Prop)
    (hPQ : ∀ a ω, (P ω ∧ f ω = a) ↔ Q a ω) {g : α → ℝ} (hg : ∀ a, μ.real {ω | Q a ω} = g a) :
    μ.real {ω | P ω} = ∑ a : α, g a := by
  have hd : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint (fun a ↦ {ω | P ω ∧ f ω = a}) :=
    fun _ _ _ _ hab ↦ disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)
  rw [show {ω | P ω} = ⋃ a ∈ (Finset.univ : Finset α), {ω | P ω ∧ f ω = a} by ext ω; simp,
    measureReal_biUnion_finset hd fun a _ ↦ meas_and hP (hf a)]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [show {ω | P ω ∧ f ω = a} = {ω | Q a ω} from Set.ext (hPQ a), hg a]

/-- Equivalence of $U$-adjustment in $G$ and the front-door formula: for a probability measure `μ`
whose joint PMF over `(X, U, Z, Yobs)` on finite `𝒰, 𝒵` satisfies `gFactorizedProb`, under the
positivity hypotheses `hPosX`, `hPosU`, and `hPosXZ`, the adjustment sum
$\sum_u p(y \mid a, u)\, p(u)$ equals `frontdoorProb μ X Z Yobs a`. -/
theorem gAdjustment_eq_frontdoorProb {Ω 𝒰 𝒵 : Type*} [MeasurableSpace Ω] [Fintype 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] [Fintype 𝒵] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Bool}
    {U : Ω → 𝒰} {Z : Ω → 𝒵} {Yobs : Ω → Bool} (hX : Measurable X) (hU : Measurable U)
    (hZ : Measurable Z) (hY : Measurable Yobs) {pX : Bool → ℝ} {pU_given_X : Bool → 𝒰 → ℝ}
    {pZ_given_X : Bool → 𝒵 → ℝ} {pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ} (hpX_nn : ∀ x, 0 ≤ pX x)
    (hpX_sum : ∑ x : Bool, pX x = 1) (hpUX_nn : ∀ x u, 0 ≤ pU_given_X x u)
    (hpUX_sum : ∀ x, ∑ u : 𝒰, pU_given_X x u = 1) (hpZ_sum : ∀ x, ∑ z : 𝒵, pZ_given_X x z = 1)
    (hpY_sum : ∀ u z, ∑ y : Bool, pY_given_UZ u z y = 1)
    (hG : ∀ x u z y, μ.real {ω | X ω = x ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y} =
      gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y)
    (a : Bool) (hPosX : probObsX X a μ ≠ 0) (hPosU : ∀ u : 𝒰, μ.real {ω | U ω = u} ≠ 0 →
      μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) (hPosXZ : ∀ xdot : Bool, ∀ z : 𝒵,
      μ.real {ω | Z ω = z ∧ X ω = a} ≠ 0 → probObsX X xdot μ ≠ 0 →
        μ.real {ω | X ω = xdot ∧ Z ω = z} ≠ 0) :
    ∑ u : 𝒰, condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ *
        μ.real {ω | U ω = u} = frontdoorProb μ X Z Yobs a := by
  obtain ⟨pU, pXU, _, _, _, hpXU_sum, hbayes, hHG, _⟩ := exists_hFactorization_of_gFactorization
    pX pU_given_X pZ_given_X pY_given_UZ hpX_nn hpX_sum hpUX_nn hpUX_sum
  have hH x u z y := (hG x u z y).trans (hHG x u z y).symm
  have mX x : MeasurableSet {ω | X ω = x} := hX (measurableSet_singleton x)
  have mU u : MeasurableSet {ω | U ω = u} := hU (measurableSet_singleton u)
  have mZ z : MeasurableSet {ω | Z ω = z} := hZ (measurableSet_singleton z)
  have mY y : MeasurableSet {ω | Yobs ω = y} := hY (measurableSet_singleton y)
  have h3 x u z : μ.real {ω | X ω = x ∧ U ω = u ∧ Z ω = z} = pU u * pXU u x * pZ_given_X x z := by
    rw [sum_fiber_eq' _ Yobs (meas_and (mX x) (meas_and (mU u) (mZ z))) mY
      (fun y ω ↦ X ω = x ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y) (fun _ _ ↦ by simp only [and_assoc])
      fun y ↦ by rw [hH, hFactorizedProb_apply], ← Finset.mul_sum, hpY_sum, mul_one]
  have h2 x u : μ.real {ω | X ω = x ∧ U ω = u} = pU u * pXU u x := by
    rw [sum_fiber_eq' _ Z (meas_and (mX x) (mU u)) mZ (fun z ω ↦ X ω = x ∧ U ω = u ∧ Z ω = z)
      (fun _ _ ↦ by simp only [and_assoc]) (h3 x u), ← Finset.mul_sum, hpZ_sum, mul_one]
  have hU_eq u : μ.real {ω | U ω = u} = pU u := by
    rw [sum_fiber_eq' _ X (mU u) mX (fun x ω ↦ X ω = x ∧ U ω = u) (fun _ _ ↦ and_comm)
      (fun x ↦ h2 x u), ← Finset.mul_sum, hpXU_sum, mul_one]
  have hX_eq x : probObsX X x μ = pX x := by
    rw [probObsX_def, sum_fiber_eq' _ U (mX x) mU (fun u ω ↦ X ω = x ∧ U ω = u)
      (fun _ _ ↦ Iff.rfl) fun u ↦ by rw [h2, hbayes], ← Finset.mul_sum, hpUX_sum, mul_one]
  have hXZ_eq x z : μ.real {ω | Z ω = z ∧ X ω = x} = pX x * pZ_given_X x z := by
    rw [sum_fiber_eq' _ U (meas_and (mZ z) (mX x)) mU (fun u ω ↦ X ω = x ∧ U ω = u ∧ Z ω = z)
      (fun _ _ ↦ by tauto) fun u ↦ by rw [h3, hbayes],
      ← Finset.sum_mul, ← Finset.mul_sum, hpUX_sum, mul_one]
  have hLHS : ∑ u : 𝒰, condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ *
      μ.real {ω | U ω = u} = ∑ z, pZ_given_X a z * ∑ u, pU u * pY_given_UZ u z true := by
    have ht u : condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ *
        μ.real {ω | U ω = u} = pU u * ∑ z, pZ_given_X a z * pY_given_UZ u z true := by
      by_cases hu : μ.real {ω | U ω = u} = 0; · simp [hu, (hU_eq u).symm.trans hu]
      · have hYXU : μ.real {ω | Yobs ω = true ∧ X ω = a ∧ U ω = u} =
            pU u * pXU u a * ∑ z, pZ_given_X a z * pY_given_UZ u z true := by
          rw [sum_fiber_eq' _ Z (meas_and (mY true) (meas_and (mX a) (mU u))) mZ
            (fun z ω ↦ X ω = a ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = true) (fun _ _ ↦ by tauto)
            (fun z ↦ by rw [hH, hFactorizedProb_apply, mul_assoc]), ← Finset.mul_sum]
        rw [condEventProb_pred, hYXU, h2, mul_div_cancel_left₀ _ (by rw [← h2]; exact hPosU u hu),
          hU_eq u, mul_comm]
    simp_rw [ht, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : frontdoorProb μ X Z Yobs a =
      ∑ z, pZ_given_X a z * ∑ u, pU u * pY_given_UZ u z true := by
    rw [frontdoorProb_apply]; have hpxa : pX a ≠ 0 := by rwa [← hX_eq a]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [condEventProb_pred, hXZ_eq a z, ← probObsX_def, hX_eq a,
      mul_div_cancel_left₀ _ hpxa]
    by_cases hz : pZ_given_X a z = 0; · simp [hz]
    · congr 1
      have hxt xdot : condEventProb {ω | Yobs ω = true} {ω | X ω = xdot ∧ Z ω = z} μ *
          probObsX X xdot μ = ∑ u, pU u * pXU u xdot * pY_given_UZ u z true := by
        by_cases hx : probObsX X xdot μ = 0
        · have h0 u : pU u * pXU u xdot = 0 := by
            rw [hbayes, (hX_eq xdot).symm.trans hx, zero_mul]
          simp [hx, h0]
        · have hZX_c : {ω | X ω = xdot ∧ Z ω = z} = {ω | Z ω = z ∧ X ω = xdot} :=
            Set.ext fun _ ↦ and_comm
          have hYXZ : μ.real {ω | Yobs ω = true ∧ X ω = xdot ∧ Z ω = z} =
              pZ_given_X xdot z * ∑ u, pU u * pXU u xdot * pY_given_UZ u z true := by
            rw [sum_fiber_eq' _ U (meas_and (mY true) (meas_and (mX xdot) (mZ z))) mU
              (fun u ω ↦ X ω = xdot ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = true) (fun _ _ ↦ by tauto)
              (fun u ↦ by rw [hH, hFactorizedProb_apply]), Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hxz' : pX xdot * pZ_given_X xdot z ≠ 0 := by
            rw [← hXZ_eq xdot z, ← hZX_c]
            exact hPosXZ xdot z (by rw [hXZ_eq a z]; exact mul_ne_zero hpxa hz) hx
          rw [condEventProb_pred, hYXZ, hZX_c, hXZ_eq xdot z, hX_eq xdot, div_mul_eq_mul_div,
            div_eq_iff hxz']; ring
      simp_rw [hxt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hpXU_sum u, mul_one]
  exact hLHS.trans hRHS.symm

/-- Under `gFactorizedProb` and the positivity hypotheses for both treatment arms on finite
`𝒰, 𝒵`, the difference between the $U$-adjusted probabilities at `X = true` and `X = false` equals
`frontdoorProb μ X Z Yobs true - frontdoorProb μ X Z Yobs false`. -/
theorem gAdjustment_sub_eq_frontdoorProb_sub {Ω 𝒰 𝒵 : Type*} [MeasurableSpace Ω] [Fintype 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] [Fintype 𝒵] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Bool}
    {U : Ω → 𝒰} {Z : Ω → 𝒵} {Yobs : Ω → Bool} (hX : Measurable X) (hU : Measurable U)
    (hZ : Measurable Z) (hY : Measurable Yobs) {pX : Bool → ℝ} {pU_given_X : Bool → 𝒰 → ℝ}
    {pZ_given_X : Bool → 𝒵 → ℝ} {pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ} (hpX_nn : ∀ x, 0 ≤ pX x)
    (hpX_sum : ∑ x : Bool, pX x = 1) (hpUX_nn : ∀ x u, 0 ≤ pU_given_X x u)
    (hpUX_sum : ∀ x, ∑ u : 𝒰, pU_given_X x u = 1) (hpZ_sum : ∀ x, ∑ z : 𝒵, pZ_given_X x z = 1)
    (hpY_sum : ∀ u z, ∑ y : Bool, pY_given_UZ u z y = 1)
    (hG : ∀ x u z y, μ.real {ω | X ω = x ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y} =
      gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y)
    (hPosX : ∀ a, probObsX X a μ ≠ 0) (hPosU : ∀ a, ∀ u : 𝒰, μ.real {ω | U ω = u} ≠ 0 →
      μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) (hPosXZ : ∀ a xdot : Bool, ∀ z : 𝒵,
      μ.real {ω | Z ω = z ∧ X ω = a} ≠ 0 → probObsX X xdot μ ≠ 0 →
        μ.real {ω | X ω = xdot ∧ Z ω = z} ≠ 0) :
    (∑ u : 𝒰, condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = u} μ *
        μ.real {ω | U ω = u}) -
      (∑ u : 𝒰, condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ U ω = u} μ *
        μ.real {ω | U ω = u}) =
      frontdoorProb μ X Z Yobs true - frontdoorProb μ X Z Yobs false := by
  rw [gAdjustment_eq_frontdoorProb hX hU hZ hY hpX_nn hpX_sum hpUX_nn hpUX_sum hpZ_sum hpY_sum hG
      true (hPosX true) (hPosU true) (hPosXZ true),
    gAdjustment_eq_frontdoorProb hX hU hZ hY hpX_nn hpX_sum hpUX_nn hpUX_sum hpZ_sum hpY_sum hG
      false (hPosX false) (hPosU false) (hPosXZ false)]

/-- Observational conditional probability under `gFactorizedProb`: for a probability measure
`μ` on finite `𝒰, 𝒵` with normalized factors `pU_given_X`, `pZ_given_X`, `pY_given_UZ` and
`probObsX X a μ ≠ 0`, $p(y \mid a) = \sum_{u, z} p(u \mid a)\, p(z \mid a)\, p(y \mid u, z)$. -/
theorem condEventProb_eq_sum_of_gFactorization {Ω 𝒰 𝒵 : Type*} [MeasurableSpace Ω] [Fintype 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] [Fintype 𝒵] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Bool}
    {U : Ω → 𝒰} {Z : Ω → 𝒵} {Yobs : Ω → Bool} (hX : Measurable X) (hU : Measurable U)
    (hZ : Measurable Z) (hY : Measurable Yobs) {pX : Bool → ℝ} {pU_given_X : Bool → 𝒰 → ℝ}
    {pZ_given_X : Bool → 𝒵 → ℝ} {pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ}
    (hpUX_sum : ∀ x, ∑ u : 𝒰, pU_given_X x u = 1) (hpZ_sum : ∀ x, ∑ z : 𝒵, pZ_given_X x z = 1)
    (hpY_sum : ∀ u z, ∑ y : Bool, pY_given_UZ u z y = 1)
    (hG : ∀ x u z y, μ.real {ω | X ω = x ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y} =
      gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y)
    (a : Bool) (hPosX : probObsX X a μ ≠ 0) :
    condEventProb {ω | Yobs ω = true} {ω | X ω = a} μ =
      ∑ u : 𝒰, ∑ z : 𝒵, pU_given_X a u * pZ_given_X a z * pY_given_UZ u z true := by
  have mX x : MeasurableSet {ω | X ω = x} := hX (measurableSet_singleton x)
  have mU u : MeasurableSet {ω | U ω = u} := hU (measurableSet_singleton u)
  have mZ z : MeasurableSet {ω | Z ω = z} := hZ (measurableSet_singleton z)
  have mY y : MeasurableSet {ω | Yobs ω = y} := hY (measurableSet_singleton y)
  have h3 u z : μ.real {ω | X ω = a ∧ U ω = u ∧ Z ω = z} =
      pX a * pU_given_X a u * pZ_given_X a z := by
    rw [sum_fiber_eq' _ Yobs (meas_and (mX a) (meas_and (mU u) (mZ z))) mY
      (fun y ω ↦ X ω = a ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y) (fun _ _ ↦ by simp only [and_assoc])
      fun y ↦ by rw [hG, gFactorizedProb_apply], ← Finset.mul_sum, hpY_sum, mul_one]
  have h2 u : μ.real {ω | X ω = a ∧ U ω = u} = pX a * pU_given_X a u := by
    rw [sum_fiber_eq' _ Z (meas_and (mX a) (mU u)) mZ (fun z ω ↦ X ω = a ∧ U ω = u ∧ Z ω = z)
      (fun _ _ ↦ by simp only [and_assoc]) (h3 u), ← Finset.mul_sum, hpZ_sum, mul_one]
  have hX_eq : probObsX X a μ = pX a := by
    rw [probObsX_def, sum_fiber_eq' _ U (mX a) mU (fun u ω ↦ X ω = a ∧ U ω = u)
      (fun _ _ ↦ Iff.rfl) h2, ← Finset.mul_sum, hpUX_sum, mul_one]
  have hYXZ u : μ.real {ω | Yobs ω = true ∧ X ω = a ∧ U ω = u} =
      pX a * ∑ z : 𝒵, pU_given_X a u * pZ_given_X a z * pY_given_UZ u z true := by
    rw [sum_fiber_eq' _ Z (meas_and (mY true) (meas_and (mX a) (mU u))) mZ
      (fun z ω ↦ X ω = a ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = true) (fun _ _ ↦ by tauto)
      fun z ↦ by rw [hG, gFactorizedProb_apply], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hYX : μ.real {ω | Yobs ω = true ∧ X ω = a} =
      pX a * ∑ u : 𝒰, ∑ z : 𝒵, pU_given_X a u * pZ_given_X a z * pY_given_UZ u z true := by
    rw [sum_fiber_eq' _ U (meas_and (mY true) (mX a)) mU
      (fun u ω ↦ Yobs ω = true ∧ X ω = a ∧ U ω = u) (fun _ _ ↦ by tauto) hYXZ, ← Finset.mul_sum]
  rw [condEventProb_pred, hYX, ← probObsX_def, hX_eq,
    mul_div_cancel_left₀ _ (by rwa [← hX_eq])]

/-- When $X$ is independent of each interventional arm `Y_G a`, `Yobs` satisfies consistency
`realizedOutcome X Y_G`, and `probObsX X a μ ≠ 0` for both arms (as in $G$, where all paths from
$X$ to $Y$ are directed), `probYx Y_G μ - probYxp Y_G μ` equals the observational association
$p(y \mid x) - p(y \mid x')$. -/
theorem totalEffect_g_eq_association {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Bool} {Y_G : Bool → Ω → Bool} {Yobs : Ω → Bool}
    (hInd : ∀ a, IndepFun X (Y_G a) μ) (hCons : Yobs = realizedOutcome X Y_G)
    (hPos : ∀ a, probObsX X a μ ≠ 0) :
    probYx Y_G μ - probYxp Y_G μ =
      condEventProb {ω | Yobs ω = true} {ω | X ω = true} μ -
        condEventProb {ω | Yobs ω = true} {ω | X ω = false} μ := by
  rw [probYx_eq_condProb_of_indepFun (hInd true) hCons (hPos true),
    probYxp_eq_condProb_of_indepFun (hInd false) hCons (hPos false),
    condProb_eq_condEventProb, condProb_eq_condEventProb]

/-- Under `gFactorizedProb` for a probability measure `μ` on finite `𝒰, 𝒵` with `probObsX X a μ ≠ 0`
for both arms, if `Y_G` realizes the interventional probabilities
$\sum_{u,z} p(u \mid a)\, p(z \mid a)\, p(y \mid u, z)$, then `probYx Y_G μ - probYxp Y_G μ` equals
the observational association $p(y \mid x) - p(y \mid x')$. -/
theorem totalEffect_g_eq_association_of_gFactorization {Ω 𝒰 𝒵 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒰] [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] [Fintype 𝒵]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Bool} {U : Ω → 𝒰} {Z : Ω → 𝒵} {Yobs : Ω → Bool} {Y_G : Bool → Ω → Bool}
    (hX : Measurable X) (hU : Measurable U) (hZ : Measurable Z) (hY : Measurable Yobs)
    {pX : Bool → ℝ} {pU_given_X : Bool → 𝒰 → ℝ} {pZ_given_X : Bool → 𝒵 → ℝ}
    {pY_given_UZ : 𝒰 → 𝒵 → Bool → ℝ} (hpUX_sum : ∀ x, ∑ u : 𝒰, pU_given_X x u = 1)
    (hpZ_sum : ∀ x, ∑ z : 𝒵, pZ_given_X x z = 1)
    (hpY_sum : ∀ u z, ∑ y : Bool, pY_given_UZ u z y = 1)
    (hG : ∀ x u z y, μ.real {ω | X ω = x ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y} =
      gFactorizedProb pX pU_given_X pZ_given_X pY_given_UZ x u z y)
    (hIntervG : ∀ a, μ.real {ω | Y_G a ω = true} =
      ∑ u : 𝒰, ∑ z : 𝒵, pU_given_X a u * pZ_given_X a z * pY_given_UZ u z true)
    (hPosX : ∀ a, probObsX X a μ ≠ 0) :
    probYx Y_G μ - probYxp Y_G μ =
      condEventProb {ω | Yobs ω = true} {ω | X ω = true} μ -
        condEventProb {ω | Yobs ω = true} {ω | X ω = false} μ := by
  rw [probYx_def, probYxp_def, hIntervG true, hIntervG false,
    condEventProb_eq_sum_of_gFactorization hX hU hZ hY hpUX_sum hpZ_sum hpY_sum hG true
      (hPosX true),
    condEventProb_eq_sum_of_gFactorization hX hU hZ hY hpUX_sum hpZ_sum hpY_sum hG false
      (hPosX false)]

private theorem g_swap_h_joint_eq {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
    (μ₁ : Measure (Bool × 𝒰)) [SFinite μ₁] (κZ : Kernel Bool 𝒵) [IsSFiniteKernel κZ]
    (κY : Kernel (𝒰 × 𝒵) Bool) [IsSFiniteKernel κY] :
    (((μ₁ ⊗ₘ κZ.prodMkRight 𝒰) ⊗ₘ liftOutcomeKernelG κY).map
      (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ (((p.1.1.2, p.1.1.1), p.1.2), p.2))) =
      ((μ₁.map Prod.swap ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY) := by
  have hm : Measurable
      (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ (((p.1.1.2, p.1.1.1), p.1.2), p.2)) :=
    (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  rw [liftOutcomeKernelG_def, liftOutcomeKernel_def]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hm hs)),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs),
    lintegral_map _ measurable_swap]
  · refine lintegral_congr_ae (ae_of_all _ fun xu ↦ ?_)
    simp only [Kernel.prodMkRight_apply, Kernel.prodMkLeft_apply]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [Kernel.comap_apply]; rfl
  · exact Measurable.lintegral_kernel_prod_right (Kernel.measurable_kernel_prodMk_left hs)

private theorem gh_obs_marginal_eq {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
    (μG : Measure (Bool × 𝒰)) [SFinite μG] (μH : Measure (𝒰 × Bool))
    (hswap : μG.map Prod.swap = μH) (κZ : Kernel Bool 𝒵) [IsSFiniteKernel κZ]
    (κY : Kernel (𝒰 × 𝒵) Bool) [IsSFiniteKernel κY] :
    (((μG ⊗ₘ κZ.prodMkRight 𝒰) ⊗ₘ liftOutcomeKernelG κY).map
      (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ ((p.1.1.1, p.1.2), p.2))) =
      (((μH ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY).map
        (fun q : ((𝒰 × Bool) × 𝒵) × Bool ↦ ((q.1.1.2, q.1.2), q.2))) := by
  let projH : ((𝒰 × Bool) × 𝒵) × Bool → (Bool × 𝒵) × Bool := fun q ↦ ((q.1.1.2, q.1.2), q.2)
  have hmH : Measurable projH :=
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hmSwap : Measurable
      (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ (((p.1.1.2, p.1.1.1), p.1.2), p.2)) :=
    (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hcomp : (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ ((p.1.1.1, p.1.2), p.2)) =
      projH ∘ (fun p ↦ (((p.1.1.2, p.1.1.1), p.1.2), p.2)) := rfl
  rw [hcomp, ← Measure.map_map hmH hmSwap, g_swap_h_joint_eq, hswap]

/-- **Measure-theoretic distribution equivalence ($G \to H$)** on arbitrary measurable confounder
and mediator spaces `𝒰, 𝒵`: any $G$-factorized Markov specification `(μX, κU, κZ, κY)` admits
a probability prior `μU : Measure 𝒰` and Markov kernel `κX : Kernel 𝒰 Bool` satisfying
`IsBayesianInverse μU κX κU`, `κX ∘ₘ μU = μX`, joint measure equivalence under coordinate swap,
and identical observable `(X, Z, Y)` marginal. -/
theorem exists_hMeasure_of_gMeasure {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒵]
    (μX : Measure Bool) [IsProbabilityMeasure μX] (κU : Kernel Bool 𝒰) [IsMarkovKernel κU]
    (κZ : Kernel Bool 𝒵) [IsMarkovKernel κZ] (κY : Kernel (𝒰 × 𝒵) Bool) [IsMarkovKernel κY] :
    ∃ (μU : Measure 𝒰) (_ : IsProbabilityMeasure μU) (κX : Kernel 𝒰 Bool) (_ : IsMarkovKernel κX),
      IsBayesianInverse μU κX κU ∧ κX ∘ₘ μU = μX ∧
      (((μX ⊗ₘ κU) ⊗ₘ κZ.prodMkRight 𝒰) ⊗ₘ liftOutcomeKernelG κY).map
        (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ (((p.1.1.2, p.1.1.1), p.1.2), p.2)) =
        (((μU ⊗ₘ κX) ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY) ∧
      (((μX ⊗ₘ κU) ⊗ₘ κZ.prodMkRight 𝒰) ⊗ₘ liftOutcomeKernelG κY).map
        (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ ((p.1.1.1, p.1.2), p.2)) =
        (((μU ⊗ₘ κX) ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY).map
          (fun q : ((𝒰 × Bool) × 𝒵) × Bool ↦ ((q.1.1.2, q.1.2), q.2)) := by
  let μU : Measure 𝒰 := κU ∘ₘ μX
  let κX : Kernel 𝒰 Bool := κU†μX
  have hpost : (μX ⊗ₘ κU).map Prod.swap = μU ⊗ₘ κX :=
    (isBayesianInverse_posterior μX κU).symm
  have hcomp : κX ∘ₘ μU = μX := by
    rw [← Measure.snd_compProd, ← hpost, Measure.snd_map_swap, Measure.fst_compProd]
  have hinv : IsBayesianInverse μU κX κU := by
    rw [isBayesianInverse_iff, hcomp, ← hpost, Measure.map_map measurable_swap measurable_swap]
    simp
  exact ⟨μU, inferInstance, κX, inferInstance, hinv, hcomp,
    by rw [g_swap_h_joint_eq, hpost], gh_obs_marginal_eq _ _ hpost κZ κY⟩

/-- **Measure-theoretic distribution equivalence ($H \to G$)** on standard Borel nonempty `𝒰`
and arbitrary measurable `𝒵`: any $H$-factorized Markov specification `(μU, κX, κZ, κY)` admits
a probability marginal `μX : Measure Bool` and Markov kernel `κU : Kernel Bool 𝒰` satisfying
`IsBayesianInverse μU κX κU`, `κU ∘ₘ μX = μU`, joint measure equivalence under coordinate swap,
and identical observable `(X, Z, Y)` marginal. -/
theorem exists_gMeasure_of_hMeasure {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰] [StandardBorelSpace 𝒰]
    [Nonempty 𝒰] [MeasurableSpace 𝒵] (μU : Measure 𝒰) [IsProbabilityMeasure μU]
    (κX : Kernel 𝒰 Bool) [IsMarkovKernel κX] (κZ : Kernel Bool 𝒵) [IsMarkovKernel κZ]
    (κY : Kernel (𝒰 × 𝒵) Bool) [IsMarkovKernel κY] :
    ∃ (μX : Measure Bool) (_ : IsProbabilityMeasure μX)
      (κU : Kernel Bool 𝒰) (_ : IsMarkovKernel κU),
      IsBayesianInverse μU κX κU ∧ κU ∘ₘ μX = μU ∧
      (((μX ⊗ₘ κU) ⊗ₘ κZ.prodMkRight 𝒰) ⊗ₘ liftOutcomeKernelG κY).map
        (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ (((p.1.1.2, p.1.1.1), p.1.2), p.2)) =
        (((μU ⊗ₘ κX) ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY) ∧
      (((μX ⊗ₘ κU) ⊗ₘ κZ.prodMkRight 𝒰) ⊗ₘ liftOutcomeKernelG κY).map
        (fun p : ((Bool × 𝒰) × 𝒵) × Bool ↦ ((p.1.1.1, p.1.2), p.2)) =
        (((μU ⊗ₘ κX) ⊗ₘ κZ.prodMkLeft 𝒰) ⊗ₘ liftOutcomeKernel κY).map
          (fun q : ((𝒰 × Bool) × 𝒵) × Bool ↦ ((q.1.1.2, q.1.2), q.2)) := by
  let μX : Measure Bool := κX ∘ₘ μU
  let κU : Kernel Bool 𝒰 := κX†μU
  have hpost : μX ⊗ₘ κU = (μU ⊗ₘ κX).map Prod.swap := isBayesianInverse_posterior μU κX
  have hswap : (μX ⊗ₘ κU).map Prod.swap = μU ⊗ₘ κX := by
    rw [hpost, Measure.map_map measurable_swap measurable_swap]; simp
  have hcomp : κU ∘ₘ μX = μU := by
    rw [← Measure.snd_compProd, hpost, Measure.snd_map_swap, Measure.fst_compProd]
  exact ⟨μX, inferInstance, κU, inferInstance, isBayesianInverse_posterior μU κX, hcomp,
    by rw [g_swap_h_joint_eq, hswap], gh_obs_marginal_eq _ _ hswap κZ κY⟩

/-- **General front-door identification in $H$** on arbitrary measurable confounder and mediator
spaces `𝒰, 𝒵`: if `Y_H a` pushes `μ` forward to `latentFrontdoorLaw μU κZ κY a` and `π` is a
Bayesian inverse of `(μU, κX)`, then `μ.real {ω | Y_H a ω = true}` equals
`(frontdoorMeasure (κX ∘ₘ μU) κZ (obsFrontdoorOutcomeKernel π κY) a).real {true}`. -/
theorem q_interventional_eq_frontdoorMeasure {Ω 𝒰 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒵] {μ : Measure Ω} (Y_H : Bool → Ω → Bool)
    (hYa : ∀ a, Measurable (Y_H a)) (μU : Measure 𝒰) [SFinite μU] (κX : Kernel 𝒰 Bool)
    [IsMarkovKernel κX] (κZ : Kernel Bool 𝒵) [IsSFiniteKernel κZ] (κY : Kernel (𝒰 × 𝒵) Bool)
    (π : Kernel Bool 𝒰) [IsSFiniteKernel π] (hπ : IsBayesianInverse μU κX π) (a : Bool)
    (hInterv : μ.map (Y_H a) = latentFrontdoorLaw μU κZ κY a) :
    μ.real {ω | Y_H a ω = true} =
      (frontdoorMeasure (κX ∘ₘ μU) κZ (obsFrontdoorOutcomeKernel π κY) a).real {true} := by
  rw [frontdoorMeasure_obsFrontdoorOutcomeKernel hπ κZ κY a, Measure.real, Measure.real,
    ← hInterv, Measure.map_apply (hYa a) (measurableSet_singleton true)]
  rfl

/-- **General $G$-adjustment vs. front-door equivalence** on arbitrary measurable confounder and
mediator spaces `𝒰, 𝒵`: for a $G$-factorized specification `(μX, κU, κZ, κY)` with
$\mu_U = \kappa_U \circ_m \mu_X$, the $U$-adjusted outcome measure
`backdoorMeasure (κU ∘ₘ μX) (κY ∘ₖ (Kernel.id ∥ₖ κZ)) a` equals the observable front-door
adjustment measure `frontdoorMeasure μX κZ (obsFrontdoorOutcomeKernel κU κY) a`. -/
theorem gAdjustmentMeasure_eq_frontdoorMeasure {𝒰 𝒵 : Type*} [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒵] (μX : Measure Bool) [IsProbabilityMeasure μX] (κU : Kernel Bool 𝒰)
    [IsMarkovKernel κU] (κZ : Kernel Bool 𝒵) [IsMarkovKernel κZ] (κY : Kernel (𝒰 × 𝒵) Bool)
    [IsMarkovKernel κY] (a : Bool) :
    backdoorMeasure (κU ∘ₘ μX) (κY ∘ₖ (Kernel.id ∥ₖ κZ)) a =
      frontdoorMeasure μX κZ (obsFrontdoorOutcomeKernel κU κY) a := by
  obtain ⟨μU, _, κX, _, hinv, hcomp, _, _⟩ := exists_hMeasure_of_gMeasure μX κU κZ κY
  have hUeq : κU ∘ₘ μX = μU := by
    rw [← hcomp, ← Measure.snd_compProd, ← Measure.fst_map_swap,
      (isBayesianInverse_iff μU κX κU).mp hinv, Measure.map_map measurable_swap measurable_swap]
    simp [Measure.fst_compProd]
  ext B hB
  rw [hUeq, backdoorMeasure_apply _ _ _ hB, ← hcomp,
    frontdoorMeasure_obsFrontdoorOutcomeKernel hinv κZ κY a,
    latentFrontdoorLaw_apply _ _ _ _ hB]
  refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.parallelComp_apply, Kernel.id_apply,
    lintegral_prod _ (κY.measurable_coe hB).aemeasurable]
  exact lintegral_dirac' u (Measurable.lintegral_kernel_prod_right
    (κ := Kernel.const 𝒰 (κZ a)) (f := fun x y ↦ (κY (x, y)) B) (κY.measurable_coe hB))
end GraphsGHAndFrontDoor
end
end Papers.arxiv_2309_11942
