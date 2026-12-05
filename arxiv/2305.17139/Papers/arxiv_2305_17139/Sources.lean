module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.HardIntervention
public import Mathlib.Probability.Notation

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Source σ-Algebras and Valid Adjustments

This module formalizes Appendix D (`\label{Ssource}`, lines 667–718) and the proof of
Theorem D.2 in Appendix F (`\label{Sproofs}`, lines 895–944) of Park, Buchholz, Schölkopf, and
Muandet, *A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v1`), on top of
`ProbabilityTheory.CausalSpace` (`PaperLib.Statistics.Causal.CausalSpace`, which supplies
`CausalSpace.IsLocalSource`, `CausalSpace.IsSourceOn`, `CausalSpace.IsGlobalSource`, and
`CausalSpace.isGlobalSource_intervene`), under standard Lean axioms. (Appendix E is formalized in
`Papers.arxiv_2305_17139.Counterfactuals`.)

## Main declarations

- `Papers.arxiv_2305_17139.isLocalSource_iff_forall_setLIntegral_eq`
- `Papers.arxiv_2305_17139.isGlobalSource_empty`, `Papers.arxiv_2305_17139.isSourceOn_of_le`,
  `Papers.arxiv_2305_17139.isSourceOn_self`, `Papers.arxiv_2305_17139.isGlobalSource_univ`,
  `Papers.arxiv_2305_17139.isSourceOn_mono`
- `Papers.arxiv_2305_17139.exists_isGlobalSource_and_subset_not_isGlobalSource`,
  `Papers.arxiv_2305_17139.exists_isGlobalSource_and_superset_not_isGlobalSource`
- `Papers.arxiv_2305_17139.softIntervene_isGlobalSource`,
  `Papers.arxiv_2305_17139.hardIntervene_isGlobalSource`,
  `Papers.arxiv_2305_17139.hardIntervene_isGlobalSource_of_subset`,
  `Papers.arxiv_2305_17139.intervene_isGlobalSource_of_subset`
- `Papers.arxiv_2305_17139.interveneObs_apply_of_isLocalSource`,
  `Papers.arxiv_2305_17139.interveneObs_eq_of_isLocalSource`,
  `Papers.arxiv_2305_17139.interveneObs_apply_of_hasNoCausalEffect`
- `Papers.arxiv_2305_17139.interveneObs_eq_of_validAdjustment`,
  `Papers.arxiv_2305_17139.interveneObs_eq_of_le_cylinderEvents`,
  `Papers.arxiv_2305_17139.interveneObs_eq_of_validAdjustment_coord`,
  `Papers.arxiv_2305_17139.exists_localSource_not_identifiable_without_ac`

## Formalization notes

- In `arXiv:2305.17139v1`, the discussion preceding Lemma D.3 (line 685) and Corollary D.5(a)
  (`\label{Cvalidadjustment}`, lines 705–713) state that if $\mathscr{H}_U$ is a local source of
  $A$ (respectively of $\mathscr{H}_V$), then $\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}(A)$ can be
  written in terms of $\mathbb{P}$ and $\mathbb{Q}$. Because Definition D.1 defines a local source
  via conditional probability $\mathbb{P}_{\mathscr{H}_U}$, which is unique only $\mathbb{P}$-almost
  everywhere, two causal spaces sharing $\mathbb{P}$ can disagree on a $\mathbb{P}$-null event in
  $\mathscr{H}_U$ charged by $\mathbb{Q}$ (`exists_localSource_not_identifiable_without_ac`).
  Adding absolute continuity $\mathbb{Q} \ll \mathbb{P}|_{\mathscr{H}_U}$ restores identifiability
  (`interveneObs_apply_of_isLocalSource`, `interveneObs_eq_of_validAdjustment_coord`).
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Local and Global Sources (Definition D.1 & Discussion) -/

section SourcesDefs

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Set-lintegral characterization of `CausalSpace.IsLocalSource`: for measurable $A$,
$\mathscr{H}_U$ is a local source of $A$ iff $\int_B K_U(\omega, A)\,\mathbb{P}(d\omega) =
\mathbb{P}(A \cap B)$ for all $B \in \mathscr{H}_U$. -/
theorem isLocalSource_iff_forall_setLIntegral_eq (C : CausalSpace E) {U : Set T}
    {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    C.IsLocalSource U A ↔
      ∀ ⦃B : Set (∀ t, E t)⦄,
        MeasurableSet[cylinderEvents U] B → ∫⁻ ω in B, C.kernel U ω A ∂C.obs = C.obs (A ∩ B) := by
  have hmU : cylinderEvents (X := E) U ≤ MeasurableSpace.pi := cylinderEvents_le_pi
  have hf_int : Integrable (A.indicator fun _ ↦ (1 : ℝ)) C.obs :=
    (integrable_const (1 : ℝ)).indicator hA
  have hg_measU : Measurable[cylinderEvents U] (fun ω ↦ (C.kernel U ω).real A) :=
    ((C.kernel U).measurable_coe hA).ennreal_toReal
  have hKA_meas : Measurable (fun ω ↦ C.kernel U ω A) :=
    ((C.kernel U).measurable_coe hA).mono hmU le_rfl
  have hg_int : Integrable (fun ω ↦ (C.kernel U ω).real A) C.obs := by
    have hlt : ∫⁻ ω, C.kernel U ω A ∂C.obs ≠ ∞ := by
      refine ne_of_lt ((lintegral_mono fun ω ↦ measure_mono (subset_univ A)).trans_lt ?_)
      simp
    exact integrable_toReal_of_lintegral_ne_top hKA_meas.aemeasurable hlt
  have hconv : ∀ {B : Set (∀ t, E t)}, MeasurableSet[cylinderEvents U] B →
      (∫ ω in B, (C.kernel U ω).real A ∂C.obs = ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂C.obs ↔
        ∫⁻ ω in B, C.kernel U ω A ∂C.obs = C.obs (A ∩ B)) := by
    intro B hB
    have hLHS : ∫ ω in B, (C.kernel U ω).real A ∂C.obs =
      (∫⁻ ω in B, C.kernel U ω A ∂C.obs).toReal := by
      simp_rw [measureReal_def]
      exact integral_toReal hKA_meas.aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ measure_lt_top (C.kernel U ω) A)
    have hRHS : ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂C.obs = (C.obs (A ∩ B)).toReal := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply hA, measureReal_def]
    have hfin₁ : ∫⁻ ω in B, C.kernel U ω A ∂C.obs ≠ ∞ := by
      refine ne_of_lt ((lintegral_mono fun ω ↦ measure_mono (subset_univ A)).trans_lt ?_)
      simp [measure_lt_top]
    have hfin₂ : C.obs (A ∩ B) ≠ ∞ := measure_ne_top C.obs (A ∩ B)
    rw [hLHS, hRHS, ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂]
  rw [CausalSpace.isLocalSource_iff]
  refine ⟨fun h B hB ↦ ?_, fun h ↦ ?_⟩
  · rw [← hconv hB]
    calc
      ∫ ω in B, (C.kernel U ω).real A ∂C.obs =
          ∫ ω in B, (C.obs⟦A | cylinderEvents U⟧) ω ∂C.obs :=
        setIntegral_congr_ae (hmU B hB) (h.mono fun _ hx _ ↦ hx)
      _ = ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂C.obs :=
        setIntegral_condExp hmU hf_int hB
  · exact ae_eq_condExp_of_forall_setIntegral_eq hmU hf_int
      (fun _ _ _ ↦ hg_int.integrableOn)
      (fun B hB _ ↦ (hconv hB).mpr (h hB))
      hg_measU.stronglyMeasurable.aestronglyMeasurable

/-- $\mathscr{H}_\emptyset = \{\emptyset, \Omega\}$ is always a global source. -/
theorem isGlobalSource_empty (C : CausalSpace E) : C.IsGlobalSource ∅ := by
  rw [CausalSpace.isGlobalSource_iff]
  intro A hA
  rw [isLocalSource_iff_forall_setLIntegral_eq C hA]
  intro B hB
  rw [cylinderEvents_empty] at hB
  rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
  · simp
  · simp_rw [Measure.restrict_univ, C.kernel_empty_apply _]
    rw [lintegral_const, measure_univ, mul_one, inter_univ]

/-- Any $\mathscr{H}_U$ is a local source of any sub-$\sigma$-algebra $\mathscr{F} \le
\mathscr{H}_U$. -/
theorem isSourceOn_of_le (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (hmF : mF ≤ cylinderEvents U) :
    C.IsSourceOn U mF := by
  rw [CausalSpace.isSourceOn_iff]
  intro A hAm
  have hAU : MeasurableSet[cylinderEvents U] A := hmF A hAm
  have hA : MeasurableSet[MeasurableSpace.pi] A := cylinderEvents_le_pi A hAU
  rw [isLocalSource_iff_forall_setLIntegral_eq C hA]
  intro B _
  simp_rw [C.kernel_apply_self U _ hAU]
  rw [@lintegral_indicator _ MeasurableSpace.pi (C.obs.restrict B) A hA _]
  simp [Measure.restrict_restrict hA]

/-- Every $\mathscr{H}_U$ is a local source of itself. -/
theorem isSourceOn_self (C : CausalSpace E) (U : Set T) :
    C.IsSourceOn U (cylinderEvents U) :=
  isSourceOn_of_le C le_rfl

/-- $\mathscr{H}_T = \mathscr{H}$ is always a global source. -/
theorem isGlobalSource_univ (C : CausalSpace E) : C.IsGlobalSource univ := by
  rw [CausalSpace.isGlobalSource_iff, ← cylinderEvents_univ]
  exact isSourceOn_self C univ

/-- Monotonicity of `CausalSpace.IsSourceOn` in the target sub-$\sigma$-algebra $\mathscr{F}$. -/
theorem isSourceOn_mono {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} (hle : mF₁ ≤ mF₂) (h : C.IsSourceOn U mF₂) :
    C.IsSourceOn U mF₁ :=
  fun _ hA ↦ h (hle _ hA)

private noncomputable def nonSourceExample : CausalSpace (fun _ : Fin 2 ↦ Bool) := by
  classical
  let obsMap : Unit → Fin 2 → Bool := fun _ ↦ ![false, true]
  let sol : Set (Fin 2) → (Fin 2 → Bool) → Unit → Fin 2 → Bool := fun S ω _ ↦
    if S = ∅ then ![false, true]
    else ![if (0 : Fin 2) ∈ S then ω 0 else false, if (1 : Fin 2) ∈ S then ω 1 else false]
  have hmeas : ExogenousJointMeas sol := by
    intro S
    let _ : MeasurableSpace ((Fin 2 → Bool) × Unit) :=
      (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) S).prod inferInstance
    by_cases hS : S = ∅
    · simp only [sol, hS, ite_true]
      exact measurable_const
    · simp only [sol, hS, ite_false]
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · dsimp
        split_ifs with h0
        · exact (measurable_cylinderEvent_apply h0).comp measurable_fst
        · exact measurable_const
      · dsimp
        split_ifs with h1
        · exact (measurable_cylinderEvent_apply h1).comp measurable_fst
        · exact measurable_const
  refine buildExogenousCausalSpace (Measure.dirac ()) obsMap sol hmeas
    (fun _ _ ↦ by simp [sol, obsMap]) (fun S ω _ t ht ↦ ?_)
  have hS : S ≠ ∅ := fun h ↦ by simp [h] at ht
  fin_cases t
  · have h0 : (0 : Fin 2) ∈ S := ht; simp [sol, hS, h0]
  · have h1 : (1 : Fin 2) ∈ S := ht; simp [sol, hS, h1]

private theorem nonSourceExample_not_isGlobalSource :
    ¬ nonSourceExample.IsGlobalSource {0} := by
  intro hglob
  let A : Set (Fin 2 → Bool) := (fun ω : Fin 2 → Bool ↦ ω 1) ⁻¹' {true}
  have hA : MeasurableSet A := measurable_pi_apply (1 : Fin 2) (measurableSet_singleton true)
  have hU : MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0}] univ :=
    @MeasurableSet.univ _ (cylinderEvents {0})
  have heq := (isLocalSource_iff_forall_setLIntegral_eq nonSourceExample hA).mp (hglob hA) hU
  rw [Measure.restrict_univ, inter_univ] at heq
  have hmeasK : Measurable (fun ω ↦ nonSourceExample.kernel {0} ω A) :=
    ((nonSourceExample.kernel {0}).measurable_coe hA).mono cylinderEvents_le_pi le_rfl
  have hobs : nonSourceExample.obs = Measure.dirac ![false, true] := by
    ext E' hE'
    rw [nonSourceExample, buildExogenousCausalSpace_obs,
      Measure.map_apply Measurable.of_discrete hE', Measure.dirac_apply' _ hE']
    simp only [Measure.dirac_apply]
    by_cases h : (![false, true] : Fin 2 → Bool) ∈ E' <;> simp [h]
  rw [hobs, lintegral_dirac' _ hmeasK, nonSourceExample, buildExogenousCausalSpace_kernel_apply,
    Measure.map_apply Measurable.of_discrete hA] at heq
  have hne : ({0} : Set (Fin 2)) ≠ ∅ := singleton_ne_empty 0
  simp [A, hne] at heq

/-- A sub-$\sigma$-algebra of a global source need not be a source: there exist a causal space on
two Boolean coordinates and $V \subseteq U$ such that $\mathscr{H}_U$ is a global source while
$\mathscr{H}_V$ is not. -/
theorem exists_isGlobalSource_and_subset_not_isGlobalSource :
    ∃ (C : CausalSpace (fun _ : Fin 2 ↦ Bool)) (U V : Set (Fin 2)),
      V ⊆ U ∧ C.IsGlobalSource U ∧ ¬ C.IsGlobalSource V :=
  ⟨nonSourceExample, univ, {0}, subset_univ _, isGlobalSource_univ nonSourceExample,
    nonSourceExample_not_isGlobalSource⟩

/-- A $\sigma$-algebra containing a global source need not be a source: there exist a causal space
on two Boolean coordinates and $U \subseteq V$ such that $\mathscr{H}_U$ is a global source while
$\mathscr{H}_V$ is not. -/
theorem exists_isGlobalSource_and_superset_not_isGlobalSource :
    ∃ (C : CausalSpace (fun _ : Fin 2 ↦ Bool)) (U V : Set (Fin 2)),
      U ⊆ V ∧ C.IsGlobalSource U ∧ ¬ C.IsGlobalSource V :=
  ⟨nonSourceExample, ∅, {0}, empty_subset _, isGlobalSource_empty nonSourceExample,
    nonSourceExample_not_isGlobalSource⟩

end SourcesDefs

/-! ### 2. Interventions Create Global Sources (Theorem D.2) -/

section InterventionSources

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Integrating an $\mathscr{H}_U$-measurable function against $\mathbb{P}^{\mathrm{do}(U,
\mathbb{Q})}$ agrees with integrating against $\mathbb{Q}$. -/
theorem lintegral_interveneObs_cylinderEvents (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) {g : (∀ t, E t) → ℝ≥0∞}
    (hg : Measurable[cylinderEvents U] g) :
    ∫⁻ ω, g ω ∂(C.interveneObs U Q) = @lintegral _ (cylinderEvents U) Q g := by
  rw [← lintegral_trim cylinderEvents_le_pi hg, C.interveneObs_trim_eq U Q]

/-- Set-lintegral form of `lintegral_interveneObs_cylinderEvents` over any $B \in \mathscr{H}_U$. -/
theorem setLIntegral_interveneObs_cylinderEvents (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) {B : Set (∀ t, E t)}
    (hB : MeasurableSet[cylinderEvents U] B) {g : (∀ t, E t) → ℝ≥0∞}
    (hg : Measurable[cylinderEvents U] g) :
    ∫⁻ ω in B, g ω ∂(C.interveneObs U Q) =
      @lintegral _ (cylinderEvents U) (@Measure.restrict _ (cylinderEvents U) Q B) g := by
  have hBpi : MeasurableSet B := cylinderEvents_le_pi B hB
  have hgInd : Measurable[cylinderEvents U] (B.indicator g) := by
    let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
    exact hg.indicator hB
  rw [← lintegral_indicator hBpi, lintegral_interveneObs_cylinderEvents C U Q hgInd]
  exact @lintegral_indicator _ (cylinderEvents U) Q B hB g

/-- Theorem D.2(i) for soft interventions: after intervening on $\mathscr{H}_U$ via any
probability measure $\mathbb{Q}$ and internal causal mechanism $\mathbb{L}$, $\mathscr{H}_U$ is a
global source of `softIntervene C U Q L`. -/
theorem softIntervene_isGlobalSource (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (L : SubCausalMechanism E U Q) :
    (softIntervene C U Q L).IsGlobalSource U := by
  rw [CausalSpace.isGlobalSource_iff]
  intro A hA
  rw [isLocalSource_iff_forall_setLIntegral_eq (softIntervene C U Q L) hA]
  intro B hB
  have hBpi : MeasurableSet B := cylinderEvents_le_pi B hB
  rw [softIntervene_obs, softIntervene_kernel, doSoftKernel_self C U L,
    setLIntegral_interveneObs_cylinderEvents C U Q hB ((C.kernel U).measurable_coe hA),
    C.interveneObs_apply U Q (hA.inter hBpi)]
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  rw [← lintegral_indicator hB]
  refine lintegral_congr fun ω ↦ ?_
  rw [inter_comm A B, C.kernel_inter_eq_indicator_mul U ω hB hA]
  by_cases hω : ω ∈ B <;> simp [hω]

/-- Theorem D.2(i) for hard interventions: $\mathscr{H}_U$ is a global source of
`hardIntervene C U Q`. -/
theorem hardIntervene_isGlobalSource (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (hardIntervene C U Q).IsGlobalSource U := by
  rw [hardIntervene_eq_intervene]
  exact C.isGlobalSource_intervene U Q

private theorem measurable_patchConfig_prod_self (U W : Set T) :
    @Measurable ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents U).prod (cylinderEvents U)) (cylinderEvents U)
      (fun p ↦ patchConfig W p.2 p.1) := by
  let _ : MeasurableSpace ((∀ t, E t) × (∀ t, E t)) := (cylinderEvents U).prod (cylinderEvents U)
  rw [measurable_cylinderEvents_iff]
  intro t htU
  by_cases htW : t ∈ W
  · simp_rw [patchConfig_of_mem _ _ htW]
    exact (measurable_cylinderEvent_apply htU).comp measurable_snd
  · simp_rw [patchConfig_of_notMem _ _ htW]
    exact (measurable_cylinderEvent_apply htU).comp measurable_fst

/-- Theorem D.2(ii): if $V \subseteq U$ and $\mathbb{Q}$ factorizes over $\mathscr{H}_V$ and
$\mathscr{H}_{U \setminus V}$ ($\mathbb{Q}(D_1 \cap D_2) = \mathbb{Q}(D_1)\mathbb{Q}(D_2)$ for all
$D_1 \in \mathscr{H}_V$ and $D_2 \in \mathscr{H}_{U \setminus V}$), then after a hard intervention
on $\mathscr{H}_U$ via $\mathbb{Q}$, $\mathscr{H}_V$ is a global source of `hardIntervene C U Q`.
-/
theorem hardIntervene_isGlobalSource_of_subset (C : CausalSpace E) {U V : Set T} (hVU : V ⊆ U)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (hfact : ∀ ⦃D₁ D₂ : Set (∀ t, E t)⦄,
      MeasurableSet[cylinderEvents V] D₁ → MeasurableSet[cylinderEvents (U \ V)] D₂ →
        Q (D₁ ∩ D₂) = Q D₁ * Q D₂) :
    (hardIntervene C U Q).IsGlobalSource V := by
  let sp : (∀ t, E t) × (∀ t, E t) → ∀ t, E t := fun p ↦ patchConfig (U \ V) p.2 p.1
  have hsp : @Measurable _ _ ((cylinderEvents U).prod (cylinderEvents U)) (cylinderEvents U) sp :=
    measurable_patchConfig_prod_self U (U \ V)
  have hmap : @Measure.map _ _ ((cylinderEvents U).prod (cylinderEvents U)) (cylinderEvents U) sp
      (@Measure.prod _ _ (cylinderEvents U) (cylinderEvents U) Q Q) = Q := by
    have hsup : cylinderEvents (X := E) U = cylinderEvents V ⊔ cylinderEvents (U \ V) := by
      rw [← cylinderEvents_union, union_sdiff_cancel hVU]
    have hgen := hsup.trans
      (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet
        (cylinderEvents (X := E) V) (cylinderEvents (X := E) (U \ V)))
    have hpi := MeasurableSpace.isPiSystem_inter_measurableSet
      (cylinderEvents (X := E) V) (cylinderEvents (X := E) (U \ V))
    let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
    refine ext_of_generate_finite _ hgen hpi ?_ ?_
    · rintro _ ⟨D₁, D₂, hD₁, hD₂, rfl⟩
      have hD₁U : MeasurableSet[cylinderEvents U] D₁ := cylinderEvents_mono hVU D₁ hD₁
      have hD₂U : MeasurableSet[cylinderEvents U] D₂ := cylinderEvents_mono sdiff_subset D₂ hD₂
      rw [Measure.map_apply hsp (hD₁U.inter hD₂U)]
      have hpre : sp ⁻¹' (D₁ ∩ D₂) = D₁ ×ˢ D₂ := by
        ext ⟨ω₁, ω₂⟩
        have hm₁ : (sp (ω₁, ω₂) ∈ D₁) ↔ (ω₁ ∈ D₁) :=
          mem_of_measurableSet_cylinderEvents hD₁ fun t htV ↦
            patchConfig_of_notMem ω₂ ω₁ (fun h ↦ h.2 htV)
        have hm₂ : (sp (ω₁, ω₂) ∈ D₂) ↔ (ω₂ ∈ D₂) :=
          mem_of_measurableSet_cylinderEvents hD₂ fun t htUV ↦ patchConfig_of_mem ω₂ ω₁ htUV
        simp [mem_prod, hm₁, hm₂]
      rw [hpre, Measure.prod_prod, hfact hD₁ hD₂]
    · rw [Measure.map_apply hsp MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]
  rw [CausalSpace.isGlobalSource_iff]
  intro A hA
  rw [isLocalSource_iff_forall_setLIntegral_eq (hardIntervene C U Q) hA]
  intro B hB
  have hBU : MeasurableSet[cylinderEvents U] B := cylinderEvents_mono hVU B hB
  have hBpi : MeasurableSet B := cylinderEvents_le_pi B hB
  have hKV_meas : Measurable[cylinderEvents U] (fun ω ↦ (doHardKernel C U Q V) ω A) :=
    ((doHardKernel C U Q V).measurable_coe hA).mono (cylinderEvents_mono hVU) le_rfl
  rw [hardIntervene_obs, hardIntervene_kernel,
    setLIntegral_interveneObs_cylinderEvents C U Q hBU hKV_meas,
    C.interveneObs_apply U Q (hA.inter hBpi)]
  have hind : @lintegral _ (cylinderEvents U) (@Measure.restrict _ (cylinderEvents U) Q B)
      (fun ω ↦ (doHardKernel C U Q V) ω A) =
      @lintegral _ (cylinderEvents U) Q (fun ω ↦ (doHardKernel C U Q V) ω (A ∩ B)) := by
    let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
    rw [← lintegral_indicator hBU]
    refine lintegral_congr fun ω ↦ ?_
    have hdet := (hardIntervene C U Q).kernel_inter_eq_indicator_mul V ω hB hA
    rw [hardIntervene_kernel, inter_comm B A] at hdet
    rw [hdet]
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [hind]
  have hexp : ∀ ω, (doHardKernel C U Q V) ω (A ∩ B) =
      @lintegral _ (cylinderEvents U) Q (fun ω' ↦ C.kernel U (sp (ω, ω')) (A ∩ B)) := by
    intro ω
    rw [doHardKernel_apply_sdiff C U Q V ω (hA.inter hBpi)]
    refine @lintegral_congr _ (cylinderEvents U) Q _ _ fun ω' ↦ ?_
    rw [C.kernel_eq_of_eq (union_eq_right.mpr hVU) (sp (ω, ω'))]
  simp_rw [hexp]
  have hKU_meas : Measurable[cylinderEvents U] (fun z ↦ C.kernel U z (A ∩ B)) :=
    (C.kernel U).measurable_coe (hA.inter hBpi)
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  rw [← lintegral_prod (fun p ↦ C.kernel U (sp p) (A ∩ B)) (hKU_meas.comp hsp).aemeasurable,
    ← @lintegral_map _ _ ((cylinderEvents U).prod (cylinderEvents U)) (cylinderEvents U)
      (Q.prod Q) (fun z ↦ C.kernel U z (A ∩ B)) sp hKU_meas hsp,
    hmap]

/-- Theorem D.2(ii) stated directly on `ProbabilityTheory.CausalSpace.intervene`. -/
theorem intervene_isGlobalSource_of_subset (C : CausalSpace E) {U V : Set T} (hVU : V ⊆ U)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (hfact : ∀ ⦃D₁ D₂ : Set (∀ t, E t)⦄,
      MeasurableSet[cylinderEvents V] D₁ → MeasurableSet[cylinderEvents (U \ V)] D₂ →
        Q (D₁ ∩ D₂) = Q D₁ * Q D₂) :
    (C.intervene U Q).IsGlobalSource V := by
  rw [← hardIntervene_eq_intervene]
  exact hardIntervene_isGlobalSource_of_subset C hVU Q hfact

end InterventionSources

/-! ### 3. Base Identifiability Cases & Valid Adjustments (Lemma D.3, Remark D.4, Corollary D.5) -/

section ValidAdjustments

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- If $\mathscr{H}_U$ is a local source of a measurable event $A$ and $\mathbb{Q}$ is absolutely
continuous with respect to $\mathbb{P}|_{\mathscr{H}_U}$, then
$(\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}).\mathrm{real}(A) =
\int \mathbb{P}_{\mathscr{H}_U}(\omega, A)\,\mathbb{Q}(d\omega)$. -/
theorem interveneObs_apply_of_isLocalSource (C : CausalSpace E) {U : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U))
    {A : Set (∀ t, E t)} (hA : MeasurableSet A) (hsrc : C.IsLocalSource U A)
    (hac : Q ≪ C.obs.trim cylinderEvents_le_pi) :
    (C.interveneObs U Q).real A = ∫ ω, (C.obs⟦A | cylinderEvents U⟧) ω ∂Q := by
  have hK_sm : StronglyMeasurable[cylinderEvents U] (fun ω ↦ (C.kernel U ω).real A) :=
    (((C.kernel U).measurable_coe hA).ennreal_toReal).stronglyMeasurable
  have htrim : (fun ω ↦ (C.kernel U ω).real A) =ᵐ[C.obs.trim cylinderEvents_le_pi]
      C.obs⟦A | cylinderEvents U⟧ :=
    (hK_sm.ae_eq_trim_iff cylinderEvents_le_pi stronglyMeasurable_condExp).mpr hsrc
  have hQae : (fun ω ↦ (C.kernel U ω).real A) =ᵐ[Q] C.obs⟦A | cylinderEvents U⟧ := hac.ae_le htrim
  rw [← integral_congr_ae hQae, measureReal_def, C.interveneObs_apply U Q hA]
  simp_rw [measureReal_def]
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  exact (integral_toReal ((C.kernel U).measurable_coe hA).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ measure_lt_top (C.kernel U ω) A)).symm

/-- Two-causal-space identifiability when $\mathscr{H}_U$ is a local source of $A$ and
$\mathbb{Q} \ll \mathbb{P}|_{\mathscr{H}_U}$. -/
theorem interveneObs_eq_of_isLocalSource {C₁ C₂ : CausalSpace E} (hobs : C₁.obs = C₂.obs)
    {U : Set T} (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    (h₁ : C₁.IsLocalSource U A) (h₂ : C₂.IsLocalSource U A)
    (hac : Q ≪ C₁.obs.trim cylinderEvents_le_pi) :
    C₁.interveneObs U Q A = C₂.interveneObs U Q A := by
  rw [← measureReal_eq_measureReal_iff,
    interveneObs_apply_of_isLocalSource C₁ Q hA h₁ hac,
    interveneObs_apply_of_isLocalSource C₂ Q hA h₂ (hobs ▸ hac), hobs]

/-- If $\mathscr{H}_U$ has no causal effect on a measurable event $A$, then
$\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}(A) = \mathbb{P}(A)$ for every probability measure
$\mathbb{Q}$ on $\mathscr{H}_U$. -/
theorem interveneObs_apply_of_hasNoCausalEffect (C : CausalSpace E) {U : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A : Set (∀ t, E t)} (hA : MeasurableSet A) (h : C.HasNoCausalEffect U A) :
    C.interveneObs U Q A = C.obs A := by
  rw [C.interveneObs_apply U Q hA]
  simp_rw [hasNoCausalEffect_apply_eq_obs h]
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  rw [lintegral_const, measure_univ, mul_one]

/-- Evaluation of $\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}(D \cap B)$ on rectangles with
$D \in \mathscr{H}_U$ and $B \in \mathscr{H}$. -/
theorem interveneObs_inter_cylinderEvents (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) {D B : Set (∀ t, E t)}
    (hD : MeasurableSet[cylinderEvents U] D) (hB : MeasurableSet B) :
    C.interveneObs U Q (D ∩ B) =
      @lintegral _ (cylinderEvents U) (@Measure.restrict _ (cylinderEvents U) Q D)
        (fun ω' ↦ C.kernel U ω' B) := by
  rw [C.interveneObs_apply U Q ((cylinderEvents_le_pi D hD).inter hB)]
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  rw [← lintegral_indicator hD]
  refine lintegral_congr fun ω' ↦ ?_
  rw [C.kernel_inter_eq_indicator_mul U ω' hD hB]
  by_cases hω' : ω' ∈ D <;> simp [hω']

/-- Functional adjustment representation: for any sub-$\sigma$-algebra $\mathscr{G} \le \mathscr{H}$
and any $(\mathscr{H}_U \vee \mathscr{G})$-measurable version $f$ of
$\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}_{\mathscr{H}_U \vee \mathscr{G}}(\cdot, A)$,
$(\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}).\mathrm{real}(A) =
\int f(\omega)\,\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}|_{\mathscr{H}_U \vee \mathscr{G}}(d\omega)$,
where $\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}|_{\mathscr{H}_U \vee \mathscr{G}}$ is uniquely
determined on $\{D \cap B \mid D \in \mathscr{H}_U,\,B \in \mathscr{G}\}$ by
`interveneObs_inter_cylinderEvents`. -/
theorem interveneObs_real_eq_integral_of_validAdjustment (C : CausalSpace E) {U : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    {mG : MeasurableSpace (∀ t, E t)} (hmG : mG ≤ MeasurableSpace.pi)
    {f : (∀ t, E t) → ℝ} (hf_meas : Measurable[cylinderEvents U ⊔ mG] f)
    (hf : f =ᵐ[C.interveneObs U Q] (C.interveneObs U Q)⟦A | cylinderEvents U ⊔ mG⟧) :
    (C.interveneObs U Q).real A =
      ∫ ω, f ω ∂((C.interveneObs U Q).trim (sup_le (cylinderEvents_le_pi (Δ := U)) hmG)) := by
  have hle : cylinderEvents (X := E) U ⊔ mG ≤ MeasurableSpace.pi := sup_le cylinderEvents_le_pi hmG
  have h1 : (C.interveneObs U Q).real A =
      ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(C.interveneObs U Q) := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, ← integral_condExp (m₀ := MeasurableSpace.pi) hle,
    integral_congr_ae hf.symm,
    integral_trim (m := cylinderEvents U ⊔ mG) (m0 := MeasurableSpace.pi) hle
      hf_meas.stronglyMeasurable]

/-- Restriction of $\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}$ to $\mathscr{H}_U \vee \mathscr{G}$ is
uniquely determined by the $\mathbb{Q}$-almost-everywhere values of $K_U(\cdot, B)$ for
$B \in \mathscr{G}$. -/
theorem trim_interveneObs_sup_eq_of_ae_eq {C₁ C₂ : CausalSpace E} {U : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {mG : MeasurableSpace (∀ t, E t)} (hmG : mG ≤ MeasurableSpace.pi)
    (hK : ∀ ⦃B : Set (∀ t, E t)⦄,
      MeasurableSet[mG] B → (fun ω' ↦ C₁.kernel U ω' B) =ᵐ[Q] (fun ω' ↦ C₂.kernel U ω' B)) :
    (C₁.interveneObs U Q).trim (sup_le (cylinderEvents_le_pi (Δ := U)) hmG) =
      (C₂.interveneObs U Q).trim (sup_le (cylinderEvents_le_pi (Δ := U)) hmG) := by
  have hle : cylinderEvents (X := E) U ⊔ mG ≤ MeasurableSpace.pi := sup_le cylinderEvents_le_pi hmG
  have hgen := MeasurableSpace.sup_eq_generateFrom_inter_measurableSet (cylinderEvents (X :=
    E) U) mG
  have hpi := MeasurableSpace.isPiSystem_inter_measurableSet (cylinderEvents (X := E) U) mG
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents (X := E) U ⊔ mG
  refine ext_of_generate_finite _ hgen hpi ?_ ?_
  · rintro _ ⟨D, B, hD, hB, rfl⟩
    have hDB : MeasurableSet[cylinderEvents (X := E) U ⊔ mG] (D ∩ B) :=
      (le_sup_left (a := cylinderEvents (X := E) U) D hD).inter (le_sup_right (b := mG) B hB)
    rw [trim_measurableSet_eq hle hDB, trim_measurableSet_eq hle hDB,
      interveneObs_inter_cylinderEvents C₁ U Q hD (hmG B hB),
      interveneObs_inter_cylinderEvents C₂ U Q hD (hmG B hB)]
    let _ : MeasurableSpace (∀ t, E t) := cylinderEvents (X := E) U
    exact lintegral_congr_ae (ae_restrict_of_ae (hK hB))
  · rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (cylinderEvents (X := E) U ⊔ mG)),
      trim_measurableSet_eq hle (@MeasurableSet.univ _ (cylinderEvents (X := E) U ⊔ mG)),
      measure_univ, measure_univ]

/-- Lemma D.3: if two causal spaces share a common $(\mathscr{H}_U \vee \mathscr{G})$-measurable
version $f$ of $\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}_{\mathscr{H}_U \vee \mathscr{G}}(\cdot, A)$
and satisfy $K_U^{(1)}(\cdot, B) = K_U^{(2)}(\cdot, B)$ $\mathbb{Q}$-almost everywhere for every
$B \in \mathscr{G}$, then $\mathbb{P}_1^{\mathrm{do}(U, \mathbb{Q})}(A) =
\mathbb{P}_2^{\mathrm{do}(U, \mathbb{Q})}(A)$. -/
theorem interveneObs_eq_of_validAdjustment {C₁ C₂ : CausalSpace E} {U : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    {mG : MeasurableSpace (∀ t, E t)} (hmG : mG ≤ MeasurableSpace.pi)
    (hcond₁ : ∃ f : (∀ t, E t) → ℝ, Measurable[cylinderEvents U ⊔ mG] f ∧
      f =ᵐ[C₁.interveneObs U Q] (C₁.interveneObs U Q)⟦A | cylinderEvents U ⊔ mG⟧ ∧
      f =ᵐ[C₂.interveneObs U Q] (C₂.interveneObs U Q)⟦A | cylinderEvents U ⊔ mG⟧)
    (hcond₂ : ∀ ⦃B : Set (∀ t, E t)⦄,
      MeasurableSet[mG] B → (fun ω' ↦ C₁.kernel U ω' B) =ᵐ[Q] (fun ω' ↦ C₂.kernel U ω' B)) :
    C₁.interveneObs U Q A = C₂.interveneObs U Q A := by
  obtain ⟨f, hf_meas, hf₁, hf₂⟩ := hcond₁
  rw [← measureReal_eq_measureReal_iff,
    interveneObs_real_eq_integral_of_validAdjustment C₁ Q hA hmG hf_meas hf₁,
    interveneObs_real_eq_integral_of_validAdjustment C₂ Q hA hmG hf_meas hf₂,
    trim_interveneObs_sup_eq_of_ae_eq Q hmG hcond₂]

/-- Remark D.4: when $\mathscr{G} \le \mathscr{H}_U$,
$\omega \mapsto (K_U(\omega)).\mathrm{real}(A)$ is a
$\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}$-almost-everywhere version of
$\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}_{\mathscr{H}_U \vee \mathscr{G}}(A)$. -/
theorem condExp_interveneObs_sup_of_le_cylinderEvents (C : CausalSpace E) {U : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    {mG : MeasurableSpace (∀ t, E t)} (hmGU : mG ≤ cylinderEvents U) :
    (fun ω ↦ (C.kernel U ω).real A) =ᵐ[C.interveneObs U Q]
      (C.interveneObs U Q)⟦A | cylinderEvents U ⊔ mG⟧ := by
  have hsup : cylinderEvents (X := E) U ⊔ mG = cylinderEvents U := sup_eq_left.mpr hmGU
  rw [hsup]
  have hsrc := C.isGlobalSource_intervene U Q hA
  rwa [CausalSpace.isLocalSource_iff, C.intervene_kernel_self U Q, C.intervene_obs] at hsrc

/-- Remark D.4: specialization of `interveneObs_eq_of_validAdjustment` to any sub-$\sigma$-algebra
$\mathscr{G} \le \mathscr{H}_U$, reducing two-causal-space identifiability of
$\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}(A)$ to $\mathbb{Q}$-almost-everywhere agreement of
$K_U(\cdot, A)$. -/
theorem interveneObs_eq_of_le_cylinderEvents {C₁ C₂ : CausalSpace E} {U : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    {mG : MeasurableSpace (∀ t, E t)} (hmGU : mG ≤ cylinderEvents U)
    (hKA : (fun ω ↦ (C₁.kernel U ω).real A) =ᵐ[Q] (fun ω ↦ (C₂.kernel U ω).real A)) :
    C₁.interveneObs U Q A = C₂.interveneObs U Q A := by
  have hsup : cylinderEvents (X := E) U ⊔ mG = cylinderEvents U := sup_eq_left.mpr hmGU
  have hf_meas : Measurable[cylinderEvents U ⊔ mG] (fun ω ↦ (C₁.kernel U ω).real A) := by
    rw [hsup]
    exact ((C₁.kernel U).measurable_coe hA).ennreal_toReal
  have hsm₁ : StronglyMeasurable[cylinderEvents U] (fun ω ↦ (C₁.kernel U ω).real A) :=
    (((C₁.kernel U).measurable_coe hA).ennreal_toReal).stronglyMeasurable
  have hsm₂ : StronglyMeasurable[cylinderEvents U] (fun ω ↦ (C₂.kernel U ω).real A) :=
    (((C₂.kernel U).measurable_coe hA).ennreal_toReal).stronglyMeasurable
  have htrim₂ :
      (fun ω ↦ (C₁.kernel U ω).real A) =ᵐ[(C₂.interveneObs U Q).trim (cylinderEvents_le_pi (Δ :=
        U))]
        (fun ω ↦ (C₂.kernel U ω).real A) := by
    rwa [C₂.interveneObs_trim_eq U Q]
  have hae₂ : (fun ω ↦ (C₁.kernel U ω).real A) =ᵐ[C₂.interveneObs U Q]
      (fun ω ↦ (C₂.kernel U ω).real A) :=
    (hsm₁.ae_eq_trim_iff cylinderEvents_le_pi hsm₂).mp htrim₂
  refine interveneObs_eq_of_validAdjustment Q hA (hmGU.trans cylinderEvents_le_pi)
    ⟨fun ω ↦ (C₁.kernel U ω).real A, hf_meas,
      condExp_interveneObs_sup_of_le_cylinderEvents C₁ Q hA hmGU,
      hae₂.trans (condExp_interveneObs_sup_of_le_cylinderEvents C₂ Q hA hmGU)⟩
    fun B hB ↦ Filter.Eventually.of_forall fun ω' ↦ ?_
  dsimp only
  rw [C₁.kernel_apply_self U ω' (hmGU B hB), C₂.kernel_apply_self U ω' (hmGU B hB)]

/-- Corollary D.5: for two causal spaces with $\mathbb{P}_1 = \mathbb{P}_2$, if both share a
common $(\mathscr{H}_U \vee \mathscr{H}_V)$-measurable version of
$\mathbb{P}^{\mathrm{do}(U, \mathbb{Q})}_{\mathscr{H}_U \vee \mathscr{H}_V}(\cdot, A)$ and either
(a) $\mathscr{H}_U$ is a local source of $\mathscr{H}_V$ in both spaces and
    $\mathbb{Q} \ll \mathbb{P}_1|_{\mathscr{H}_U}$,
(b) $\mathscr{H}_U$ has no causal effect on $\mathscr{H}_V$ in both spaces, or
(c) $V \subseteq U$,
then $\mathbb{P}_1^{\mathrm{do}(U, \mathbb{Q})}(A) =
\mathbb{P}_2^{\mathrm{do}(U, \mathbb{Q})}(A)$. -/
theorem interveneObs_eq_of_validAdjustment_coord {C₁ C₂ : CausalSpace E} (hobs : C₁.obs = C₂.obs)
    {U V : Set T} (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    (hcond₁ : ∃ f : (∀ t, E t) → ℝ, Measurable[cylinderEvents U ⊔ cylinderEvents V] f ∧
      f =ᵐ[C₁.interveneObs U Q] (C₁.interveneObs U Q)⟦A | cylinderEvents U ⊔ cylinderEvents V⟧ ∧
      f =ᵐ[C₂.interveneObs U Q] (C₂.interveneObs U Q)⟦A | cylinderEvents U ⊔ cylinderEvents V⟧)
    (hcond₂ :
      (C₁.IsSourceOn U (cylinderEvents V) ∧ C₂.IsSourceOn U (cylinderEvents V) ∧
        Q ≪ C₁.obs.trim cylinderEvents_le_pi) ∨
      (C₁.HasNoCausalEffectSigma U (cylinderEvents V) ∧
        C₂.HasNoCausalEffectSigma U (cylinderEvents V)) ∨
      V ⊆ U) :
    C₁.interveneObs U Q A = C₂.interveneObs U Q A := by
  refine interveneObs_eq_of_validAdjustment Q hA cylinderEvents_le_pi hcond₁ fun B hB ↦ ?_
  have hBpi : MeasurableSet B := cylinderEvents_le_pi B hB
  rcases hcond₂ with ⟨hsrc₁, hsrc₂, hac⟩ | ⟨hno₁, hno₂⟩ | hVU
  · have hsm₁ : StronglyMeasurable[cylinderEvents U] (fun ω' ↦ (C₁.kernel U ω').real B) :=
      (((C₁.kernel U).measurable_coe hBpi).ennreal_toReal).stronglyMeasurable
    have hsm₂ : StronglyMeasurable[cylinderEvents U] (fun ω' ↦ (C₂.kernel U ω').real B) :=
      (((C₂.kernel U).measurable_coe hBpi).ennreal_toReal).stronglyMeasurable
    have haeP : (fun ω' ↦ (C₁.kernel U ω').real B) =ᵐ[C₁.obs] (fun ω' ↦ (C₂.kernel U ω').real B)
      := by
      have he₁ : (fun ω' ↦ (C₁.kernel U ω').real B) =ᵐ[C₁.obs] C₁.obs⟦B | cylinderEvents U⟧ :=
        CausalSpace.isLocalSource_iff.mp (hsrc₁ hB)
      have he₂ : (fun ω' ↦ (C₂.kernel U ω').real B) =ᵐ[C₁.obs] C₁.obs⟦B | cylinderEvents U⟧ := by
        have h₂ := CausalSpace.isLocalSource_iff.mp (hsrc₂ hB)
        rwa [← hobs] at h₂
      exact he₁.trans he₂.symm
    have htrim : (fun ω' ↦ (C₁.kernel U ω').real B) =ᵐ[C₁.obs.trim cylinderEvents_le_pi]
        (fun ω' ↦ (C₂.kernel U ω').real B) :=
      (hsm₁.ae_eq_trim_iff cylinderEvents_le_pi hsm₂).mpr haeP
    filter_upwards [hac.ae_le htrim] with ω' hω'
    exact (measureReal_eq_measureReal_iff (μ := C₁.kernel U ω') (ν := C₂.kernel U ω')).mp hω'
  · rw [CausalSpace.hasNoCausalEffectSigma_iff] at hno₁ hno₂
    refine Filter.Eventually.of_forall fun ω' ↦ ?_
    dsimp only
    rw [hasNoCausalEffect_apply_eq_obs (hno₁ hB) ω', hasNoCausalEffect_apply_eq_obs (hno₂ hB) ω',
      hobs]
  · have hBU : MeasurableSet[cylinderEvents U] B := cylinderEvents_mono hVU B hB
    refine Filter.Eventually.of_forall fun ω' ↦ ?_
    dsimp only
    rw [C₁.kernel_apply_self U ω' hBU, C₂.kernel_apply_self U ω' hBU]

private noncomputable def overlapCounterexample (b : Bool) : CausalSpace (fun _ : Fin 2 ↦ Bool)
    := by
  classical
  let obsMap : Unit → Fin 2 → Bool := fun _ ↦ ![false, false]
  let sol : Set (Fin 2) → (Fin 2 → Bool) → Unit → Fin 2 → Bool := fun S ω _ ↦
    let x₀ := if (0 : Fin 2) ∈ S then ω 0 else false
    let x₁ := if (1 : Fin 2) ∈ S then ω 1 else if b then x₀ else false
    ![x₀, x₁]
  have hmeas : ExogenousJointMeas sol := by
    intro S
    let _ : MeasurableSpace ((Fin 2 → Bool) × Unit) :=
      (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) S).prod inferInstance
    have hx₀ : Measurable (fun p : (Fin 2 → Bool) × Unit ↦
        if (0 : Fin 2) ∈ S then p.1 0 else false) := by
      split_ifs with h0
      · exact (measurable_cylinderEvent_apply h0).comp measurable_fst
      · exact measurable_const
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hx₀
    · change Measurable (fun p : (Fin 2 → Bool) × Unit ↦
        if (1 : Fin 2) ∈ S then p.1 1
        else if b then (if (0 : Fin 2) ∈ S then p.1 0 else false) else false)
      by_cases h1 : (1 : Fin 2) ∈ S
      · simp only [h1, ite_true]
        exact (measurable_cylinderEvent_apply h1).comp measurable_fst
      · simp only [h1, ite_false]
        cases b
        · exact measurable_const
        · exact hx₀
  refine buildExogenousCausalSpace (Measure.dirac ()) obsMap sol hmeas
    (fun _ _ ↦ by simp [sol, obsMap]) (fun S ω _ t ht ↦ ?_)
  fin_cases t
  · have h0 : (0 : Fin 2) ∈ S := ht; simp [sol, h0]
  · have h1 : (1 : Fin 2) ∈ S := ht; simp [sol, h1]

private theorem overlapCounterexample_isSourceOn (b : Bool) :
    (overlapCounterexample b).IsSourceOn {0}
      (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}) := by
  rw [CausalSpace.isSourceOn_iff]
  intro B hB
  have hBpi : MeasurableSet B := cylinderEvents_le_pi B hB
  rw [isLocalSource_iff_forall_setLIntegral_eq (overlapCounterexample b) hBpi]
  intro D hD
  have hDpi : MeasurableSet D := cylinderEvents_le_pi D hD
  have hobs : (overlapCounterexample b).obs = Measure.dirac ![false, false] := by
    ext E' hE'
    rw [overlapCounterexample, buildExogenousCausalSpace_obs,
      Measure.map_apply Measurable.of_discrete hE', Measure.dirac_apply' _ hE']
    simp only [Measure.dirac_apply]
    by_cases h : (![false, false] : Fin 2 → Bool) ∈ E' <;> simp [h]
  rw [hobs]
  by_cases hmem : ![false, false] ∈ D
  · have hmeasK : Measurable (fun ω ↦ (overlapCounterexample b).kernel {0} ω B) :=
      (((overlapCounterexample b).kernel {0}).measurable_coe hBpi).mono cylinderEvents_le_pi le_rfl
    rw [← lintegral_indicator hDpi, lintegral_dirac' _ (hmeasK.indicator hDpi),
      indicator_of_mem hmem, overlapCounterexample, buildExogenousCausalSpace_kernel_apply,
      Measure.map_apply Measurable.of_discrete hBpi, Measure.dirac_apply' _ (hBpi.inter hDpi)]
    simp only [Measure.dirac_apply]
    cases b <;> by_cases hBmem : (![false, false] : Fin 2 → Bool) ∈ B <;> simp [hmem, hBmem]
  · have hres : (Measure.dirac ![false, false] : Measure (Fin 2 → Bool)).restrict D = 0 := by
      rw [Measure.restrict_eq_zero]
      simp [Measure.dirac_apply' _ hDpi, hmem]
    rw [hres, lintegral_zero_measure, Measure.dirac_apply' _ (hBpi.inter hDpi),
      indicator_of_notMem (fun h : ![false, false] ∈ B ∩ D ↦ hmem h.2)]

/-- Without the overlap condition $\mathbb{Q} \ll \mathbb{P}|_{\mathscr{H}_U}$, two causal spaces
$C_1, C_2$ on two Boolean coordinates can satisfy $C_1.\mathbb{P} = C_2.\mathbb{P}$, have
$\mathscr{H}_{\{0\}}$ as a local source of $\mathscr{H}_{\{1\}}$, and share a common
$(\mathscr{H}_{\{0\}} \vee \mathscr{H}_{\{1\}})$-measurable version of the interventional
conditional probability of $A = \{\omega \mid \omega_1 = \mathrm{true}\}$, while
$C_1.\mathrm{interveneObs}\,\{0\}\,\mathbb{Q}\,A = 1 \neq 0 =
C_2.\mathrm{interveneObs}\,\{0\}\,\mathbb{Q}\,A$. -/
theorem exists_localSource_not_identifiable_without_ac :
    ∃ (C₁ C₂ : CausalSpace (fun _ : Fin 2 ↦ Bool))
      (Q : @Measure (Fin 2 → Bool) (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0}))
      (_ : @IsProbabilityMeasure _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0}) Q)
      (A : Set (Fin 2 → Bool)),
      MeasurableSet A ∧
      C₁.obs = C₂.obs ∧
      C₁.IsSourceOn {0} (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}) ∧
      C₂.IsSourceOn {0} (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}) ∧
      (∃ f : (Fin 2 → Bool) → ℝ,
        Measurable[cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0} ⊔
          cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}] f ∧
        f =ᵐ[C₁.interveneObs {0} Q]
          (C₁.interveneObs {0} Q)⟦A | cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0} ⊔
            cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}⟧ ∧
        f =ᵐ[C₂.interveneObs {0} Q]
          (C₂.interveneObs {0} Q)⟦A | cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0} ⊔
            cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}⟧) ∧
      C₁.interveneObs {0} Q A ≠ C₂.interveneObs {0} Q A := by
  let Q : @Measure (Fin 2 → Bool) (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0}) :=
    @Measure.dirac _ (cylinderEvents {0}) ![true, false]
  have hQ : @IsProbabilityMeasure _ (cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0}) Q :=
    @Measure.dirac.isProbabilityMeasure _ (cylinderEvents {0}) ![true, false]
  let A : Set (Fin 2 → Bool) := (fun ω : Fin 2 → Bool ↦ ω 1) ⁻¹' {true}
  have hA : MeasurableSet A := measurable_pi_apply (1 : Fin 2) (measurableSet_singleton true)
  have hsup : cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0} ⊔
      cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1} = MeasurableSpace.pi := by
    rw [← cylinderEvents_union]
    have huniv : ({0} : Set (Fin 2)) ∪ {1} = univ := by ext i; fin_cases i <;> simp
    rw [huniv, cylinderEvents_univ]
  have hcond : ∀ b : Bool,
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[(overlapCounterexample b).interveneObs {0} Q]
        ((overlapCounterexample b).interveneObs {0} Q)⟦A |
          cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {0} ⊔
            cylinderEvents (X := fun _ : Fin 2 ↦ Bool) {1}⟧ := by
    intro b
    rw [hsup]
    have hint : Integrable (A.indicator fun _ ↦ (1 : ℝ))
        ((overlapCounterexample b).interveneObs {0} Q) :=
      (integrable_const (1 : ℝ)).indicator hA
    exact ae_eq_condExp_of_forall_setIntegral_eq le_rfl hint
      (fun _ _ _ ↦ hint.integrableOn) (fun _ _ _ ↦ rfl)
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hA).aestronglyMeasurable
  refine ⟨overlapCounterexample true, overlapCounterexample false, Q, hQ, A, hA,
    by rw [overlapCounterexample, overlapCounterexample,
      buildExogenousCausalSpace_obs, buildExogenousCausalSpace_obs],
    overlapCounterexample_isSourceOn true, overlapCounterexample_isSourceOn false,
    ⟨A.indicator fun _ ↦ (1 : ℝ), by rw [hsup]; exact measurable_const.indicator hA,
      hcond true, hcond false⟩, ?_⟩
  rw [CausalSpace.interveneObs_dirac, CausalSpace.interveneObs_dirac,
    overlapCounterexample, buildExogenousCausalSpace_kernel_apply,
    Measure.map_apply Measurable.of_discrete hA,
    overlapCounterexample, buildExogenousCausalSpace_kernel_apply,
    Measure.map_apply Measurable.of_discrete hA]
  simp [A]

end ValidAdjustments

end Papers.arxiv_2305_17139
