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

public import Papers.arxiv_2305_17139.CausalSpace
public import Papers.arxiv_2305_17139.CausalEffect

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Special Cases of Interventions, Hard Interventions, and Preservation of Causal Structure

This module formalizes Appendix C (`\label{Sinterventions}`, lines 605–666) and Appendix F
(`\label{Sproofs}`, lines 807–894 and 945–1027) of Park, Buchholz, Schölkopf, and Muandet,
*A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v3`), on top of
`ProbabilityTheory.CausalSpace` (`PaperLib.Statistics.Causal.CausalSpace`), under standard Lean
axioms:

1. **Remark C.1**: `doSoftKernel_of_subset`,
   `doSoftKernel_eq_comp_of_subset`, `doSoftKernel_of_disjoint`,
   `interveneObs_softIntervene_of_disjoint`.
2. **Definition C.2 & Theorem C.3**:
   `SubCausalMechanism.IsTrivialCausalKernel`, `hardSubMechanism`,
   `SubCausalMechanism.eq_hardSubMechanism_iff`, `doHardKernel`, `hardIntervene`,
   `doHardKernel_apply`, `doHardKernel_apply_sdiff`, `doHardKernel_eq_interveneKernel`, and the
   canonical bridge `hardIntervene_eq_intervene` (`hardIntervene C U Q = C.intervene U Q`).
3. **Lemmas C.4–C.6**:
   post-intervention causal-effect preservation, dormant-effect activation with a 3-coordinate XOR
   witness `exists_hasDormantCausalEffect`, and conditional non-effect invariance.
4. **Theorem C.7**: `respectsTime_hardIntervene`,
   `respectsTime_intervene`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Special Cases of Intervention Causal Kernels (Remark C.1) -/

section SpecialCases

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

private theorem subMechanism_L_eq_of_eq {U : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q)
    {W₁ W₂ : Set T} (hW₁ : W₁ ⊆ U) (hW₂ : W₂ ⊆ U) (h : W₁ = W₂) (ω : ∀ t, E t) :
    L.L W₁ hW₁ ω = L.L W₂ hW₂ ω := by
  subst h; rfl

private theorem measurable_patchConfig_left_fixed {W U : Set T} (hW : W ⊆ U) (S : Set T)
    (ω : ∀ t, E t) :
    Measurable[cylinderEvents (X := E) U, cylinderEvents (X := E) (S ∪ U)]
      (fun ω' ↦ patchConfig W ω' ω) := by
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents (X := E) U
  rw [measurable_cylinderEvents_iff]
  intro t _
  by_cases htW : t ∈ W
  · simp_rw [patchConfig_of_mem _ _ htW]; exact measurable_cylinderEvent_apply (hW htW)
  · simp_rw [patchConfig_of_notMem _ _ htW]; exact measurable_const

/-- Remark C.1(a): when $U \subseteq S$, a subsequent intervention on $\mathscr{H}_S$ overwrites
an earlier intervention on $\mathscr{H}_U$, so $K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})} = K_S$.
-/
theorem doSoftKernel_of_subset (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) (hUS : U ⊆ S) :
    doSoftKernel C U L S = C.kernel S := by
  ext ω A hA
  rw [doSoftKernel_apply C U L S ω hA,
    subMechanism_L_eq_of_eq L inter_subset_right Subset.rfl (inter_eq_right.mpr hUS) ω, L.L_self]
  have hmeas : Measurable[cylinderEvents U]
      (fun ω' ↦ C.kernel (S ∪ U) (patchConfig U ω' ω) A) :=
    ((C.kernel (S ∪ U)).measurable_coe hA).comp
      (measurable_patchConfig_left_fixed Subset.rfl S ω)
  rw [@lintegral_dirac' _ (cylinderEvents U) ω _ hmeas, patchConfig_self,
    C.kernel_eq_of_eq (union_eq_left.mpr hUS) ω]

/-- Remark C.1(a) at $S = U$: $K_U^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})} = K_U$. -/
@[simp]
theorem doSoftKernel_self (C : CausalSpace E) (U : Set T)
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) :
    doSoftKernel C U L U = C.kernel U :=
  doSoftKernel_of_subset C L Subset.rfl

/-- Pointwise measure equality for $K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})}(\omega)$ when
$U \subseteq S$. -/
theorem doSoftKernel_of_subset_apply_measure (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) (hUS : U ⊆ S)
    (ω : ∀ t, E t) : (doSoftKernel C U L S) ω = C.kernel S ω := by
  rw [doSoftKernel_of_subset C L hUS]

/-- Pointwise event evaluation for $K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})}(\omega, A)$ when
$U \subseteq S$. -/
theorem doSoftKernel_of_subset_apply (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) (hUS : U ⊆ S)
    (ω : ∀ t, E t) (A : Set (∀ t, E t)) : (doSoftKernel C U L S) ω A = C.kernel S ω A := by
  rw [doSoftKernel_of_subset C L hUS]

/-- Remark C.1(b): for $S \subseteq U$, the intervention causal kernel
$K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})}$ equals the kernel composition $K_U \circ_k L_S$. -/
theorem doSoftKernel_eq_comp_of_subset (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) (hSU : S ⊆ U) :
    doSoftKernel C U L S =
      Kernel.comp (mα := cylinderEvents S) (mβ := cylinderEvents U) (mγ := MeasurableSpace.pi)
        (C.kernel U) (L.L S hSU) := by
  ext ω A hA
  rw [doSoftKernel_apply C U L S ω hA,
    Kernel.comp_apply' (mα := cylinderEvents S) (mβ := cylinderEvents U) (mγ := MeasurableSpace.pi)
      (C.kernel U) (L.L S hSU) ω hA,
    subMechanism_L_eq_of_eq L inter_subset_right hSU (inter_eq_left.mpr hSU) ω]
  refine @lintegral_congr _ (cylinderEvents U) (L.L S hSU ω) _ _ fun ω' ↦ ?_
  have hunion : S ∪ U = U := union_eq_right.mpr hSU
  have hpatch : ∀ t ∈ S ∪ U, patchConfig U ω' ω t = ω' t := by
    intro t ht; rw [hunion] at ht; exact patchConfig_of_mem ω' ω ht
  rw [C.kernel_congr hpatch, C.kernel_eq_of_eq hunion ω']

/-- Remark C.1(b): for $S \subseteq U$ and measurable $A$,
$K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})}(\omega, A) =
\int L_S(\omega, d\omega') K_U(\omega', A)$. -/
theorem doSoftKernel_of_subset_right (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) (hSU : S ⊆ U)
    (ω : ∀ t, E t) {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    (doSoftKernel C U L S) ω A =
      @lintegral _ (cylinderEvents U) (L.L S hSU ω) (fun ω' ↦ C.kernel U ω' A) := by
  rw [doSoftKernel_eq_comp_of_subset C L hSU,
    Kernel.comp_apply' (mα := cylinderEvents S) (mβ := cylinderEvents U) (mγ := MeasurableSpace.pi)
      (C.kernel U) (L.L S hSU) ω hA]

/-- For arbitrary $S \subseteq T$ and any event $A \in \mathscr{H}_U$, evaluating
$K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})}(\omega, A)$ collapses to
$L_{S \cap U}(\omega, A)$. -/
theorem doSoftKernel_apply_of_measurableSet_cylinderEvents (C : CausalSpace E) (U : Set T)
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) (S : Set T)
    (ω : ∀ t, E t) {A : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents U] A) :
    (doSoftKernel C U L S) ω A = L.L (S ∩ U) inter_subset_right ω A := by
  rw [doSoftKernel_apply C U L S ω (cylinderEvents_le_pi A hA)]
  have hAU : MeasurableSet[cylinderEvents (S ∪ U)] A :=
    cylinderEvents_mono subset_union_right A hA
  have hcongr : ∀ ω', C.kernel (S ∪ U) (patchConfig U ω' ω) A =
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω' := fun ω' ↦ by
    rw [C.kernel_apply_self (S ∪ U) (patchConfig U ω' ω) hAU]
    exact indicator_patchConfig_of_measurableSet_cylinderEvents hA (1 : ℝ≥0∞) ω' ω
  simp_rw [hcongr]
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  exact lintegral_indicator_one hA

/-- Remark C.1(b) specialization: for $S \subseteq U$ and $A \in \mathscr{H}_U$,
$K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})}(\omega, A) = L_S(\omega, A)$. -/
theorem doSoftKernel_apply_of_subset_of_measurableSet (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q) (hSU : S ⊆ U)
    (ω : ∀ t, E t) {A : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents U] A) :
    (doSoftKernel C U L S) ω A = L.L S hSU ω A := by
  rw [doSoftKernel_apply_of_measurableSet_cylinderEvents C U L S ω hA,
    subMechanism_L_eq_of_eq L inter_subset_right hSU (inter_eq_left.mpr hSU) ω]

/-- Remark C.1(c): for $S \cap U = \emptyset$ and measurable $A$,
$K_S^{\mathrm{do}(U, \mathbb{Q}, \mathbb{L})}(\omega, A) =
\int \mathbb{Q}(d\omega') K_{S \cup U}(\mathrm{patchConfig}\,U\,\omega'\,\omega, A)$. -/
theorem doSoftKernel_of_disjoint (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} (L : SubCausalMechanism E U Q)
    (hSU : Disjoint S U) (ω : ∀ t, E t) {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    (doSoftKernel C U L S) ω A =
      @lintegral _ (cylinderEvents U) Q (fun ω' ↦ C.kernel (S ∪ U) (patchConfig U ω' ω) A) := by
  rw [doSoftKernel_apply C U L S ω hA,
    subMechanism_L_eq_of_eq L inter_subset_right (empty_subset U) hSU.inter_eq ω, L.L_empty]

/-- Remark C.1(c) sequential-intervention corollary: for $S \cap U = \emptyset$, intervening on
$\mathscr{H}_U$ via $(\mathbb{Q}, \mathbb{L})$ and then on $\mathscr{H}_S$ via $\mathbb{Q}_S$
integrates $K_{S \cup U}(\mathrm{patchConfig}\,U\,\omega'\,\omega, A)$ against $\mathbb{Q}$ and
$\mathbb{Q}_S$. -/
theorem interveneObs_softIntervene_of_disjoint (C : CausalSpace E) {U S : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (L : SubCausalMechanism E U Q) (hSU : Disjoint S U)
    (Q_S : @Measure (∀ t, E t) (cylinderEvents S)) {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    (softIntervene C U Q L).interveneObs S Q_S A =
      @lintegral _ (cylinderEvents S) Q_S (fun ω ↦
        @lintegral _ (cylinderEvents U) Q (fun ω' ↦ C.kernel (S ∪ U) (patchConfig U ω' ω) A)) := by
  rw [(softIntervene C U Q L).interveneObs_apply S Q_S hA]
  refine @lintegral_congr _ (cylinderEvents S) Q_S _ _ fun ω ↦ ?_
  rw [softIntervene_kernel, doSoftKernel_of_disjoint C L hSU ω hA]

end SpecialCases

/-! ### 2. Hard Interventions and Trivial Internal Mechanisms (Definition C.2 & Theorem C.3) -/

section HardInterventions

variable {T : Type*}

namespace SubCausalMechanism

variable {E : T → Type*} [∀ t, MeasurableSpace (E t)] {U : Set T}
  {Q : @Measure (∀ t, E t) (cylinderEvents U)}

/-- Within an internal causal mechanism $\mathbb{L}$ on $(\Omega, \mathscr{H}_U, \mathbb{Q})$,
$\mathscr{H}_V$ has **no internal causal effect** on an event $A$ if
$L_W(\omega, A) = L_{W \setminus V}(\omega, A)$ for all $W \subseteq U$ and $\omega \in \Omega$. -/
def HasNoCausalEffectOnEvent (L : SubCausalMechanism E U Q) (V : Set T)
    (A : Set (∀ t, E t)) : Prop :=
  ∀ (W : Set T) (hW : W ⊆ U) (ω : ∀ t, E t),
    L.L W hW ω A = L.L (W \ V) (sdiff_subset.trans hW) ω A

theorem hasNoCausalEffectOnEvent_def (L : SubCausalMechanism E U Q) (V : Set T)
    (A : Set (∀ t, E t)) : L.HasNoCausalEffectOnEvent V A =
      (∀ (W : Set T) (hW : W ⊆ U) (ω : ∀ t, E t),
        L.L W hW ω A = L.L (W \ V) (sdiff_subset.trans hW) ω A) := by rfl

@[simp, grind =]
theorem hasNoCausalEffectOnEvent_iff (L : SubCausalMechanism E U Q) {V : Set T}
    {A : Set (∀ t, E t)} : L.HasNoCausalEffectOnEvent V A ↔
      ∀ (W : Set T) (hW : W ⊆ U) (ω : ∀ t, E t),
        L.L W hW ω A = L.L (W \ V) (sdiff_subset.trans hW) ω A := by rfl

/-- An internal causal kernel $L_V$ ($V \subseteq U$) is **trivial** if $\mathscr{H}_V$ has no
internal causal effect on any event in $\mathscr{H}_{U \setminus V}$ (Definition C.2). -/
def IsTrivialCausalKernel (L : SubCausalMechanism E U Q) (V : Set T) : Prop :=
  ∀ ⦃B : Set (∀ t, E t)⦄, MeasurableSet[cylinderEvents (U \ V)] B → L.HasNoCausalEffectOnEvent V B

theorem isTrivialCausalKernel_def (L : SubCausalMechanism E U Q) (V : Set T) :
    L.IsTrivialCausalKernel V = (∀ ⦃B : Set (∀ t, E t)⦄,
      MeasurableSet[cylinderEvents (U \ V)] B → L.HasNoCausalEffectOnEvent V B) := by rfl

@[simp, grind =]
theorem isTrivialCausalKernel_iff (L : SubCausalMechanism E U Q) {V : Set T} :
    L.IsTrivialCausalKernel V ↔ ∀ ⦃B : Set (∀ t, E t)⦄,
      MeasurableSet[cylinderEvents (U \ V)] B → L.HasNoCausalEffectOnEvent V B := by rfl

/-- If $L_V$ is a trivial internal causal kernel, then $L_V(\omega, A \cap B) =
1_A(\omega)\mathbb{Q}(B)$ for all $A \in \mathscr{H}_V$ and $B \in \mathscr{H}_{U \setminus V}$. -/
theorem IsTrivialCausalKernel.apply_inter {L : SubCausalMechanism E U Q} {V : Set T} (hV : V ⊆ U)
    (htriv : L.IsTrivialCausalKernel V) (ω : ∀ t, E t) {A B : Set (∀ t, E t)}
    (hA : MeasurableSet[cylinderEvents V] A) (hB : MeasurableSet[cylinderEvents (U \ V)] B) :
    L.L V hV ω (A ∩ B) = A.indicator 1 ω * Q B := by
  have hBU : MeasurableSet[cylinderEvents U] B := cylinderEvents_mono sdiff_subset B hB
  rw [L.apply_inter V hV ω hA hBU, htriv hB V hV ω,
    subMechanism_L_eq_of_eq L (sdiff_subset.trans hV) (empty_subset U) Set.sdiff_self ω,
    L.apply_empty ω hBU]

end SubCausalMechanism

private theorem measurable_patchConfig_prod_self {E : T → Type*} [∀ t, MeasurableSpace (E t)]
    {U V : Set T} (hV : V ⊆ U) :
    @Measurable ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
      ((cylinderEvents V).prod (cylinderEvents U)) (cylinderEvents U)
      (fun p ↦ patchConfig V p.1 p.2) := by
  have h := measurable_patchConfig_cylinderEvents (E := E) V U
  rwa [union_eq_right.mpr hV] at h

private theorem measurable_patchConfig_left_self {E : T → Type*} [∀ t, MeasurableSpace (E t)]
    {U V : Set T} (ω : ∀ t, E t) :
    Measurable[cylinderEvents U, cylinderEvents U] (patchConfig V ω) := by
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents (X := E) U
  rw [measurable_cylinderEvents_iff]
  intro t htU
  by_cases htV : t ∈ V
  · simp_rw [patchConfig_of_mem _ _ htV]; exact measurable_const
  · simp_rw [patchConfig_of_notMem _ _ htV]; exact measurable_cylinderEvent_apply htU

private noncomputable def hardSubKernel (E : T → Type*) [∀ t, MeasurableSpace (E t)]
    (U : Set T) (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] {V : Set T} (hV : V ⊆ U) :
    Kernel[cylinderEvents V, cylinderEvents U] (∀ t, E t) (∀ t, E t) :=
  have _ : IsMarkovKernel
      (@Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents V) (cylinderEvents U) Q) := ⟨fun _ ↦ hQ⟩
  (@Kernel.deterministic ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
    ((cylinderEvents V).prod (cylinderEvents U)) (cylinderEvents U)
    (fun p ↦ patchConfig V p.1 p.2) (measurable_patchConfig_prod_self hV)) ∘ₖ
    (@Kernel.id (∀ t, E t) (cylinderEvents V) ×ₖ
      @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents V) (cylinderEvents U) Q)

private theorem hardSubKernel_apply {E : T → Type*} [∀ t, MeasurableSpace (E t)]
    {U : Set T} {Q : @Measure (∀ t, E t) (cylinderEvents U)}
    [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] {V : Set T} (hV : V ⊆ U) (ω : ∀ t, E t)
    {B : Set (∀ t, E t)} (hB : MeasurableSet[cylinderEvents U] B) :
    hardSubKernel E U Q hV ω B = Q (patchConfig V ω ⁻¹' B) := by
  have _ : IsMarkovKernel
      (@Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents V) (cylinderEvents U) Q) := ⟨fun _ ↦ hQ⟩
  let κdet := @Kernel.deterministic ((∀ t, E t) × (∀ t, E t)) (∀ t, E t)
    ((cylinderEvents V).prod (cylinderEvents U)) (cylinderEvents U)
    (fun p ↦ patchConfig V p.1 p.2) (measurable_patchConfig_prod_self hV)
  let κQ := @Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents V) (cylinderEvents U) Q
  change (κdet ∘ₖ (@Kernel.id (∀ t, E t) (cylinderEvents V) ×ₖ κQ)) ω B = _
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.lintegral_id_prod (Kernel.measurable_coe κdet hB) κQ ω]
  simp only [κdet, κQ, Kernel.const_apply, Kernel.deterministic_apply,
    @Measure.dirac_apply' _ (cylinderEvents U) _ _ hB]
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  exact lintegral_indicator_one ((measurable_patchConfig_left_self ω) hB)

/-- The canonical **hard internal causal mechanism** on $(\Omega, \mathscr{H}_U, \mathbb{Q})$ whose
internal causal kernels $L_V$ ($V \subseteq U$) fix coordinates in $V$ deterministically at
$\omega_V$ and sample coordinates in $U \setminus V$ independently from $\mathbb{Q}$. -/
noncomputable def hardSubMechanism (E : T → Type*) [∀ t, MeasurableSpace (E t)] (U : Set T)
    (Q : @Measure (∀ t,
      E t) (cylinderEvents U)) [hQ : @IsProbabilityMeasure _ (cylinderEvents U) Q] :
    SubCausalMechanism E U Q where
  L _ hV := hardSubKernel E U Q hV
  isMarkovKernel_L V _ := by
    have _ : IsMarkovKernel
        (@Kernel.const (∀ t, E t) (∀ t, E t) (cylinderEvents V) (cylinderEvents U) Q) :=
      ⟨fun _ ↦ hQ⟩
    dsimp only [hardSubKernel]; infer_instance
  apply_empty ω B hB := by
    rw [hardSubKernel_apply (empty_subset U) ω hB]
    have hpre : patchConfig ∅ ω ⁻¹' B = B := by ext ω'; simp [patchConfig_empty]
    rw [hpre]
  apply_inter V hV ω A B hA hB := by
    have hAU : MeasurableSet[cylinderEvents U] A := cylinderEvents_mono hV A hA
    rw [hardSubKernel_apply hV ω (hAU.inter hB), hardSubKernel_apply hV ω hB]
    by_cases hω : ω ∈ A
    · have hpre : patchConfig V ω ⁻¹' A = univ := by
        ext ω'; simp [patchConfig_mem_cylinderEvents_iff hA ω ω', hω]
      simp [preimage_inter, hpre, hω]
    · have hpre : patchConfig V ω ⁻¹' A = ∅ := by
        ext ω'; simp [patchConfig_mem_cylinderEvents_iff hA ω ω', hω]
      let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
      simp [preimage_inter, hpre, hω]

variable {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Pointwise evaluation of `(hardSubMechanism E U Q).L V hV ω` via `patchConfig V ω`. -/
theorem hardSubMechanism_apply {U V : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (hV : V ⊆ U) (ω : ∀ t, E t) {B : Set (∀ t, E t)} (hB : MeasurableSet[cylinderEvents U] B) :
    (hardSubMechanism E U Q).L V hV ω B = Q (patchConfig V ω ⁻¹' B) :=
  hardSubKernel_apply hV ω hB

/-- Pushforward representation of `(hardSubMechanism E U Q).L V hV ω` on $(\Omega, \mathscr{H}_U)$.
-/
theorem hardSubMechanism_L_eq_map {U V : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (hV : V ⊆ U) (ω : ∀ t, E t) :
    (hardSubMechanism E U Q).L V hV ω =
      @Measure.map _ _ (cylinderEvents U) (cylinderEvents U) (patchConfig V ω) Q := by
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  ext B hB
  rw [hardSubMechanism_apply hV ω hB,
    @Measure.map_apply _ _ (cylinderEvents U) (cylinderEvents U) Q (patchConfig V ω)
      (measurable_patchConfig_left_self ω) B hB]

/-- Every internal causal kernel of `hardSubMechanism E U Q` is trivial. -/
theorem hardSubMechanism_isTrivialCausalKernel {U V : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (_hV : V ⊆ U) :
    (hardSubMechanism E U Q).IsTrivialCausalKernel V := by
  intro B hB W hW ω
  have hBU : MeasurableSet[cylinderEvents U] B := cylinderEvents_mono sdiff_subset B hB
  rw [hardSubMechanism_apply hW ω hBU, hardSubMechanism_apply (sdiff_subset.trans hW) ω hBU]
  have hpre : patchConfig W ω ⁻¹' B = patchConfig (W \ V) ω ⁻¹' B := by
    ext ω'
    refine mem_of_measurableSet_cylinderEvents hB fun t ht ↦ ?_
    by_cases htW : t ∈ W
    · rw [patchConfig_of_mem ω ω' htW, patchConfig_of_mem ω ω' (⟨htW, ht.2⟩ : t ∈ W \ V)]
    · have htWV : t ∉ W \ V := fun h ↦ htW h.1
      rw [patchConfig_of_notMem ω ω' htW, patchConfig_of_notMem ω ω' htWV]
  rw [hpre]

/-- Rectangle factorization for `hardSubMechanism`: for $A \in \mathscr{H}_V$ and
$B \in \mathscr{H}_{U \setminus V}$, $L_V(\omega, A \cap B) = 1_A(\omega)\mathbb{Q}(B)$. -/
theorem hardSubMechanism_apply_inter {U V : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (hV : V ⊆ U) (ω : ∀ t, E t) {A B : Set (∀ t, E t)}
    (hA : MeasurableSet[cylinderEvents V] A) (hB : MeasurableSet[cylinderEvents (U \ V)] B) :
    (hardSubMechanism E U Q).L V hV ω (A ∩ B) = A.indicator 1 ω * Q B :=
  (hardSubMechanism_isTrivialCausalKernel hV).apply_inter hV ω hA hB

/-- Uniqueness of `hardSubMechanism E U Q` among mechanisms with all trivial internal kernels. -/
theorem SubCausalMechanism.eq_hardSubMechanism_of_isTrivialCausalKernel {U : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {L : SubCausalMechanism E U Q}
    (htriv : ∀ ⦃V : Set T⦄, V ⊆ U → L.IsTrivialCausalKernel V) :
    L = hardSubMechanism E U Q := by
  refine SubCausalMechanism.ext (funext fun V ↦ funext fun hV ↦ Kernel.ext fun ω ↦ ?_)
  have hsup : cylinderEvents (X := E) U = cylinderEvents V ⊔ cylinderEvents (U \ V) := by
    rw [← cylinderEvents_union, union_sdiff_cancel hV]
  have hgen := hsup.trans
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet
      (cylinderEvents (X := E) V) (cylinderEvents (X := E) (U \ V)))
  have hpi := MeasurableSpace.isPiSystem_inter_measurableSet
    (cylinderEvents (X := E) V) (cylinderEvents (X := E) (U \ V))
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents (X := E) U
  refine ext_of_generate_finite _ hgen hpi ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨A, B, hA, hB, rfl⟩
  rw [(htriv hV).apply_inter hV ω hA hB, hardSubMechanism_apply_inter hV ω hA hB]

/-- Characterization of `hardSubMechanism E U Q` by triviality of all internal causal kernels. -/
theorem SubCausalMechanism.eq_hardSubMechanism_iff {U : Set T}
    {Q : @Measure (∀ t, E t) (cylinderEvents U)} [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    {L : SubCausalMechanism E U Q} :
    L = hardSubMechanism E U Q ↔ ∀ ⦃V : Set T⦄, V ⊆ U → L.IsTrivialCausalKernel V :=
  ⟨fun h _ hV ↦ h ▸ hardSubMechanism_isTrivialCausalKernel hV,
    SubCausalMechanism.eq_hardSubMechanism_of_isTrivialCausalKernel⟩

/-- The **hard intervention causal kernel** $K_S^{\mathrm{do}(U, \mathbb{Q}, \mathrm{hard})}$
(Definition C.2). -/
noncomputable def doHardKernel (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    ∀ S : Set T, Kernel[cylinderEvents S, MeasurableSpace.pi] (∀ t, E t) (∀ t, E t) :=
  doSoftKernel C U (hardSubMechanism E U Q)

theorem doHardKernel_def (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    doHardKernel C U Q = doSoftKernel C U (hardSubMechanism E U Q) := by rfl

/-- The causal space produced by a **hard intervention** on $\mathscr{H}_U$ via $\mathbb{Q}$
(Definition C.2). -/
noncomputable def hardIntervene (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    CausalSpace E :=
  softIntervene C U Q (hardSubMechanism E U Q)

theorem hardIntervene_def (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    hardIntervene C U Q = softIntervene C U Q (hardSubMechanism E U Q) := by rfl

@[simp]
theorem hardIntervene_obs (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (hardIntervene C U Q).obs = C.interveneObs U Q := by rw [hardIntervene_def, softIntervene_obs]

@[simp]
theorem hardIntervene_kernel (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (hardIntervene C U Q).kernel = doHardKernel C U Q := by
  rw [hardIntervene_def, softIntervene_kernel, doHardKernel_def]

/-- Theorem C.3: after a hard intervention on $\mathscr{H}_U$ via $\mathbb{Q}$, the intervention
causal kernels are given by $K_S^{\mathrm{do}(U, \mathbb{Q}, \mathrm{hard})}(\omega, A) =
\int \mathbb{Q}(d\omega') K_{S \cup U}(\mathrm{patchConfig}\,S\,\omega\,\omega', A)$. -/
theorem doHardKernel_apply (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (S : Set T) (ω : ∀ t, E t) {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    (doHardKernel C U Q S) ω A =
      @lintegral _ (cylinderEvents U) Q (fun ω' ↦ C.kernel (S ∪ U) (patchConfig S ω ω') A) := by
  rw [doHardKernel_def, doSoftKernel_apply C U (hardSubMechanism E U Q) S ω hA,
    hardSubMechanism_L_eq_map inter_subset_right ω]
  have hmeas_fn : Measurable[cylinderEvents U]
      (fun ω'' ↦ C.kernel (S ∪ U) (patchConfig U ω'' ω) A) :=
    ((C.kernel (S ∪ U)).measurable_coe hA).comp
      (measurable_patchConfig_left_fixed Subset.rfl S ω)
  let _ : MeasurableSpace (∀ t, E t) := cylinderEvents U
  rw [@lintegral_map _ _ (cylinderEvents U) (cylinderEvents U) Q
    (fun ω'' ↦ C.kernel (S ∪ U) (patchConfig U ω'' ω) A) (patchConfig (S ∩ U) ω)
    hmeas_fn (measurable_patchConfig_left_self ω)]
  refine lintegral_congr fun ω' ↦ ?_
  have hpatch : ∀ t ∈ S ∪ U,
      patchConfig U (patchConfig (S ∩ U) ω ω') ω t = patchConfig S ω ω' t := by
    intro t ht
    by_cases htS : t ∈ S
    · rw [patchConfig_of_mem ω ω' htS]
      by_cases htU : t ∈ U
      · rw [patchConfig_of_mem _ ω htU, patchConfig_of_mem ω ω' (⟨htS, htU⟩ : t ∈ S ∩ U)]
      · rw [patchConfig_of_notMem _ ω htU]
    · have htU : t ∈ U := ht.resolve_left htS
      have htSU : t ∉ S ∩ U := fun h ↦ htS h.1
      rw [patchConfig_of_mem _ ω htU, patchConfig_of_notMem ω ω' htSU,
        patchConfig_of_notMem ω ω' htS]
  rw [C.kernel_congr hpatch]

/-- Equivalent `patchConfig (U \ S)` representation for Theorem C.3:
$K_S^{\mathrm{do}(U, \mathbb{Q}, \mathrm{hard})}(\omega, A) =
\int \mathbb{Q}(d\omega') K_{S \cup U}(\mathrm{patchConfig}\,(U \setminus S)\,\omega'\,\omega, A)$.
-/
theorem doHardKernel_apply_sdiff (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (S : Set T) (ω : ∀ t, E t) {A : Set (∀ t, E t)} (hA : MeasurableSet A) :
    (doHardKernel C U Q S) ω A =
      @lintegral _ (cylinderEvents U) Q
        (fun ω' ↦ C.kernel (S ∪ U) (patchConfig (U \ S) ω' ω) A) := by
  rw [doHardKernel_apply C U Q S ω hA]
  refine @lintegral_congr _ (cylinderEvents U) Q _ _ fun ω' ↦ ?_
  have hpatch : ∀ t ∈ S ∪ U, patchConfig S ω ω' t = patchConfig (U \ S) ω' ω t := by
    intro t ht
    by_cases htS : t ∈ S
    · rw [patchConfig_of_mem ω ω' htS,
        patchConfig_of_notMem ω' ω (fun h : t ∈ U \ S ↦ h.2 htS)]
    · rw [patchConfig_of_notMem ω ω' htS,
        patchConfig_of_mem ω' ω (⟨ht.resolve_left htS, htS⟩ : t ∈ U \ S)]
  rw [C.kernel_congr hpatch]

/-- Kernel equality identifying `doHardKernel C U Q` with the canonical upstream intervention
kernel `C.interveneKernel U Q`. -/
theorem doHardKernel_eq_interveneKernel (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (S : Set T) :
    doHardKernel C U Q S = C.interveneKernel U Q S := by
  ext ω A hA
  rw [doHardKernel_apply C U Q S ω hA, C.interveneKernel_apply U Q S ω hA]

/-- Canonical bridge: Park et al.'s Definition C.2 hard intervention `hardIntervene C U Q`
coincides identically with `ProbabilityTheory.CausalSpace.intervene C U Q`. -/
theorem hardIntervene_eq_intervene (C : CausalSpace E) (U : Set T)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    hardIntervene C U Q = C.intervene U Q := by
  ext1
  · rw [hardIntervene_obs, C.intervene_obs]
  · funext S
    rw [hardIntervene_kernel, C.intervene_kernel, doHardKernel_eq_interveneKernel]

end HardInterventions

/-! ### 3. Causal Effects After Soft and Hard Interventions (Lemmas C.4–C.6 & Theorem C.7) -/

section PostInterventionEffects

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Lemma C.4(i): after intervening on $\mathscr{H}_U$ via any $(\mathbb{Q}, \mathbb{L})$, any
$\mathscr{H}_V$ with $V \cap U = \emptyset$ has no causal effect on any event $A \in \mathscr{H}_U$.
-/
theorem softIntervene_hasNoCausalEffect_of_mem_cylinderEvents (C : CausalSpace E)
    {U V : Set T} (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] (L : SubCausalMechanism E U Q)
    {A : Set (∀ t, E t)} (hA : MeasurableSet[cylinderEvents U] A) (hVU : Disjoint V U) :
    (softIntervene C U Q L).HasNoCausalEffect V A := by
  rw [CausalSpace.hasNoCausalEffect_iff]
  intro S ω
  have hset : (S \ V) ∩ U = S ∩ U := by
    ext t; simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hVU.notMem_of_mem_right h.2⟩, h.2⟩⟩
  rw [softIntervene_kernel,
    doSoftKernel_apply_of_measurableSet_cylinderEvents C U L S ω hA,
    doSoftKernel_apply_of_measurableSet_cylinderEvents C U L (S \ V) ω hA,
    subMechanism_L_eq_of_eq L inter_subset_right inter_subset_right hset ω]

/-- Sub-$\sigma$-algebra form of Lemma C.4(i). -/
theorem softIntervene_hasNoCausalEffectSigma_cylinderEvents (C : CausalSpace E) {U V : Set T}
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q]
    (L : SubCausalMechanism E U Q) (hVU : Disjoint V U) :
    (softIntervene C U Q L).HasNoCausalEffectSigma V (cylinderEvents U) :=
  fun _ hA ↦ softIntervene_hasNoCausalEffect_of_mem_cylinderEvents C Q L hA hVU

/-- Lemma C.6: if $\mathscr{H}_U$ has no causal effect on a measurable event $A$ given
$\mathscr{H}_V$, then after any soft intervention on $\mathscr{H}_V$ via $(\mathbb{Q}, \mathbb{L})$,
$\mathscr{H}_{U \setminus V}$ has no causal effect on $A$. -/
theorem hasNoCausalEffectGivenEvent_softIntervene {C : CausalSpace E} {U V : Set T}
    {A : Set (∀ t, E t)} (hA : MeasurableSet A) (h : HasNoCausalEffectGivenEvent C U A V)
    (Q : @Measure (∀ t, E t) (cylinderEvents V)) [@IsProbabilityMeasure _ (cylinderEvents V) Q]
    (L : SubCausalMechanism E V Q) :
    (softIntervene C V Q L).HasNoCausalEffect (U \ V) A := by
  rw [hasNoCausalEffectGivenEvent_iff] at h
  rw [CausalSpace.hasNoCausalEffect_iff]
  intro S ω
  have hinter : (S \ (U \ V)) ∩ V = S ∩ V := by ext t; simp; grind
  have hunion : (S ∪ V) \ (U \ V) = (S \ (U \ V)) ∪ V := by ext t; simp; grind
  rw [softIntervene_kernel,
    doSoftKernel_apply C V L S ω hA, doSoftKernel_apply C V L (S \ (U \ V)) ω hA,
    subMechanism_L_eq_of_eq L inter_subset_right inter_subset_right hinter ω]
  refine @lintegral_congr _ (cylinderEvents V) (L.L (S ∩ V) inter_subset_right ω) _ _ fun ω' ↦ ?_
  rw [h S (patchConfig V ω' ω), C.kernel_eq_of_eq hunion (patchConfig V ω' ω)]

/-- Sub-$\sigma$-algebra form of Lemma C.6. -/
theorem hasNoCausalEffectGiven_softIntervene {C : CausalSpace E} {U V : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (hmF : mF ≤ MeasurableSpace.pi)
    (h : HasNoCausalEffectGiven C U mF V)
    (Q : @Measure (∀ t, E t) (cylinderEvents V)) [@IsProbabilityMeasure _ (cylinderEvents V) Q]
    (L : SubCausalMechanism E V Q) :
    (softIntervene C V Q L).HasNoCausalEffectSigma (U \ V) mF := by
  rw [hasNoCausalEffectGiven_iff] at h
  exact fun A hAm ↦ hasNoCausalEffectGivenEvent_softIntervene (hmF A hAm) (h hAm) Q L

/-- Lemma C.4(ii): if $\mathscr{H}_V$ has no causal effect on a measurable event $A$ in $C$ and
$V \cap U = \emptyset$, then $\mathscr{H}_V$ still has no causal effect on $A$ after any soft
intervention on $\mathscr{H}_U$. -/
theorem hasNoCausalEffect_softIntervene_of_disjoint {C : CausalSpace E} {U V : Set T}
    {A : Set (∀ t, E t)} (hA : MeasurableSet A) (hVU : Disjoint V U)
    (h : C.HasNoCausalEffect V A) (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] (L : SubCausalMechanism E U Q) :
    (softIntervene C U Q L).HasNoCausalEffect V A := by
  have hgiven : HasNoCausalEffectGivenEvent C V A U := by
    rw [hasNoCausalEffectGivenEvent_iff]
    intro S ω
    rw [hVU.sdiff_eq_left]
    exact h (S ∪ U) ω
  simpa [hVU.sdiff_eq_left] using hasNoCausalEffectGivenEvent_softIntervene hA hgiven Q L

/-- Sub-$\sigma$-algebra form of Lemma C.4(ii). -/
theorem hasNoCausalEffectSigma_softIntervene_of_disjoint {C : CausalSpace E} {U V : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (hmF : mF ≤ MeasurableSpace.pi) (hVU : Disjoint V U)
    (h : C.HasNoCausalEffectSigma V mF) (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] (L : SubCausalMechanism E U Q) :
    (softIntervene C U Q L).HasNoCausalEffectSigma V mF :=
  fun A hAm ↦ hasNoCausalEffect_softIntervene_of_disjoint (hmF A hAm) hVU (h hAm) Q L

/-- Lemma C.4(iii): if $\mathscr{H}_V$ has no causal effect on a measurable event $A$ in $C$, then
$\mathscr{H}_V$ still has no causal effect on $A$ after any hard intervention on $\mathscr{H}_U$
(for arbitrary $U, V \subseteq T$). -/
theorem hasNoCausalEffect_hardIntervene {C : CausalSpace E} {U V : Set T}
    {A : Set (∀ t, E t)} (hA : MeasurableSet A) (h : C.HasNoCausalEffect V A)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (hardIntervene C U Q).HasNoCausalEffect V A := by
  rw [CausalSpace.hasNoCausalEffect_iff] at h ⊢
  intro S ω
  rw [hardIntervene_kernel,
    doHardKernel_apply C U Q S ω hA, doHardKernel_apply C U Q (S \ V) ω hA]
  refine @lintegral_congr _ (cylinderEvents U) Q _ _ fun ω' ↦ ?_
  rw [h (S ∪ U) (patchConfig S ω ω'), h ((S \ V) ∪ U) (patchConfig (S \ V) ω ω')]
  have hpatch : ∀ t ∈ (S ∪ U) \ V, patchConfig S ω ω' t = patchConfig (S \ V) ω ω' t := by
    intro t ht
    by_cases htS : t ∈ S
    · rw [patchConfig_of_mem ω ω' htS, patchConfig_of_mem ω ω' (⟨htS, ht.2⟩ : t ∈ S \ V)]
    · rw [patchConfig_of_notMem ω ω' htS,
        patchConfig_of_notMem ω ω' (fun hs : t ∈ S \ V ↦ htS hs.1)]
  have hset : (S ∪ U) \ V = ((S \ V) ∪ U) \ V := by ext t; simp; grind
  rw [C.kernel_congr hpatch, C.kernel_eq_of_eq hset (patchConfig (S \ V) ω ω')]

/-- Sub-$\sigma$-algebra form of Lemma C.4(iii) for `hardIntervene`. -/
theorem hasNoCausalEffectSigma_hardIntervene {C : CausalSpace E} {U V : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (hmF : mF ≤ MeasurableSpace.pi)
    (h : C.HasNoCausalEffectSigma V mF) (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (hardIntervene C U Q).HasNoCausalEffectSigma V mF :=
  fun A hAm ↦ hasNoCausalEffect_hardIntervene (hmF A hAm) (h hAm) Q

/-- Lemma C.4(iii) stated directly on `ProbabilityTheory.CausalSpace.intervene`. -/
theorem hasNoCausalEffect_intervene {C : CausalSpace E} {U V : Set T}
    {A : Set (∀ t, E t)} (hA : MeasurableSet A) (h : C.HasNoCausalEffect V A)
    (Q : @Measure (∀ t, E t) (cylinderEvents U)) [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).HasNoCausalEffect V A := by
  rw [← hardIntervene_eq_intervene]; exact hasNoCausalEffect_hardIntervene hA h Q

/-- Sub-$\sigma$-algebra form of Lemma C.4(iii) stated on `ProbabilityTheory.CausalSpace.intervene`.
-/
theorem hasNoCausalEffectSigma_intervene {C : CausalSpace E} {U V : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (hmF : mF ≤ MeasurableSpace.pi)
    (h : C.HasNoCausalEffectSigma V mF) (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (C.intervene U Q).HasNoCausalEffectSigma V mF := by
  rw [← hardIntervene_eq_intervene]; exact hasNoCausalEffectSigma_hardIntervene hmF h Q

/-- Lemma C.5: if $\mathscr{H}_U$ has a dormant causal effect on a measurable event $A$ in $C$,
then there exist a hard intervention on some $\mathscr{H}_W$ via a probability measure $\mathbb{Q}$
and a subset $V \subseteq U$ such that $\mathscr{H}_V$ has an active causal effect on $A$ in
`hardIntervene C W Q`. -/
theorem exists_hardIntervene_hasActiveCausalEffect_of_dormant
    {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    (h : C.HasDormantCausalEffect U A) :
    ∃ (W : Set T) (Q : @Measure (∀ t, E t) (cylinderEvents W))
      (_ : @IsProbabilityMeasure _ (cylinderEvents W) Q) (V : Set T),
      V ⊆ U ∧ (hardIntervene C W Q).HasActiveCausalEffect V A := by
  rw [CausalSpace.hasDormantCausalEffect_iff, CausalSpace.hasNoCausalEffect_iff] at h
  obtain ⟨hnot_no, _⟩ := h
  push Not at hnot_no
  obtain ⟨S, ω₀, hne⟩ := hnot_no
  let W : Set T := S \ U
  let Q : @Measure (∀ t, E t) (cylinderEvents W) := @Measure.dirac _ (cylinderEvents W) ω₀
  have hQ : @IsProbabilityMeasure _ (cylinderEvents W) Q :=
    @Measure.dirac.isProbabilityMeasure _ (cylinderEvents W) ω₀
  refine ⟨W, Q, hQ, S ∩ U, inter_subset_right, ?_⟩
  rw [CausalSpace.hasActiveCausalEffect_iff]
  refine ⟨ω₀, ?_⟩
  rw [hardIntervene_kernel, hardIntervene_obs,
    doHardKernel_apply_sdiff C W Q (S ∩ U) ω₀ hA, C.interveneObs_apply W Q hA]
  have hmeas₁ : Measurable[cylinderEvents W]
      (fun ω' ↦ C.kernel ((S ∩ U) ∪ W) (patchConfig (W \ (S ∩ U)) ω' ω₀) A) :=
    ((C.kernel ((S ∩ U) ∪ W)).measurable_coe hA).comp
      (measurable_patchConfig_left_fixed sdiff_subset (S ∩ U) ω₀)
  have hmeas₂ : Measurable[cylinderEvents W] (fun ω' ↦ C.kernel W ω' A) :=
    (C.kernel W).measurable_coe hA
  rw [@lintegral_dirac' _ (cylinderEvents W) ω₀ _ hmeas₁,
    @lintegral_dirac' _ (cylinderEvents W) ω₀ _ hmeas₂, patchConfig_self,
    C.kernel_eq_of_eq (inter_union_sdiff S U) ω₀]
  exact hne

/-- Lemma C.5 stated directly on `ProbabilityTheory.CausalSpace.intervene`. -/
theorem exists_intervene_hasActiveCausalEffect_of_dormant
    {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)} (hA : MeasurableSet A)
    (h : C.HasDormantCausalEffect U A) :
    ∃ (W : Set T) (Q : @Measure (∀ t, E t) (cylinderEvents W))
      (_ : @IsProbabilityMeasure _ (cylinderEvents W) Q) (V : Set T),
      V ⊆ U ∧ (C.intervene W Q).HasActiveCausalEffect V A := by
  obtain ⟨W, Q, hQ, V, hVU, hact⟩ := exists_hardIntervene_hasActiveCausalEffect_of_dormant hA h
  exact ⟨W, Q, hQ, V, hVU, by rwa [← hardIntervene_eq_intervene]⟩

/-- Concrete three-coordinate XOR causal space ($X_0 = \mathrm{false}$,
$X_1 \sim \mathrm{Bern}(1/2)$, $X_2 = X_0 \oplus X_1$) witnessing Lemma C.5. -/
theorem exists_hasDormantCausalEffect :
    ∃ (C : CausalSpace (fun _ : Fin 3 ↦ Bool)) (A : Set (Fin 3 → Bool)),
      MeasurableSet A ∧ C.HasDormantCausalEffect {0} A := by
  classical
  let P₀ : Measure Bool :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  let obsMap : Bool → Fin 3 → Bool := fun b ↦ ![false, b, b]
  let sol : Set (Fin 3) → (Fin 3 → Bool) → Bool → Fin 3 → Bool := fun S ω b ↦
    let x₀ := if (0 : Fin 3) ∈ S then ω 0 else false
    let x₁ := if (1 : Fin 3) ∈ S then ω 1 else b
    ![x₀, x₁, if (2 : Fin 3) ∈ S then ω 2 else bne x₀ x₁]
  have hmeas : ExogenousJointMeas sol := by
    intro S
    let _ : MeasurableSpace ((Fin 3 → Bool) × Bool) :=
      (cylinderEvents (X := fun _ : Fin 3 ↦ Bool) S).prod inferInstance
    have hx₀ : Measurable (fun p : (Fin 3 → Bool) × Bool ↦
        if (0 : Fin 3) ∈ S then p.1 0 else false) := by
      split_ifs with h0
      · exact (measurable_cylinderEvent_apply h0).comp measurable_fst
      · exact measurable_const
    have hx₁ : Measurable (fun p : (Fin 3 → Bool) × Bool ↦
        if (1 : Fin 3) ∈ S then p.1 1 else p.2) := by
      split_ifs with h1
      · exact (measurable_cylinderEvent_apply h1).comp measurable_fst
      · exact measurable_snd
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hx₀
    · exact hx₁
    · change Measurable (fun p : (Fin 3 → Bool) × Bool ↦
        if (2 : Fin 3) ∈ S then p.1 2 else
          bne (if (0 : Fin 3) ∈ S then p.1 0 else false) (if (1 : Fin 3) ∈ S then p.1 1 else p.2))
      by_cases h2 : (2 : Fin 3) ∈ S
      · simp only [h2, ite_true]
        exact (measurable_cylinderEvent_apply h2).comp measurable_fst
      · simp only [h2, ite_false]
        exact (Measurable.of_discrete (f := fun q : Bool × Bool ↦ bne q.1 q.2)).comp
          (hx₀.prodMk hx₁)
  have h_empty : ∀ (ω : Fin 3 → Bool) (b : Bool), sol ∅ ω b = obsMap b := fun ω b ↦ by
    ext i; fin_cases i <;> simp [sol, obsMap]
  have h_inter : ∀ (S : Set (Fin 3)) (ω : Fin 3 → Bool) (b : Bool) {t : Fin 3},
      t ∈ S → sol S ω b t = ω t := by
    intro S ω b t ht
    fin_cases t
    · have h0 : (0 : Fin 3) ∈ S := ht; simp [sol, h0]
    · have h1 : (1 : Fin 3) ∈ S := ht; simp [sol, h1]
    · have h2 : (2 : Fin 3) ∈ S := ht; simp [sol, h2]
  let C := buildExogenousCausalSpace P₀ obsMap sol hmeas h_empty h_inter
  let A : Set (Fin 3 → Bool) := (fun ω : Fin 3 → Bool ↦ ω 2) ⁻¹' {true}
  have hA : MeasurableSet A := measurable_pi_apply (2 : Fin 3) (measurableSet_singleton true)
  have hmapA : ∀ (f : Bool → Fin 3 → Bool) (T₀ : Set Bool),
      (∀ b, (f b 2 = true) ↔ b ∈ T₀) → P₀.map f A = P₀ T₀ := fun f T₀ hf ↦ by
    rw [Measure.map_apply Measurable.of_discrete hA]
    congr 1; ext b; exact hf b
  have hPA : C.obs A = (2 : ℝ≥0∞)⁻¹ := by
    rw [buildExogenousCausalSpace_obs, hmapA obsMap {true} (fun b ↦ by cases b <;> simp [obsMap])]
    simp [P₀]
  refine ⟨C, A, hA, ?_⟩
  rw [CausalSpace.hasDormantCausalEffect_iff]
  refine ⟨?_, ?_⟩
  · rw [CausalSpace.hasNoCausalEffect_iff]
    push Not
    refine ⟨{0, 1}, ![true, false, false], ?_⟩
    rw [buildExogenousCausalSpace_kernel_apply, buildExogenousCausalSpace_kernel_apply,
      hmapA _ univ (fun b ↦ by cases b <;> simp [sol]),
      hmapA _ ∅ (fun b ↦ by cases b <;> simp [sol]), measure_univ, measure_empty]
    exact one_ne_zero
  · rw [CausalSpace.hasActiveCausalEffect_iff]
    push Not
    intro ω
    rw [hPA, buildExogenousCausalSpace_kernel_apply]
    cases hω : ω 0
    · rw [hmapA _ {true} (fun b ↦ by cases b <;> simp [sol, hω])]; simp [P₀]
    · rw [hmapA _ {false} (fun b ↦ by cases b <;> simp [sol, hω])]; simp [P₀]

/-- Theorem C.7: if a causal space indexed by $T = W \times \tilde{T}$ with ordered time set $W$
respects time, then after any hard intervention on any $\mathscr{H}_U$ via any probability measure
$\mathbb{Q}$, `hardIntervene C U Q` also respects time. -/
theorem respectsTime_hardIntervene {W T' : Type*} [LinearOrder W] {E : W × T' → Type*}
    [∀ t, MeasurableSpace (E t)] {C : CausalSpace E} (htime : RespectsTime C)
    (U : Set (W × T')) (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    RespectsTime (hardIntervene C U Q) := by
  rw [respectsTime_iff] at htime ⊢
  intro w₁ w₂ hw
  exact hasNoCausalEffectSigma_hardIntervene cylinderEvents_le_pi (htime hw) Q

/-- Theorem C.7 stated directly on `ProbabilityTheory.CausalSpace.intervene`. -/
theorem respectsTime_intervene {W T' : Type*} [LinearOrder W] {E : W × T' → Type*}
    [∀ t, MeasurableSpace (E t)] {C : CausalSpace E} (htime : RespectsTime C)
    (U : Set (W × T')) (Q : @Measure (∀ t, E t) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    RespectsTime (C.intervene U Q) := by
  rw [← hardIntervene_eq_intervene]
  exact respectsTime_hardIntervene htime U Q

end PostInterventionEffects

end Papers.arxiv_2305_17139
