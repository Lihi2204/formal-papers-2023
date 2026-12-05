module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07013.BivariatePID
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Mutual Information Chain Rule, BROJA Redundancy Consistency, and Conditional MI Bridge

This module formalizes the countable-conditioning mutual information chain rule
$I_Q(M; Y, Z) = I_Q(M; Y) + I_Q(M; Z \mid Y)$, BROJA redundancy consistency
$I(M; Y) + UI(M; Z \setminus Y) = I(M; Z) + UI(M; Y \setminus Z)$, canonical BROJA PID atom
recovery (`brojaPID`), and the bridge equating `condMutualInfoMZ` / `condMutualInfoMY` to the
shared disintegration carrier `InformationTheory.condMutualInfoRV` from Section II-B of Chaitanya
Goswami, Amanda Merkley, and Pulkit Grover, *Computing Unique Information for Poisson and
Multinomial Systems* (`arXiv:2305.07013v1`).

## Main declarations

* `Papers.arxiv_2305_07013.mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ`,
  `Papers.arxiv_2305_07013.mutualInfo_eq_mutualInfo_marginalMZ_add_condMutualInfoMY`:
  the mutual information chain rules $I_Q(M; Y, Z) = I_Q(M; Y) + I_Q(M; Z \mid Y)$ and
  $I_Q(M; Y, Z) = I_Q(M; Z) + I_Q(M; Y \mid Z)$.
* `Papers.arxiv_2305_07013.condMutualInfoMZ_eq_condMutualInfoRV`,
  `Papers.arxiv_2305_07013.condMutualInfoMY_eq_condMutualInfoRV`,
  `Papers.arxiv_2305_07013.eUniqueInfoMZY_eq_iInf_condMutualInfoRV`,
  `Papers.arxiv_2305_07013.eUniqueInfoMYZ_eq_iInf_condMutualInfoRV`:
  bridges equating countable-slice conditional mutual information and extended BROJA unique
  information with `InformationTheory.condMutualInfoRV`.
* `Papers.arxiv_2305_07013.mutualInfo_marginalMY_add_eUniqueInfoMZY_eq`,
  `Papers.arxiv_2305_07013.pos_eUniqueInfoMZY_of_mutualInfo_lt`,
  `Papers.arxiv_2305_07013.pos_uniqueInfoMZY_of_mutualInfo_lt`:
  BROJA redundancy consistency and strict positivity of $UI(M; Z \setminus Y)$ whenever
  $I(M; Y) < I(M; Z)$.
* `Papers.arxiv_2305_07013.mutualInfoMYReal_sub_uniqueInfoMYZ_eq`,
  `Papers.arxiv_2305_07013.brojaPID`,
  `Papers.arxiv_2305_07013.uniqueInfoMYZ_of_uniqueInfoMZY_eq_zero`,
  `Papers.arxiv_2305_07013.synergisticInfo_of_uniqueInfoMZY_eq_zero`:
  real-valued BROJA redundancy consistency, canonical `BivariatePID` construction, and closed-form
  atom recovery when $UI(M; Z \setminus Y) = 0$.

## Source correspondence

* `\label{sec:PID_background}`, `\label{eq:ui_def}` in
  `Computing_UI_poisson_multinomial.tex` (Section II-B,
  lines 372–401):
  `Papers.arxiv_2305_07013.mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ`,
  `Papers.arxiv_2305_07013.condMutualInfoMZ_eq_condMutualInfoRV`,
  `Papers.arxiv_2305_07013.condMutualInfoMY_eq_condMutualInfoRV`,
  `Papers.arxiv_2305_07013.eUniqueInfoMZY_eq_iInf_condMutualInfoRV`,
  `Papers.arxiv_2305_07013.eUniqueInfoMYZ_eq_iInf_condMutualInfoRV`,
  `Papers.arxiv_2305_07013.mutualInfo_marginalMY_add_eUniqueInfoMZY_eq`,
  `Papers.arxiv_2305_07013.brojaPID`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_07013

/-! ### Mutual information chain rule, `condMutualInfoRV` bridge, and BROJA redundancy -/

section ChainRule

private lemma isProbabilityMeasure_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma klDiv_map_involutive {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {e : α → β} {e' : β → α} (he : Measurable e) (he' : Measurable e')
    (hleft : e' ∘ e = id) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν he) ?_
  have hμ : (μ.map e).map e' = μ := by rw [Measure.map_map he' he, hleft, Measure.map_id]
  have hν : (ν.map e).map e' = ν := by rw [Measure.map_map he' he, hleft, Measure.map_id]
  simpa [hμ, hν] using InformationTheory.klDiv_map_le (μ.map e) (ν.map e) he'

private def reordY {M Y Z : Type*} (w : M × Y × Z) : Y × (M × Z) :=
  (w.2.1, (w.1, w.2.2))

private def unreordY {M Y Z : Type*} (u : Y × (M × Z)) : M × Y × Z :=
  (u.2.1, u.1, u.2.2)

private lemma isProbabilityMeasure_condSliceMZ {M Y Z : Type*}
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] {y : Y} (hy : marginalY Q {y} ≠ 0) :
    IsProbabilityMeasure (condSliceMZ Q y) := by
  have hQy : Q {w | w.2.1 = y} ≠ 0 := by
    rwa [marginalY_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)] at hy
  have : IsProbabilityMeasure (ProbabilityTheory.cond Q {w | w.2.1 = y}) :=
    ProbabilityTheory.cond_isProbabilityMeasure hQy
  rw [condSliceMZ_def]
  exact isProbabilityMeasure_of_map (by fun_prop)

private noncomputable def sliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) : Kernel Y (M × Z) where
  toFun y := if marginalY Q {y} = 0 then (marginalM Q).prod (marginalZ Q) else condSliceMZ Q y
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelSliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    IsMarkovKernel (sliceKernelMZ Q) :=
  ⟨fun y ↦ by
    dsimp [sliceKernelMZ]
    split_ifs with hy
    · infer_instance
    · exact isProbabilityMeasure_condSliceMZ Q hy⟩

private lemma compProd_sliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    (marginalY Q).compProd (sliceKernelMZ Q) = Q.map reordY := by
  have hreord : Measurable (reordY (M := M) (Y := Y) (Z := Z)) := by unfold reordY; fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_countable', Measure.map_apply hreord hs]
  have hpart : reordY ⁻¹' s = ⋃ y : Y, ({w : M × Y × Z | w.2.1 = y} ∩ reordY ⁻¹' s) := by
    ext w
    simp
  rw [hpart, measure_iUnion]
  · refine tsum_congr fun y ↦ ?_
    have hQy : marginalY Q {y} = Q {w | w.2.1 = y} := by
      rw [marginalY_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
      rfl
    dsimp [sliceKernelMZ]
    split_ifs with hy
    · rw [hy, mul_zero]
      symm
      rw [← nonpos_iff_eq_zero]
      exact (measure_mono Set.inter_subset_left).trans (by rw [← hQy, hy])
    · have hSy : MeasurableSet {w : M × Y × Z | w.2.1 = y} :=
        (measurable_fst.comp measurable_snd) (measurableSet_singleton y)
      rw [condSliceMZ_def,
        Measure.map_apply (by fun_prop) (hs.preimage measurable_prodMk_left),
        ProbabilityTheory.cond_apply hSy Q]
      have hset :
          {w : M × Y × Z | w.2.1 = y} ∩
              ((fun w : M × Y × Z ↦ (w.1, w.2.2)) ⁻¹' (Prod.mk y ⁻¹' s)) =
            {w : M × Y × Z | w.2.1 = y} ∩ reordY ⁻¹' s := by
        ext ⟨m, y', z⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, reordY]
        exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
      rw [hset, ← hQy, mul_comm _ (marginalY Q {y}), ← mul_assoc,
        ENNReal.mul_inv_cancel hy (measure_ne_top (marginalY Q) {y}), one_mul]
  · intro y₁ y₂ hne
    exact Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne (hw₁.1.symm.trans hw₂.1)
  · intro y
    exact ((measurable_fst.comp measurable_snd) (measurableSet_singleton y)).inter
      (hs.preimage hreord)

private noncomputable def condSliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [Nonempty M] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [Nonempty Z] (Q : Measure (M × Y × Z)) : Kernel Y (M × Z) where
  toFun y :=
    if marginalY Q {y} = 0 then Measure.dirac (Classical.arbitrary (M × Z)) else condSliceMZ Q y
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelCondSliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [Nonempty M] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [Nonempty Z] (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    IsMarkovKernel (condSliceKernelMZ Q) :=
  ⟨fun y ↦ by
    dsimp [condSliceKernelMZ]
    split_ifs with hy
    · infer_instance
    · exact isProbabilityMeasure_condSliceMZ Q hy⟩

private lemma compProd_condSliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [Nonempty M] [MeasurableSpace Y] [Countable Y]
    [DiscreteMeasurableSpace Y] [MeasurableSpace Z] [Nonempty Z]
    (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    (marginalY Q).compProd (condSliceKernelMZ Q) = Q.map reordY := by
  have hreord : Measurable (reordY (M := M) (Y := Y) (Z := Z)) := by unfold reordY; fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_countable', Measure.map_apply hreord hs]
  have hpart : reordY ⁻¹' s = ⋃ y : Y, ({w : M × Y × Z | w.2.1 = y} ∩ reordY ⁻¹' s) := by
    ext w
    simp
  rw [hpart, measure_iUnion]
  · refine tsum_congr fun y ↦ ?_
    have hQy : marginalY Q {y} = Q {w | w.2.1 = y} := by
      rw [marginalY_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
      rfl
    dsimp [condSliceKernelMZ]
    split_ifs with hy
    · rw [hy, mul_zero]
      symm
      rw [← nonpos_iff_eq_zero]
      exact (measure_mono Set.inter_subset_left).trans (by rw [← hQy, hy])
    · have hSy : MeasurableSet {w : M × Y × Z | w.2.1 = y} :=
        (measurable_fst.comp measurable_snd) (measurableSet_singleton y)
      rw [condSliceMZ_def,
        Measure.map_apply (by fun_prop) (hs.preimage measurable_prodMk_left),
        ProbabilityTheory.cond_apply hSy Q]
      have hset :
          {w : M × Y × Z | w.2.1 = y} ∩
              ((fun w : M × Y × Z ↦ (w.1, w.2.2)) ⁻¹' (Prod.mk y ⁻¹' s)) =
            {w : M × Y × Z | w.2.1 = y} ∩ reordY ⁻¹' s := by
        ext ⟨m, y', z⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, reordY]
        exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
      rw [hset, ← hQy, mul_comm _ (marginalY Q {y}), ← mul_assoc,
        ENNReal.mul_inv_cancel hy (measure_ne_top (marginalY Q) {y}), one_mul]
  · intro y₁ y₂ hne
    exact Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne (hw₁.1.symm.trans hw₂.1)
  · intro y
    exact ((measurable_fst.comp measurable_snd) (measurableSet_singleton y)).inter
      (hs.preimage hreord)

private lemma lintegral_mutualInfo_condKernel_congr {γ δ₁ δ₂ : Type*}
    [MeasurableSpace γ] [MeasurableSpace δ₁] [StandardBorelSpace δ₁] [Nonempty δ₁]
    [MeasurableSpace δ₂] [StandardBorelSpace δ₂] [Nonempty δ₂]
    {ρ₁ ρ₂ : Measure (γ × (δ₁ × δ₂))} [h₁ : IsFiniteMeasure ρ₁] [h₂ : IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) :
    (∫⁻ x, InformationTheory.mutualInfo (ρ₁.condKernel x) ∂ρ₁.fst) =
      ∫⁻ x, InformationTheory.mutualInfo (ρ₂.condKernel x) ∂ρ₂.fst := by
  cases h
  rfl

/-- **Disintegration bridge for $I_Q(M; Z \mid Y)$**: for countable discrete $Y$ and standard Borel
nonempty $M, Z$, `condMutualInfoMZ Q` agrees with `InformationTheory.condMutualInfoRV`. -/
theorem condMutualInfoMZ_eq_condMutualInfoRV {M Y Z : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace Y] [Countable Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    condMutualInfoMZ Q =
      InformationTheory.condMutualInfoRV Prod.fst (fun w ↦ w.2.2) (fun w ↦ w.2.1) Q := by
  let ρ : Measure (Y × (M × Z)) := Q.map reordY
  have hreord : Measurable (reordY (M := M) (Y := Y) (Z := Z)) := by unfold reordY; fun_prop
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hfst : ρ.fst = marginalY Q := by
    rw [Measure.fst, Measure.map_map measurable_fst hreord, marginalY_def]
    rfl
  have hcomp : ρ = ρ.fst ⊗ₘ condSliceKernelMZ Q := by
    rw [hfst, compProd_condSliceKernelMZ Q]
  have hae_kern : ∀ᵐ y ∂(marginalY Q), condSliceKernelMZ Q y = ρ.condKernel y := by
    rw [← hfst]
    exact ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (condSliceKernelMZ Q) hcomp
  have hae_pos : ∀ᵐ y ∂(marginalY Q), marginalY Q {y} ≠ 0 := by
    rw [ae_iff]
    let nullSet : Set Y := {y : Y | ¬ marginalY Q {y} ≠ 0}
    have hEq : nullSet = ⋃ y : nullSet, ({y.1} : Set Y) := by
      ext y
      simp [nullSet]
    change marginalY Q nullSet = 0
    rw [hEq, measure_iUnion_null_iff]
    intro y
    simpa [nullSet] using y.2
  rw [condMutualInfoMZ_def, InformationTheory.condMutualInfoRV_def]
  change (∫⁻ y, InformationTheory.mutualInfo (condSliceMZ Q y) ∂(marginalY Q)) =
    ∫⁻ y, InformationTheory.mutualInfo (ρ.condKernel y) ∂ρ.fst
  rw [hfst]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_kern, hae_pos] with y hykern hypos
  have hslice : condSliceKernelMZ Q y = condSliceMZ Q y := by
    dsimp [condSliceKernelMZ]
    simp [hypos]
  rw [← hslice, hykern]

/-- **Disintegration bridge for $I_Q(M; Y \mid Z)$**: for countable discrete $Z$ and standard Borel
nonempty $M, Y$, `condMutualInfoMY Q` agrees with `InformationTheory.condMutualInfoRV`. -/
theorem condMutualInfoMY_eq_condMutualInfoRV {M Y Z : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [Countable Z] [DiscreteMeasurableSpace Z]
    (Q : Measure (M × Y × Z)) [IsFiniteMeasure Q] :
    condMutualInfoMY Q =
      InformationTheory.condMutualInfoRV Prod.fst (fun w ↦ w.2.1) (fun w ↦ w.2.2) Q := by
  have : IsFiniteMeasure (Q.map swapYZ) := Measure.isFiniteMeasure_map _ _
  rw [← condMutualInfoMZ_map_swapYZ Q, condMutualInfoMZ_eq_condMutualInfoRV (Q.map swapYZ),
    InformationTheory.condMutualInfoRV_def, InformationTheory.condMutualInfoRV_def]
  have hmap : (Q.map swapYZ).map (fun w : M × Z × Y ↦ (w.2.1, (w.1, w.2.2))) =
      Q.map (fun w : M × Y × Z ↦ (w.2.2, (w.1, w.2.1))) := by
    rw [Measure.map_map (by fun_prop) measurable_swapYZ]
    congr 1
    funext w
    simp [swapYZ_def]
  exact lintegral_mutualInfo_condKernel_congr hmap

/-- **Disintegration bridge for $UI_{\mathrm{ext}}(M; Z \setminus Y)$**: for countable discrete $Y$
and standard Borel nonempty $M, Z$, `eUniqueInfoMZY P` equals the infimum over $Q \in \Delta_P$ of
`InformationTheory.condMutualInfoRV`. -/
theorem eUniqueInfoMZY_eq_iInf_condMutualInfoRV {M Y Z : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace Y] [Countable Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (P : Measure (M × Y × Z)) :
    eUniqueInfoMZY P =
      ⨅ (Q : Measure (M × Y × Z)) (hQ : Q ∈ deltaP P),
        let : IsProbabilityMeasure Q := (mem_deltaP_iff.mp hQ).1
        InformationTheory.condMutualInfoRV Prod.fst (fun w ↦ w.2.2) (fun w ↦ w.2.1) Q := by
  rw [eUniqueInfoMZY_def]
  refine iInf_congr fun Q ↦ iInf_congr fun hQ ↦ ?_
  have : IsProbabilityMeasure Q := (mem_deltaP_iff.mp hQ).1
  exact condMutualInfoMZ_eq_condMutualInfoRV Q

/-- **Disintegration bridge for $UI_{\mathrm{ext}}(M; Y \setminus Z)$**: for countable discrete $Z$
and standard Borel nonempty $M, Y$, `eUniqueInfoMYZ P` equals the infimum over $Q \in \Delta_P$ of
`InformationTheory.condMutualInfoRV`. -/
theorem eUniqueInfoMYZ_eq_iInf_condMutualInfoRV {M Y Z : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [Countable Z] [DiscreteMeasurableSpace Z]
    (P : Measure (M × Y × Z)) :
    eUniqueInfoMYZ P =
      ⨅ (Q : Measure (M × Y × Z)) (hQ : Q ∈ deltaP P),
        let : IsProbabilityMeasure Q := (mem_deltaP_iff.mp hQ).1
        InformationTheory.condMutualInfoRV Prod.fst (fun w ↦ w.2.1) (fun w ↦ w.2.2) Q := by
  rw [eUniqueInfoMYZ_def]
  refine iInf_congr fun Q ↦ iInf_congr fun hQ ↦ ?_
  have : IsProbabilityMeasure Q := (mem_deltaP_iff.mp hQ).1
  exact condMutualInfoMY_eq_condMutualInfoRV Q

private lemma compProd_fst_sliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    (marginalY Q).compProd (Kernel.fst (sliceKernelMZ Q)) = (marginalMY Q).map Prod.swap := by
  have h1 :
      (marginalY Q).compProd (Kernel.fst (sliceKernelMZ Q)) =
        ((marginalY Q).compProd (sliceKernelMZ Q)).map (fun u : Y × (M × Z) ↦ (u.1, u.2.1)) := by
    ext t ht
    rw [Measure.compProd_apply ht,
      Measure.map_apply (by fun_prop) ht,
      Measure.compProd_apply (ht.preimage (by fun_prop))]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.fst_apply' _ _ (ht.preimage (by fun_prop))]
    rfl
  rw [h1, compProd_sliceKernelMZ Q,
    Measure.map_map (by fun_prop) (by unfold reordY; fun_prop),
    marginalMY_def, Measure.map_map measurable_swap (by fun_prop)]
  rfl

private lemma compProd_snd_sliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    (marginalY Q).compProd (Kernel.snd (sliceKernelMZ Q)) = marginalYZ Q := by
  have h1 :
      (marginalY Q).compProd (Kernel.snd (sliceKernelMZ Q)) =
        ((marginalY Q).compProd (sliceKernelMZ Q)).map (fun u : Y × (M × Z) ↦ (u.1, u.2.2)) := by
    ext t ht
    rw [Measure.compProd_apply ht,
      Measure.map_apply (by fun_prop) ht,
      Measure.compProd_apply (ht.preimage (by fun_prop))]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.snd_apply' _ _ (ht.preimage (by fun_prop))]
    rfl
  rw [h1, compProd_sliceKernelMZ Q,
    Measure.map_map (by fun_prop) (by unfold reordY; fun_prop), marginalYZ_def]
  rfl

private lemma compProd_const_prod_snd_sliceKernelMZ {M Y Z : Type*}
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    (marginalY Q).compProd ((Kernel.const Y (marginalM Q)).prod (Kernel.snd (sliceKernelMZ Q))) =
      ((marginalM Q).prod (marginalYZ Q)).map reordY := by
  have hreord : Measurable (reordY (M := M) (Y := Y) (Z := Z)) := by unfold reordY; fun_prop
  have hunreord : Measurable (unreordY (M := M) (Y := Y) (Z := Z)) := by unfold unreordY; fun_prop
  let μL :=
    (marginalY Q).compProd ((Kernel.const Y (marginalM Q)).prod (Kernel.snd (sliceKernelMZ Q)))
  have hmap_eq : (marginalM Q).prod (marginalYZ Q) = μL.map unreordY := by
    refine Measure.prod_eq fun sM sYZ hsM hsYZ ↦ ?_
    rw [Measure.map_apply hunreord (hsM.prod hsYZ),
      Measure.compProd_apply ((hsM.prod hsYZ).preimage hunreord)]
    have hfiber : ∀ y : Y,
        ((Kernel.const Y (marginalM Q)).prod (Kernel.snd (sliceKernelMZ Q))) y
            (Prod.mk y ⁻¹' (unreordY ⁻¹' (sM ×ˢ sYZ))) =
          marginalM Q sM * Kernel.snd (sliceKernelMZ Q) y (Prod.mk y ⁻¹' sYZ) := by
      intro y
      have hset :
          Prod.mk y ⁻¹' (unreordY ⁻¹' (sM ×ˢ sYZ)) = sM ×ˢ (Prod.mk y ⁻¹' sYZ) := by
        ext ⟨m, z⟩
        simp [unreordY]
      rw [hset, Kernel.prod_apply, Kernel.const_apply, Measure.prod_prod]
    simp_rw [hfiber]
    rw [lintegral_const_mul _ Measurable.of_discrete,
      ← Measure.compProd_apply hsYZ, compProd_snd_sliceKernelMZ Q]
  calc
    μL = (μL.map unreordY).map reordY := by
      rw [Measure.map_map hreord hunreord]
      exact Measure.map_id.symm
    _ = ((marginalM Q).prod (marginalYZ Q)).map reordY := by rw [← hmap_eq]

/-- **Chain rule for mutual information with countable discrete conditioning variable $Y$**:
$I_Q(M; Y, Z) = I_Q(M; Y) + I_Q(M; Z \mid Y)$ in `ℝ≥0∞`. -/
theorem mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ
    {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y]
    (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    InformationTheory.mutualInfo Q =
      InformationTheory.mutualInfo (marginalMY Q) + condMutualInfoMZ Q := by
  have hreord : Measurable (reordY (M := M) (Y := Y) (Z := Z)) := by unfold reordY; fun_prop
  have hunreord : Measurable (unreordY (M := M) (Y := Y) (Z := Z)) := by unfold unreordY; fun_prop
  have hQ_snd : Q.snd = marginalYZ Q := by rw [marginalYZ_def, Measure.snd]
  have hQ_fst : Q.fst = marginalM Q := by rw [marginalM_def]
  rw [InformationTheory.mutualInfo_def, hQ_fst, hQ_snd,
    ← klDiv_map_involutive hreord hunreord (funext fun ⟨_, _, _⟩ ↦ rfl),
    ← compProd_sliceKernelMZ Q, ← compProd_const_prod_snd_sliceKernelMZ Q,
    TauCeti.klDiv_compProd_right]
  have hintegrand : ∀ y : Y,
      InformationTheory.klDiv (sliceKernelMZ Q y)
          (((Kernel.const Y (marginalM Q)).prod (Kernel.snd (sliceKernelMZ Q))) y) =
        InformationTheory.mutualInfo (condSliceMZ Q y) +
          InformationTheory.klDiv (Kernel.fst (sliceKernelMZ Q) y) (marginalM Q) := by
    intro y
    rw [Kernel.prod_apply, Kernel.const_apply, Kernel.snd_apply, Kernel.fst_apply,
      ← Measure.snd, ← Measure.fst,
      InformationTheory.klDiv_prod_snd_eq_mutualInfo_add (sliceKernelMZ Q y) (marginalM Q)]
    congr 1
    dsimp [sliceKernelMZ]
    split_ifs with hy
    · have hQy : Q {w | w.2.1 = y} = 0 := by
        rwa [marginalY_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)] at hy
      have hcond0 : condSliceMZ Q y = 0 := by
        simp [condSliceMZ_def, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hQy]
      rw [hcond0, InformationTheory.mutualInfo_prod, InformationTheory.mutualInfo_zero]
    · rfl
  simp_rw [hintegrand]
  rw [lintegral_add_left Measurable.of_discrete, ← condMutualInfoMZ_def]
  have hMY :
      (∫⁻ y, InformationTheory.klDiv (Kernel.fst (sliceKernelMZ Q) y) (marginalM Q)
          ∂marginalY Q) =
        InformationTheory.mutualInfo (marginalMY Q) := by
    have hconst :
        (marginalY Q).compProd (Kernel.const Y (marginalM Q)) =
          ((marginalM Q).prod (marginalY Q)).map Prod.swap := by
      rw [Measure.compProd_const, Measure.prod_swap]
    have h1 := TauCeti.klDiv_compProd_right (μ := marginalY Q)
      (κ := Kernel.fst (sliceKernelMZ Q)) (η := Kernel.const Y (marginalM Q))
    simp only [Kernel.const_apply] at h1
    rw [← h1, compProd_fst_sliceKernelMZ Q, hconst,
      klDiv_map_involutive measurable_swap measurable_swap (funext fun ⟨_, _⟩ ↦ rfl),
      InformationTheory.mutualInfo_def, marginalMY_fst, marginalMY_snd]
  rw [hMY, add_comm]

/-- **Chain rule for mutual information with countable discrete conditioning variable $Z$**:
$I_Q(M; Y, Z) = I_Q(M; Z) + I_Q(M; Y \mid Z)$ in `ℝ≥0∞`. -/
theorem mutualInfo_eq_mutualInfo_marginalMZ_add_condMutualInfoMY
    {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Z] [DiscreteMeasurableSpace Z]
    (Q : Measure (M × Y × Z)) [IsProbabilityMeasure Q] :
    InformationTheory.mutualInfo Q =
      InformationTheory.mutualInfo (marginalMZ Q) + condMutualInfoMY Q := by
  have : IsProbabilityMeasure (Q.map swapYZ) := isProbabilityMeasure_of_map measurable_swapYZ
  have hswap : InformationTheory.mutualInfo (Q.map swapYZ) = InformationTheory.mutualInfo Q := by
    rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def]
    have hfst : (Q.map swapYZ).fst = Q.fst := by
      rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_swapYZ]
      congr 1
      funext w
      simp [swapYZ_def]
    have hsnd : (Q.map swapYZ).snd = Q.snd.map Prod.swap := by
      rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_swapYZ,
        Measure.map_map measurable_swap measurable_snd]
      congr 1
      funext w
      simp [swapYZ_def, Prod.swap]
    have : IsProbabilityMeasure (Q.snd.map Prod.swap) := isProbabilityMeasure_of_map measurable_swap
    have hprod :
        ((Q.map swapYZ).fst.prod (Q.map swapYZ).snd) = (Q.fst.prod Q.snd).map swapYZ := by
      rw [hfst, hsnd]
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [Measure.map_apply measurable_swapYZ (hs.prod ht)]
      have hpre : swapYZ ⁻¹' (s ×ˢ t) = s ×ˢ (Prod.swap ⁻¹' t) := by
        ext ⟨m, y, z⟩
        simp [swapYZ_def]
      rw [hpre, Measure.prod_prod, Measure.map_apply measurable_swap ht]
    rw [hprod, klDiv_map_involutive measurable_swapYZ measurable_swapYZ
      (funext fun ⟨_, _, _⟩ ↦ by simp [swapYZ_def])]
  rw [← hswap, mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ (Q.map swapYZ),
    marginalMY_map_swapYZ, condMutualInfoMZ_map_swapYZ]

private lemma ennreal_add_biInf {α : Type*} (a : ℝ≥0∞) (S : Set α) (f : α → ℝ≥0∞) :
    a + (⨅ x ∈ S, f x) = ⨅ x ∈ S, (a + f x) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ add_le_add_right (biInf_le f hx) a) ?_
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  · have hab : a ≤ ⨅ x ∈ S, (a + f x) := le_iInf₂ fun _ _ ↦ le_self_add
    have hsub : (⨅ x ∈ S, (a + f x)) - a ≤ ⨅ x ∈ S, f x := by
      refine le_iInf₂ fun x hx ↦ ?_
      have hle : (⨅ y ∈ S, (a + f y)) ≤ f x + a := by
        simpa [add_comm] using biInf_le (fun y ↦ a + f y) hx
      exact tsub_le_iff_right.mpr hle
    calc
      (⨅ x ∈ S, (a + f x)) = a + ((⨅ x ∈ S, (a + f x)) - a) :=
        (add_tsub_cancel_of_le hab).symm
      _ ≤ a + (⨅ x ∈ S, f x) := add_le_add_right hsub a

/-- **BROJA redundancy consistency in `ℝ≥0∞`**: for countable discrete $Y$ and $Z$,
$I(M; Y) + UI_{\mathrm{ext}}(M; Z \setminus Y) = I(M; Z) + UI_{\mathrm{ext}}(M; Y \setminus Z)$. -/
theorem mutualInfo_marginalMY_add_eUniqueInfoMZY_eq
    {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y] [Countable Z] [DiscreteMeasurableSpace Z]
    (P : Measure (M × Y × Z)) :
    InformationTheory.mutualInfo (marginalMY P) + eUniqueInfoMZY P =
      InformationTheory.mutualInfo (marginalMZ P) + eUniqueInfoMYZ P := by
  rw [eUniqueInfoMZY_def, eUniqueInfoMYZ_def, ennreal_add_biInf, ennreal_add_biInf]
  refine iInf_congr fun Q ↦ iInf_congr fun hQ ↦ ?_
  obtain ⟨hprobQ, hMY_eq, hMZ_eq⟩ := mem_deltaP_iff.mp hQ
  have : IsProbabilityMeasure Q := hprobQ
  rw [← hMY_eq, ← hMZ_eq,
    ← mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ Q,
    ← mutualInfo_eq_mutualInfo_marginalMZ_add_condMutualInfoMY Q]

/-- Whenever $I(M; Y) < I(M; Z)$ in `ℝ≥0∞`, the extended BROJA unique information
$UI_{\mathrm{ext}}(M; Z \setminus Y)$ is strictly positive. -/
theorem pos_eUniqueInfoMZY_of_mutualInfo_lt
    {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y] [Countable Z] [DiscreteMeasurableSpace Z]
    {P : Measure (M × Y × Z)}
    (hlt : InformationTheory.mutualInfo (marginalMY P) <
      InformationTheory.mutualInfo (marginalMZ P)) :
    0 < eUniqueInfoMZY P := by
  rw [pos_iff_ne_zero]
  intro h0
  have heq := mutualInfo_marginalMY_add_eUniqueInfoMZY_eq P
  rw [h0, add_zero] at heq
  have hle : InformationTheory.mutualInfo (marginalMZ P) ≤
      InformationTheory.mutualInfo (marginalMY P) := by
    rw [heq]
    exact le_self_add
  exact not_lt_of_ge hle hlt

/-- Whenever $I(M; Y, Z) < \infty$ and $I(M; Y) < I(M; Z)$, the real-valued BROJA unique information
$UI(M; Z \setminus Y)$ is strictly positive. -/
theorem pos_uniqueInfoMZY_of_mutualInfo_lt
    {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [DiscreteMeasurableSpace Y] [Countable Z] [DiscreteMeasurableSpace Z]
    {P : Measure (M × Y × Z)} [IsProbabilityMeasure P]
    (hfin : InformationTheory.mutualInfo P ≠ ∞)
    (hlt : InformationTheory.mutualInfo (marginalMY P) <
      InformationTheory.mutualInfo (marginalMZ P)) :
    0 < uniqueInfoMZY P := by
  have hcond_fin : condMutualInfoMZ P ≠ ∞ := by
    rw [mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ P] at hfin
    exact (ENNReal.add_ne_top.mp hfin).2
  have he_fin : eUniqueInfoMZY P ≠ ∞ :=
    ne_top_of_le_ne_top hcond_fin (eUniqueInfoMZY_le_of_mem_deltaP (self_mem_deltaP P))
  rw [uniqueInfoMZY_def]
  exact ENNReal.toReal_pos (pos_eUniqueInfoMZY_of_mutualInfo_lt hlt).ne' he_fin

end ChainRule

section BrojaPIDAtoms

variable {M Y Z : Type*} [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace Z]
  [Countable Y] [DiscreteMeasurableSpace Y] [Countable Z] [DiscreteMeasurableSpace Z]

/-- When $I(M; Y, Z) < \infty$, the real-valued BROJA redundancy consistency identity
$I(M; Y) - UI(M; Y \setminus Z) = I(M; Z) - UI(M; Z \setminus Y)$ holds unconditionally. -/
theorem mutualInfoMYReal_sub_uniqueInfoMYZ_eq {P : Measure (M × Y × Z)} [IsProbabilityMeasure P]
    (hfin : InformationTheory.mutualInfo P ≠ ∞) :
    mutualInfoMYReal P - uniqueInfoMYZ P = mutualInfoMZReal P - uniqueInfoMZY P := by
  have hMY_cond : InformationTheory.mutualInfo (marginalMY P) + condMutualInfoMZ P ≠ ∞ := by
    rwa [← mutualInfo_eq_mutualInfo_marginalMY_add_condMutualInfoMZ P]
  have hMZ_cond : InformationTheory.mutualInfo (marginalMZ P) + condMutualInfoMY P ≠ ∞ := by
    rwa [← mutualInfo_eq_mutualInfo_marginalMZ_add_condMutualInfoMY P]
  have hMY_fin := (ENNReal.add_ne_top.mp hMY_cond).1
  have hMZ_fin := (ENNReal.add_ne_top.mp hMZ_cond).1
  have heZY_fin : eUniqueInfoMZY P ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mp hMY_cond).2
      (eUniqueInfoMZY_le_of_mem_deltaP (self_mem_deltaP P))
  have heYZ_fin : eUniqueInfoMYZ P ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mp hMZ_cond).2
      (eUniqueInfoMYZ_le_of_mem_deltaP (self_mem_deltaP P))
  have hsum := congrArg ENNReal.toReal (mutualInfo_marginalMY_add_eUniqueInfoMZY_eq P)
  rw [ENNReal.toReal_add hMY_fin heZY_fin, ENNReal.toReal_add hMZ_fin heYZ_fin] at hsum
  simp only [mutualInfoMYReal_def, mutualInfoMZReal_def, uniqueInfoMYZ_def, uniqueInfoMZY_def]
  linarith

/-- The canonical **BROJA bivariate PID** attached to any probability measure $P$ with finite joint
mutual information $I(M; Y, Z) < \infty$. -/
noncomputable def brojaPID (P : Measure (M × Y × Z)) [IsProbabilityMeasure P]
    (hfin : InformationTheory.mutualInfo P ≠ ∞) : BivariatePID P where
  uiYZ := uniqueInfoMYZ P
  uiZY := uniqueInfoMZY P
  ri := redundantInfo P
  si := synergisticInfo P
  joint_eq := by
    simp only [redundantInfo_def, synergisticInfo_def]
    ring
  marginalY_eq := by
    have h_symm := mutualInfoMYReal_sub_uniqueInfoMYZ_eq hfin
    simp only [redundantInfo_def]
    linarith
  marginalZ_eq := by
    simp only [redundantInfo_def]
    ring

/-- When $I(M; Y, Z) < \infty$ and $UI(M; Z \setminus Y) = 0$, the complementary BROJA unique
information equals $I(M; Y) - I(M; Z)$. -/
theorem uniqueInfoMYZ_of_uniqueInfoMZY_eq_zero {P : Measure (M × Y × Z)} [IsProbabilityMeasure P]
    (hfin : InformationTheory.mutualInfo P ≠ ∞) (h : uniqueInfoMZY P = 0) :
    uniqueInfoMYZ P = mutualInfoMYReal P - mutualInfoMZReal P := by
  have h_symm := mutualInfoMYReal_sub_uniqueInfoMYZ_eq hfin
  linarith

/-- When $I(M; Y, Z) < \infty$ and $UI(M; Z \setminus Y) = 0$, the BROJA synergistic information
equals $I(M; Y, Z) - I(M; Y)$. -/
theorem synergisticInfo_of_uniqueInfoMZY_eq_zero {P : Measure (M × Y × Z)} [IsProbabilityMeasure P]
    (hfin : InformationTheory.mutualInfo P ≠ ∞) (h : uniqueInfoMZY P = 0) :
    synergisticInfo P = mutualInfoMYZReal P - mutualInfoMYReal P := by
  have hui := uniqueInfoMYZ_of_uniqueInfoMZY_eq_zero hfin h
  rw [synergisticInfo_def, hui]
  ring

end BrojaPIDAtoms

end Papers.arxiv_2305_07013
