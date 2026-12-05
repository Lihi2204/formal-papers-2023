module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2304_01384.RateFunction
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Self-Interacting Markov Chains: Compactness of Rate Function Level Sets

This module formalizes Section 7 (`\label{sec:levelset}`, lines 2633–2725) of Amarjit Budhiraja,
Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures of
self-interacting Markov chains* (`arXiv:2304.01384`), proving that for every stochastic Lipschitz
transition map $G$ and every matrix $A$, the dynamical rate function $I = \mathrm{simcRate}\;G\;A$
has closed and compact sublevel sets in $\mathcal{P}(\Delta^o)$ and is therefore a good rate
function. All results hold under standard Lean axioms.

## Main declarations and source correspondence

- `main.tex`, Section 7, discounted joint probability measures and
  tightness (lines 2641–2648): `expNegMeasure`, `expNegProb`, `discountedControlProb`,
  `discountedRefProb`, `klDiv_discountedControlProb_discountedRefProb`,
  `isCompact_setOf_marginal3Prob_eq_expNegProb`.
- Section 7, equicontinuity and Arzelà–Ascoli compactness of controlled trajectories
  (lines 2649–2660, 2685–2688): `SolvesRateControl.l1Dist_le_two_mul`,
  `isCompact_l1LipschitzTwo_continuousMap`.
- Section 7, disintegration along the exponential time marginal, verification of `(P1)`–`(P3)`,
  limit identification `\eqref{eq:33193319}`, and sublevel-set compactness (lines 2661–2724):
  `disintegrateDiscountedControl`, `discountedControlProb_disintegrateDiscountedControl`,
  `isClosed_sublevel_simcRate`, `isCompact_sublevel_simcRate`, `lowerSemicontinuous_simcRate`,
  `isGoodRateFunction_simcRate`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private theorem tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integrable_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    rw [integral_add (hf i (Finset.mem_insert_self i t))
        (integrable_finset_sum' t fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### 1. Exponential Time Marginal and Discounted Joint Probability Measures -/

/-- Standard unit-rate exponential measure $e^{-s}\,ds$ on $\mathbb{R}_{\ge 0}$, defined as the
pushforward under `Real.toNNReal` of `(volume.restrict [0, ∞)).withDensity (e^{-s})`. -/
noncomputable def expNegMeasure : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ici (0 : ℝ))).withDensity
    (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s)))).map Real.toNNReal

private theorem measurable_exp_neg_ofReal :
    Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s))) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable

/-- `expNegMeasure` is a probability measure on $\mathbb{R}_{\ge 0}$. -/
instance instIsProbabilityMeasureExpNegMeasure : IsProbabilityMeasure expNegMeasure := by
  refine ⟨?_⟩
  rw [expNegMeasure, Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_exp_neg_Ici]

/-- Standard unit-rate exponential probability measure on $\mathbb{R}_{\ge 0}$. -/
noncomputable def expNegProb : ProbabilityMeasure ℝ≥0 := ⟨expNegMeasure, inferInstance⟩

theorem lintegral_expNegMeasure {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s : ℝ≥0, f s ∂expNegMeasure =
      ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * f (Real.toNNReal s) := by
  rw [expNegMeasure, lintegral_map hf continuous_real_toNNReal.measurable]
  exact lintegral_withDensity_eq_lintegral_mul₀ measurable_exp_neg_ofReal.aemeasurable
    (hf.comp continuous_real_toNNReal.measurable).aemeasurable

theorem expNegMeasure_Iic (t : ℝ≥0) :
    expNegMeasure (Set.Iic t) =
      ∫⁻ s in Set.Icc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-s)) := by
  rw [← lintegral_indicator_one measurableSet_Iic,
    lintegral_expNegMeasure (measurable_one.indicator measurableSet_Iic)]
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s)) * (Set.Iic t).indicator 1 (Real.toNNReal s))
      ((Set.Icc (0 : ℝ) t).indicator (fun r ↦ ENNReal.ofReal (Real.exp (-r))))
      (Set.Ici (0 : ℝ)) := fun s hs ↦ by
    dsimp only
    have hmem : Real.toNNReal s ∈ Set.Iic t ↔ s ∈ Set.Icc (0 : ℝ) t :=
      ⟨fun h ↦ ⟨hs, Real.toNNReal_le_iff_le_coe.mp h⟩,
        fun h ↦ Real.toNNReal_le_iff_le_coe.mpr h.2⟩
    by_cases hst : s ∈ Set.Icc (0 : ℝ) t
    · rw [Set.indicator_of_mem (hmem.mpr hst), Set.indicator_of_mem hst, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (mt hmem.mp hst), Set.indicator_of_notMem hst, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici hcongr, lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict_of_subset Set.Icc_subset_Ici_self]

theorem expNegMeasure_compl_Iic (R : ℝ≥0) :
    expNegMeasure (Set.Iic R)ᶜ = ENNReal.ofReal (Real.exp (-(R : ℝ))) := by
  rw [← lintegral_indicator_one measurableSet_Iic.compl,
    lintegral_expNegMeasure (measurable_one.indicator measurableSet_Iic.compl)]
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s)) * (Set.Iic R)ᶜ.indicator 1 (Real.toNNReal s))
      ((Set.Ioi (R : ℝ)).indicator (fun r ↦ ENNReal.ofReal (Real.exp (-r))))
      (Set.Ici (0 : ℝ)) := fun s _ ↦ by
    dsimp only
    have hmem : Real.toNNReal s ∈ (Set.Iic R)ᶜ ↔ s ∈ Set.Ioi (R : ℝ) := by
      simp [Real.lt_toNNReal_iff_coe_lt]
    by_cases hsR : s ∈ Set.Ioi (R : ℝ)
    · rw [Set.indicator_of_mem (hmem.mpr hsR), Set.indicator_of_mem hsR, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (mt hmem.mp hsR), Set.indicator_of_notMem hsR, mul_zero]
  have hsub : Set.Ioi (R : ℝ) ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ R.2.trans ( Set.mem_Ioi.mp hs ).le
  rw [setLIntegral_congr_fun measurableSet_Ici hcongr, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset hsub,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi (R : ℝ))
      (Eventually.of_forall fun s ↦ (Real.exp_pos (-s)).le),
    integral_exp_neg_Ioi]

theorem expNegMeasure_real_Ioc_le (t δ : ℝ≥0) :
    expNegMeasure.real (Set.Ioc t (t + δ)) ≤ δ := by
  rw [Measure.real, ← lintegral_indicator_one measurableSet_Ioc,
    lintegral_expNegMeasure (measurable_one.indicator measurableSet_Ioc)]
  let J : Set ℝ := Set.Ioc (t : ℝ) ((t : ℝ) + δ)
  have hcongr : Set.EqOn
      (fun s : ℝ ↦
        ENNReal.ofReal (Real.exp (-s)) * (Set.Ioc t (t + δ)).indicator 1 (Real.toNNReal s))
      (J.indicator (fun r ↦ ENNReal.ofReal (Real.exp (-r)))) (Set.Ici (0 : ℝ)) := fun s _ ↦ by
    dsimp only
    have hmem : Real.toNNReal s ∈ Set.Ioc t (t + δ) ↔ s ∈ J :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨Real.lt_toNNReal_iff_coe_lt.mp h1,
          by simpa [Real.toNNReal_le_iff_le_coe] using h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Real.lt_toNNReal_iff_coe_lt.mpr h1,
          by simpa [Real.toNNReal_le_iff_le_coe] using h2⟩⟩
    by_cases hsJ : s ∈ J
    · rw [Set.indicator_of_mem (hmem.mpr hsJ), Set.indicator_of_mem hsJ, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (mt hmem.mp hsJ), Set.indicator_of_notMem hsJ, mul_zero]
  have hsub : J ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ t.2.trans hs.1.le
  rw [setLIntegral_congr_fun measurableSet_Ici hcongr, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hsub]
  have hle : (∫⁻ s in J, ENNReal.ofReal (Real.exp (-s))) ≤ ∫⁻ _s in J, (1 : ℝ≥0∞) :=
    setLIntegral_mono measurable_one fun s hs ↦
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hsub hs)))
  have hvol : (∫⁻ _s in J, (1 : ℝ≥0∞)) = ENNReal.ofReal (δ : ℝ) := by simp [J]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans_eq hvol)).trans_eq
    (ENNReal.toReal_ofReal δ.2)

/-- Coordinate permutation `(s, (x, y)) ↦ (x, y, s)` as a homeomorphism between
$\mathbb{R}_{\ge 0} \times (S \times S)$ and $S \times S \times \mathbb{R}_{\ge 0}$. -/
def timeFirstSwapHomeomorph (S : Type*) [TopologicalSpace S] :
    (ℝ≥0 × (S × S)) ≃ₜ (S × S × ℝ≥0) :=
  (Homeomorph.prodComm ℝ≥0 (S × S)).trans (Homeomorph.prodAssoc S S ℝ≥0)

/-- Coordinate permutation `(s, (x, y)) ↦ (x, y, s)` as a measurable equivalence. -/
def timeFirstSwapMeasurableEquiv (S : Type*) [MeasurableSpace S] :
    (ℝ≥0 × (S × S)) ≃ᵐ (S × S × ℝ≥0) :=
  (MeasurableEquiv.prodComm).trans (MeasurableEquiv.prodAssoc)

@[simp] theorem timeFirstSwapMeasurableEquiv_apply {S : Type*} [MeasurableSpace S]
    (q : ℝ≥0 × (S × S)) :
    timeFirstSwapMeasurableEquiv S q = (q.2.1, q.2.2, q.1) := rfl

@[simp] theorem timeFirstSwapMeasurableEquiv_symm_apply {S : Type*} [MeasurableSpace S]
    (z : S × S × ℝ≥0) :
    (timeFirstSwapMeasurableEquiv S).symm z = (z.2.2, (z.1, z.2.1)) := rfl

/-- Markov kernel $\mathbb{R}_{\ge 0} \to \mathcal{P}(S \times S)$ associated with a measurable
rate control $\eta$. -/
noncomputable def rateControlKernel {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η) :
    Kernel ℝ≥0 (S × S) where
  toFun s := (η s : Measure (S × S))
  measurable' := measurable_subtype_coe.comp hη

@[simp] theorem rateControlKernel_apply {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η) (s : ℝ≥0) :
    rateControlKernel η hη s = (η s : Measure (S × S)) := rfl

instance instIsMarkovKernelRateControlKernel {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η) :
    IsMarkovKernel (rateControlKernel η hη) :=
  ⟨fun s ↦ (η s).prop⟩

/-- Discounted joint probability measure $\hat\gamma \in \mathcal{P}(S \times S \times
\mathbb{R}_{\ge 0})$ induced by a measurable rate control $\eta$, characterized by
$\hat\gamma(\{x\} \times \{y\} \times [0, t]) = \int_0^t e^{-s} \eta(s)(x, y)\,ds$. -/
noncomputable def discountedControlProb {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η) :
    ProbabilityMeasure (S × S × ℝ≥0) :=
  ⟨(expNegMeasure ⊗ₘ rateControlKernel η hη).map (timeFirstSwapMeasurableEquiv S),
    (Measure.isProbabilityMeasure_map_iff
      (timeFirstSwapMeasurableEquiv S).measurable.aemeasurable).mpr inferInstance⟩

/-- Measurability of the reference semidirect-product control
$s \mapsto \eta_{(1)}(s) \otimes G(M(s))$ along a continuous state trajectory $M$. -/
theorem isMeasurableRateControl_semiDirect {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) (M : C(ℝ≥0, ProbabilityMeasure S)) :
    IsMeasurableRateControl
      (fun s : ℝ ↦ semiDirectProb (fstProb (η s)) (G (M (Real.toNNReal s))) (hG _)) := by
  have ⟨L_G, hLG⟩ := hLip
  refine measurable_iff_forall_probMass.mpr fun p ↦ ?_
  simp only [probMass_semiDirectProb, Real.toNNReal_coe]
  exact (((measurable_iff_forall_probMass.mp measurable_fstProb) p.1).comp hη).mul
    (((hLG.continuous_apply p.1 p.2).comp M.continuous).measurable)

/-- Discounted reference probability measure $\hat\theta \in \mathcal{P}(S \times S \times
\mathbb{R}_{\ge 0})$ associated with $(G, \eta, M)$, characterized by
$\hat\theta(\{x\} \times \{y\} \times [0, t]) = \int_0^t e^{-s} \eta_{(1)}(s)(x) G(M(s))_{x,y}\,ds$.
-/
noncomputable def discountedRefProb {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (η : ℝ → ProbabilityMeasure (S × S))
    (hη : IsMeasurableRateControl η) (M : C(ℝ≥0, ProbabilityMeasure S)) :
    ProbabilityMeasure (S × S × ℝ≥0) :=
  discountedControlProb
    (fun s : ℝ ↦ semiDirectProb (fstProb (η s)) (G (M (Real.toNNReal s))) (hG _))
    (isMeasurableRateControl_semiDirect hG hLip hη M)

/-- The third coordinate marginal of `discountedControlProb η hη` is `expNegProb`. -/
@[simp] theorem marginal3Prob_discountedControlProb {S : Type*} [MeasurableSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η) :
    marginal3Prob (discountedControlProb η hη) = expNegProb := by
  apply ProbabilityMeasure.toMeasure_injective
  let e := timeFirstSwapMeasurableEquiv S
  change (((expNegMeasure ⊗ₘ rateControlKernel η hη).map e).map Prod.snd).map Prod.snd =
    expNegMeasure
  rw [Measure.map_map measurable_snd e.measurable,
    Measure.map_map measurable_snd (measurable_snd.comp e.measurable)]
  have hcomp : (Prod.snd ∘ Prod.snd ∘ ⇑e) = Prod.fst := rfl
  rw [hcomp]
  exact Measure.fst_compProd expNegMeasure (rateControlKernel η hη)

@[simp] theorem marginal3Prob_discountedRefProb {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (η : ℝ → ProbabilityMeasure (S × S))
    (hη : IsMeasurableRateControl η) (M : C(ℝ≥0, ProbabilityMeasure S)) :
    marginal3Prob (discountedRefProb G hG hLip η hη M) = expNegProb :=
  marginal3Prob_discountedControlProb _ _

private theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  calc klDiv μ ν
      = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
          rw [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- **Chain-rule identity for discounted control measures**: the relative entropy
$R(\hat\gamma \| \hat\theta)$ equals `rateControlCost G hG η M`. -/
theorem klDiv_discountedControlProb_discountedRefProb {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (η : ℝ → ProbabilityMeasure (S × S))
    (hη : IsMeasurableRateControl η) (M : C(ℝ≥0, ProbabilityMeasure S)) :
    klDiv (discountedControlProb η hη : Measure (S × S × ℝ≥0))
      (discountedRefProb G hG hLip η hη M : Measure (S × S × ℝ≥0)) =
      rateControlCost G hG η M := by
  change klDiv ((expNegMeasure ⊗ₘ rateControlKernel η hη).map (timeFirstSwapMeasurableEquiv S))
    ((expNegMeasure ⊗ₘ rateControlKernel _ _).map (timeFirstSwapMeasurableEquiv S)) = _
  rw [klDiv_map_measurableEquiv, TauCeti.klDiv_compProd_right,
    lintegral_expNegMeasure (Kernel.measurable_klDiv _ _), rateControlCost_eq_joint_lintegral]
  refine setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
  simp only [rateControlKernel_apply]
  rw [Real.coe_toNNReal s hs]

/-- Integral formula on $\{x\} \times \{y\} \times [0, t]$ against `discountedControlProb`:
$\int_{\{x\} \times \{y\} \times [0, t]} g(s)\,d\hat\gamma =
\int_0^t e^{-s} \eta(s)(x, y) g(s)\,ds$. -/
theorem setIntegral_Iic_discountedControlProb {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η)
    (x y : S) (t : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    ∫ z in ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t),
      g z.2.2 ∂(discountedControlProb η hη : Measure (S × S × ℝ≥0)) =
      ∫ s in Set.Icc (0 : ℝ) t,
        Real.exp (-s) * probMass (η s) (x, y) * g (Real.toNNReal s) := by
  cases nonempty_fintype S
  let E : Set (S × S × ℝ≥0) := ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)
  have hE_meas : MeasurableSet E :=
    (measurableSet_singleton x).prod ((measurableSet_singleton y).prod measurableSet_Iic)
  let φ : S × S × ℝ≥0 → ℝ := E.indicator (fun z ↦ g z.2.2)
  have hφ_meas : StronglyMeasurable φ :=
    (hg.comp (continuous_snd.comp continuous_snd)).stronglyMeasurable.indicator hE_meas
  rw [← integral_indicator hE_meas]
  change ∫ z, φ z ∂((expNegMeasure ⊗ₘ rateControlKernel η hη).map
    (timeFirstSwapMeasurableEquiv S)) = _
  rw [integral_map (timeFirstSwapMeasurableEquiv S).measurable.aemeasurable
    hφ_meas.aestronglyMeasurable]
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hg.continuousOn
  have hB : ∀ q : ℝ≥0 × (S × S), |φ (timeFirstSwapMeasurableEquiv S q)| ≤ max B₀ 0 := fun q ↦ by
    dsimp [φ, E]
    by_cases hq : (q.2.1, q.2.2, q.1) ∈ ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)
    · rw [Set.indicator_of_mem hq]
      have hbq := hB₀ q.1 ⟨zero_le, hq.2.2⟩
      rw [Real.norm_eq_abs] at hbq
      exact hbq.trans (le_max_left B₀ 0)
    · rw [Set.indicator_of_notMem hq, abs_zero]
      exact le_max_right B₀ 0
  have hint_comp : Integrable (fun q ↦ φ (timeFirstSwapMeasurableEquiv S q))
      (expNegMeasure ⊗ₘ rateControlKernel η hη) :=
    ⟨(hφ_meas.comp_measurable (timeFirstSwapMeasurableEquiv S).measurable).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := max B₀ 0) (Eventually.of_forall hB)⟩
  rw [Measure.integral_compProd hint_comp]
  have hinner : ∀ s : ℝ≥0,
      ∫ p : S × S, φ (timeFirstSwapMeasurableEquiv S (s, p)) ∂rateControlKernel η hη s =
        if s ≤ t then probMass (η s) (x, y) * g s else 0 := fun s ↦ by
    change ∫ p : S × S, φ (p.1, p.2, s) ∂(η s : Measure (S × S)) = _
    rw [integral_probMeasure_eq_sum]
    by_cases hst : s ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h, Finset.sum_eq_single (x, y)]
      · have hmem : (x, y, s) ∈ E := ⟨rfl, rfl, hst⟩
        simp [φ, E, hmem]
      · intro p _ hp
        have hnot : (p.1, p.2, s) ∉ E := fun h ↦ hp (Prod.ext h.1 h.2.1)
        simp [φ, hnot]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : (p.1, p.2, s) ∉ E := fun h ↦ hst h.2.2
      simp [φ, hnot]
  simp_rw [hinner]
  let ψ : ℝ≥0 → ℝ := (Set.Iic t).indicator (fun s : ℝ≥0 ↦ probMass (η s) (x, y) * g s)
  have hψ_eq : (fun s : ℝ≥0 ↦ if s ≤ t then probMass (η s) (x, y) * g s else 0) = ψ := by
    ext s; simp [ψ, Set.indicator_apply]
  have hψ_meas : Measurable ψ :=
    ((((measurable_iff_forall_probMass.mp measurable_id) (x, y)).comp hη).mul
      hg.measurable).indicator measurableSet_Iic
  rw [hψ_eq]
  change ∫ s : ℝ≥0, ψ s ∂((volume.restrict (Set.Ici (0 : ℝ))).withDensity
    (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-r)))).map Real.toNNReal = _
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hψ_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_exp_neg_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∀ r ∈ Set.Ici (0 : ℝ),
      (ENNReal.ofReal (Real.exp (-r))).toReal • ψ (Real.toNNReal r) =
        (Set.Icc (0 : ℝ) t).indicator
          (fun s : ℝ ↦ Real.exp (-s) * probMass (η s) (x, y) * g (Real.toNNReal s)) r := by
    intro r hr
    rw [ENNReal.toReal_ofReal (Real.exp_pos (-r)).le, smul_eq_mul]
    have hmem : Real.toNNReal r ∈ Set.Iic t ↔ r ∈ Set.Icc (0 : ℝ) t :=
      ⟨fun h ↦ ⟨hr, Real.toNNReal_le_iff_le_coe.mp h⟩,
        fun h ↦ Real.toNNReal_le_iff_le_coe.mpr h.2⟩
    by_cases hrt : r ∈ Set.Icc (0 : ℝ) t
    · rw [Set.indicator_of_mem hrt]; dsimp [ψ]
      rw [Set.indicator_of_mem (hmem.mpr hrt), Real.coe_toNNReal r hr, mul_assoc]
    · rw [Set.indicator_of_notMem hrt]; dsimp [ψ]
      rw [Set.indicator_of_notMem (mt hmem.mp hrt), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict_of_subset Set.Icc_subset_Ici_self]

/-- Evaluation of `discountedControlProb` on $\{x\} \times \{y\} \times [0, t]$. -/
theorem measureReal_Iic_discountedControlProb {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η) (x y : S) (t : ℝ≥0) :
    (discountedControlProb η hη : Measure (S × S × ℝ≥0)).real
      (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)) =
      ∫ s in Set.Icc (0 : ℝ) t, Real.exp (-s) * probMass (η s) (x, y) := by
  simpa [setIntegral_const] using
    setIntegral_Iic_discountedControlProb η hη x y t (g := fun _ ↦ (1 : ℝ)) continuous_const

/-- Evaluation of `discountedRefProb` on $\{x\} \times \{y\} \times [0, t]$. -/
theorem measureReal_Iic_discountedRefProb {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (η : ℝ → ProbabilityMeasure (S × S))
    (hη : IsMeasurableRateControl η) (M : C(ℝ≥0, ProbabilityMeasure S)) (x y : S) (t : ℝ≥0) :
    (discountedRefProb G hG hLip η hη M : Measure (S × S × ℝ≥0)).real
      (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)) =
      ∫ s in Set.Icc (0 : ℝ) t,
        Real.exp (-s) * (probMass (fstProb (η s)) x * G (M (Real.toNNReal s)) x y) := by
  simpa [discountedRefProb, mul_assoc] using
    measureReal_Iic_discountedControlProb
      (fun s : ℝ ↦ semiDirectProb (fstProb (η s)) (G (M (Real.toNNReal s))) (hG _))
      (isMeasurableRateControl_semiDirect hG hLip hη M) x y t

/-! ### 2. Tightness and Prokhorov Compactness for Discounted Measures -/

/-- The family of all probability measures on $S \times S \times \mathbb{R}_{\ge 0}$ whose third
marginal equals `expNegProb` is compact (by Prokhorov's theorem and continuity of `marginal3Prob`).
-/
theorem isCompact_setOf_marginal3Prob_eq_expNegProb (S : Type*) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] :
    IsCompact {γ : ProbabilityMeasure (S × S × ℝ≥0) | marginal3Prob γ = expNegProb} := by
  let Tset : Set (ProbabilityMeasure (S × S × ℝ≥0)) := {γ | marginal3Prob γ = expNegProb}
  have hclosed : IsClosed Tset :=
    isClosed_eq (continuous_sndProb.comp continuous_sndProb) continuous_const
  have htight : IsTightMeasureSet
      {((γ : ProbabilityMeasure (S × S × ℝ≥0)) : Measure (S × S × ℝ≥0)) | γ ∈ Tset} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε1 : 1 ≤ ε
    · refine ⟨∅, isCompact_empty, ?_⟩
      rintro _ ⟨γ, _, rfl⟩
      exact prob_le_one.trans hε1
    · push Not at hε1
      have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' (hε1.trans_le le_top).ne
      let R : ℝ≥0 := Real.toNNReal (-Real.log ε.toReal)
      let K : Set (S × S × ℝ≥0) := Set.univ ×ˢ (Set.univ ×ˢ Set.Icc 0 R)
      refine ⟨K, isCompact_univ.prod (isCompact_univ.prod isCompact_Icc), ?_⟩
      rintro _ ⟨γ, hγ : marginal3Prob γ = expNegProb, rfl⟩
      have hcompl : Kᶜ = (Prod.snd ∘ Prod.snd) ⁻¹' (Set.Iic R)ᶜ := by
        ext ⟨a, b, s⟩; simp [K, zero_le]
      have hmap : ((γ : Measure (S × S × ℝ≥0)).map Prod.snd).map Prod.snd = expNegMeasure :=
        congrArg ProbabilityMeasure.toMeasure hγ
      have hR_ge : -Real.log ε.toReal ≤ (R : ℝ) := le_max_left _ 0
      have hexp_le : Real.exp (-(R : ℝ)) ≤ ε.toReal :=
        (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hε_real)
      rw [hcompl, ← Measure.map_apply (measurable_snd.comp measurable_snd) measurableSet_Iic.compl,
        ← Measure.map_map measurable_snd measurable_snd, hmap, expNegMeasure_compl_Iic]
      exact (ENNReal.ofReal_le_ofReal hexp_le).trans_eq
        (ENNReal.ofReal_toReal (hε1.trans_le le_top).ne)
  exact (isCompact_closure_of_isTightMeasureSet (E := S × S × ℝ≥0) htight).of_isClosed_subset
    hclosed subset_closure

/-! ### 3. Equicontinuity and Arzelà–Ascoli Compactness of Controlled Paths -/

/-- Every trajectory $M \in C(\mathbb{R}_{\ge 0}, \mathcal{P}(S))$ solving `SolvesRateControl m η M`
under a measurable control $\eta$ is $2$-Lipschitz in `l1Dist`. -/
theorem SolvesRateControl.l1Dist_le_two_mul {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {m : ProbabilityMeasure S}
    {η : ℝ → ProbabilityMeasure (S × S)} (hη : IsMeasurableRateControl η)
    {M : C(ℝ≥0, ProbabilityMeasure S)} (hM : SolvesRateControl m η M) (s t : ℝ≥0) :
    l1Dist (M t) (M s) ≤ 2 * |(t : ℝ) - s| := by
  have hle_case : ∀ u v : ℝ≥0, u ≤ v → l1Dist (M v) (M u) ≤ 2 * ((v : ℝ) - u) := by
    intro u v huv
    have huv_r : (u : ℝ) ≤ v := huv
    have hunion : Set.Icc (0 : ℝ) v = Set.Icc (0 : ℝ) u ∪ Set.Ioc (u : ℝ) v :=
      (Set.Icc_union_Ioc_eq_Icc u.2 huv_r).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) u) (Set.Ioc (u : ℝ) v) :=
      Set.disjoint_left.mpr fun r hr1 hr2 ↦ hr2.1.not_ge hr1.2
    have hsub_Ioc : Set.Ioc (u : ℝ) v ⊆ Set.Icc (0 : ℝ) v :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left u.2)
    have hint_η : ∀ x : S, IntegrableOn (fun r ↦ probMass (fstProb (η r)) x) (Set.Ioc (u : ℝ) v) :=
      fun x ↦ (hη.integrableOn_fstProb_Icc x v.2).mono_set hsub_Ioc
    have hint_M : ∀ x : S,
        IntegrableOn (fun r ↦ probMass (M (Real.toNNReal r)) x) (Set.Ioc (u : ℝ) v) := fun x ↦
      (((continuous_probMass x).comp
        (M.continuous.comp continuous_real_toNNReal)).integrableOn_Icc).mono_set hsub_Ioc
    have hcoord : ∀ x : S,
        |probMass (M v) x - probMass (M u) x| ≤
          (∫ r in Set.Ioc (u : ℝ) v, probMass (fstProb (η r)) x) +
            ∫ r in Set.Ioc (u : ℝ) v, probMass (M (Real.toNNReal r)) x := by
      intro x
      have h1 : (∫ r in Set.Icc (0 : ℝ) v, probMass (fstProb (η r)) x) =
          (∫ r in Set.Icc (0 : ℝ) u, probMass (fstProb (η r)) x) +
            ∫ r in Set.Ioc (u : ℝ) v, probMass (fstProb (η r)) x := by
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj measurableSet_Ioc
          (hη.integrableOn_fstProb_Icc x u.2) (hint_η x)
      have h2 : (∫ r in Set.Icc (0 : ℝ) v, probMass (M (Real.toNNReal r)) x) =
          (∫ r in Set.Icc (0 : ℝ) u, probMass (M (Real.toNNReal r)) x) +
            ∫ r in Set.Ioc (u : ℝ) v, probMass (M (Real.toNNReal r)) x := by
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj measurableSet_Ioc
          (((continuous_probMass x).comp
            (M.continuous.comp continuous_real_toNNReal)).integrableOn_Icc) (hint_M x)
      have hdiff : probMass (M v) x - probMass (M u) x =
          -(∫ r in Set.Ioc (u : ℝ) v, probMass (fstProb (η r)) x) +
            ∫ r in Set.Ioc (u : ℝ) v, probMass (M (Real.toNNReal r)) x := by
        linarith [hM v x, hM u x, h1, h2]
      have hnn1 : 0 ≤ ∫ r in Set.Ioc (u : ℝ) v, probMass (fstProb (η r)) x :=
        setIntegral_nonneg measurableSet_Ioc fun r _ ↦ probMass_nonneg _ x
      have hnn2 : 0 ≤ ∫ r in Set.Ioc (u : ℝ) v, probMass (M (Real.toNNReal r)) x :=
        setIntegral_nonneg measurableSet_Ioc fun r _ ↦ probMass_nonneg _ x
      rw [hdiff]
      exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg hnn1, abs_of_nonneg hnn2])
    rw [l1Dist_eq_sum]
    calc ∑ x : S, |probMass (M v) x - probMass (M u) x|
        ≤ ∑ x : S, ((∫ r in Set.Ioc (u : ℝ) v, probMass (fstProb (η r)) x) +
            ∫ r in Set.Ioc (u : ℝ) v, probMass (M (Real.toNNReal r)) x) :=
          Finset.sum_le_sum fun x _ ↦ hcoord x
      _ = (∫ r in Set.Ioc (u : ℝ) v, ∑ x : S, probMass (fstProb (η r)) x) +
            ∫ r in Set.Ioc (u : ℝ) v, ∑ x : S, probMass (M (Real.toNNReal r)) x := by
          rw [Finset.sum_add_distrib,
            ← integral_finset_sum Finset.univ (fun x _ ↦ hint_η x),
            ← integral_finset_sum Finset.univ (fun x _ ↦ hint_M x)]
      _ = 2 * ((v : ℝ) - u) := by
          simp_rw [sum_probMass]
          simp [Real.volume_real_Ioc_of_le huv_r]
          ring
  rcases le_total s t with hst | hts
  · have hst_r : (s : ℝ) ≤ t := hst
    rw [abs_of_nonneg (sub_nonneg.mpr hst_r)]
    exact hle_case s t hst
  · have hts_r : (t : ℝ) ≤ s := hts
    rw [l1Dist_comm, abs_sub_comm (t : ℝ) s, abs_of_nonneg (sub_nonneg.mpr hts_r)]
    exact hle_case t s hts

private noncomputable def continuousMapProbSimplexHomeomorph (D : Type*) [Fintype D]
    [TopologicalSpace D] [DiscreteTopology D] [MeasurableSpace D] [BorelSpace D] :
    C(ℝ≥0, probSimplex D) ≃ₜ C(ℝ≥0, ProbabilityMeasure D) where
  toFun G := (⟨(probSimplexHomeomorph D).symm, (probSimplexHomeomorph D).symm.continuous⟩ :
    C(probSimplex D, ProbabilityMeasure D)).comp G
  invFun F := (⟨probSimplexHomeomorph D, (probSimplexHomeomorph D).continuous⟩ :
    C(ProbabilityMeasure D, probSimplex D)).comp F
  left_inv G := by ext1 t; exact (probSimplexHomeomorph D).apply_symm_apply (G t)
  right_inv F := by ext1 t; exact (probSimplexHomeomorph D).symm_apply_apply (F t)
  continuous_toFun := ContinuousMap.continuous_postcomp _
  continuous_invFun := ContinuousMap.continuous_postcomp _

/-- By the Arzelà–Ascoli theorem, the family of `l1Dist`-$2$-Lipschitz paths in
$C(\mathbb{R}_{\ge 0}, \mathcal{P}(D))$ on a finite discrete Borel space $D$ is compact in the
compact-open topology. -/
theorem isCompact_l1LipschitzTwo_continuousMap (D : Type*) [Fintype D] [TopologicalSpace D]
    [DiscreteTopology D] [MeasurableSpace D] [BorelSpace D] :
    IsCompact {F : C(ℝ≥0, ProbabilityMeasure D) |
      ∀ s t : ℝ≥0, l1Dist (F t) (F s) ≤ 2 * |(t : ℝ) - s|} := by
  have : CompactSpace (probSimplex D) :=
    isCompact_iff_compactSpace.mp (isCompact_probSimplex D)
  let L1simp : Set C(ℝ≥0, probSimplex D) :=
    {G | ∀ s t : ℝ≥0, l1Norm ((G t).1 - (G s).1) ≤ 2 * |(t : ℝ) - s|}
  have himg : ContinuousMap.toFun '' L1simp =
      {g : ℝ≥0 → probSimplex D |
        ∀ s t : ℝ≥0, l1Norm ((g t).1 - (g s).1) ≤ 2 * |(t : ℝ) - s|} := by
    ext g
    refine ⟨fun ⟨G, hG, hGg⟩ ↦ hGg ▸ hG, fun hg ↦ ?_⟩
    refine ⟨⟨g, Metric.continuous_iff.mpr fun s ε hε ↦ ⟨ε / 3, by linarith, fun t hts ↦ ?_⟩⟩,
      hg, rfl⟩
    have hd : |(t : ℝ) - s| = dist t s := rfl
    have hle : dist (g t) (g s) ≤ l1Norm ((g t).1 - (g s).1) := norm_le_l1Norm ((g t).1 - (g s).1)
    linarith [hg s t, hd, hle]
  have hclosed_pi : IsClosed
      {g : ℝ≥0 → probSimplex D |
        ∀ s t : ℝ≥0, l1Norm ((g t).1 - (g s).1) ≤ 2 * |(t : ℝ) - s|} := by
    have heq : {g : ℝ≥0 → probSimplex D |
          ∀ s t : ℝ≥0, l1Norm ((g t).1 - (g s).1) ≤ 2 * |(t : ℝ) - s|} =
        ⋂ (s : ℝ≥0) (t : ℝ≥0), {g | l1Norm ((g t).1 - (g s).1) ≤ 2 * |(t : ℝ) - s|} := by
      ext g; simp
    rw [heq]
    refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    simp_rw [l1Norm_def, Pi.sub_apply]
    have hct : Continuous (fun g : ℝ≥0 → probSimplex D ↦ (g t).1) :=
      continuous_subtype_val.comp (continuous_apply t)
    have hcs : Continuous (fun g : ℝ≥0 → probSimplex D ↦ (g s).1) :=
      continuous_subtype_val.comp (continuous_apply s)
    exact continuous_sum_finset Finset.univ fun x _ ↦
      (((continuous_apply x).comp hct).sub ((continuous_apply x).comp hcs)).abs
  have hcomp_pi : IsCompact (ContinuousMap.toFun '' L1simp) := by
    rw [himg]; exact hclosed_pi.isCompact
  have hequi : Equicontinuous ((↑) : L1simp → ℝ≥0 → probSimplex D) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / 3, by linarith, fun t hts ⟨G, hG⟩ ↦ ?_⟩
    change dist (G s) (G t) < ε
    have hd : |(s : ℝ) - t| = dist t s := by rw [abs_sub_comm]; rfl
    have hle : dist (G s) (G t) ≤ l1Norm ((G s).1 - (G t).1) :=
      norm_le_l1Norm ((G s).1 - (G t).1)
    linarith [hG t s, hd, hle]
  have hcomp_simp : IsCompact L1simp :=
    ArzelaAscoli.isCompact_of_equicontinuous L1simp hcomp_pi hequi
  let Φ := continuousMapProbSimplexHomeomorph D
  have htarget_eq : {F : C(ℝ≥0, ProbabilityMeasure D) |
        ∀ s t : ℝ≥0, l1Dist (F t) (F s) ≤ 2 * |(t : ℝ) - s|} = Φ '' L1simp := by
    ext F
    refine ⟨fun hF ↦ ⟨Φ.symm F, fun s t ↦ hF s t, Φ.apply_symm_apply F⟩,
      fun ⟨G, hG, hGF⟩ s t ↦ ?_⟩
    subst hGF
    have hvec : ∀ r : ℝ≥0, probVec (Φ G r) = (G r).1 := fun r ↦
      congrArg Subtype.val ((probSimplexHomeomorph D).apply_symm_apply (G r))
    rw [l1Dist_def, hvec t, hvec s]
    exact hG s t
  rw [htarget_eq]
  exact hcomp_simp.image Φ.continuous

private theorem firstCountableTopology_continuousMap_prob (D : Type*) [Finite D]
    [TopologicalSpace D] [DiscreteTopology D] [MeasurableSpace D] [BorelSpace D] :
    FirstCountableTopology C(ℝ≥0, ProbabilityMeasure D) := by
  cases nonempty_fintype D
  have : FirstCountableTopology C(ℝ≥0, probSimplex D) :=
    UniformSpace.firstCountableTopology C(ℝ≥0, probSimplex D)
  exact (continuousMapProbSimplexHomeomorph D).symm.isInducing.firstCountableTopology

/-! ### 4. Disintegration, Cutoff Convergence, and Level-Set Compactness -/

/-- Disintegration control $\hat\eta : \mathbb{R} \to \mathcal{P}(S \times S)$ obtained from a
discounted joint probability measure $\hat\gamma \in \mathcal{P}(S \times S \times
\mathbb{R}_{\ge 0})$ via regular conditional distribution along its third coordinate. -/
noncomputable def disintegrateDiscountedControl {S : Type*} [Nonempty S] [MeasurableSpace S]
    [StandardBorelSpace S] (γ : ProbabilityMeasure (S × S × ℝ≥0)) (r : ℝ) :
    ProbabilityMeasure (S × S) :=
  ⟨(((γ : Measure (S × S × ℝ≥0)).map
      (timeFirstSwapMeasurableEquiv S).symm).condKernel (Real.toNNReal r)),
    inferInstance⟩

theorem isMeasurableRateControl_disintegrateDiscountedControl {S : Type*} [Nonempty S]
    [MeasurableSpace S] [StandardBorelSpace S] (γ : ProbabilityMeasure (S × S × ℝ≥0)) :
    IsMeasurableRateControl (disintegrateDiscountedControl γ) := by
  have heq : (fun s : ℝ≥0 ↦ disintegrateDiscountedControl γ s) =
      fun s : ℝ≥0 ↦ ⟨(((γ : Measure (S × S × ℝ≥0)).map
        (timeFirstSwapMeasurableEquiv S).symm).condKernel s), inferInstance⟩ := by
    ext1 s
    apply ProbabilityMeasure.toMeasure_injective
    simp [disintegrateDiscountedControl]
  rw [isMeasurableRateControl_def, heq]
  exact Measurable.subtype_mk (Kernel.measurable _)

/-- **Exact disintegration recovery**: whenever $\hat\gamma_{(3)} = e^{-s}\,ds$, reconstructing the
discounted joint probability measure from `disintegrateDiscountedControl γ` recovers $\hat\gamma$
identically. -/
theorem discountedControlProb_disintegrateDiscountedControl {S : Type*} [Nonempty S]
    [MeasurableSpace S] [StandardBorelSpace S] {γ : ProbabilityMeasure (S × S × ℝ≥0)}
    (hγ : marginal3Prob γ = expNegProb) :
    discountedControlProb (disintegrateDiscountedControl γ)
      (isMeasurableRateControl_disintegrateDiscountedControl γ) = γ := by
  apply ProbabilityMeasure.toMeasure_injective
  let ρ : Measure (ℝ≥0 × (S × S)) :=
    (γ : Measure (S × S × ℝ≥0)).map (timeFirstSwapMeasurableEquiv S).symm
  have hfst : ρ.fst = expNegMeasure := by
    have hcomp : Prod.fst ∘ ⇑(timeFirstSwapMeasurableEquiv S).symm = Prod.snd ∘ Prod.snd := rfl
    rw [Measure.fst, Measure.map_map measurable_fst
      (timeFirstSwapMeasurableEquiv S).symm.measurable, hcomp,
      ← Measure.map_map measurable_snd measurable_snd]
    exact congrArg ProbabilityMeasure.toMeasure hγ
  have hker : rateControlKernel (disintegrateDiscountedControl γ)
      (isMeasurableRateControl_disintegrateDiscountedControl γ) = ρ.condKernel := by
    ext s : 1
    simp [rateControlKernel, disintegrateDiscountedControl, ρ]
  change (expNegMeasure ⊗ₘ rateControlKernel (disintegrateDiscountedControl γ)
    (isMeasurableRateControl_disintegrateDiscountedControl γ)).map
    (timeFirstSwapMeasurableEquiv S) = (γ : Measure (S × S × ℝ≥0))
  rw [hker, ← hfst, Measure.disintegrate ρ]
  dsimp [ρ]
  rw [Measure.map_map (timeFirstSwapMeasurableEquiv S).measurable
    (timeFirstSwapMeasurableEquiv S).symm.measurable]
  simp

/-- Extensionality for probability measures on $S \times S \times \mathbb{R}_{\ge 0}$ from
agreement on all cylinder intervals $\{x\} \times \{y\} \times [0, t]$. -/
theorem ext_probabilityMeasure_triple_Iic {S : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {μ ν : ProbabilityMeasure (S × S × ℝ≥0)}
    (h : ∀ (x y : S) (t : ℝ≥0),
      (μ : Measure (S × S × ℝ≥0)).real (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)) =
        (ν : Measure (S × S × ℝ≥0)).real (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) :
    μ = ν := by
  refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq μ ν fun E hE ↦ ?_
  let sliceMeas (ρ : Measure (S × S × ℝ≥0)) (x y : S) : Measure ℝ≥0 :=
    (ρ.restrict (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.univ))).map (Prod.snd ∘ Prod.snd)
  have hslice_apply : ∀ (ρ : Measure (S × S × ℝ≥0)) (x y : S) {B : Set ℝ≥0},
      MeasurableSet B → sliceMeas ρ x y B = ρ (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ B)) := by
    intro ρ x y B hB
    dsimp only [sliceMeas]
    rw [Measure.map_apply (measurable_snd.comp measurable_snd) hB,
      Measure.restrict_apply ((measurable_snd.comp measurable_snd) hB)]
    congr 1; ext ⟨a, b, s⟩; simp [and_assoc, and_comm]
  have hslice_eq : ∀ x y : S, sliceMeas (μ : Measure _) x y = sliceMeas (ν : Measure _) x y := by
    intro x y
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    rw [hslice_apply _ x y measurableSet_Iic, hslice_apply _ x y measurableSet_Iic]
    have hμ_eq : ENNReal.ofReal
        ((μ : Measure (S × S × ℝ≥0)).real (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) =
        (μ : Measure (S × S × ℝ≥0)) (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)) :=
      ENNReal.ofReal_toReal (measure_ne_top (μ : Measure (S × S × ℝ≥0)) _)
    have hν_eq : ENNReal.ofReal
        ((ν : Measure (S × S × ℝ≥0)).real (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) =
        (ν : Measure (S × S × ℝ≥0)) (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)) :=
      ENNReal.ofReal_toReal (measure_ne_top (ν : Measure (S × S × ℝ≥0)) _)
    rw [← hμ_eq, ← hν_eq, h x y t]
  let fiber (x y : S) : Set ℝ≥0 := {s : ℝ≥0 | (x, y, s) ∈ E}
  have hfiber_meas : ∀ x y : S, MeasurableSet (fiber x y) := fun x y ↦
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hE
  let piece (p : S × S) : Set (S × S × ℝ≥0) :=
    ({p.1} : Set S) ×ˢ (({p.2} : Set S) ×ˢ fiber p.1 p.2)
  have hpiece_meas : ∀ p : S × S, MeasurableSet (piece p) := fun p ↦
    (measurableSet_singleton p.1).prod ((measurableSet_singleton p.2).prod (hfiber_meas p.1 p.2))
  have hdisj : Pairwise (fun p₁ p₂ ↦ Disjoint (piece p₁) (piece p₂)) := fun p₁ p₂ hp ↦
    Set.disjoint_left.mpr fun ⟨_, _, _⟩ h1 h2 ↦
      hp (Prod.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1))
  have hunion : E = ⋃ p : S × S, piece p := by
    ext ⟨a, b, s⟩
    simp only [Set.mem_iUnion, piece, Set.mem_prod, Set.mem_singleton_iff, fiber, Set.mem_ofPred_eq]
    exact ⟨fun hm ↦ ⟨(a, b), rfl, rfl, hm⟩, fun ⟨⟨x, y⟩, hx, hy, hm⟩ ↦ by subst hx hy; exact hm⟩
  rw [hunion, measure_iUnion hdisj hpiece_meas, measure_iUnion hdisj hpiece_meas]
  refine tsum_congr fun p ↦ ?_
  dsimp [piece]
  rw [← hslice_apply _ p.1 p.2 (hfiber_meas p.1 p.2),
    ← hslice_apply _ p.1 p.2 (hfiber_meas p.1 p.2), hslice_eq p.1 p.2]

private theorem tendsto_setIntegral_Iic_of_marginal3Prob_eq_expNeg {S : Type*} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {μs : ℕ → ProbabilityMeasure (S × S × ℝ≥0)} {μ : ProbabilityMeasure (S × S × ℝ≥0)}
    (htend : Tendsto μs atTop (𝓝 μ)) (hmarg : ∀ n : ℕ, marginal3Prob (μs n) = expNegProb)
    (x y : S) (t : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦
      ∫ z in ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t),
        g z.2.2 ∂(μs n : Measure (S × S × ℝ≥0)))
      atTop
      (𝓝 (∫ z in ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t),
        g z.2.2 ∂(μ : Measure (S × S × ℝ≥0)))) := by
  classical
  have hm3_cont : Continuous (marginal3Prob (S₁ := S) (S₂ := S) (S₃ := ℝ≥0)) :=
    continuous_sndProb.comp continuous_sndProb
  have hmarg_μ : marginal3Prob μ = expNegProb :=
    tendsto_nhds_unique (hm3_cont.continuousAt.tendsto.comp htend)
      ((tendsto_const_nhds (x := expNegProb)).congr fun n ↦ (hmarg n).symm)
  let gb : ℝ≥0 → ℝ := fun s ↦ g (min s (t + 1))
  have hgb_cont : Continuous gb := hg.comp (continuous_id.min continuous_const)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t + 1)).exists_bound_of_continuousOn
    hg.continuousOn
  let B : ℝ := max B₀ 0 + 1
  have hB_pos : 0 < B := by positivity
  have hgb_le : ∀ s : ℝ≥0, |gb s| ≤ B := fun s ↦ by
    have hb := hB₀ (min s (t + 1)) ⟨zero_le, min_le_right s (t + 1)⟩
    rw [Real.norm_eq_abs] at hb; dsimp [gb, B]; linarith [le_max_left B₀ 0]
  let E : Set (S × S × ℝ≥0) := ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)
  have hE_meas : MeasurableSet E :=
    (measurableSet_singleton x).prod ((measurableSet_singleton y).prod measurableSet_Iic)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ≥0 := ⟨min 1 (ε / (3 * B)), le_min zero_le_one (div_nonneg hε.le (by positivity))⟩
  have hδ_pos : (0 : ℝ) < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hBδ : B * (δ : ℝ) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
  let cut : ℝ≥0 → ℝ := fun s ↦ max 0 (min 1 (1 - ((s : ℝ) - t) / (δ : ℝ)))
  have hcut_cont : Continuous cut :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((NNReal.continuous_coe.sub continuous_const).div_const _)))
  let indP : S × S → ℝ := fun p ↦ if p = (x, y) then 1 else 0
  have hindP_cont : Continuous (fun z : S × S × ℝ≥0 ↦ indP (z.1, z.2.1)) :=
    (continuous_of_discreteTopology (f := indP)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  let φ_fun : S × S × ℝ≥0 → ℝ := fun z ↦ indP (z.1, z.2.1) * gb z.2.2 * cut z.2.2
  have hφ_cont : Continuous φ_fun :=
    (hindP_cont.mul (hgb_cont.comp (continuous_snd.comp continuous_snd))).mul
      (hcut_cont.comp (continuous_snd.comp continuous_snd))
  have hφ_bound : ∀ z, |φ_fun z| ≤ B := fun z ↦ by
    dsimp [φ_fun, indP, cut]
    have hcut0 : 0 ≤ max (0 : ℝ) (min 1 (1 - ((z.2.2 : ℝ) - t) / (δ : ℝ))) := le_max_left _ _
    have hcut1 : max (0 : ℝ) (min 1 (1 - ((z.2.2 : ℝ) - t) / (δ : ℝ))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    split_ifs
    · rw [one_mul, abs_mul, abs_of_nonneg hcut0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hcut1).trans (hgb_le z.2.2)
    · simp [hB_pos.le]
  let φ_bcf : (S × S × ℝ≥0) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨φ_fun, hφ_cont⟩ (2 * B) (fun z₁ z₂ ↦ by
      rw [Real.dist_eq]; change |φ_fun z₁ - φ_fun z₂| ≤ 2 * B
      exact (abs_sub _ _).trans (by linarith [hφ_bound z₁, hφ_bound z₂]))
  have happrox : ∀ ν : ProbabilityMeasure (S × S × ℝ≥0), marginal3Prob ν = expNegProb →
      |(∫ z in E, g z.2.2 ∂(ν : Measure (S × S × ℝ≥0))) -
        ∫ z, φ_bcf z ∂(ν : Measure (S × S × ℝ≥0))| ≤ B * (δ : ℝ) := by
    intro ν hν
    let F_tail : Set (S × S × ℝ≥0) := Set.univ ×ˢ (Set.univ ×ˢ Set.Ioc t (t + δ))
    have hF_meas : MeasurableSet F_tail :=
      MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Ioc)
    have hpt : ∀ z : S × S × ℝ≥0,
        |E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2) z - φ_bcf z| ≤
          F_tail.indicator (fun _ ↦ B) z := by
      rintro ⟨a, b, s⟩
      by_cases hab : (a, b) = (x, y)
      · rcases Prod.mk.inj hab.symm with ⟨rfl, rfl⟩
        by_cases hst : s ≤ t
        · have hmem : (x, y, s) ∈ E := ⟨rfl, rfl, hst⟩
          have hnotF : (x, y, s) ∉ F_tail := fun hf ↦ hf.2.2.1.not_ge hst
          have hgb_eq : gb s = g s := by
            dsimp [gb]; rw [min_eq_left (hst.trans (le_add_of_nonneg_right zero_le_one))]
          have hcut_eq : cut s = 1 := by
            dsimp [cut]; have hst_r : (s : ℝ) ≤ t := hst
            have hle0 : ((s : ℝ) - t) / (δ : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst_r) hδ_pos.le
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          change |E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2) (x, y, s) - φ_fun (x, y, s)| ≤ _
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnotF]
          simp [φ_fun, indP, hgb_eq, hcut_eq]
        · have hts : t < s := not_le.mp hst
          have hnotE : (x, y, s) ∉ E := fun he ↦ hst he.2.2
          by_cases hsδ : s ≤ t + δ
          · have hmemF : (x, y, s) ∈ F_tail := ⟨trivial, trivial, hts, hsδ⟩
            change |E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2) (x, y, s) - φ_fun (x, y, s)| ≤ _
            rw [Set.indicator_of_notMem hnotE, zero_sub, abs_neg, Set.indicator_of_mem hmemF]
            exact hφ_bound (x, y, s)
          · have hgt : t + δ < s := not_le.mp hsδ
            have hnotF : (x, y, s) ∉ F_tail := fun hf ↦ hsδ hf.2.2.2
            have hcut0 : cut s = 0 := by
              dsimp [cut]
              have hge1 : 1 ≤ ((s : ℝ) - t) / (δ : ℝ) := by
                rw [le_div_iff₀ hδ_pos]; have hgt_r : (t : ℝ) + δ < s := by exact_mod_cast hgt
                linarith
              rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            change |E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2) (x, y, s) - φ_fun (x, y, s)| ≤ _
            rw [Set.indicator_of_notMem hnotE, Set.indicator_of_notMem hnotF]
            simp [φ_fun, hcut0]
      · have hnotE : (a, b, s) ∉ E := fun he ↦ hab (Prod.ext he.1 he.2.1)
        change |E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2) (a, b, s) - φ_fun (a, b, s)| ≤ _
        rw [Set.indicator_of_notMem hnotE]
        simp only [φ_fun, indP, hab, ↓reduceIte, zero_mul, sub_zero, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hB_pos.le) _
    have hint_E : Integrable (E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2))
        (ν : Measure (S × S × ℝ≥0)) := by
      refine ⟨(hg.comp (continuous_snd.comp
        continuous_snd)).stronglyMeasurable.indicator hE_meas |>.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := B) (Eventually.of_forall fun z ↦ ?_)⟩
      rw [Real.norm_eq_abs]
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        have hmin : min z.2.2 (t + 1) = z.2.2 :=
          min_eq_left (hz.2.2.trans (le_add_of_nonneg_right zero_le_one))
        simpa [gb, hmin] using hgb_le z.2.2
      · rw [Set.indicator_of_notMem hz, abs_zero]; exact hB_pos.le
    have hint_φ : Integrable (fun z ↦ (φ_bcf z : ℝ)) (ν : Measure (S × S × ℝ≥0)) :=
      ⟨φ_bcf.continuous.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := B) (Eventually.of_forall hφ_bound)⟩
    rw [← integral_indicator hE_meas, ← integral_sub hint_E hint_φ, ← Real.norm_eq_abs]
    calc ‖∫ z, (E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2) z - φ_bcf z)
            ∂(ν : Measure (S × S × ℝ≥0))‖
        ≤ ∫ z, ‖E.indicator (fun w : S × S × ℝ≥0 ↦ g w.2.2) z - φ_bcf z‖
            ∂(ν : Measure (S × S × ℝ≥0)) := norm_integral_le_integral_norm _
      _ ≤ ∫ z, F_tail.indicator (fun _ ↦ B) z ∂(ν : Measure (S × S × ℝ≥0)) :=
          integral_mono (hint_E.sub hint_φ).norm ((integrable_const B).indicator hF_meas)
            (fun z ↦ by rw [Real.norm_eq_abs]; exact hpt z)
      _ = B * (ν : Measure (S × S × ℝ≥0)).real F_tail := by
          rw [integral_indicator hF_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ = B * expNegMeasure.real (Set.Ioc t (t + δ)) := by
          have hpre : F_tail = (Prod.snd ∘ Prod.snd) ⁻¹' Set.Ioc t (t + δ) := by
            ext ⟨a, b, s⟩; simp [F_tail]
          have hmap : ((ν : Measure (S × S × ℝ≥0)).map Prod.snd).map Prod.snd = expNegMeasure :=
            congrArg ProbabilityMeasure.toMeasure hν
          rw [hpre, ← map_measureReal_apply (measurable_snd.comp measurable_snd) measurableSet_Ioc,
            ← Measure.map_map measurable_snd measurable_snd, hmap]
      _ ≤ B * (δ : ℝ) := mul_le_mul_of_nonneg_left (expNegMeasure_real_Ioc_le t δ) hB_pos.le
  have htend_bcf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) φ_bcf
  rw [Metric.tendsto_atTop] at htend_bcf
  obtain ⟨N, hN⟩ := htend_bcf (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := happrox (μs n) (hmarg n)
  have h2 := happrox μ hmarg_μ
  have h3 : |(∫ z, φ_bcf z ∂(μs n : Measure _)) - ∫ z, φ_bcf z ∂(μ : Measure _)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  have htri : |(∫ z in E, g z.2.2 ∂(μs n : Measure _)) - ∫ z in E, g z.2.2 ∂(μ : Measure _)| ≤
      |(∫ z in E, g z.2.2 ∂(μs n : Measure _)) - ∫ z, φ_bcf z ∂(μs n : Measure _)| +
      |(∫ z, φ_bcf z ∂(μs n : Measure _)) - ∫ z, φ_bcf z ∂(μ : Measure _)| +
      |(∫ z, φ_bcf z ∂(μ : Measure _)) - ∫ z in E, g z.2.2 ∂(μ : Measure _)| := by
    have heq_sub : (∫ z in E, g z.2.2 ∂(μs n : Measure _)) - ∫ z in E, g z.2.2 ∂(μ : Measure _) =
        ((∫ z in E, g z.2.2 ∂(μs n : Measure _)) - ∫ z, φ_bcf z ∂(μs n : Measure _)) +
          ((∫ z, φ_bcf z ∂(μs n : Measure _)) - ∫ z, φ_bcf z ∂(μ : Measure _)) +
          ((∫ z, φ_bcf z ∂(μ : Measure _)) - ∫ z in E, g z.2.2 ∂(μ : Measure _)) := by ring
    rw [heq_sub]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (∫ z, φ_bcf z ∂(μ : Measure _))] at htri
  linarith

private theorem integrableOn_exp_neg_mul_probMass_Icc {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η) (p : S × S) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probMass (η s) p) (Set.Icc (0 : ℝ) t) := by
  cases nonempty_fintype S
  refine (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono'
    ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (hη.aestronglyMeasurable_on ((measurable_iff_forall_probMass.mp measurable_id) p)
        Set.Icc_subset_Ici_self measurableSet_Icc)) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)),
    abs_of_nonneg (probMass_nonneg (η s) p)]
  exact mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one (η s) p)

private theorem hasBalancedMarginalsAE_of_forall_integral_Icc_eq {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {η : ℝ → ProbabilityMeasure (S × S)}
    (hη : IsMeasurableRateControl η)
    (hbal_Icc : ∀ (x : S) (t : ℝ≥0),
      (∫ s in Set.Icc (0 : ℝ) t, Real.exp (-s) * probMass (fstProb (η s)) x) =
        ∫ s in Set.Icc (0 : ℝ) t, Real.exp (-s) * probMass (sndProb (η s)) x) :
    HasBalancedMarginalsAE η := by
  cases nonempty_fintype S
  have hcoord : ∀ x : S, ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))),
      probMass (fstProb (η s)) x = probMass (sndProb (η s)) x := by
    intro x
    let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
    let f₁ : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (Real.exp (-s) * probMass (fstProb (η (Real.toNNReal s))) x)
    let f₂ : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (Real.exp (-s) * probMass (sndProb (η (Real.toNNReal s))) x)
    have hf₁_meas : Measurable f₁ :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.mul
        (((measurable_iff_forall_probMass.mp measurable_fstProb) x).comp
          hη.measurable_comp_toNNReal))
    have hf₂_meas : Measurable f₂ :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.mul
        (((measurable_iff_forall_probMass.mp measurable_sndProb) x).comp
          hη.measurable_comp_toNNReal))
    have hfin₁ : IsFiniteMeasure ((μ₀.withDensity f₁).map Real.toNNReal) := by
      refine ⟨?_⟩
      rw [Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ,
        Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine (setLIntegral_mono measurable_exp_neg_ofReal fun s _ ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one _ _))).trans_lt ?_
      rw [lintegral_exp_neg_Ici]; exact ENNReal.one_lt_top
    have hwd_eq : (μ₀.withDensity f₁).map Real.toNNReal =
        (μ₀.withDensity f₂).map Real.toNNReal := by
      refine Measure.ext_of_Iic _ _ fun t ↦ ?_
      have hcalc : ∀ (g : ℝ → ProbabilityMeasure S)
          (hg : Measurable (fun s : ℝ≥0 ↦ probMass (g s) x)),
          ((μ₀.withDensity (fun s : ℝ ↦
            ENNReal.ofReal (Real.exp (-s) * probMass (g (Real.toNNReal s)) x))).map
              Real.toNNReal) (Set.Iic t) =
            ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) t, Real.exp (-s) * probMass (g s) x) := by
        intro g hg
        rw [Measure.map_apply continuous_real_toNNReal.measurable measurableSet_Iic,
          withDensity_apply _ (continuous_real_toNNReal.measurable measurableSet_Iic)]
        have hset : (volume.restrict (Set.Ici (0 : ℝ))).restrict (Real.toNNReal ⁻¹' Set.Iic t) =
            volume.restrict (Set.Icc (0 : ℝ) t) := by
          rw [Measure.restrict_restrict (continuous_real_toNNReal.measurable measurableSet_Iic)]
          congr 1; ext s
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Real.toNNReal_le_iff_le_coe.mp h1⟩,
            fun ⟨h1, h2⟩ ↦ ⟨Real.toNNReal_le_iff_le_coe.mpr h2, h1⟩⟩
        rw [hset]
        have hint_g : IntegrableOn (fun s ↦ Real.exp (-s) * probMass (g s) x)
            (Set.Icc (0 : ℝ) t) := by
          refine ⟨((Real.continuous_exp.comp continuous_neg).measurable.mul
            (hg.comp continuous_real_toNNReal.measurable)).aestronglyMeasurable.congr ?_,
            HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_⟩
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            change Real.exp (-s) * probMass (g (Real.toNNReal s : ℝ)) x = _
            rw [Real.coe_toNNReal s hs.1]
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)),
              abs_of_nonneg (probMass_nonneg _ _)]
            exact (mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one _ _)).trans
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
        have hlcongr : Set.EqOn
            (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s) * probMass (g (Real.toNNReal s)) x))
            (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s) * probMass (g s) x))
            (Set.Icc (0 : ℝ) t) := fun s hs ↦ by
          dsimp only
          rw [Real.coe_toNNReal s hs.1]
        rw [setLIntegral_congr_fun measurableSet_Icc hlcongr,
          ← ofReal_integral_eq_lintegral_ofReal hint_g
            (Eventually.of_forall fun s ↦
              mul_nonneg (Real.exp_pos (-s)).le (probMass_nonneg _ _))]
      rw [hcalc (fun r ↦ fstProb (η r))
          (((measurable_iff_forall_probMass.mp measurable_fstProb) x).comp hη),
        hcalc (fun r ↦ sndProb (η r))
          (((measurable_iff_forall_probMass.mp measurable_sndProb) x).comp hη),
        hbal_Icc x t]
    have hwd_real : μ₀.withDensity f₁ = μ₀.withDensity f₂ := by
      refine Measure.ext fun B hB ↦ ?_
      have h1 : ∀ f : ℝ → ℝ≥0∞,
          μ₀.withDensity f B =
            ((μ₀.withDensity f).map Real.toNNReal) (((↑) : ℝ≥0 → ℝ) ⁻¹' B) := fun f ↦ by
        rw [Measure.map_apply continuous_real_toNNReal.measurable
          (NNReal.continuous_coe.measurable hB),
          withDensity_apply _ hB,
          withDensity_apply _ (continuous_real_toNNReal.measurable
            (NNReal.continuous_coe.measurable hB)),
          Measure.restrict_restrict hB,
          Measure.restrict_restrict (continuous_real_toNNReal.measurable
            (NNReal.continuous_coe.measurable hB))]
        congr 2; ext s
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
        exact ⟨fun ⟨hsB, hs0⟩ ↦ ⟨by rwa [Real.coe_toNNReal s hs0], hs0⟩,
          fun ⟨hsB, hs0⟩ ↦ ⟨by rwa [Real.coe_toNNReal s hs0] at hsB, hs0⟩⟩
      rw [h1 f₁, h1 f₂, hwd_eq]
    have hae_f := (withDensity_eq_iff_of_sigmaFinite hf₁_meas.aemeasurable
      hf₂_meas.aemeasurable).mp hwd_real
    filter_upwards [hae_f, ae_restrict_mem measurableSet_Ici] with s hs hs0
    have hreal : ENNReal.toReal (ENNReal.ofReal
        (Real.exp (-s) * probMass (fstProb (η (Real.toNNReal s))) x)) =
        ENNReal.toReal (ENNReal.ofReal
          (Real.exp (-s) * probMass (sndProb (η (Real.toNNReal s))) x)) :=
      congrArg ENNReal.toReal hs
    rw [Real.coe_toNNReal s hs0,
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos (-s)).le (probMass_nonneg _ _)),
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos (-s)).le (probMass_nonneg _ _))] at hreal
    exact mul_left_cancel₀ (Real.exp_pos (-s)).ne' hreal
  rw [← eventually_all] at hcoord
  filter_upwards [hcoord] with s hs using ext_probMass hs

/-- **Closedness of all sublevel sets of `simcRate`**: for every $k \in [0, \infty]$,
$\{m \in \mathcal{P}(S) : I(m) \le k\}$ is closed in $\mathcal{P}(S)$. -/
theorem isClosed_sublevel_simcRate {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (A : Matrix S S ℝ) (k : ℝ≥0∞) :
    IsClosed {m : ProbabilityMeasure S | simcRate G hG A m ≤ k} := by
  classical
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · have hemp : IsEmpty (ProbabilityMeasure S) := ⟨fun m ↦ by
      have h0 : (m : Measure S) Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hEmpty]
      exact zero_ne_one (h0.symm.trans measure_univ)⟩
    have heq : {m : ProbabilityMeasure S | simcRate G hG A m ≤ k} = ∅ :=
      Set.eq_empty_of_isEmpty _
    rw [heq]; exact isClosed_empty
  rcases eq_or_ne k ∞ with rfl | hk_ne_top
  · suffices {m : ProbabilityMeasure S | simcRate G hG A m ≤ ∞} = Set.univ by
      rw [this]; exact isClosed_univ
    ext m; simp
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure S) := inferInstance
  rw [← isSeqClosed_iff_isClosed]
  intro ms m hms_mem hms_lim
  have hexists : ∀ n : ℕ, ∃ (η : ℝ → ProbabilityMeasure (S × S))
      (M : C(ℝ≥0, ProbabilityMeasure S)) (T : C(ℝ≥0, ProbabilityMeasure (S × S))),
      IsMeasurableRateControl η ∧ HasZeroOffSupportIntegral A η ∧ HasBalancedMarginalsAE η ∧
      SolvesRateControl (ms n) η M ∧
      (∀ s t : ℝ≥0, l1Dist (T t) (T s) ≤ 2 * |(t : ℝ) - s|) ∧
      (∀ t : ℝ≥0, fstProb (T t) = M t ∧ sndProb (T t) = M t) ∧
      (∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (T t) p = 0) ∧
      rateControlCost G hG η M ≤ k + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    have hlt : simcRate G hG A (ms n) < k + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      (hms_mem n).trans_lt (ENNReal.lt_add_right hk_ne_top
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))).ne')
    rw [simcRate_eq_joint_iInf] at hlt
    simp_rw [← rateControlCost_eq_joint_lintegral] at hlt
    rcases (iInf_lt_iff.mp hlt) with ⟨η, hlt1⟩
    rcases (iInf_lt_iff.mp hlt1) with ⟨hadm, hlt2⟩
    rcases (iInf_lt_iff.mp hlt2) with ⟨M, hlt3⟩
    rcases (iInf_lt_iff.mp hlt3) with ⟨hM, hcost⟩
    rcases hadm with ⟨hη, hP1, hP2, M', T, hM', hTLip, hTBal, hTSupp⟩
    obtain rfl : M = M' := hM.unique hM'
    exact ⟨η, M, T, hη, hP1, hP2, hM, hTLip, hTBal, hTSupp, hcost.le⟩
  choose ηn Mn Tn hηn hP1n hP2n hMn hTLipn hTBaln hTSuppn hcostn using hexists
  let γn : ℕ → ProbabilityMeasure (S × S × ℝ≥0) := fun n ↦ discountedControlProb (ηn n) (hηn n)
  let θn : ℕ → ProbabilityMeasure (S × S × ℝ≥0) :=
    fun n ↦ discountedRefProb G hG hLip (ηn n) (hηn n) (Mn n)
  have hγn_marg : ∀ k : ℕ, marginal3Prob (γn k) = expNegProb :=
    fun k ↦ marginal3Prob_discountedControlProb (ηn k) (hηn k)
  have hθn_marg : ∀ k : ℕ, marginal3Prob (θn k) = expNegProb :=
    fun k ↦ marginal3Prob_discountedRefProb G hG hLip (ηn k) (hηn k) (Mn k)
  have hseq_meas : IsSeqCompact
      {γ : ProbabilityMeasure (S × S × ℝ≥0) | marginal3Prob γ = expNegProb} :=
    (isCompact_setOf_marginal3Prob_eq_expNegProb S).isSeqCompact
  obtain ⟨γHat, hγHat_marg, φ₁, hφ₁_mono, hφ₁_lim⟩ := hseq_meas (x := γn) hγn_marg
  obtain ⟨θHat, hθHat_marg, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    hseq_meas (x := θn ∘ φ₁) (fun n ↦ hθn_marg (φ₁ n))
  have : FirstCountableTopology C(ℝ≥0, ProbabilityMeasure S) :=
    firstCountableTopology_continuousMap_prob S
  have : FirstCountableTopology C(ℝ≥0, ProbabilityMeasure (S × S)) :=
    firstCountableTopology_continuousMap_prob (S × S)
  obtain ⟨M, _, φ₃, hφ₃_mono, hφ₃_lim⟩ :=
    (isCompact_l1LipschitzTwo_continuousMap S).isSeqCompact (x := Mn ∘ φ₁ ∘ φ₂)
      (fun n s t ↦ (hMn (φ₁ (φ₂ n))).l1Dist_le_two_mul (hηn (φ₁ (φ₂ n))) s t)
  obtain ⟨T, hTLip, φ₄, hφ₄_mono, hφ₄_lim⟩ :=
    (isCompact_l1LipschitzTwo_continuousMap (S × S)).isSeqCompact (x := Tn ∘ φ₁ ∘ φ₂ ∘ φ₃)
      (fun n ↦ hTLipn (φ₁ (φ₂ (φ₃ n))))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp (hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono))
  have hm_sub : Tendsto (ms ∘ ψ) atTop (𝓝 m) := hms_lim.comp hψ_mono.tendsto_atTop
  have hγ_sub : Tendsto (γn ∘ ψ) atTop (𝓝 γHat) :=
    hφ₁_lim.comp (hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono)).tendsto_atTop
  have hθ_sub : Tendsto (θn ∘ ψ) atTop (𝓝 θHat) :=
    hφ₂_lim.comp (hφ₃_mono.comp hφ₄_mono).tendsto_atTop
  have hM_sub : Tendsto (Mn ∘ ψ) atTop (𝓝 M) := hφ₃_lim.comp hφ₄_mono.tendsto_atTop
  have hT_sub : Tendsto (Tn ∘ ψ) atTop (𝓝 T) := hφ₄_lim
  let ηHat : ℝ → ProbabilityMeasure (S × S) := disintegrateDiscountedControl γHat
  have hηHat : IsMeasurableRateControl ηHat :=
    isMeasurableRateControl_disintegrateDiscountedControl γHat
  have hγHat_eq : discountedControlProb ηHat hηHat = γHat :=
    discountedControlProb_disintegrateDiscountedControl hγHat_marg
  let gExp : ℝ≥0 → ℝ := fun r ↦ Real.exp (r : ℝ)
  have hgExp_cont : Continuous gExp := Real.continuous_exp.comp NNReal.continuous_coe
  have hint_exp_pair : ∀ (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η)
      (x y : S) (t : ℝ≥0),
      ∫ z in ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t),
        gExp z.2.2 ∂(discountedControlProb η hη : Measure _) =
        ∫ s in Set.Icc (0 : ℝ) t, probMass (η s) (x, y) := by
    intro η hη x y t
    rw [setIntegral_Iic_discountedControlProb η hη x y t hgExp_cont]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    change Real.exp (-s) * probMass (η s) (x, y) * Real.exp (Real.toNNReal s : ℝ) = _
    rw [Real.coe_toNNReal s hs.1, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul]
  have hP1 : HasZeroOffSupportIntegral A ηHat := by
    intro ⟨x, y⟩ hp t ht
    let tnn : ℝ≥0 := ⟨t, ht⟩
    have hlim := tendsto_setIntegral_Iic_of_marginal3Prob_eq_expNeg hγ_sub
      (fun n ↦ hγn_marg (ψ n)) x y tnn hgExp_cont
    have hzero_n : (fun n : ℕ ↦
        ∫ z in ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic tnn),
          gExp z.2.2 ∂((γn ∘ ψ) n : Measure _)) = fun _ ↦ 0 := funext fun n ↦ by
      rw [Function.comp_apply, hint_exp_pair (ηn (ψ n)) (hηn (ψ n)) x y tnn]
      exact hP1n (ψ n) (x, y) hp t ht
    have hlim_val : ∫ z in ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic tnn),
        gExp z.2.2 ∂(γHat : Measure _) = 0 :=
      tendsto_nhds_unique hlim (hzero_n ▸ tendsto_const_nhds)
    rw [← hγHat_eq, hint_exp_pair ηHat hηHat x y tnn] at hlim_val
    exact hlim_val
  have hP2 : HasBalancedMarginalsAE ηHat := by
    refine hasBalancedMarginalsAE_of_forall_integral_Icc_eq hηHat fun x t ↦ ?_
    have hsum_n : (fun n : ℕ ↦
        ∑ y : S, ((γn ∘ ψ) n : Measure (S × S × ℝ≥0)).real
          (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) =
        fun n : ℕ ↦ ∑ y : S, ((γn ∘ ψ) n : Measure (S × S × ℝ≥0)).real
          (({y} : Set S) ×ˢ (({x} : Set S) ×ˢ Set.Iic t)) := funext fun n ↦ by
      change (∑ y : S, (discountedControlProb (ηn (ψ n)) (hηn (ψ n)) :
          Measure (S × S × ℝ≥0)).real (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) =
        ∑ y : S, (discountedControlProb (ηn (ψ n)) (hηn (ψ n)) :
          Measure (S × S × ℝ≥0)).real (({y} : Set S) ×ˢ (({x} : Set S) ×ˢ Set.Iic t))
      simp_rw [measureReal_Iic_discountedControlProb]
      rw [← integral_finset_sum (f := fun y s ↦ Real.exp (-s) * probMass (ηn (ψ n) s) (x, y))
          Finset.univ (fun y _ ↦ integrableOn_exp_neg_mul_probMass_Icc (hηn (ψ n)) (x, y) t),
        ← integral_finset_sum (f := fun y s ↦ Real.exp (-s) * probMass (ηn (ψ n) s) (y, x))
          Finset.univ (fun y _ ↦ integrableOn_exp_neg_mul_probMass_Icc (hηn (ψ n)) (y, x) t)]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl)
        (hP2n (ψ n))] with s hs
      simp_rw [← Finset.mul_sum, ← probMass_fstProb, ← probMass_sndProb, hs]
    have hlim_lhs : Tendsto (fun n : ℕ ↦ ∑ y : S, ((γn ∘ ψ) n : Measure _).real
        (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) atTop
        (𝓝 (∑ y : S, (γHat : Measure _).real
          (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)))) :=
      tendsto_sum_finset Finset.univ fun y _ ↦ by
        simpa [setIntegral_const] using tendsto_setIntegral_Iic_of_marginal3Prob_eq_expNeg hγ_sub
          (fun n ↦ hγn_marg (ψ n)) x y t (g := fun _ ↦ (1 : ℝ)) continuous_const
    have hlim_rhs : Tendsto (fun n : ℕ ↦ ∑ y : S, ((γn ∘ ψ) n : Measure _).real
        (({y} : Set S) ×ˢ (({x} : Set S) ×ˢ Set.Iic t))) atTop
        (𝓝 (∑ y : S, (γHat : Measure _).real
          (({y} : Set S) ×ˢ (({x} : Set S) ×ˢ Set.Iic t)))) :=
      tendsto_sum_finset Finset.univ fun y _ ↦ by
        simpa [setIntegral_const] using tendsto_setIntegral_Iic_of_marginal3Prob_eq_expNeg hγ_sub
          (fun n ↦ hγn_marg (ψ n)) y x t (g := fun _ ↦ (1 : ℝ)) continuous_const
    have heq_lim := tendsto_nhds_unique hlim_lhs (hsum_n.symm ▸ hlim_rhs)
    rw [← hγHat_eq] at heq_lim
    simp_rw [measureReal_Iic_discountedControlProb] at heq_lim
    rw [← integral_finset_sum (f := fun y s ↦ Real.exp (-s) * probMass (ηHat s) (x, y))
        Finset.univ (fun y _ ↦ integrableOn_exp_neg_mul_probMass_Icc hηHat (x, y) t),
      ← integral_finset_sum (f := fun y s ↦ Real.exp (-s) * probMass (ηHat s) (y, x))
        Finset.univ (fun y _ ↦ integrableOn_exp_neg_mul_probMass_Icc hηHat (y, x) t)] at heq_lim
    simpa [← Finset.mul_sum, ← probMass_fstProb, ← probMass_sndProb] using heq_lim
  have hM_unif_l1 : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ r ∈ Set.Icc (0 : ℝ) t,
        l1Dist (Mn (ψ n) (Real.toNNReal r)) (M (Real.toNNReal r)) < ε := by
    intro t ε hε
    let hSimp : C(ProbabilityMeasure S, probSimplex S) :=
      ⟨probSimplexHomeomorph S, (probSimplexHomeomorph S).continuous⟩
    have hSimp_sub : Tendsto (fun n ↦ hSimp.comp (Mn (ψ n))) atTop (𝓝 (hSimp.comp M)) :=
      (ContinuousMap.continuous_postcomp hSimp).continuousAt.tendsto.comp hM_sub
    let K : Set ℝ≥0 := Set.Icc 0 t
    have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
    have hrest : Tendsto (fun n ↦ (hSimp.comp (Mn (ψ n))).restrict K) atTop
        (𝓝 ((hSimp.comp M).restrict K)) :=
      (ContinuousMap.continuous_restrict K).continuousAt.tendsto.comp hSimp_sub
    rw [Metric.tendsto_atTop] at hrest
    have hcard_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨N, hN⟩ := hrest (ε / Fintype.card S) (div_pos hε hcard_pos)
    refine ⟨N, fun n hn r hr ↦ ?_⟩
    have hrK : Real.toNNReal r ∈ K := ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
    have hd_le : dist (probSimplexHomeomorph S (Mn (ψ n) (Real.toNNReal r)))
        (probSimplexHomeomorph S (M (Real.toNNReal r))) ≤
        dist ((hSimp.comp (Mn (ψ n))).restrict K) ((hSimp.comp M).restrict K) :=
      ContinuousMap.dist_apply_le_dist (f := (hSimp.comp (Mn (ψ n))).restrict K)
        (g := (hSimp.comp M).restrict K) ⟨Real.toNNReal r, hrK⟩
    calc l1Dist (Mn (ψ n) (Real.toNNReal r)) (M (Real.toNNReal r))
        ≤ (Fintype.card S : ℝ) * dist (probSimplexHomeomorph S (Mn (ψ n) (Real.toNNReal r)))
            (probSimplexHomeomorph S (M (Real.toNNReal r))) :=
          l1Dist_le_card_mul_dist_probSimplexHomeomorph _ _
      _ ≤ (Fintype.card S : ℝ) *
            dist ((hSimp.comp (Mn (ψ n))).restrict K) ((hSimp.comp M).restrict K) :=
          mul_le_mul_of_nonneg_left hd_le hcard_pos.le
      _ < (Fintype.card S : ℝ) * (ε / Fintype.card S) :=
          mul_lt_mul_of_pos_left (hN n hn) hcard_pos
      _ = ε := mul_div_cancel₀ ε hcard_pos.ne'
  have hM_sol : SolvesRateControl m ηHat M := by
    intro t x
    have hlim_m : Tendsto (fun n ↦ probMass (ms (ψ n)) x) atTop (𝓝 (probMass m x)) :=
      (continuous_probMass x).continuousAt.tendsto.comp hm_sub
    have hlim_Mt : Tendsto (fun n ↦ probMass (Mn (ψ n) t) x) atTop (𝓝 (probMass (M t) x)) :=
      ((continuous_probMass x).comp (continuous_eval_const t)).continuousAt.tendsto.comp hM_sub
    have hlim_eta : Tendsto (fun n ↦ ∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (ηn (ψ n) s)) x)
        atTop (𝓝 (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (ηHat s)) x)) := by
      have hsum_eq : ∀ (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η),
          (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (η s)) x) =
            ∑ y : S, ∫ z in ({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t),
              gExp z.2.2 ∂(discountedControlProb η hη : Measure _) := by
        intro η hη
        simp_rw [hint_exp_pair η hη x _ t, probMass_fstProb]
        exact integral_finset_sum Finset.univ fun y _ ↦ hη.integrableOn_probMass_Icc (x, y) t.2
      simp_rw [fun n ↦ hsum_eq (ηn (ψ n)) (hηn (ψ n)), hsum_eq ηHat hηHat, hγHat_eq]
      exact tendsto_sum_finset Finset.univ fun y _ ↦
        tendsto_setIntegral_Iic_of_marginal3Prob_eq_expNeg hγ_sub
          (fun n ↦ hγn_marg (ψ n)) x y t hgExp_cont
    have hlim_Mint : Tendsto
        (fun n ↦ ∫ s in Set.Icc (0 : ℝ) t, probMass (Mn (ψ n) (Real.toNNReal s)) x) atTop
        (𝓝 (∫ s in Set.Icc (0 : ℝ) t, probMass (M (Real.toNNReal s)) x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hM_unif_l1 t (ε / ((t : ℝ) + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hint1 : IntegrableOn (fun s ↦ probMass (Mn (ψ n) (Real.toNNReal s)) x)
          (Set.Icc (0 : ℝ) t) :=
        ((continuous_probMass x).comp ((Mn (ψ n)).continuous.comp
          continuous_real_toNNReal)).integrableOn_Icc
      have hint2 : IntegrableOn (fun s ↦ probMass (M (Real.toNNReal s)) x) (Set.Icc (0 : ℝ) t) :=
        ((continuous_probMass x).comp (M.continuous.comp
          continuous_real_toNNReal)).integrableOn_Icc
      rw [Real.dist_eq, ← integral_sub hint1 hint2, ← Real.norm_eq_abs]
      calc ‖∫ s in Set.Icc (0 : ℝ) t,
            (probMass (Mn (ψ n) (Real.toNNReal s)) x - probMass (M (Real.toNNReal s)) x)‖
          ≤ ∫ s in Set.Icc (0 : ℝ) t,
              ‖probMass (Mn (ψ n) (Real.toNNReal s)) x - probMass (M (Real.toNNReal s)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _s in Set.Icc (0 : ℝ) t, (ε / ((t : ℝ) + 1)) := by
            refine setIntegral_mono_on (hint1.sub hint2).norm
              (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun s hs ↦ ?_
            rw [Real.norm_eq_abs]
            exact (abs_probMass_sub_le_l1Dist _ _ x).trans (hN n hn s hs).le
        _ = (t : ℝ) * (ε / ((t : ℝ) + 1)) := by simp
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    have heq_n : (fun n : ℕ ↦ probMass (Mn (ψ n) t) x) = fun n : ℕ ↦
        probMass (ms (ψ n)) x - (∫ s in Set.Icc (0 : ℝ) t, probMass (fstProb (ηn (ψ n) s)) x) +
          ∫ s in Set.Icc (0 : ℝ) t, probMass (Mn (ψ n) (Real.toNNReal s)) x :=
      funext fun n ↦ hMn (ψ n) t x
    exact tendsto_nhds_unique hlim_Mt (heq_n.symm ▸ ((hlim_m.sub hlim_eta).add hlim_Mint))
  have hT_bal : ∀ t : ℝ≥0, fstProb (T t) = M t ∧ sndProb (T t) = M t := by
    intro t
    have hTt : Tendsto (fun n ↦ Tn (ψ n) t) atTop (𝓝 (T t)) :=
      (continuous_eval_const t).continuousAt.tendsto.comp hT_sub
    have hMt : Tendsto (fun n ↦ Mn (ψ n) t) atTop (𝓝 (M t)) :=
      (continuous_eval_const t).continuousAt.tendsto.comp hM_sub
    have hfst_eq : (fstProb ∘ fun n ↦ Tn (ψ n) t) = fun n ↦ Mn (ψ n) t :=
      funext fun n ↦ (hTBaln (ψ n) t).1
    have hsnd_eq : (sndProb ∘ fun n ↦ Tn (ψ n) t) = fun n ↦ Mn (ψ n) t :=
      funext fun n ↦ (hTBaln (ψ n) t).2
    exact ⟨tendsto_nhds_unique (continuous_fstProb.continuousAt.tendsto.comp hTt) (hfst_eq ▸ hMt),
      tendsto_nhds_unique (continuous_sndProb.continuousAt.tendsto.comp hTt) (hsnd_eq ▸ hMt)⟩
  have hT_supp : ∀ t : ℝ≥0, ∀ p ∉ posSupport A, probMass (T t) p = 0 := by
    intro t p hp
    have hTt : Tendsto (fun n ↦ probMass (Tn (ψ n) t) p) atTop (𝓝 (probMass (T t) p)) :=
      ((continuous_probMass p).comp (continuous_eval_const t)).continuousAt.tendsto.comp hT_sub
    have h0 : (fun n ↦ probMass (Tn (ψ n) t) p) = fun _ ↦ 0 :=
      funext fun n ↦ hTSuppn (ψ n) t p hp
    exact tendsto_nhds_unique hTt (h0 ▸ tendsto_const_nhds)
  have hadm_Hat : IsAdmissibleRateControl A m ηHat :=
    ⟨hηHat, hP1, hP2, M, T, hM_sol, hTLip, hT_bal, hT_supp⟩
  have hθHat_eq : θHat = discountedRefProb G hG hLip ηHat hηHat M := by
    have ⟨L_G, hLG⟩ := hLip
    refine ext_probabilityMeasure_triple_Iic fun x y t ↦ ?_
    have hlim_θ : Tendsto (fun n ↦ ((θn ∘ ψ) n : Measure _).real
        (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) atTop
        (𝓝 ((θHat : Measure _).real (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)))) := by
      simpa [setIntegral_const] using tendsto_setIntegral_Iic_of_marginal3Prob_eq_expNeg hθ_sub
        (fun n ↦ hθn_marg (ψ n)) x y t (g := fun _ ↦ (1 : ℝ)) continuous_const
    have hgM_cont : Continuous (fun s : ℝ≥0 ↦ G (M s) x y) :=
      (hLG.continuous_apply x y).comp M.continuous
    have hG_le : ∀ μ : ProbabilityMeasure S, G μ x y ≤ 1 := fun μ ↦
      (Finset.single_le_sum (f := fun w ↦ G μ x w) (fun w _ ↦ (hG μ).nonneg x w)
        (Finset.mem_univ y)).trans_eq ((hG μ).row_sum x)
    have hterm1 : Tendsto (fun n ↦
        ∫ s in Set.Icc (0 : ℝ) t,
          Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x * G (M (Real.toNNReal s)) x y))
        atTop
        (𝓝 (∫ s in Set.Icc (0 : ℝ) t,
          Real.exp (-s) * (probMass (fstProb (ηHat s)) x * G (M (Real.toNNReal s)) x y))) := by
      have hrew : ∀ (η : ℝ → ProbabilityMeasure (S × S)) (hη : IsMeasurableRateControl η),
          (∫ s in Set.Icc (0 : ℝ) t,
            Real.exp (-s) * (probMass (fstProb (η s)) x * G (M (Real.toNNReal s)) x y)) =
          ∑ z : S, ∫ w in ({x} : Set S) ×ˢ (({z} : Set S) ×ˢ Set.Iic t),
            G (M w.2.2) x y ∂(discountedControlProb η hη : Measure _) := by
        intro η hη
        simp_rw [setIntegral_Iic_discountedControlProb η hη x _ t hgM_cont]
        rw [← integral_finset_sum (f := fun z s ↦
            Real.exp (-s) * probMass (η s) (x, z) * G (M (Real.toNNReal s)) x y) Finset.univ
          (fun z _ ↦ by
            refine ((integrableOn_exp_neg_mul_probMass_Icc hη (x, z) t).mono'
              (((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
                (hη.aestronglyMeasurable_on
                  ((measurable_iff_forall_probMass.mp measurable_id) (x, z))
                  Set.Icc_subset_Ici_self measurableSet_Icc)).mul
                (hgM_cont.comp continuous_real_toNNReal).aestronglyMeasurable) ?_)
            filter_upwards with s
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s)),
              abs_of_nonneg (probMass_nonneg _ _), abs_of_nonneg ((hG _).nonneg x y)]
            exact mul_le_of_le_one_right
              (mul_nonneg (Real.exp_pos (-s)).le (probMass_nonneg _ _)) (hG_le _))]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        simp_rw [probMass_fstProb, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      simp_rw [fun n ↦ hrew (ηn (ψ n)) (hηn (ψ n)), hrew ηHat hηHat, hγHat_eq]
      exact tendsto_sum_finset Finset.univ fun z _ ↦
        tendsto_setIntegral_Iic_of_marginal3Prob_eq_expNeg hγ_sub
          (fun n ↦ hγn_marg (ψ n)) x z t hgM_cont
    have hint_diff : ∀ n : ℕ, IntegrableOn (fun s ↦
        Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x *
          (G (Mn (ψ n) (Real.toNNReal s)) x y - G (M (Real.toNNReal s)) x y)))
        (Set.Icc (0 : ℝ) t) := fun n ↦ by
      refine ⟨(Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
        (((hηn (ψ n)).aestronglyMeasurable_on
          ((measurable_iff_forall_probMass.mp measurable_fstProb) x)
          Set.Icc_subset_Ici_self measurableSet_Icc).mul
          ((((hLG.continuous_apply x y).comp (Mn (ψ n)).continuous).comp
            continuous_real_toNNReal).sub
              (hgM_cont.comp continuous_real_toNNReal)).aestronglyMeasurable),
        HasFiniteIntegral.restrict_of_bounded (C := 2) measure_Icc_lt_top ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s)),
        abs_of_nonneg (probMass_nonneg _ _)]
      have habsG : |G (Mn (ψ n) (Real.toNNReal s)) x y - G (M (Real.toNNReal s)) x y| ≤ 2 :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg ((hG _).nonneg x y), abs_of_nonneg ((hG _).nonneg x y)]
          linarith [hG_le (Mn (ψ n) (Real.toNNReal s)), hG_le (M (Real.toNNReal s))])
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul (probMass_le_one _ _) habsG (abs_nonneg _) zero_le_one)
        (Real.exp_pos (-s)).le).trans (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)])
    have hterm2 : Tendsto (fun n ↦
        ∫ s in Set.Icc (0 : ℝ) t,
          Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x *
            (G (Mn (ψ n) (Real.toNNReal s)) x y - G (M (Real.toNNReal s)) x y)))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hM_unif_l1 t (ε / (L_G * ((t : ℝ) + 1)))
        (div_pos hε (mul_pos hLG.1 (by positivity)))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
      have hvol_t : (volume : Measure ℝ).real (Set.Icc (0 : ℝ) t) = t := by simp
      calc ‖∫ s in Set.Icc (0 : ℝ) t,
            Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x *
              (G (Mn (ψ n) (Real.toNNReal s)) x y - G (M (Real.toNNReal s)) x y))‖
          ≤ ∫ s in Set.Icc (0 : ℝ) t,
              ‖Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x *
                (G (Mn (ψ n) (Real.toNNReal s)) x y - G (M (Real.toNNReal s)) x y))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _s in Set.Icc (0 : ℝ) t, (L_G * (ε / (L_G * ((t : ℝ) + 1)))) := by
            refine setIntegral_mono_on (hint_diff n).norm
              (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun s hs ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s)),
              abs_of_nonneg (probMass_nonneg _ _)]
            calc Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x *
                  |G (Mn (ψ n) (Real.toNNReal s)) x y - G (M (Real.toNNReal s)) x y|)
                ≤ 1 * (1 * (L_G * l1Dist (Mn (ψ n) (Real.toNNReal s)) (M (Real.toNNReal s)))) :=
                  mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
                    (mul_le_mul (probMass_le_one _ _) (hLG.abs_sub_le _ _ x y)
                      (abs_nonneg _) zero_le_one)
                    (mul_nonneg (probMass_nonneg _ _) (abs_nonneg _)) zero_le_one
              _ ≤ L_G * (ε / (L_G * ((t : ℝ) + 1))) := by
                  rw [one_mul, one_mul]
                  exact mul_le_mul_of_nonneg_left (hN n hn s hs).le hLG.1.le
        _ = (t : ℝ) * (ε / ((t : ℝ) + 1)) := by
            rw [setIntegral_const, hvol_t, smul_eq_mul]; field_simp [hLG.1.ne']
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    have heq_θn : (fun n : ℕ ↦ ((θn ∘ ψ) n : Measure (S × S × ℝ≥0)).real
        (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) =
        fun n : ℕ ↦
          (∫ s in Set.Icc (0 : ℝ) t,
            Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x * G (M (Real.toNNReal s)) x y)) +
          ∫ s in Set.Icc (0 : ℝ) t,
            Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x *
              (G (Mn (ψ n) (Real.toNNReal s)) x y - G (M (Real.toNNReal s)) x y)) :=
      funext fun n ↦ by
        change (discountedRefProb G hG hLip (ηn (ψ n)) (hηn (ψ n)) (Mn (ψ n)) :
          Measure (S × S × ℝ≥0)).real (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)) = _
        rw [measureReal_Iic_discountedRefProb]
        have hint1 : IntegrableOn (fun s ↦
            Real.exp (-s) * (probMass (fstProb (ηn (ψ n) s)) x * G (M (Real.toNNReal s)) x y))
            (Set.Icc (0 : ℝ) t) := by
          refine ⟨(Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
            (((hηn (ψ n)).aestronglyMeasurable_on
              ((measurable_iff_forall_probMass.mp measurable_fstProb) x)
              Set.Icc_subset_Ici_self measurableSet_Icc).mul
              (hgM_cont.comp continuous_real_toNNReal).aestronglyMeasurable),
            HasFiniteIntegral.restrict_of_bounded (C := 1) measure_Icc_lt_top ?_⟩
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s)),
            abs_of_nonneg (probMass_nonneg _ _), abs_of_nonneg ((hG _).nonneg x y), ← mul_assoc]
          exact (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos (-s)).le (probMass_nonneg _ _))
            (hG_le _)).trans ((mul_le_of_le_one_right (Real.exp_pos (-s)).le
              (probMass_le_one _ _)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)))
        rw [← integral_add hint1 (hint_diff n)]
        exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by ring
    have hlim_sum : Tendsto (fun n ↦ ((θn ∘ ψ) n : Measure (S × S × ℝ≥0)).real
        (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t))) atTop
        (𝓝 ((discountedRefProb G hG hLip ηHat hηHat M : Measure (S × S × ℝ≥0)).real
          (({x} : Set S) ×ˢ (({y} : Set S) ×ˢ Set.Iic t)))) := by
      rw [heq_θn, measureReal_Iic_discountedRefProb, ← add_zero (∫ s in Set.Icc (0 : ℝ) t, _)]
      exact hterm1.add hterm2
    exact tendsto_nhds_unique hlim_θ hlim_sum
  have hkl_le_k : klDiv (γHat : Measure (S × S × ℝ≥0)) (θHat : Measure (S × S × ℝ≥0)) ≤ k := by
    by_contra! hgt
    obtain ⟨c, hkc, hc⟩ := exists_between hgt
    have hev : ∀ᶠ n : ℕ in atTop, c ≤ k + ((ψ n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      filter_upwards [(hγ_sub.prodMk_nhds hθ_sub).eventually
        (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (γHat, θHat) c hc)] with n hn
      exact hn.le.trans ((klDiv_discountedControlProb_discountedRefProb G hG hLip _ _ _).trans_le
        (hcostn (ψ n)))
    have hinv0 : Tendsto (fun n : ℕ ↦ ((ψ n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp ((tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop)
    have htend_rhs : Tendsto (fun n : ℕ ↦ k + ((ψ n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 k) := by
      simpa using tendsto_const_nhds.add hinv0
    exact hkc.not_ge (ge_of_tendsto htend_rhs hev)
  calc simcRate G hG A m
      ≤ rateControlCost G hG ηHat M :=
        iInf₂_le_of_le ηHat hadm_Hat (iInf₂_le M hM_sol)
    _ = klDiv (discountedControlProb ηHat hηHat : Measure (S × S × ℝ≥0))
          (discountedRefProb G hG hLip ηHat hηHat M : Measure (S × S × ℝ≥0)) :=
        (klDiv_discountedControlProb_discountedRefProb G hG hLip ηHat hηHat M).symm
    _ = klDiv (γHat : Measure (S × S × ℝ≥0)) (θHat : Measure (S × S × ℝ≥0)) := by
        rw [hγHat_eq, ← hθHat_eq]
    _ ≤ k := hkl_le_k

/-- **Compactness of sublevel sets of `simcRate`**: for every $k \in [0, \infty]$,
$\{m \in \mathcal{P}(S) : I(m) \le k\}$ is compact in $\mathcal{P}(S)$. -/
theorem isCompact_sublevel_simcRate {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (A : Matrix S S ℝ) (k : ℝ≥0∞) :
    IsCompact {m : ProbabilityMeasure S | simcRate G hG A m ≤ k} :=
  (isCompact_univ_probabilityMeasure S).of_isClosed_subset
    (isClosed_sublevel_simcRate hG hLip A k) (Set.subset_univ _)

/-- **Lower semicontinuity of `simcRate`**: for every stochastic Lipschitz transition map $G$ and
every matrix $A$, $m \mapsto I(m)$ is lower semicontinuous on $\mathcal{P}(S)$. -/
theorem lowerSemicontinuous_simcRate {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (A : Matrix S S ℝ) :
    LowerSemicontinuous (simcRate G hG A) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr (isClosed_sublevel_simcRate hG hLip A)

/-- **Good rate function theorem**: for every stochastic Lipschitz transition map $G$ on a finite
discrete Borel state space $S$ and every matrix $A$, `simcRate G hG A` is a good rate function on
`ProbabilityMeasure S`. -/
theorem isGoodRateFunction_simcRate {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) (A : Matrix S S ℝ) :
    TauCeti.Probability.IsGoodRateFunction (simcRate G hG A) where
  lowerSemicontinuous := lowerSemicontinuous_simcRate hG hLip A
  isCompact_sublevel k _ := isCompact_sublevel_simcRate hG hLip A k

end Papers.arxiv_2304_01384
