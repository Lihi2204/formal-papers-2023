module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwanghee Choi, Jee-weon Jung, Shinji
   Watanabe, "Understanding Probe Behaviors through Variational Bounds of Mutual Information",
   arXiv:2312.10019 (v1), https://arxiv.org/abs/2312.10019v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Conditional
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Variational

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.ParallelComp
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Theoretical Background for Variational Mutual Information Probing

This module formalizes the information-theoretic background from Section 2
and the deterministic-label identity from Section 3.1: mutual information via KL divergence,
entropy bounds, Markov-chain and feedforward neural-network data processing inequalities,
Donsker–Varadhan / MINE variational identities, and empirical/population InfoNCE lower bounds.

## Main declarations

* **Mutual information and entropy**: `mutualInfoRV_eq_klDiv`,
  `mutualInfoRV_comp_eq_shannonEntropyRVReal`, `toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal`,
  `mutualInfoRV_self_eq_shannonEntropyRV`, `toReal_mutualInfoRV_self_eq_shannonEntropyRVReal`,
  `toReal_mutualInfoRV_le_min_shannonEntropyRVReal`,
  `toReal_mutualInfoRV_le_max_shannonEntropyRVReal`, `mutualInfoRV_le_max_shannonEntropyRV`.
* **Markov chains and NN information paths**: `mutualInfoRV_le_of_condIndepFun`,
  `mutualInfoRV_le_self`, `markov_chain_dpi`, `annChainHiddenAt`, `annChainStep`, `annChainTail`,
  `annHiddenAt`, `annStep`, `annTail`, `ann_information_path_step`,
  `ann_information_path_antitone`, `layerSeqComp`, `general_layer_seq_dpi`.
* **Donsker–Varadhan, MINE, and InfoNCE**: `dvObjective`, `ofReal_dvObjective_le_klDiv`,
  `klDiv_eq_iSup_dvObjective_boundedMeasurable`, `klDiv_eq_iSup_dvObjective_boundedContinuous`,
  `mineObjective`, `mineObjectiveRV`, `ofReal_mineObjectiveRV_le_mutualInfoRV`,
  `mutualInfoRV_eq_iSup_mineObjectiveRV_integrable`,
  `mutualInfoRV_eq_iSup_mineObjectiveRV_boundedContinuous`, `infonceLoss`, `empiricalMineObjective`,
  `empiricalMineObjective_le_infonceLoss`, `infonceLoss_population_le_mutualInfoRV`.

## Source correspondence

* `sections/2_theory.tex`: `\label{eq:mi_def}` (`mutualInfoRV_eq_klDiv`),
  `\label{eq:entropy_upper_bounds_mi}` (`mutualInfoRV_le_max_shannonEntropyRV`),
  `\label{eq:three_MI}` (`markov_chain_dpi`), `\label{eq:layerwise_nn}` / `\label{eq:dpi_nn}`
  (`annHiddenAt`, `annTail`, `ann_information_path_antitone`, `general_layer_seq_dpi`),
  `\label{eq:dv_repr}` / `\label{eq:mine}` (`dvObjective`,
  `klDiv_eq_iSup_dvObjective_boundedContinuous`, `mineObjectiveRV`,
  `ofReal_mineObjectiveRV_le_mutualInfoRV`,
  `mutualInfoRV_eq_iSup_mineObjectiveRV_boundedContinuous`),
  `\label{eq:infonce}` (`infonceLoss`, `infonceLoss_eq_log_add_avg_log_softmax`,
  `empiricalMineObjective_le_infonceLoss`, `infonceLoss_population_le_mutualInfoRV`).
* `sections/3_method.tex` (`\label{sec:method}`, line 7): deterministic label identity
  (`mutualInfoRV_comp_eq_shannonEntropyRVReal`, `toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal`,
  `mutualInfoRV_self_eq_shannonEntropyRV`).

## Formalization Notes

* `sections/2_theory.tex`, line 36 (`\label{eq:layerwise_nn}`, Eq. `(4)` in `arXiv:2312.10019v1`):
  `annHiddenAt_tail_comp`, `ann_information_path_antitone`, and `general_layer_seq_dpi` use the
  repaired forward composition order $f^{i+1 \ldots L} \circ f^{1 \ldots i}$; the counterexample to
  the paper's reversed composition order is proved in `VariationalProbing.lean`
  (`erratum_layerwise_nn_comp_counterexample`) and documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter NeuralNetwork
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2312_10019

section MutualInfoAndEntropy

variable {Ω α β : Type*} [MeasurableSpace Ω]

/-- Mutual information of two random variables equals the Kullback–Leibler divergence between their
joint pushforward distribution and the product of their marginal distributions. -/
theorem mutualInfoRV_eq_klDiv [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {V : Ω → α} {W : Ω → β}
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    mutualInfoRV V W P =
      klDiv (P.map fun ω ↦ (V ω, W ω)) ((P.map V).prod (P.map W)) := by
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hV hW,
    Measure.snd_map_prodMk₀ hV hW]

private lemma measurable_detDensity [MeasurableSpace α] [Finite β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (ν : Measure β) (g : α → β)
    (hg : Measurable g) :
    Measurable fun z : α × β ↦ if z.2 = g z.1 then (ν {z.2})⁻¹ else 0 := by
  let _ : Fintype β := Fintype.ofFinite β
  have heq : (fun z : α × β ↦ if z.2 = g z.1 then (ν {z.2})⁻¹ else 0) =
      fun z : α × β ↦ ∑ y : β, ((g ⁻¹' {y}) ×ˢ ({y} : Set β)).indicator
        (fun _ ↦ (ν {y})⁻¹) z := by
    ext ⟨x, y⟩
    rw [Finset.sum_eq_single y]
    · by_cases hy : y = g x
      · simp [hy]
      · simp [hy, Ne.symm hy]
    · intro y' _ hy'
      simp [Ne.symm hy']
    · intro hmem
      exact (hmem (Finset.mem_univ y)).elim
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ measurable_const.indicator ?_
  exact (hg (measurableSet_singleton y)).prod (measurableSet_singleton y)

private lemma map_prod_eq_withDensity_det [MeasurableSpace α] [Finite β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {g : α → β} (hX : AEMeasurable X P) (hg : Measurable g)
    (hY : Y =ᵐ[P] g ∘ X) :
    P.map (fun ω ↦ (X ω, Y ω)) = ((P.map X).prod (P.map Y)).withDensity
        (fun z : α × β ↦ if z.2 = g z.1 then ((P.map Y) {z.2})⁻¹ else 0) := by
  let _ : Fintype β := Fintype.ofFinite β; classical
  let d : α × β → ℝ≥0∞ := fun z ↦ if z.2 = g z.1 then ((P.map Y) {z.2})⁻¹ else 0
  have hd : Measurable d := measurable_detDensity (P.map Y) g hg
  have hmapY : P.map Y = (P.map X).map g := by
    rw [Measure.map_congr hY, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hprod_map : P.map (fun ω ↦ (X ω, Y ω)) (s ×ˢ t) = (P.map X) (s ∩ g ⁻¹' t) := by
    have hcongr : P.map (fun ω ↦ (X ω, Y ω)) = P.map (fun ω ↦ (X ω, g (X ω))) :=
      Measure.map_congr (by filter_upwards [hY] with ω hω; simp [hω])
    have hXg : AEMeasurable (fun ω ↦ (X ω, g (X ω))) P := hX.prodMk (hg.comp_aemeasurable hX)
    rw [hcongr, Measure.map_apply_of_aemeasurable hXg (hs.prod ht),
      Measure.map_apply_of_aemeasurable hX (hs.inter (hg ht))]; rfl
  rw [hprod_map, withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict s t,
    lintegral_prod_symm _ hd.aemeasurable]
  have hinner : ∀ y : β, ∫⁻ x in s, d (x, y) ∂P.map X =
      ((P.map Y) {y})⁻¹ * (P.map X) (s ∩ g ⁻¹' {y}) := fun y ↦ by
    have heq : (fun x : α ↦ d (x, y)) = (g ⁻¹' {y}).indicator (fun _ ↦ ((P.map Y) {y})⁻¹) := by
      ext x; by_cases hy : y = g x <;> simp [d, hy, eq_comm]
    rw [heq, setLIntegral_indicator (hg (measurableSet_singleton y)), lintegral_const,
      Measure.restrict_apply_univ, Set.inter_comm]
  have hrestrict : ∀ y : β, ((P.map Y).restrict t) {y} = if y ∈ t then (P.map Y) {y} else 0 :=
    fun y ↦ by rw [Measure.restrict_apply (measurableSet_singleton y)]; split_ifs <;> simp [*]
  have hterm : ∀ y : β, ((P.map Y) {y})⁻¹ * (P.map X) (s ∩ g ⁻¹' {y}) *
      (if y ∈ t then (P.map Y) {y} else 0) = if y ∈ t then (P.map X) (s ∩ g ⁻¹' {y}) else 0 :=
    fun y ↦ by
      by_cases hyt : y ∈ t
      · simp only [hyt, ↓reduceIte]
        by_cases hy0 : (P.map Y) {y} = 0
        · have hPX0 : (P.map X) (g ⁻¹' {y}) = 0 := by
            rwa [hmapY, Measure.map_apply hg (measurableSet_singleton y)] at hy0
          simp [measure_mono_null Set.inter_subset_right hPX0]
        · rw [mul_comm (((P.map Y) {y})⁻¹) _, mul_assoc, ENNReal.inv_mul_cancel hy0
            (measure_ne_top _ _), mul_one]
      · simp [hyt]
  simp_rw [hinner, lintegral_fintype, hrestrict, hterm]; rw [← Finset.sum_filter]
  have hunion : s ∩ g ⁻¹' t =
      ⋃ y ∈ (Finset.univ.filter (· ∈ t) : Finset β), (s ∩ g ⁻¹' {y}) := by ext x; simp
  rw [hunion, measure_biUnion_finset]
  · exact fun y₁ _ y₂ _ hne ↦ Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_left.2 fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂))
  · exact fun y _ ↦ hs.inter (hg (measurableSet_singleton y))

/-- **Deterministic-label mutual information identity**: for an arbitrary measurable space `α`,
a finite discrete space `β`, an `a.e.`-measurable `X : Ω → α`, and measurable `g : α → β`, if
`Y =ᵐ[P] g ∘ X` then $I_P(X; Y) = H_P(Y) \in [0, \infty]$. -/
theorem mutualInfoRV_comp_eq_shannonEntropyRVReal [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {g : α → β} (hX : AEMeasurable X P) (hg : Measurable g)
    (hY : Y =ᵐ[P] g ∘ X) : mutualInfoRV X Y P = ENNReal.ofReal (shannonEntropyRVReal Y P) := by
  classical
  have hY_aem : AEMeasurable Y P := (hg.comp_aemeasurable hX).congr hY.symm
  let μ : Measure (α × β) := (P.map X).prod (P.map Y)
  let d : α × β → ℝ≥0∞ := fun z ↦ if z.2 = g z.1 then ((P.map Y) {z.2})⁻¹ else 0
  have hd : Measurable d := measurable_detDensity (P.map Y) g hg
  have hwd := map_prod_eq_withDensity_det hX hg hY
  have hrn : (P.map (fun ω ↦ (X ω, Y ω))).rnDeriv μ =ᵐ[μ] d :=
    hwd ▸ Measure.rnDeriv_withDensity μ hd
  rw [mutualInfoRV_eq_klDiv hX hY_aem, klDiv_eq_lintegral_klFun_of_ac
    (hwd ▸ withDensity_absolutelyContinuous μ d)]
  rw [lintegral_congr_ae (by filter_upwards [hrn] with z hz; rw [hz])]
  rw [lintegral_prod (fun z ↦ ENNReal.ofReal (klFun (d z).toReal))
    ((measurable_klFun.comp hd.ennreal_toReal).ennreal_ofReal.aemeasurable)]
  have hmapY : P.map Y = (P.map X).map g := by
    rw [Measure.map_congr hY, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX]
  have hae_pos : ∀ᵐ x ∂P.map X, (P.map Y) {g x} ≠ 0 := by
    rw [ae_iff]
    have hset : {x : α | ¬ (P.map Y) {g x} ≠ 0} =
        ⋃ y ∈ (Finset.univ.filter (fun y : β ↦ (P.map Y) {y} = 0) : Finset β), g ⁻¹' {y} := by
      ext x; simp
    rw [hset, measure_biUnion_finset]
    · exact Finset.sum_eq_zero fun y hy ↦ by
        have hy0 : (P.map Y) {y} = 0 := (Finset.mem_filter.1 hy).2
        rwa [hmapY, Measure.map_apply hg (measurableSet_singleton y)] at hy0
    · exact fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.2 fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    · exact fun y _ ↦ hg (measurableSet_singleton y)
  have hinner_ae : (fun x : α ↦ ∫⁻ y : β, ENNReal.ofReal (klFun (d (x, y)).toReal) ∂P.map Y)
      =ᵐ[P.map X] fun x : α ↦ ENNReal.ofReal (-Real.log ((P.map Y).real {g x})) := by
    filter_upwards [hae_pos] with x hx; rw [lintegral_fintype]
    let p : β → ℝ := fun y ↦ (P.map Y).real {y}
    have hp_sum : ∑ y : β, p y = 1 := by
      have hm : (∑ y : β, (P.map Y) {y}) = (P.map Y) Set.univ := by
        rw [← Finset.coe_univ, ← sum_measure_singleton]
      have hreal := congrArg ENNReal.toReal hm
      rwa [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top _ _), measure_univ, ENNReal.toReal_one]
        at hreal
    have hgx_pos : 0 < p (g x) := ENNReal.toReal_pos hx (measure_ne_top _ _)
    have hterm : ∀ y : β, ENNReal.ofReal (klFun (d (x, y)).toReal) * (P.map Y) {y} =
        ENNReal.ofReal (if y = g x then -Real.log (p (g x)) + p (g x) - 1 else p y) := fun y ↦ by
      by_cases hy : y = g x
      · subst hy
        have hd_eq : (d (x, g x)).toReal = (p (g x))⁻¹ := by
          dsimp [d, p, Measure.real]; rw [ite_eq_left rfl, ENNReal.toReal_inv]
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {g x})]
        change ENNReal.ofReal (klFun (d (x, g x)).toReal) * ENNReal.ofReal (p (g x)) = _
        rw [hd_eq, ← ENNReal.ofReal_mul (klFun_nonneg (inv_nonneg.2 hgx_pos.le)), klFun_apply]
        congr 1; simp only [↓reduceIte]; rw [Real.log_inv]; field_simp [hgx_pos.ne']
      · have hd0 : d (x, y) = 0 := ite_eq_right hy
        rw [hd0, ENNReal.toReal_zero, klFun_zero, ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {y})]; simp [hy, p, Measure.real]
    have hnn : ∀ y : β, 0 ≤ (if y = g x then -Real.log (p (g x)) + p (g x) - 1 else p y) :=
      fun y ↦ by split_ifs with hy <;>
        [linarith [Real.log_le_sub_one_of_pos hgx_pos]; exact measureReal_nonneg]
    simp_rw [hterm]; rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnn y)]; congr 1
    have hsplit : (∑ y : β, if y = g x then -Real.log (p (g x)) + p (g x) - 1 else p y) =
        (-Real.log (p (g x)) + p (g x) - 1) + ∑ y ∈ Finset.univ.erase (g x), p y := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (g x))]
      simp only [↓reduceIte, add_right_inj]
      exact Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.ne_of_mem_erase hy)
    have hsum_erase : ∑ y ∈ Finset.univ.erase (g x), p y = 1 - p (g x) := by
      linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ (g x))]
    rw [hsplit, hsum_erase]; ring
  rw [lintegral_congr_ae hinner_ae,
    ← lintegral_map (f := fun y : β ↦ ENNReal.ofReal (-Real.log ((P.map Y).real {y})))
      (by fun_prop) hg, ← hmapY, lintegral_fintype]
  have hsh : shannonEntropyRVReal Y P = ∑ y : β, Real.negMulLog ((P.map Y).real {y}) := rfl
  rw [hsh, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : (P.map Y) {y} = 0
    · simp [Measure.real, hy0]
    · have hy_pos : 0 < (P.map Y).real {y} := ENNReal.toReal_pos hy0 (measure_ne_top _ _)
      have hneglog : 0 ≤ -Real.log ((P.map Y).real {y}) :=
        neg_nonneg.2 (Real.log_nonpos hy_pos.le (by simp))
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {y}), ← ENNReal.ofReal_mul hneglog]
      congr 1; rw [Real.negMulLog]; change -Real.log ((P.map Y).real {y}) * (P.map Y).real {y} = _
      ring
  · exact fun y _ ↦ Real.negMulLog_nonneg measureReal_nonneg (by simp)

/-- Real-valued version of the deterministic-label mutual information identity. -/
theorem toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {g : α → β} (hX : AEMeasurable X P) (hg : Measurable g)
    (hY : Y =ᵐ[P] g ∘ X) :
    (mutualInfoRV X Y P).toReal = shannonEntropyRVReal Y P := by
  rw [mutualInfoRV_comp_eq_shannonEntropyRVReal hX hg hY, shannonEntropyRVReal_def,
    ENNReal.toReal_ofReal (shannonEntropyReal_nonneg _)]

/-- On a finite discrete space, the self-mutual information of a random variable equals its
discrete Shannon entropy. -/
theorem mutualInfoRV_self_eq_shannonEntropyRV [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hU : AEMeasurable U P) :
    mutualInfoRV U U P = shannonEntropyRV U P := by
  let _ : Fintype α := Fintype.ofFinite α
  have h := mutualInfoRV_comp_eq_shannonEntropyRVReal (g := id) hU measurable_id EventuallyEq.rfl
  rwa [shannonEntropyRVReal_def, ← shannonEntropy_eq_ofReal_shannonEntropyReal,
    ← shannonEntropyRV_def] at h

/-- Real-valued self-mutual information equals real-valued discrete Shannon entropy on a finite
discrete space. -/
theorem toReal_mutualInfoRV_self_eq_shannonEntropyRVReal [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} (hU : AEMeasurable U P) :
    (mutualInfoRV U U P).toReal = shannonEntropyRVReal U P :=
  toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal hU measurable_id EventuallyEq.rfl

/-- On finite discrete spaces, mutual information is nonnegative and bounded above by the minimum
of the two marginal Shannon entropies. -/
theorem toReal_mutualInfoRV_le_min_shannonEntropyRVReal [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → α} {W : Ω → β}
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    0 ≤ (mutualInfoRV V W P).toReal ∧
      (mutualInfoRV V W P).toReal ≤ min (shannonEntropyRVReal V P) (shannonEntropyRVReal W P) := by
  refine ⟨ENNReal.toReal_nonneg, le_min ?_ ?_⟩
  · rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hW]
    linarith [condEntropyRVReal_nonneg V W P]
  · rw [mutualInfoRV_comm hV hW, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hW hV]
    linarith [condEntropyRVReal_nonneg W V P]

/-- On finite discrete spaces, real-valued mutual information is bounded between `0` and the
maximum of the two marginal Shannon entropies. -/
theorem toReal_mutualInfoRV_le_max_shannonEntropyRVReal [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → α} {W : Ω → β}
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    0 ≤ (mutualInfoRV V W P).toReal ∧
      (mutualInfoRV V W P).toReal ≤ max (shannonEntropyRVReal V P) (shannonEntropyRVReal W P) :=
  let h := toReal_mutualInfoRV_le_min_shannonEntropyRVReal hV hW
  ⟨h.1, h.2.trans min_le_max⟩

/-- Extended mutual information is bounded above by the maximum of the two marginal Shannon
entropies on finite discrete spaces. -/
theorem mutualInfoRV_le_max_shannonEntropyRV [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → α} {W : Ω → β}
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    mutualInfoRV V W P ≤ max (shannonEntropyRV V P) (shannonEntropyRV W P) := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hfin : mutualInfoRV V W P ≠ ∞ := mutualInfoRV_ne_top_of_fintype V W P
  have hmax := (toReal_mutualInfoRV_le_max_shannonEntropyRVReal hV hW).2
  rw [← ENNReal.ofReal_toReal hfin, shannonEntropyRV_def, shannonEntropyRV_def,
    shannonEntropy_eq_ofReal_shannonEntropyReal (P.map V),
    shannonEntropy_eq_ofReal_shannonEntropyReal (P.map W)]
  rcases le_max_iff.1 hmax with hV_le | hW_le
  · exact (ENNReal.ofReal_le_ofReal hV_le).trans (le_max_left _ _)
  · exact (ENNReal.ofReal_le_ofReal hW_le).trans (le_max_right _ _)

end MutualInfoAndEntropy

section MarkovChainAndNN

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

private lemma parallelComp_condDistrib_bind_prod [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    (Kernel.id ∥ₖ condDistrib W V P) ∘ₘ ((P.map U).prod (P.map V)) =
      (P.map U).prod (P.map W) := by
  let κ : Kernel (α × β) (α × γ) := Kernel.id ∥ₖ condDistrib W V P
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.bind_apply (hs.prod ht) κ.aemeasurable,
    lintegral_prod _ (κ.measurable_coe (hs.prod ht)).aemeasurable]
  have hinner : ∀ u : α, ∫⁻ v : β, κ (u, v) (s ×ˢ t) ∂(P.map V) =
      s.indicator 1 u * (P.map W) t := fun u ↦ by
    have hpt : (fun v : β ↦ κ (u, v) (s ×ˢ t)) =
        fun v : β ↦ s.indicator 1 u * condDistrib W V P v t := by
      ext v
      rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, Measure.dirac_apply' _ hs]
    rw [hpt, lintegral_const_mul _ (Kernel.measurable_coe _ ht),
      ← Measure.bind_apply ht (Kernel.aemeasurable _), condDistrib_comp_map hV hW]
  simp_rw [hinner]
  have hmeas_ind : Measurable (s.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hs
  rw [lintegral_mul_const _ hmeas_ind, lintegral_indicator hs]
  simp only [Pi.one_apply, setLIntegral_one, Measure.prod_prod]

/-- **Data processing inequality for conditional independence**: if `U` and `W` are conditionally
independent given `V`, then $I_P(U; W) \le I_P(U; V)$. -/
theorem mutualInfoRV_le_of_condIndepFun [StandardBorelSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hUVW : U ⟂ᵢ[V, hV; P] W) :
    mutualInfoRV U W P ≤ mutualInfoRV U V P := by
  let κ : Kernel (α × β) (α × γ) := Kernel.id ∥ₖ condDistrib W V P
  have hprod := parallelComp_condDistrib_bind_prod (P := P) (U := U) hV.aemeasurable hW.aemeasurable
  have hjoint : κ ∘ₘ (P.map fun ω ↦ (U ω, V ω)) = P.map fun ω ↦ (U ω, W ω) := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) κ.aemeasurable,
      lintegral_map (κ.measurable_coe (hs.prod ht)) (hU.prodMk hV)]
    have hpt : (fun ω : Ω ↦ κ (U ω, V ω) (s ×ˢ t)) = fun ω : Ω ↦ ENNReal.ofReal
        ((U ⁻¹' s).indicator (1 : Ω → ℝ) ω * (condDistrib W V P (V ω)).real t) := by
      ext ω; rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, Measure.dirac_apply' _ hs]
      by_cases hω : U ω ∈ s
      · simp [hω, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · simp [hω]
    have hmeas : Measurable fun ω : Ω ↦
        (U ⁻¹' s).indicator (1 : Ω → ℝ) ω * (condDistrib W V P (V ω)).real t :=
      (measurable_const.indicator (hU hs)).mul
        ((Kernel.measurable_coe _ ht).comp hV).ennreal_toReal
    have hint : Integrable (fun ω : Ω ↦
        (U ⁻¹' s).indicator (1 : Ω → ℝ) ω * (condDistrib W V P (V ω)).real t) P := by
      refine .of_bound hmeas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
      have ha : |(U ⁻¹' s).indicator (1 : Ω → ℝ) ω| ≤ 1 := by by_cases hω : U ω ∈ s <;> simp [hω]
      have hb : |(condDistrib W V P (V ω)).real t| ≤ 1 := by
        rw [abs_of_nonneg measureReal_nonneg]; simp
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg ((U ⁻¹' s).indicator (1 : Ω → ℝ) ω),
        abs_nonneg ((condDistrib W V P (V ω)).real t)]
    have hnn : 0 ≤ᵐ[P] fun ω : Ω ↦
        (U ⁻¹' s).indicator (1 : Ω → ℝ) ω * (condDistrib W V P (V ω)).real t :=
      ae_of_all P fun ω ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) measureReal_nonneg
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      Measure.map_apply (hU.prodMk hW) (hs.prod ht), ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    congr 1
    let mV : MeasurableSpace Ω := MeasurableSpace.comap V inferInstance
    have hcd : (fun ω ↦ (condDistrib W V P (V ω)).real t) =ᵐ[P] P⟦W ⁻¹' t | mV⟧ :=
      condDistrib_ae_eq_condExp hV hW ht
    have hbd : ∀ᵐ ω ∂P, ‖(P⟦W ⁻¹' t | mV⟧) ω‖ ≤ 1 := by
      filter_upwards [hcd] with ω hω
      rw [← hω, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; simp
    have hmul : P[(fun ω ↦ (P⟦W ⁻¹' t | mV⟧) ω * (U ⁻¹' s).indicator (1 : Ω → ℝ) ω) | mV] =ᵐ[P]
        fun ω ↦ (P⟦W ⁻¹' t | mV⟧) ω * (P⟦U ⁻¹' s | mV⟧) ω :=
      condExp_stronglyMeasurable_mul_of_bound hV.comap_le stronglyMeasurable_condExp
        ((integrable_const (1 : ℝ)).indicator (hU hs)) 1 hbd
    have hci : P⟦U ⁻¹' s ∩ W ⁻¹' t | mV⟧ =ᵐ[P]
        fun ω ↦ (P⟦U ⁻¹' s | mV⟧) ω * (P⟦W ⁻¹' t | mV⟧) ω :=
      (condIndepFun_iff_condExp_inter_preimage_eq_mul hU hW).1 hUVW s t hs ht
    calc ∫ ω, (U ⁻¹' s).indicator (1 : Ω → ℝ) ω * (condDistrib W V P (V ω)).real t ∂P
        = ∫ ω, (P⟦W ⁻¹' t | mV⟧) ω * (U ⁻¹' s).indicator (1 : Ω → ℝ) ω ∂P :=
          integral_congr_ae (by filter_upwards [hcd] with ω hω; rw [hω, mul_comm])
      _ = ∫ ω, P[(fun ω ↦ (P⟦W ⁻¹' t | mV⟧) ω * (U ⁻¹' s).indicator (1 : Ω → ℝ) ω) | mV] ω ∂P :=
          (integral_condExp hV.comap_le).symm
      _ = ∫ ω, (P⟦U ⁻¹' s ∩ W ⁻¹' t | mV⟧) ω ∂P :=
          integral_congr_ae (by filter_upwards [hmul, hci] with ω h₁ h₂; rw [h₁, h₂, mul_comm])
      _ = ∫ ω, (U ⁻¹' s ∩ W ⁻¹' t).indicator (1 : Ω → ℝ) ω ∂P := integral_condExp hV.comap_le
      _ = (P ((fun ω ↦ (U ω, W ω)) ⁻¹' (s ×ˢ t))).toReal := by
          rw [integral_indicator ((hU hs).inter (hW ht))]
          simp [measureReal_def, Set.mk_preimage_prod]
  rw [mutualInfoRV_eq_klDiv hU.aemeasurable hW.aemeasurable,
    mutualInfoRV_eq_klDiv hU.aemeasurable hV.aemeasurable, ← hjoint, ← hprod]
  exact klDiv_comp_right_le _ _ κ

/-- **Self-mutual-information upper bound**: for any `a.e.`-measurable `U` and `V` into a
standard Borel nonempty space, $I_P(U; V) \le I_P(U; U)$. -/
theorem mutualInfoRV_le_self [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV U V P ≤ mutualInfoRV U U P := by
  let κ : Kernel (α × α) (α × β) := Kernel.id ∥ₖ condDistrib V U P
  have hprod := parallelComp_condDistrib_bind_prod (P := P) (U := U) hU hV
  have hjoint : κ ∘ₘ (P.map fun ω ↦ (U ω, U ω)) = P.map fun ω ↦ (U ω, V ω) := by
    have hdiag : P.map (fun ω ↦ (U ω, U ω)) = (P.map U).map (fun u ↦ (u, u)) := by
      have hdup : AEMeasurable (fun u : α ↦ (u, u)) (P.map U) :=
        (measurable_id.prodMk measurable_id).aemeasurable
      rw [AEMeasurable.map_map_of_aemeasurable hdup hU]
      rfl
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) κ.aemeasurable, hdiag,
      lintegral_map (f := fun z : α × α ↦ κ z (s ×ˢ t)) (g := fun u : α ↦ (u, u))
        (κ.measurable_coe (hs.prod ht)) (measurable_id.prodMk measurable_id)]
    have hpt : (fun u : α ↦ κ (u, u) (s ×ˢ t)) =
        s.indicator (fun u ↦ condDistrib V U P u t) := by
      ext u
      rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, Measure.dirac_apply' _ hs]
      by_cases hu : u ∈ s
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    rw [hpt, lintegral_indicator hs, ← Measure.compProd_apply_prod hs ht,
      compProd_map_condDistrib hU hV]
  rw [mutualInfoRV_eq_klDiv hU hV, mutualInfoRV_eq_klDiv hU hU, ← hjoint, ← hprod]
  exact klDiv_comp_right_le _ _ κ

/-- **Markov-chain data processing inequality**: for a Markov chain $U \to V \to W$ encoded as
`U ⟂ᵢ[V, hV; P] W` with `U` valued in a finite discrete space `α`,
$I_P(U; W) \le I_P(U; V) \le I_P(U; U) = H_P(U)$. -/
theorem markov_chain_dpi [StandardBorelSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hUVW : U ⟂ᵢ[V, hV; P] W) :
    mutualInfoRV U W P ≤ mutualInfoRV U V P ∧
      mutualInfoRV U V P ≤ mutualInfoRV U U P ∧
      mutualInfoRV U U P = shannonEntropyRV U P :=
  ⟨mutualInfoRV_le_of_condIndepFun hU hV hW hUVW,
    mutualInfoRV_le_self hU.aemeasurable hV.aemeasurable,
    mutualInfoRV_self_eq_shannonEntropyRV hU.aemeasurable⟩

/-- Intermediate hidden-state map $f^{1 \ldots i}$ of an `ANNChain` at depth `i` with scalar
activation `a`. -/
def annChainHiddenAt : {m n : ℕ} → (c : ANNChain m n) → (a : ℝ → ℝ) → (i : ℕ) →
    (Fin m → ℝ) → (Fin (c.dimAt i) → ℝ)
  | _, _, .single _, _, 0, x => x
  | _, _, .single L, _, 1, x => L.eval x
  | _, _, .single _, _, _ + 2, _ => fun _ ↦ 0
  | _, _, .cons _ _, _, 0, x => x
  | _, _, .cons head tail, a, i + 1, x => annChainHiddenAt tail a i (multidimAct a (head.eval x))

/-- Definitional unfolding of `annChainHiddenAt` at `i = 0`. -/
@[simp, grind =] lemma annChainHiddenAt_zero {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) :
    annChainHiddenAt c a 0 = id := by cases c <;> rfl

/-- Definitional unfolding of `annChainHiddenAt` on `single L` at `i = 1`. -/
@[simp, grind =] lemma annChainHiddenAt_single_one {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ) :
    annChainHiddenAt (.single L) a 1 = L.eval := rfl

/-- Definitional unfolding of `annChainHiddenAt` on `cons head tail` at `i + 1`. -/
@[simp, grind =] lemma annChainHiddenAt_cons_succ {m k n : ℕ} (head : AffineLayer m k)
    (tail : ANNChain k n) (a : ℝ → ℝ) (i : ℕ) (x : Fin m → ℝ) :
    annChainHiddenAt (.cons head tail) a (i + 1) x =
      annChainHiddenAt tail a i (multidimAct a (head.eval x)) := rfl

/-- At `i = c.length`, `annChainHiddenAt` coincides with `c.realize a` up to endpoint
dimension transport `castVec c.dimAt_length.symm`. -/
theorem annChainHiddenAt_length {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    castVec c.dimAt_length.symm (annChainHiddenAt c a c.length x) = c.realize a x := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    simp only [ANNChain.length_cons, annChainHiddenAt_cons_succ, ANNChain.realize_cons]
    exact ih (multidimAct a (head.eval x))

/-- Single layer transition map $f^{i+1}$ of an `ANNChain` from depth `i` to depth `i + 1`. -/
def annChainStep {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (i : ℕ) :
    (Fin (c.dimAt i) → ℝ) → (Fin (c.dimAt (i + 1)) → ℝ) :=
  if i + 1 < c.length then multidimAct a ∘ (c.layerAt i).eval else (c.layerAt i).eval

/-- Definitional unfolding of `annChainStep`. -/
lemma annChainStep_def {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (i : ℕ) :
    annChainStep c a i =
      if i + 1 < c.length then multidimAct a ∘ (c.layerAt i).eval else (c.layerAt i).eval := rfl

/-- Successor recurrence
`annChainHiddenAt c a (i + 1) = annChainStep c a i ∘ annChainHiddenAt c a i` for `i < c.length`. -/
theorem annChainHiddenAt_succ {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) {i : ℕ}
    (hi : i < c.length) :
    annChainHiddenAt c a (i + 1) = annChainStep c a i ∘ annChainHiddenAt c a i := by
  induction c generalizing i with
  | single L =>
    have hi0 : i = 0 := by simp only [ANNChain.length_single] at hi; omega
    subst hi0; ext x j; simp [annChainStep_def]
  | cons head tail ih =>
    cases i with
    | zero =>
      have hpos : 0 < tail.length := tail.one_le_length
      ext x j; simp [annChainStep_def, hpos]
    | succ k =>
      have hk : k < tail.length := by simp only [ANNChain.length_cons] at hi; omega
      have hstep : annChainStep (.cons head tail) a (k + 1) = annChainStep tail a k := by
        simp only [annChainStep_def, ANNChain.length_cons, ANNChain.layerAt_cons_succ]
        by_cases hlt : k + 1 < tail.length
        · simp [hlt, show k + 1 + 1 < tail.length + 1 by omega]
        · simp [hlt, show ¬ (k + 1 + 1 < tail.length + 1) by omega]
      rw [hstep]; ext x j; simp only [annChainHiddenAt_cons_succ]
      exact congrFun (congrFun (ih hk) (multidimAct a (head.eval x))) j

/-- Tail sub-network $f^{i+1 \ldots L}$ of an `ANNChain` starting at depth `i < c.length`. -/
def annChainTail : {m n : ℕ} → (c : ANNChain m n) → (i : ℕ) → i < c.length →
    ANNChain (c.dimAt i) n
  | _, _, c, 0, _ => c
  | _, _, .single _, _ + 1, hi => (by simp at hi : False).elim
  | _, _, .cons _ tail, i + 1, hi =>
      annChainTail tail i (by simp only [ANNChain.length_cons] at hi; omega)

/-- Definitional unfolding of `annChainTail` at `i = 0`. -/
@[simp, grind =] lemma annChainTail_zero {m n : ℕ} (c : ANNChain m n) (h0 : 0 < c.length) :
    annChainTail c 0 h0 = c := by cases c <;> rfl

/-- Layerwise decomposition `f^{1 \ldots L} = f^{i+1 \ldots L} ∘ f^{1 \ldots i}` on `ANNChain`. -/
theorem annChainHiddenAt_tail_comp {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {i : ℕ} (hi : i < c.length) :
    (annChainTail c i hi).realize a ∘ annChainHiddenAt c a i = c.realize a := by
  induction c generalizing i with
  | single L =>
    have hi0 : i = 0 := by simp only [ANNChain.length_single] at hi; omega
    subst hi0; rfl
  | cons head tail ih =>
    cases i with
    | zero => rfl
    | succ k =>
      ext x j; simp only [Function.comp_apply, annChainTail, annChainHiddenAt_cons_succ,
        ANNChain.realize_cons]
      exact congrFun (congrFun (ih (by simp only [ANNChain.length_cons] at hi; omega))
        (multidimAct a (head.eval x))) j

/-- Measurability of `annChainStep` for any measurable activation `a : ℝ → ℝ`. -/
theorem measurable_annChainStep {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ} (ha : Measurable a)
    (i : ℕ) : Measurable (annChainStep c a i) := by
  rw [annChainStep_def]; split_ifs
  · exact (measurable_pi_iff.2 fun k ↦ ha.comp (continuous_apply k).measurable).comp
      (c.layerAt i).continuous_eval.measurable
  · exact (c.layerAt i).continuous_eval.measurable

/-- Continuity of `annChainStep` for any continuous activation `a : ℝ → ℝ`. -/
theorem continuous_annChainStep {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ} (ha : Continuous a)
    (i : ℕ) : Continuous (annChainStep c a i) := by
  rw [annChainStep_def]; split_ifs
  · exact (NeuralNetwork.continuous_multidimAct ha).comp (c.layerAt i).continuous_eval
  · exact (c.layerAt i).continuous_eval

/-- Measurability of `annChainHiddenAt` for any measurable activation `a : ℝ → ℝ`. -/
theorem measurable_annChainHiddenAt {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Measurable a) (i : ℕ) : Measurable (annChainHiddenAt c a i) := by
  induction c generalizing i with
  | single L => rcases i with _ | _ | k <;>
      first | exact measurable_id | exact L.continuous_eval.measurable | exact measurable_const
  | cons head tail ih =>
    cases i with
    | zero => exact measurable_id
    | succ k => exact (ih k).comp ((measurable_pi_iff.2 fun j ↦
        ha.comp (continuous_apply j).measurable).comp head.continuous_eval.measurable)

/-- Continuity of `annChainHiddenAt` for any continuous activation `a : ℝ → ℝ`. -/
theorem continuous_annChainHiddenAt {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : Continuous a) (i : ℕ) : Continuous (annChainHiddenAt c a i) := by
  induction c generalizing i with
  | single L => rcases i with _ | _ | k <;>
      first | exact continuous_id | exact L.continuous_eval | exact continuous_const
  | cons head tail ih =>
    cases i with
    | zero => exact continuous_id
    | succ k =>
      exact (ih k).comp ((NeuralNetwork.continuous_multidimAct ha).comp head.continuous_eval)

/-- Intermediate hidden-state map $f^{1 \ldots i}$ of a bundled `NeuralNetwork.ANN` at depth `i`. -/
def annHiddenAt (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (i : ℕ) :
    (Fin Φ.inDim → ℝ) → (Fin (Φ.dimAt i) → ℝ) := annChainHiddenAt Φ.chain a i

/-- Definitional unfolding of `annHiddenAt`. -/
lemma annHiddenAt_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (i : ℕ) :
    annHiddenAt Φ a i = annChainHiddenAt Φ.chain a i := rfl

/-- At `i = 0`, `annHiddenAt` is the identity map. -/
@[simp, grind =] lemma annHiddenAt_zero (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) :
    annHiddenAt Φ a 0 = id := annChainHiddenAt_zero Φ.chain a

/-- At `i = Φ.length`, `annHiddenAt` equals `Φ.realize a` up to endpoint dimension transport. -/
theorem annHiddenAt_length (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    NeuralNetwork.castVec Φ.dimAt_length.symm (annHiddenAt Φ a Φ.length x) = Φ.realize a x :=
  annChainHiddenAt_length Φ.chain a x

/-- Single layer transition map $f^{i+1}$ of a bundled `NeuralNetwork.ANN` at depth `i`. -/
def annStep (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (i : ℕ) :
    (Fin (Φ.dimAt i) → ℝ) → (Fin (Φ.dimAt (i + 1)) → ℝ) := annChainStep Φ.chain a i

/-- Definitional unfolding of `annStep`. -/
lemma annStep_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (i : ℕ) :
    annStep Φ a i = annChainStep Φ.chain a i := rfl

/-- Successor recurrence `annHiddenAt Φ a (i + 1) = annStep Φ a i ∘ annHiddenAt Φ a i`
for `i < Φ.length`. -/
theorem annHiddenAt_succ (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {i : ℕ} (hi : i < Φ.length) :
    annHiddenAt Φ a (i + 1) = annStep Φ a i ∘ annHiddenAt Φ a i :=
  annChainHiddenAt_succ Φ.chain a hi

/-- Tail sub-network $f^{i+1 \ldots L}$ of a bundled `NeuralNetwork.ANN` starting at depth
`i < Φ.length`. -/
def annTail (Φ : NeuralNetwork.ANN) (i : ℕ) (hi : i < Φ.length) : NeuralNetwork.ANN :=
  ⟨Φ.dimAt i, Φ.outDim, annChainTail Φ.chain i hi⟩

/-- Definitional unfolding of `annTail`. -/
lemma annTail_def (Φ : NeuralNetwork.ANN) (i : ℕ) (hi : i < Φ.length) :
    annTail Φ i hi = ⟨Φ.dimAt i, Φ.outDim, annChainTail Φ.chain i hi⟩ := rfl

/-- Layerwise decomposition `(annTail Φ i hi).realize a ∘ annHiddenAt Φ a i = Φ.realize a`. -/
theorem annHiddenAt_tail_comp (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {i : ℕ}
    (hi : i < Φ.length) : (annTail Φ i hi).realize a ∘ annHiddenAt Φ a i = Φ.realize a :=
  annChainHiddenAt_tail_comp Φ.chain a hi

/-- Measurability of `annStep` for measurable `a`. -/
theorem measurable_annStep (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Measurable a) (i : ℕ) :
    Measurable (annStep Φ a i) := measurable_annChainStep Φ.chain ha i

/-- Measurability of `annHiddenAt` for measurable `a`. -/
theorem measurable_annHiddenAt (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Measurable a) (i : ℕ) :
    Measurable (annHiddenAt Φ a i) := measurable_annChainHiddenAt Φ.chain ha i

/-- Continuity of `annHiddenAt` for continuous `a`. -/
theorem continuous_annHiddenAt (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a) (i : ℕ) :
    Continuous (annHiddenAt Φ a i) := continuous_annChainHiddenAt Φ.chain ha i

/-- **One-step neural network information path inequality**: for any layer `i < Φ.length`,
$I_P(X; f^{1 \ldots i + 1}(X)) \le I_P(X; f^{1 \ldots i}(X))$. -/
theorem ann_information_path_step (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Measurable a)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → (Fin Φ.inDim → ℝ)}
    (hX : AEMeasurable X P) {i : ℕ} (hi : i < Φ.length) :
    mutualInfoRV X (annHiddenAt Φ a (i + 1) ∘ X) P ≤
      mutualInfoRV X (annHiddenAt Φ a i ∘ X) P := by
  rw [annHiddenAt_succ Φ a hi, Function.comp_assoc]
  exact mutualInfoRV_comp_le (f := id) (g := annStep Φ a i) hX
    ((measurable_annHiddenAt Φ ha i).comp_aemeasurable hX) measurable_id (measurable_annStep Φ ha i)

/-- **Neural network information path monotonicity**: for $i \le j \le L$,
$I_P(X; f^{1 \ldots j}(X)) \le I_P(X; f^{1 \ldots i}(X)) \le I_P(X; X)$. -/
theorem ann_information_path_antitone (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Measurable a)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → (Fin Φ.inDim → ℝ)}
    (hX : AEMeasurable X P) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Φ.length) :
    mutualInfoRV X (annHiddenAt Φ a j ∘ X) P ≤
        mutualInfoRV X (annHiddenAt Φ a i ∘ X) P ∧
      mutualInfoRV X (annHiddenAt Φ a i ∘ X) P ≤ mutualInfoRV X X P := by
  have hstep : ∀ k l, k ≤ l → l ≤ Φ.length →
      mutualInfoRV X (annHiddenAt Φ a l ∘ X) P ≤
        mutualInfoRV X (annHiddenAt Φ a k ∘ X) P := fun k l hkl hl ↦ by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ann_information_path_step Φ ha hX (by omega)).trans (ih (by omega))
  refine ⟨hstep i j hij hj, ?_⟩
  have h0 := hstep 0 i (Nat.zero_le i) (hij.trans hj)
  have hcomp0 : annHiddenAt Φ a 0 ∘ X = X := by rcases Φ with ⟨m, n, c⟩; cases c <;> rfl
  rwa [hcomp0] at h0

/-- Prefix composition $f^i \circ \cdots \circ f^1$ of an arbitrary sequence of layer maps. -/
def layerSeqComp {H : ℕ → Type*} (f : ∀ i, H i → H (i + 1)) : (i : ℕ) → H 0 → H i
  | 0 => id
  | i + 1 => f i ∘ layerSeqComp f i

/-- Definitional unfolding of `layerSeqComp` at `i = 0`. -/
@[simp, grind =] lemma layerSeqComp_zero {H : ℕ → Type*} (f : ∀ i, H i → H (i + 1)) :
    layerSeqComp f 0 = id := rfl

/-- Definitional unfolding of `layerSeqComp` at `i + 1`. -/
@[simp, grind =] lemma layerSeqComp_succ {H : ℕ → Type*} (f : ∀ i, H i → H (i + 1)) (i : ℕ) :
    layerSeqComp f (i + 1) = f i ∘ layerSeqComp f i := rfl

/-- **General layer-sequence data processing inequality**: for an arbitrary sequence of measurable
maps $f^i : H_i \to H_{i+1}$ and $i \le j$,
$I_P(X; f^{1 \ldots j}(X)) \le I_P(X; f^{1 \ldots i}(X)) \le I_P(X; X)$. -/
theorem general_layer_seq_dpi {H : ℕ → Type*} [∀ i, MeasurableSpace (H i)]
    (f : ∀ i, H i → H (i + 1)) (hf : ∀ i, Measurable (f i))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H 0} (hX : AEMeasurable X P)
    {i j : ℕ} (hij : i ≤ j) :
    mutualInfoRV X (layerSeqComp f j ∘ X) P ≤
        mutualInfoRV X (layerSeqComp f i ∘ X) P ∧
      mutualInfoRV X (layerSeqComp f i ∘ X) P ≤ mutualInfoRV X X P := by
  have hmeas : ∀ k, Measurable (layerSeqComp f k) := fun k ↦ by
    induction k with
    | zero => exact measurable_id
    | succ k ih => exact (hf k).comp ih
  have hmono : ∀ k l, k ≤ l →
      mutualInfoRV X (layerSeqComp f l ∘ X) P ≤
        mutualInfoRV X (layerSeqComp f k ∘ X) P := fun k l hkl ↦ by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      refine le_trans ?_ ih
      rw [layerSeqComp_succ, Function.comp_assoc]
      exact mutualInfoRV_comp_le (f := id) (g := f m)
        hX ((hmeas m).comp_aemeasurable hX) measurable_id (hf m)
  exact ⟨hmono i j hij, hmono 0 i (Nat.zero_le i)⟩

end MarkovChainAndNN

section DonskerVaradhanAndInfoNCE

variable {Ω α β : Type*} [MeasurableSpace Ω]

/-- **Donsker–Varadhan variational objective** $\mathbb{E}_\mu[f] - \log \mathbb{E}_\nu[e^f]$. -/
noncomputable def dvObjective [MeasurableSpace α] (μ ν : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x ∂μ - Real.log (∫ x, Real.exp (f x) ∂ν)

/-- Definitional unfolding of `dvObjective`. -/
lemma dvObjective_def [MeasurableSpace α] (μ ν : Measure α) (f : α → ℝ) :
    dvObjective μ ν f = ∫ x, f x ∂μ - Real.log (∫ x, Real.exp (f x) ∂ν) := rfl

/-- **MINE variational objective**
$\mathbb{E}_\rho[T] - \log \mathbb{E}_{\rho_1 \otimes \rho_2}[e^T]$. -/
noncomputable def mineObjective [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β))
    (T : α × β → ℝ) : ℝ := dvObjective ρ (ρ.fst.prod ρ.snd) T

/-- Definitional unfolding of `mineObjective`. -/
lemma mineObjective_def [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β))
    (T : α × β → ℝ) : mineObjective ρ T =
      ∫ z, T z ∂ρ - Real.log (∫ z, Real.exp (T z) ∂(ρ.fst.prod ρ.snd)) := rfl

/-- **MINE variational objective** for random variables `X : Ω → α`, `Y : Ω → β` under `P`. -/
noncomputable def mineObjectiveRV [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (T : α × β → ℝ) : ℝ :=
  mineObjective (P.map fun ω ↦ (X ω, Y ω)) T

/-- Definitional unfolding of `mineObjectiveRV`. -/
lemma mineObjectiveRV_def [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) (T : α × β → ℝ) :
    mineObjectiveRV X Y P T = mineObjective (P.map fun ω ↦ (X ω, Y ω)) T := rfl

/-- Explicit integral formula for `mineObjectiveRV`. -/
theorem mineObjectiveRV_eq [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (T : α × β → ℝ) :
    mineObjectiveRV X Y P T = ∫ z, T z ∂(P.map fun ω ↦ (X ω, Y ω)) -
        Real.log (∫ z, Real.exp (T z) ∂((P.map X).prod (P.map Y))) := by
  rw [mineObjectiveRV_def, mineObjective_def, Measure.fst_map_prodMk₀ hX hY,
    Measure.snd_map_prodMk₀ hX hY]

/-- **Donsker–Varadhan lower bound** for `dvObjective` between probability measures. -/
theorem ofReal_dvObjective_le_klDiv [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Integrable f μ) (hef : Integrable (fun x ↦ Real.exp (f x)) ν) :
    ENNReal.ofReal (dvObjective μ ν f) ≤ klDiv μ ν :=
  TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef

/-- **Donsker–Varadhan variational representation** of KL divergence over bounded measurable test
functions. -/
theorem klDiv_eq_iSup_dvObjective_boundedMeasurable [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν =
      ⨆ (f : α → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
        ENNReal.ofReal (dvObjective μ ν f) :=
  TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp

/-- **Donsker–Varadhan variational representation** of KL divergence over bounded continuous
functions on a normal Borel space whose sum measure is weakly regular (in particular, any compact
Hausdorff or pseudometrizable Borel space). -/
theorem klDiv_eq_iSup_dvObjective_boundedContinuous [TopologicalSpace α] [MeasurableSpace α]
    [NormalSpace α] [BorelSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [(μ + ν).WeaklyRegular] :
    klDiv μ ν = ⨆ f : α →ᵇ ℝ, ENNReal.ofReal (dvObjective μ ν f) :=
  TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp

/-- **MINE lower bound** for a joint probability measure $\rho$ on $\alpha \times \beta$. -/
theorem ofReal_mineObjective_le_mutualInfo [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {T : α × β → ℝ}
    (hT : Integrable T ρ) (heT : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd)) :
    ENNReal.ofReal (mineObjective ρ T) ≤ mutualInfo ρ := by
  rw [mineObjective, mutualInfo_def]
  exact ofReal_dvObjective_le_klDiv hT heT

/-- **MINE lower bound for random variables**:
$\mathrm{ofReal}(\mathrm{mineObjectiveRV}(X, Y, P, T)) \le I_P(X; Y)$. -/
theorem ofReal_mineObjectiveRV_le_mutualInfoRV [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {T : α × β → ℝ}
    (hT : Integrable T (P.map fun ω ↦ (X ω, Y ω)))
    (heT : Integrable (fun z ↦ Real.exp (T z)) ((P.map X).prod (P.map Y))) :
    ENNReal.ofReal (mineObjectiveRV X Y P T) ≤ mutualInfoRV X Y P := by
  rw [mineObjectiveRV_eq hX hY, mutualInfoRV_eq_klDiv hX hY]
  exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hT heT

/-- Real-valued **MINE lower bound** when $I_P(X; Y) < \infty$. -/
theorem mineObjectiveRV_le_toReal_mutualInfoRV [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {T : α × β → ℝ}
    (hT : Integrable T (P.map fun ω ↦ (X ω, Y ω)))
    (heT : Integrable (fun z ↦ Real.exp (T z)) ((P.map X).prod (P.map Y)))
    (hfin : mutualInfoRV X Y P ≠ ∞) :
    mineObjectiveRV X Y P T ≤ (mutualInfoRV X Y P).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (ofReal_mineObjectiveRV_le_mutualInfoRV hX hY hT heT)

/-- **Donsker–Varadhan / MINE variational identity** over bounded measurable critics `T`. -/
theorem mutualInfoRV_eq_iSup_mineObjectiveRV_boundedMeasurable
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P =
      ⨆ (T : α × β → ℝ) (_ : Measurable T) (_ : ∃ C, ∀ z, |T z| ≤ C),
        ENNReal.ofReal (mineObjectiveRV X Y P T) := by
  rw [mutualInfoRV_eq_klDiv hX hY, TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup_congr fun T ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [mineObjectiveRV_eq hX hY]

/-- **Donsker–Varadhan / MINE variational identity** over integrable critics `T`. -/
theorem mutualInfoRV_eq_iSup_mineObjectiveRV_integrable
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P =
      ⨆ (T : α × β → ℝ) (_ : Integrable T (P.map fun ω ↦ (X ω, Y ω)))
        (_ : Integrable (fun z ↦ Real.exp (T z)) ((P.map X).prod (P.map Y))),
        ENNReal.ofReal (mineObjectiveRV X Y P T) := by
  refine le_antisymm ?_ (iSup₂_le fun T hT ↦ iSup_le fun heT ↦
    ofReal_mineObjectiveRV_le_mutualInfoRV hX hY hT heT)
  rw [mutualInfoRV_eq_iSup_mineObjectiveRV_boundedMeasurable hX hY]
  refine iSup₂_le fun T hTm ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  refine le_iSup₂_of_le T (.of_bound hTm.aestronglyMeasurable C (ae_of_all _ hC))
    (le_iSup_of_le (.of_bound hTm.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (le_of_abs_le (hC z)))) le_rfl)

/-- **Donsker–Varadhan / MINE variational identity** over bounded continuous functions on a
normal Borel space whose joint-plus-product measure is weakly regular. -/
theorem mutualInfoRV_eq_iSup_mineObjectiveRV_boundedContinuous
    [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    [NormalSpace (α × β)] [BorelSpace (α × β)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [(P.map (fun ω ↦ (X ω, Y ω)) + (P.map X).prod (P.map Y)).WeaklyRegular] :
    mutualInfoRV X Y P =
      ⨆ T : α × β →ᵇ ℝ, ENNReal.ofReal (mineObjectiveRV X Y P T) := by
  rw [mutualInfoRV_eq_klDiv hX hY,
    TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp]
  exact iSup_congr fun T ↦ congrArg ENNReal.ofReal (mineObjectiveRV_eq hX hY T).symm

/-- **Donsker–Varadhan / MINE variational identity** over bounded continuous functions on
pseudometrizable Borel spaces. -/
theorem mutualInfoRV_eq_iSup_mineObjectiveRV_boundedContinuous_pseudoMetrizable
    [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace.PseudoMetrizableSpace (α × β)] [BorelSpace (α × β)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P =
      ⨆ T : α × β →ᵇ ℝ, ENNReal.ofReal (mineObjectiveRV X Y P T) :=
  mutualInfoRV_eq_iSup_mineObjectiveRV_boundedContinuous hX hY

/-- **InfoNCE** empirical contrast objective over a nonempty finite batch `ι` for critic
`f : α → β → ℝ`. -/
noncomputable def infonceLoss {ι : Type*} [Fintype ι] (f : α → β → ℝ)
    (x : ι → α) (y : ι → β) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (Real.exp (f (x i) (y i)) /
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (f (x i) (y j))))

/-- Definitional unfolding of `infonceLoss`. -/
lemma infonceLoss_def {ι : Type*} [Fintype ι] (f : α → β → ℝ) (x : ι → α) (y : ι → β) :
    infonceLoss f x y = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (Real.exp (f (x i) (y i)) /
        ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (f (x i) (y j)))) := rfl

/-- Softmax decomposition of `infonceLoss`:
$I_{\mathrm{NCE}}(f; x, y) = \log K + \frac{1}{K} \sum_i \log \mathrm{softmax}(f(x_i, y_\cdot))_i$.
-/
theorem infonceLoss_eq_log_add_avg_log_softmax {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : α → β → ℝ) (x : ι → α) (y : ι → β) :
    infonceLoss f x y = Real.log (Fintype.card ι : ℝ) +
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, Real.log ((Finset.univ : Finset ι).softmax (fun j ↦ f (x i) (y j)) i) := by
  have hK_ne : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have hterm : ∀ i : ι,
      Real.log (Real.exp (f (x i) (y i)) /
          ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (f (x i) (y j)))) =
        Real.log (Fintype.card ι : ℝ) +
          Real.log ((Finset.univ : Finset ι).softmax (fun j ↦ f (x i) (y j)) i) := fun i ↦ by
    have hZ_pos : 0 < ∑ j : ι, Real.exp (f (x i) (y j)) :=
      Finset.sum_exp_pos Finset.univ_nonempty _
    rw [Finset.softmax_apply, div_mul_eq_div_div_swap, div_inv_eq_mul,
      Real.log_mul (div_pos (Real.exp_pos _) hZ_pos).ne' hK_ne, add_comm]
  rw [infonceLoss_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul]

/-- **InfoNCE $\log K$ upper bound**: for any critic `f` and batch `(x, y)` of size $K = |\iota|$,
$I_{\mathrm{NCE}}(f; x, y) \le \log K$. -/
theorem infonceLoss_le_log {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : α → β → ℝ) (x : ι → α) (y : ι → β) :
    infonceLoss f x y ≤ Real.log (Fintype.card ι : ℝ) := by
  rw [infonceLoss_eq_log_add_avg_log_softmax]
  have hK_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  have hsum_le : ∑ i : ι,
      Real.log ((Finset.univ : Finset ι).softmax (fun j ↦ f (x i) (y j)) i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Real.log_nonpos
      (Finset.softmax_pos Finset.univ_nonempty _ i).le
      (Finset.softmax_le_one _ (Finset.mem_univ i))
  linarith [mul_nonpos_of_nonneg_of_nonpos hK_nn hsum_le]

/-- Empirical MINE objective on a nonempty finite batch `((x i, y i))_{i ∈ ι}`. -/
noncomputable def empiricalMineObjective {ι : Type*} [Fintype ι] (T : α × β → ℝ)
    (x : ι → α) (y : ι → β) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, T (x i, y i) -
    Real.log ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (T (x i, y j)))

/-- Definitional unfolding of `empiricalMineObjective`. -/
lemma empiricalMineObjective_def {ι : Type*} [Fintype ι] (T : α × β → ℝ)
    (x : ι → α) (y : ι → β) :
    empiricalMineObjective T x y =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, T (x i, y i) -
        Real.log ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (T (x i, y j))) := rfl

/-- On any nonempty finite batch `((x i, y i))_{i ∈ ι}`, the uniform empirical measure `ρ` is a
probability measure and `empiricalMineObjective` equals `mineObjective ρ T`. -/
theorem empiricalMineObjective_eq_mineObjective [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Fintype ι] [Nonempty ι] {T : α × β → ℝ} (hT : Measurable T)
    (x : ι → α) (y : ι → β) :
    let ρ : Measure (α × β) :=
      (Fintype.card ι : ℝ≥0)⁻¹ • ∑ i : ι, Measure.dirac (x i, y i)
    IsProbabilityMeasure ρ ∧ empiricalMineObjective T x y = mineObjective ρ T := by
  intro ρ; let K : ℝ := Fintype.card ι
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    have hK_ne : (Fintype.card ι : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [ρ, smul_apply, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ENNReal.smul_def, smul_eq_mul]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, inv_mul_cancel₀ hK_ne, ENNReal.coe_one]⟩
  have hfst : ρ.fst = (Fintype.card ι : ℝ≥0)⁻¹ • ∑ i : ι, Measure.dirac (x i) := by
    ext s hs; simp only [ρ, Measure.fst_apply hs, smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ (measurable_fst hs), Measure.sum_apply _ hs,
      Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]; rfl
  have hsnd : ρ.snd = (Fintype.card ι : ℝ≥0)⁻¹ • ∑ j : ι, Measure.dirac (y j) := by
    ext t ht; simp only [ρ, Measure.snd_apply ht, smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ (measurable_snd ht), Measure.sum_apply _ ht,
      Measure.dirac_apply' _ (measurable_snd ht), Measure.dirac_apply' _ ht]; rfl
  have hE1 : ∫ z, T z ∂ρ = K⁻¹ * ∑ i : ι, T (x i, y i) := by
    have hint_dir : ∀ i : ι, Integrable T (Measure.dirac (x i, y i)) := fun i ↦
      (integrable_const (T (x i, y i))).congr (ae_eq_dirac' hT).symm
    rw [show ρ = (Fintype.card ι : ℝ≥0)⁻¹ • ∑ i : ι, Measure.dirac (x i, y i) from rfl,
      integral_smul_nnreal_measure, integral_finsetSum_measure (fun i _ ↦ hint_dir i)]
    simp [integral_dirac' _ _ hT.stronglyMeasurable, NNReal.smul_def, smul_eq_mul, K]
  have hE2 : ∫ z, Real.exp (T z) ∂(ρ.fst.prod ρ.snd) =
      K⁻¹ * ∑ i : ι, K⁻¹ * ∑ j : ι, Real.exp (T (x i, y j)) := by
    have hprod_eq : ρ.fst.prod ρ.snd = (Fintype.card ι : ℝ≥0)⁻¹ • ∑ i : ι,
        ((Fintype.card ι : ℝ≥0)⁻¹ • ∑ j : ι, Measure.dirac (x i, y j)) := by
      refine Measure.ext_prod fun {s t} hs ht ↦ ?_; rw [Measure.prod_prod, hfst, hsnd]
      have hbox : ∀ i j : ι, (s ×ˢ t).indicator (1 : α × β → ℝ≥0∞) (x i, y j) =
          s.indicator 1 (x i) * t.indicator 1 (y j) := fun i j ↦ by
        by_cases hxi : x i ∈ s <;> by_cases hyj : y j ∈ t <;> simp [hxi, hyj]
      simp only [smul_apply, ← Measure.sum_fintype, Measure.sum_apply _ hs, Measure.sum_apply _ ht,
        Measure.sum_apply _ (hs.prod ht), Measure.dirac_apply' _ hs, Measure.dirac_apply' _ ht,
        Measure.dirac_apply' _ (hs.prod ht), hbox]
      simp_rw [ENNReal.smul_def, smul_eq_mul, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]; ring
    have heT : Measurable (fun z : α × β ↦ Real.exp (T z)) := Real.measurable_exp.comp hT
    have hint_exp : ∀ i j : ι, Integrable (fun z ↦ Real.exp (T z)) (Measure.dirac (x i, y j)) :=
      fun i j ↦ (integrable_const (Real.exp (T (x i, y j)))).congr (ae_eq_dirac' heT).symm
    have hfin : ∀ i : ι, Integrable (fun z ↦ Real.exp (T z))
        ((Fintype.card ι : ℝ≥0)⁻¹ • ∑ j : ι, Measure.dirac (x i, y j)) := fun i ↦
      (integrable_finsetSum_measure.2 fun j _ ↦ hint_exp i j).smul_measure ENNReal.coe_ne_top
    rw [hprod_eq, integral_smul_nnreal_measure, integral_finsetSum_measure (fun i _ ↦ hfin i)]
    simp [integral_smul_nnreal_measure, integral_finsetSum_measure (fun j _ ↦ hint_exp _ j),
      integral_dirac' _ _ heT.stronglyMeasurable, NNReal.smul_def, smul_eq_mul, K]
  exact ⟨hρ_prob, by rw [empiricalMineObjective_def, mineObjective_def, hE1, hE2]⟩

/-- **MINE is bounded above by InfoNCE** on every finite batch:
$\hat{I}_{\mathrm{MINE}}(f; x, y) \le I_{\mathrm{NCE}}(f; x, y)$. -/
theorem empiricalMineObjective_le_infonceLoss {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : α → β → ℝ) (x : ι → α) (y : ι → β) :
    empiricalMineObjective (fun z ↦ f z.1 z.2) x y ≤ infonceLoss f x y := by
  let K : ℝ := Fintype.card ι
  have hK_pos : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  have hK_ne : K ≠ 0 := hK_pos.ne'
  let Z : ι → ℝ := fun i ↦ K⁻¹ * ∑ j : ι, Real.exp (f (x i) (y j))
  have hZ_pos : ∀ i : ι, 0 < Z i := fun i ↦
    mul_pos (inv_pos.2 hK_pos) (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have hjensen : K⁻¹ * ∑ i : ι, Real.log (Z i) ≤ Real.log (K⁻¹ * ∑ i : ι, Z i) := by
    let M : ℝ := K⁻¹ * ∑ i : ι, Z i
    have hM_pos : 0 < M := mul_pos (inv_pos.2 hK_pos)
      (Finset.sum_pos (fun i _ ↦ hZ_pos i) Finset.univ_nonempty)
    have hterm : ∀ i : ι, Real.log (Z i) - Real.log M ≤ Z i / M - 1 := fun i ↦ by
      rw [← Real.log_div (hZ_pos i).ne' hM_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hZ_pos i) hM_pos)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum
    have hKM : (∑ i : ι, Z i) / M = K := by
      rw [show M = K⁻¹ * ∑ i : ι, Z i from rfl]
      field_simp [hK_ne, (Finset.sum_pos (fun i _ ↦ hZ_pos i) Finset.univ_nonempty).ne']
    rw [show (Fintype.card ι : ℝ) = K from rfl, hKM, sub_self] at hsum
    have hle : ∑ i : ι, Real.log (Z i) ≤ K * Real.log M := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.2 hK_pos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul] at hmul
  have hnce : infonceLoss f x y =
      K⁻¹ * ∑ i : ι, f (x i) (y i) - K⁻¹ * ∑ i : ι, Real.log (Z i) := by
    rw [infonceLoss_def]
    have hterm : ∀ i : ι,
        Real.log (Real.exp (f (x i) (y i)) / Z i) = f (x i) (y i) - Real.log (Z i) := fun i ↦ by
      rw [Real.log_div (Real.exp_pos _).ne' (hZ_pos i).ne', Real.log_exp]
    simp_rw [show ∀ i : ι, (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.exp (f (x i) (y j)) = Z i
        from fun _ ↦ rfl, hterm, Finset.sum_sub_distrib, mul_sub]
    rfl
  rw [empiricalMineObjective_def, hnce]
  change K⁻¹ * ∑ i : ι, f (x i) (y i) - Real.log (K⁻¹ * ∑ i : ι, Z i) ≤ _
  linarith

private lemma measurable_exp_pair {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    {u : γ → α} {v : γ → β} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun c ↦ Real.exp (f (u c) (v c)) :=
  Real.measurable_exp.comp (hf.comp (hu.prodMk hv))

private lemma sum_subtype_ne_add {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (g : ι → ℝ) :
    g i₀ + ∑ j : {j : ι // j ≠ i₀}, g j.1 = ∑ j : ι, g j := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀),
    Finset.sum_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀) (by simp) g]

private def piSplitAt {γ : Type*} [MeasurableSpace γ] {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    (ι → γ) ≃ᵐ γ × ({j : ι // j ≠ i₀} → γ) where
  toFun := fun b ↦ (b i₀, fun j ↦ b j.1)
  invFun := fun p j ↦ if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
  left_inv := fun b ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj]
  right_inv := fun ⟨a, rest⟩ ↦
    Prod.ext (by simp) (funext fun x ↦ by simp [dite_eq_right x.2])
  measurable_toFun := (measurable_pi_apply i₀).prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_iff.2 fun j ↦ by
    by_cases hj : j = i₀
    · simpa [hj] using measurable_fst
    · convert (measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ≠ i₀})).comp measurable_snd using 1
      ext p; exact dite_eq_right hj

private lemma measurePreserving_piSplitAt {γ : Type*} [MeasurableSpace γ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure γ) [IsProbabilityMeasure μ] (i₀ : ι) :
    MeasurePreserving (piSplitAt (γ := γ) i₀) (Measure.pi fun _ : ι ↦ μ)
      (μ.prod (Measure.pi fun _ : {j : ι // j ≠ i₀} ↦ μ)) := by
  let ι' := {j : ι // j ≠ i₀}
  have hsymm : MeasurePreserving (piSplitAt (γ := γ) i₀).symm (μ.prod (Measure.pi fun _ : ι' ↦ μ))
      (Measure.pi fun _ : ι ↦ μ) := by
    refine ⟨(piSplitAt i₀).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : (piSplitAt (γ := γ) i₀).symm ⁻¹' (Set.univ.pi s) =
        s i₀ ×ˢ Set.univ.pi (fun j : ι' ↦ s j.1) := by
      ext ⟨a, rest⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, piSplitAt]
      constructor
      · intro h; exact ⟨by simpa using h i₀, fun j ↦ by simpa [j.2] using h j.1⟩
      · rintro ⟨ha, hr⟩ j
        by_cases hj : j = i₀
        · simpa [hj] using ha
        · simpa [dite_eq_right hj] using hr ⟨j, hj⟩
    rw [Measure.map_apply (piSplitAt i₀).symm.measurable (MeasurableSet.univ_pi hs), hpre,
      Measure.prod_prod, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ (s i)) (Finset.mem_univ i₀),
      Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀) (by simp) (fun i ↦ μ (s i))]
  exact hsymm.symm

private def piPermEquiv {γ : Type*} [MeasurableSpace γ] {ι : Type*} (σ : Equiv.Perm ι) :
    (ι → γ) ≃ᵐ (ι → γ) where
  toFun := fun b i ↦ b (σ i)
  invFun := fun b i ↦ b (σ⁻¹ i)
  left_inv := fun b ↦ by ext i; simp
  right_inv := fun b ↦ by ext i; simp
  measurable_toFun := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
  measurable_invFun := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ⁻¹ i)

private lemma measurePreserving_piPermEquiv {γ : Type*} [MeasurableSpace γ]
    {ι : Type*} [Fintype ι] (μ : Measure γ) [IsProbabilityMeasure μ] (σ : Equiv.Perm ι) :
    MeasurePreserving (piPermEquiv (γ := γ) σ)
      (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ μ) := by
  refine ⟨(piPermEquiv σ).measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (piPermEquiv (γ := γ) σ) ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i ↦ s (σ⁻¹ i)) := by
    ext b; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, piPermEquiv]
    exact ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ by simpa using h (σ i)⟩
  rw [Measure.map_apply (piPermEquiv σ).measurable (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi,
    Equiv.prod_comp σ⁻¹ (fun i ↦ μ (s i))]

/-- **Population InfoNCE lower bound on mutual information**: for $K$ i.i.d. pairs
$(X_i, Y_i)_{i \in \iota} \sim (P_{X,Y})^{\otimes \iota}$ and any bounded measurable critic
$f : \alpha \times \beta \to \mathbb{R}$,
$\mathrm{ofReal}(\mathbb{E}[I_{\mathrm{NCE}}(f; X_\cdot, Y_\cdot)]) \le I_P(X; Y)$. -/
theorem infonceLoss_population_le_mutualInfoRV [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) (hbd : ∃ C, ∀ a b, |f a b| ≤ C) :
    ENNReal.ofReal
        (∫ b : ι → α × β, infonceLoss f (fun i ↦ (b i).1) (fun i ↦ (b i).2)
          ∂(Measure.pi fun _ : ι ↦ P.map fun ω ↦ (X ω, Y ω))) ≤
      mutualInfoRV X Y P := by
  classical
  obtain ⟨C₀, hC₀⟩ := hbd
  let C : ℝ := max C₀ 0
  have hC : ∀ a b, |f a b| ≤ C := fun a b ↦ (hC₀ a b).trans (le_max_left _ _)
  let ρ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  let μ₀ : Measure (α × β) := (P.map X).prod (P.map Y)
  let μB : Measure (ι → α × β) := Measure.pi fun _ : ι ↦ ρ
  let K : ℝ := Fintype.card ι
  have hK_pos : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  have hK_ne : K ≠ 0 := hK_pos.ne'
  let term : ι → (ι → α × β) → ℝ := fun i b ↦
    Real.log (Real.exp (f (b i).1 (b i).2) / (K⁻¹ * ∑ j : ι, Real.exp (f (b i).1 (b j).2)))
  have hterm_meas : ∀ i : ι, Measurable (term i) := fun i ↦
    ((measurable_exp_pair hf (measurable_fst.comp (measurable_pi_apply i))
      (measurable_snd.comp (measurable_pi_apply i))).div
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_exp_pair hf (measurable_fst.comp (measurable_pi_apply i))
          (measurable_snd.comp (measurable_pi_apply j))))).log
  have hterm_bound : ∀ (i : ι) (b : ι → α × β), |term i b| ≤ 2 * C := fun i b ↦ by
    let Z := K⁻¹ * ∑ j : ι, Real.exp (f (b i).1 (b j).2)
    have hZ_pos : 0 < Z := mul_pos (inv_pos.2 hK_pos)
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty)
    have hZ_lo : Real.exp (-C) ≤ Z := by
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Real.exp_le_exp.2 (neg_le_of_abs_le (hC (b i).1 (b j).2))
      have hm := mul_le_mul_of_nonneg_left (by simpa using hs) (inv_pos.2 hK_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul] at hm
    have hZ_hi : Z ≤ Real.exp C := by
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Real.exp_le_exp.2 (le_of_abs_le (hC (b i).1 (b j).2))
      have hm := mul_le_mul_of_nonneg_left (by simpa using hs) (inv_pos.2 hK_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul] at hm
    have hlogZ : |Real.log Z| ≤ C := abs_le.2
      ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ_lo,
       by simpa [Real.log_exp] using Real.log_le_log hZ_pos hZ_hi⟩
    have hteq : term i b = f (b i).1 (b i).2 - Real.log Z := by
      dsimp only [term]; rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    rw [hteq]
    linarith [(abs_sub (f (b i).1 (b i).2) (Real.log Z)).trans (add_le_add (hC _ _) hlogZ)]
  have hterm_int : ∀ i : ι, Integrable (term i) μB := fun i ↦
    .of_bound (hterm_meas i).aestronglyMeasurable (2 * C) (ae_of_all _ (hterm_bound i))
  have hterm_le_mi : ∀ i₀ : ι, ENNReal.ofReal (∫ b, term i₀ b ∂μB) ≤ mutualInfoRV X Y P := by
    intro i₀
    let ι' := {j : ι // j ≠ i₀}
    let g : (α × β) × (ι' → β) → ℝ := fun p ↦ Real.log (Real.exp (f p.1.1 p.1.2) /
      (K⁻¹ * (Real.exp (f p.1.1 p.1.2) + ∑ j : ι', Real.exp (f p.1.1 (p.2 j)))))
    have hg_meas : Measurable g :=
      ((measurable_exp_pair hf (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)).div
        (measurable_const.mul ((measurable_exp_pair hf (measurable_fst.comp measurable_fst)
          (measurable_snd.comp measurable_fst)).add
          (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_exp_pair hf (measurable_fst.comp measurable_fst)
              ((measurable_pi_apply j).comp measurable_snd))))).log
    have hg_bd : ∀ p : (α × β) × (ι' → β), |g p| ≤ 2 * C := by
      rintro ⟨⟨x₀, y₀⟩, yrest⟩
      let y_all : ι → β := fun j ↦ if hj : j = i₀ then y₀ else yrest ⟨j, hj⟩
      have hsub : ∑ j : ι', Real.exp (f x₀ (yrest j)) = ∑ j : ι', Real.exp (f x₀ (y_all j.1)) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [y_all, dite_eq_right j.2]
      have hsum_eq : Real.exp (f x₀ y₀) + ∑ j : ι', Real.exp (f x₀ (yrest j)) =
          ∑ j : ι, Real.exp (f x₀ (y_all j)) := by
        rw [hsub, show y₀ = y_all i₀ from by simp [y_all]]
        exact sum_subtype_ne_add i₀ (fun j ↦ Real.exp (f x₀ (y_all j)))
      have hgeq : g ((x₀, y₀), yrest) = term i₀ (fun j ↦ (x₀, y_all j)) := by
        dsimp only [g, term]; simp [y_all, hsum_eq]
      exact hgeq ▸ hterm_bound i₀ (fun j ↦ (x₀, y_all j))
    let projBatch : (ι → α × β) → (α × β) × (ι' → β) := fun b ↦ (b i₀, fun j ↦ (b j.1).2)
    have hπ_meas : Measurable projBatch := (measurable_pi_apply i₀).prodMk
      (measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j.1))
    let μRest : Measure (ι' → β) := Measure.pi fun _ : ι' ↦ P.map Y
    have hμRest_prob : IsProbabilityMeasure μRest := by dsimp [μRest]; infer_instance
    have hπ_map : μB.map projBatch = ρ.prod μRest := by
      have he := measurePreserving_piSplitAt ρ i₀
      have hgm : Measurable (fun (r : ι' → α × β) (j : ι') ↦ (r j).2) :=
        measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j)
      have hproj_meas : Measurable (Prod.map (id : α × β → α × β)
          (fun (r : ι' → α × β) (j : ι') ↦ (r j).2)) := measurable_id.prodMap hgm
      rw [show projBatch = (Prod.map (id : α × β → α × β)
          (fun (r : ι' → α × β) (j : ι') ↦ (r j).2)) ∘ (piSplitAt i₀) from rfl,
        ← Measure.map_map hproj_meas he.measurable,
        he.map_eq, (Measure.map_prod_map ρ (Measure.pi fun _ : ι' ↦ ρ) measurable_id hgm).symm,
        Measure.map_id]
      congr 1; rw [Measure.pi_map_pi (f := fun _ : ι' ↦ (Prod.snd : α × β → β))
        (fun _ ↦ measurable_snd.aemeasurable)]
      congr 1; funext _; exact Measure.snd_map_prodMk₀ hX hY
    have hterm_eq_g : term i₀ = g ∘ projBatch := by
      ext b; dsimp only [term, g, projBatch, Function.comp_apply]; congr 3
      exact (sum_subtype_ne_add i₀ (fun j ↦ Real.exp (f (b i₀).1 (b j).2))).symm
    have hg_int_μ : Integrable g (ρ.prod μRest) :=
      .of_bound hg_meas.aestronglyMeasurable (2 * C) (ae_of_all _ hg_bd)
    have hexp_g_bd : ∀ p : (α × β) × (ι' → β), ‖Real.exp (g p)‖ ≤ K := by
      rintro ⟨⟨x₀, y₀⟩, yrest⟩
      have hden_pos : 0 < K⁻¹ * (Real.exp (f x₀ y₀) + ∑ j : ι', Real.exp (f x₀ (yrest j))) :=
        mul_pos (inv_pos.2 hK_pos) (add_pos_of_pos_of_nonneg (Real.exp_pos _)
          (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le))
      have hexp_eq : Real.exp (g ((x₀, y₀), yrest)) = Real.exp (f x₀ y₀) /
          (K⁻¹ * (Real.exp (f x₀ y₀) + ∑ j : ι', Real.exp (f x₀ (yrest j)))) :=
        Real.exp_log (div_pos (Real.exp_pos _) hden_pos)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexp_eq, div_le_iff₀ hden_pos]
      have hsum_nn : 0 ≤ ∑ j : ι', Real.exp (f x₀ (yrest j)) :=
        Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le
      calc Real.exp (f x₀ y₀) ≤ Real.exp (f x₀ y₀) + ∑ j : ι', Real.exp (f x₀ (yrest j)) :=
            le_add_of_nonneg_right hsum_nn
        _ = K * (K⁻¹ * (Real.exp (f x₀ y₀) + ∑ j : ι', Real.exp (f x₀ (yrest j)))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hK_ne, one_mul]
    have hexp_g_int_ν : Integrable (fun p ↦ Real.exp (g p)) (μ₀.prod μRest) :=
      .of_bound (Real.measurable_exp.comp hg_meas).aestronglyMeasurable K (ae_of_all _ hexp_g_bd)
    have hE_exp_eq_one : ∫ p, Real.exp (g p) ∂(μ₀.prod μRest) = 1 := by
      let h_fn : α × β × (ι' → β) → ℝ := fun q ↦ Real.exp (g ((q.1, q.2.1), q.2.2))
      have h_assoc : MeasurePreserving
          (MeasurableEquiv.prodAssoc : (α × β) × (ι' → β) ≃ᵐ α × β × (ι' → β))
          (μ₀.prod μRest) ((P.map X).prod ((P.map Y).prod μRest)) :=
        measurePreserving_prodAssoc (P.map X) (P.map Y) μRest
      have h_int_prod : Integrable h_fn ((P.map X).prod ((P.map Y).prod μRest)) := by
        rw [← h_assoc.map_eq, integrable_map_measure (by fun_prop) h_assoc.measurable.aemeasurable]
        exact hexp_g_int_ν
      have h_eq : (fun p : (α × β) × (ι' → β) ↦ Real.exp (g p)) =
          fun p ↦ h_fn (MeasurableEquiv.prodAssoc p) := by ext ⟨⟨_, _⟩, _⟩; rfl
      rw [h_eq, h_assoc.integral_comp' (g := h_fn), integral_prod _ h_int_prod]
      have hinner_one : ∀ x₀ : α,
          ∫ q : β × (ι' → β), h_fn (x₀, q) ∂((P.map Y).prod μRest) = 1 := fun x₀ ↦ by
        let μY_pi : Measure (ι → β) := Measure.pi fun _ : ι ↦ P.map Y
        have heY := measurePreserving_piSplitAt (P.map Y) i₀
        let termY : ι → (ι → β) → ℝ := fun k y ↦
          Real.exp (f x₀ (y k)) / (K⁻¹ * ∑ j : ι, Real.exp (f x₀ (y j)))
        have htermY_meas : ∀ k : ι, Measurable (termY k) := fun k ↦
          (measurable_exp_pair hf measurable_const (measurable_pi_apply k)).div
            (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
              measurable_exp_pair hf measurable_const (measurable_pi_apply j)))
        have htermY_int : ∀ k : ι, Integrable (termY k) μY_pi := fun k ↦
          .of_bound (htermY_meas k).aestronglyMeasurable K (ae_of_all _ fun y ↦ by
            have hden_pos : 0 < K⁻¹ * ∑ j : ι, Real.exp (f x₀ (y j)) := mul_pos (inv_pos.2 hK_pos)
              (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hden_pos.le),
              div_le_iff₀ hden_pos]
            calc Real.exp (f x₀ (y k)) ≤ ∑ j : ι, Real.exp (f x₀ (y j)) := Finset.single_le_sum
                  (f := fun j ↦ Real.exp (f x₀ (y j))) (fun j _ ↦ (Real.exp_pos _).le)
                  (Finset.mem_univ k)
              _ = K * (K⁻¹ * ∑ j : ι, Real.exp (f x₀ (y j))) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hK_ne, one_mul])
        have heq_map : ∫ q : β × (ι' → β), h_fn (x₀, q) ∂((P.map Y).prod μRest) =
            ∫ y : ι → β, termY i₀ y ∂μY_pi := by
          rw [← heY.map_eq, integral_map heY.measurable.aemeasurable]
          · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            change Real.exp (g ((x₀, y i₀), fun j ↦ y j.1)) = termY i₀ y; dsimp only [g, termY]
            have hpos : 0 < Real.exp (f x₀ (y i₀)) / (K⁻¹ * ∑ j : ι, Real.exp (f x₀ (y j))) :=
              div_pos (Real.exp_pos _) (mul_pos (inv_pos.2 hK_pos)
                (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))
            rw [sum_subtype_ne_add i₀ (fun j ↦ Real.exp (f x₀ (y j))), Real.exp_log hpos]
          · have hgm_in : Measurable fun q : β × (ι' → β) ↦ Real.exp (g ((x₀, q.1), q.2)) :=
              Real.measurable_exp.comp ((measurable_exp_pair hf measurable_const measurable_fst).div
                (measurable_const.mul ((measurable_exp_pair hf measurable_const measurable_fst).add
                  (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_exp_pair hf
                    measurable_const ((measurable_pi_apply j).comp measurable_snd))))).log
            exact hgm_in.aestronglyMeasurable
        have hperm_eq : ∀ k : ι, ∫ y, termY i₀ y ∂μY_pi = ∫ y, termY k y ∂μY_pi := fun k ↦ by
          have hp := measurePreserving_piPermEquiv (P.map Y) (Equiv.swap i₀ k)
          calc ∫ y, termY i₀ y ∂μY_pi
              = ∫ y, termY i₀ (piPermEquiv (Equiv.swap i₀ k) y) ∂μY_pi :=
                (hp.integral_comp' (termY i₀)).symm
            _ = ∫ y, termY k y ∂μY_pi := by
                refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                change Real.exp (f x₀ (y (Equiv.swap i₀ k i₀))) /
                  (K⁻¹ * ∑ j : ι, Real.exp (f x₀ (y (Equiv.swap i₀ k j)))) = termY k y
                rw [Equiv.swap_apply_left]; dsimp only [termY]; congr 2
                exact Equiv.sum_comp (Equiv.swap i₀ k) (fun j ↦ Real.exp (f x₀ (y j)))
        have havg : ∫ y, termY i₀ y ∂μY_pi = K⁻¹ * ∑ k : ι, ∫ y, termY k y ∂μY_pi := by
          have hsum_eq : ∑ k : ι, ∫ y, termY k y ∂μY_pi = K * ∫ y, termY i₀ y ∂μY_pi := by
            simp_rw [← hperm_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K]
          rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul]
        have hsum_one : (fun y : ι → β ↦ K⁻¹ * ∑ k : ι, termY k y) = fun _ ↦ (1 : ℝ) := by
          ext y; dsimp only [termY]; rw [← Finset.sum_div, mul_div_assoc', div_self]
          exact ne_of_gt (mul_pos (inv_pos.2 hK_pos)
            (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))
        rw [heq_map, havg, ← integral_finsetSum _ (fun k _ ↦ htermY_int k), ← integral_const_mul,
          hsum_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
      simp_rw [hinner_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hg_int_μ hexp_g_int_ν
    rw [hE_exp_eq_one, Real.log_one, sub_zero] at hdv
    have hkl : klDiv (ρ.prod μRest) (μ₀.prod μRest) = mutualInfoRV X Y P := by
      rw [Measure.klDiv_prod_left, measure_univ, one_mul, mutualInfoRV_eq_klDiv hX hY]
    have hint_eq : ∫ b, term i₀ b ∂μB = ∫ p, g p ∂(ρ.prod μRest) := by
      rw [← hπ_map, integral_map hπ_meas.aemeasurable hg_meas.aestronglyMeasurable, hterm_eq_g]; rfl
    exact hint_eq ▸ hdv.trans_eq hkl
  have havg_eq : ∫ b : ι → α × β, infonceLoss f (fun i ↦ (b i).1) (fun i ↦ (b i).2) ∂μB =
      K⁻¹ * ∑ i : ι, ∫ b, term i b ∂μB := by
    change ∫ b : ι → α × β, K⁻¹ * ∑ i : ι, term i b ∂μB = _
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hterm_int i)]
  rw [havg_eq]
  by_cases hfin : mutualInfoRV X Y P = ∞
  · simp [hfin]
  · rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    have hsum_le : ∑ i : ι, ∫ b, term i b ∂μB ≤ K * (mutualInfoRV X Y P).toReal :=
      (Finset.sum_le_sum fun i _ ↦
        (ENNReal.ofReal_le_iff_le_toReal hfin).1 (hterm_le_mi i)).trans_eq (by simp [K])
    calc K⁻¹ * ∑ i : ι, ∫ b, term i b ∂μB ≤ K⁻¹ * (K * (mutualInfoRV X Y P).toReal) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_pos.2 hK_pos).le
      _ = (mutualInfoRV X Y P).toReal := by rw [← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul]

end DonskerVaradhanAndInfoNCE

end Papers.arxiv_2312_10019
