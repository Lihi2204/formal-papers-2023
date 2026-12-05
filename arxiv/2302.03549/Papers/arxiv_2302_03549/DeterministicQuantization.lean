module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Song, Kai Wan, Zhenyu Liao, Giuseppe
   Caire, "An Achievable and Analytic Solution to Information Bottleneck for Gaussian Mixtures",
   arXiv:2302.03549 (v1), https://arxiv.org/abs/2302.03549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03549.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Order.IntermediateValue

/-!
# Achievable Information Bottleneck via Multi-Level Deterministic Quantization

Multi-level deterministic quantization for the scalar symmetric Gaussian mixture information
bottleneck problem, its $\lceil e^R \rceil$-level quantile design, consistency on $[0, \infty)$,
and binary classification error (`arXiv:2302.03549v1`) under standard Lean axioms.

## Main declarations
* `detQuantIndex`, `detQuantFinKernel`, `detQuantMap`, `detQuantKernel`, `ibDetQuantOptimalRate`,
  `detQuantLevels`, `detQuantTargetProb`, `detQuantTargetEntropy`, `detQuantShift`,
  `detQuantThresholds`, `detQuantAchievableRate`, `prop_det_quant`, `detQuantAchievableRate_zero`,
  `gmmPosterior`, `tendsto_detQuantAchievableRate_atTop`, `misclassProb_detQuantKernel`.

## Source correspondence
* `\label{sec:det_Q}`,
  `\label{eq:constriat_detfunc}` (`paper_v7.tex:452-472`): `detQuantIndex`,
  `setOf_val_detQuantIndex_le`, `setOf_lt_val_detQuantIndex`, `setOf_detQuantIndex_eq_zero`,
  `setOf_detQuantIndex_eq_Ioc`, `setOf_detQuantIndex_eq_last`,
  `awgnBpskKernel_real_detQuantIndex_zero`, `awgnBpskKernel_real_detQuantIndex_Ioc`,
  `awgnBpskKernel_real_detQuantIndex_last`, `detQuantFinKernel`, `detQuantMap`, `detQuantKernel`,
  `ibComplexity_detQuantFinKernel`, `ibComplexity_detQuantKernel`, `ibRelevance_detQuantKernel`,
  `ibDetQuantAchievableSet`, `ibDetQuantOptimalRate`, `ibDetQuantOptimalRate_le_ibOptimalRate`.
* `\label{eq:prob_t}`, `\label{eq:Q_points}`
  (`paper_v7.tex:474-511`): `detQuantLevels`, `detQuantTargetProb`, `detQuantTargetEntropy`,
  `existsUnique_detQuantTargetEntropy_eq`, `detQuantShift`, `strictMono_gmmCDF`, `surjOn_gmmCDF`,
  `detQuantThresholds`, `gmmMeasure_real_detQuantIndex_eq`,
  `gmmMeasure_real_Icc_detQuantThresholds`, `detQuantAchievableRate`, `prop_det_quant`.
* Remark (`paper_v7.tex:513-515`): `detQuantAchievableRate_zero`,
  `mutualInfoYX_eq_log_two_sub_integral_binEntropy`, `tendsto_detQuantAchievableRate_atTop`.
* `\label{prop:derterm_Q_2}`, `\label{eq:error_multi_a}`
  (`paper_v7.tex:761-780, 3568-3595`): `misclassProb_detQuantKernel`.

## Formalization Notes
None.
-/

public section
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2302_03549

/-! ### General multi-level deterministic interval quantizer -/
/-- Bin index of `x : ℝ` under an `L`-level threshold quantizer `q : Fin (L - 1) → ℝ`. -/
noncomputable def detQuantIndex {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (x : ℝ) : Fin L :=
  ⟨(Finset.univ.filter fun i : Fin (L - 1) ↦ q i < x).card, by
    have := (Finset.card_filter_le Finset.univ fun i : Fin (L - 1) ↦ q i < x).trans_eq
      (Fintype.card_fin (L - 1)); omega⟩
@[simp] theorem val_detQuantIndex {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (x : ℝ) :
    (detQuantIndex hL q x).val = (Finset.univ.filter fun i : Fin (L - 1) ↦ q i < x).card := by rfl
private lemma monotone_detQuantIndex {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) :
    Monotone (detQuantIndex hL q) := fun _ _ hxy ↦ by
  rw [Fin.le_def, val_detQuantIndex, val_detQuantIndex]
  exact Finset.card_le_card fun _ hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hxy⟩
@[fun_prop] theorem measurable_detQuantIndex {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) :
    Measurable (detQuantIndex hL q) := by
  let cnt : ℝ → ℕ := fun x ↦ ∑ i : Fin (L - 1), (Ioi (q i)).indicator (fun _ ↦ 1) x
  have h : detQuantIndex hL q = (fun k ↦ if hk : k < L then ⟨k, hk⟩ else ⟨0, hL⟩) ∘ cnt := by
    ext x; have hc : (detQuantIndex hL q x).val = cnt x := by
      rw [val_detQuantIndex, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hq : q i < x <;> simp [hq]
    dsimp; split_ifs with hk <;> [exact hc; exact absurd (hc ▸ (detQuantIndex hL q x).isLt) hk]
  exact h ▸ (measurable_of_countable _).comp
    (Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioi)
private lemma val_detQuantIndex_le_iff {L : ℕ} (hL : 0 < L) {q : Fin (L - 1) → ℝ} (hq : Monotone q)
    {m : ℕ} (hm : m < L - 1) (x : ℝ) : (detQuantIndex hL q x).val ≤ m ↔ x ≤ q ⟨m, hm⟩ := by
  refine ⟨fun hle ↦ le_of_not_gt fun hgt ↦ ?_, fun hx ↦ ?_⟩
  · have hsub : Finset.Iic ⟨m, hm⟩ ⊆ Finset.univ.filter fun i : Fin (L - 1) ↦ q i < x :=
      fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hq (Finset.mem_Iic.mp hi)).trans_lt hgt⟩
    have hcard := (Fin.card_Iic ⟨m, hm⟩).symm.trans_le (Finset.card_le_card hsub)
    rw [← val_detQuantIndex hL q x] at hcard; dsimp at hcard; omega
  · have hsub : (Finset.univ.filter fun i : Fin (L - 1) ↦ q i < x) ⊆ Finset.Iio ⟨m, hm⟩ :=
      fun _ hi ↦ Finset.mem_Iio.mpr <| lt_of_not_ge fun hge ↦
        not_lt_of_ge (hq hge) ((Finset.mem_filter.mp hi).2.trans_le hx)
    exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iio ⟨m, hm⟩)
private lemma lt_val_detQuantIndex_iff {L : ℕ} (hL : 0 < L) {q : Fin (L - 1) → ℝ} (hq : Monotone q)
    {m : ℕ} (hm : m < L - 1) (x : ℝ) : m < (detQuantIndex hL q x).val ↔ q ⟨m, hm⟩ < x := by
  rw [← not_le, val_detQuantIndex_le_iff hL hq hm, not_le]
theorem setOf_val_detQuantIndex_le {L : ℕ} (hL : 0 < L) {q : Fin (L - 1) → ℝ} (hq : Monotone q)
    {m : ℕ} (hm : m < L - 1) : {x : ℝ | (detQuantIndex hL q x).val ≤ m} = Set.Iic (q ⟨m, hm⟩) :=
  Set.ext (val_detQuantIndex_le_iff hL hq hm)
theorem setOf_lt_val_detQuantIndex {L : ℕ} (hL : 0 < L) {q : Fin (L - 1) → ℝ} (hq : Monotone q)
    {m : ℕ} (hm : m < L - 1) : {x : ℝ | m < (detQuantIndex hL q x).val} = Set.Ioi (q ⟨m, hm⟩) :=
  Set.ext (lt_val_detQuantIndex_iff hL hq hm)
theorem setOf_detQuantIndex_eq_zero {L : ℕ} (hL : 0 < L) (hL2 : 2 ≤ L) {q : Fin (L - 1) → ℝ}
    (hq : Monotone q) : {x : ℝ | detQuantIndex hL q x = ⟨0, hL⟩} = Set.Iic (q ⟨0, by omega⟩) := by
  ext x; rw [mem_ofPred_eq, mem_Iic, Fin.ext_iff, Fin.val_mk, ← Nat.le_zero,
    val_detQuantIndex_le_iff hL hq (by omega)]
theorem setOf_detQuantIndex_eq_Ioc {L : ℕ} (hL : 0 < L) {q : Fin (L - 1) → ℝ} (hq : Monotone q)
    (j : Fin L) (hj0 : 0 < j.val) (hj1 : j.val + 1 < L) : {x : ℝ | detQuantIndex hL q x = j} =
      Set.Ioc (q ⟨j.val - 1, by omega⟩) (q ⟨j.val, by omega⟩) := by
  ext x; rw [mem_ofPred_eq, mem_Ioc, ← lt_val_detQuantIndex_iff hL hq (by omega),
    ← val_detQuantIndex_le_iff hL hq (by omega), Fin.ext_iff]; omega
theorem setOf_detQuantIndex_eq_last {L : ℕ} (hL : 0 < L) (hL2 : 2 ≤ L) {q : Fin (L - 1) → ℝ}
    (hq : Monotone q) (j : Fin L) (hjL : j.val + 1 = L) :
    {x : ℝ | detQuantIndex hL q x = j} = Set.Ioi (q ⟨L - 2, by omega⟩) := by
  ext x; have := (detQuantIndex hL q x).isLt
  rw [mem_ofPred_eq, mem_Ioi, ← lt_val_detQuantIndex_iff hL hq (by omega), Fin.ext_iff]; omega
private lemma probReal_compl_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) : μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, ← measureReal_def]
private lemma gaussianReal_real_Ioi_one (m a : ℝ) :
    (gaussianReal m 1).real (Ioi a) = gaussianQ (a - m) := by
  rw [show gaussianReal m 1 = (gaussianReal 0 1).map (fun u ↦ u + m) by
    simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) m).symm,
    map_measureReal_apply (by measurability) measurableSet_Ioi,
    show (fun u : ℝ ↦ u + m) ⁻¹' Ioi a = Ioi (a - m) by ext u; simp [sub_lt_iff_lt_add],
    gaussianQ_eq_measureReal_Ioi]
private lemma gaussianReal_real_Iic_one (m b : ℝ) :
    (gaussianReal m 1).real (Iic b) = 1 - gaussianQ (b - m) := by
  rw [← compl_Ioi, probReal_compl_eq measurableSet_Ioi, gaussianReal_real_Ioi_one]
private lemma gaussianReal_real_Ioc_one (m a b : ℝ) (hab : a ≤ b) :
    (gaussianReal m 1).real (Ioc a b) = gaussianQ (a - m) - gaussianQ (b - m) := by
  rw [← show Iic b \ Iic a = Ioc a b by ext x; simp [mem_Ioc],
    measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic,
    gaussianReal_real_Iic_one, gaussianReal_real_Iic_one]; ring
theorem awgnBpskKernel_real_detQuantIndex_zero (β : ℝ) (b : Bool) {L : ℕ} (hL : 0 < L)
    (hL2 : 2 ≤ L) {q : Fin (L - 1) → ℝ} (hq : Monotone q) :
    (awgnBpskKernel β b).real {x : ℝ | detQuantIndex hL q x = ⟨0, hL⟩} =
      1 - gaussianQ (q ⟨0, by omega⟩ - β * bipolarSign b) := by
  rw [awgnBpskKernel_apply, setOf_detQuantIndex_eq_zero hL hL2 hq, gaussianReal_real_Iic_one]
theorem awgnBpskKernel_real_detQuantIndex_Ioc (β : ℝ) (b : Bool) {L : ℕ} (hL : 0 < L)
    {q : Fin (L - 1) → ℝ} (hq : Monotone q) (j : Fin L) (hj0 : 0 < j.val) (hj1 : j.val + 1 < L) :
    (awgnBpskKernel β b).real {x : ℝ | detQuantIndex hL q x = j} =
      gaussianQ (q ⟨j.val - 1, by omega⟩ - β * bipolarSign b) -
        gaussianQ (q ⟨j.val, by omega⟩ - β * bipolarSign b) := by
  rw [awgnBpskKernel_apply, setOf_detQuantIndex_eq_Ioc hL hq j hj0 hj1]
  exact gaussianReal_real_Ioc_one _ _ _ (hq (Fin.mk_le_mk.mpr (by omega)))
theorem awgnBpskKernel_real_detQuantIndex_last (β : ℝ) (b : Bool) {L : ℕ} (hL : 0 < L)
    (hL2 : 2 ≤ L) {q : Fin (L - 1) → ℝ} (hq : Monotone q) (j : Fin L) (hjL : j.val + 1 = L) :
    (awgnBpskKernel β b).real {x : ℝ | detQuantIndex hL q x = j} =
      gaussianQ (q ⟨L - 2, by omega⟩ - β * bipolarSign b) := by
  rw [awgnBpskKernel_apply, setOf_detQuantIndex_eq_last hL hL2 hq j hjL, gaussianReal_real_Ioi_one]
/-- Deterministic Markov kernel mapping scalar observations `x : ℝ` to `Fin L`. -/
noncomputable def detQuantFinKernel {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) :
    Kernel ℝ (Fin L) := Kernel.deterministic (detQuantIndex hL q) (measurable_detQuantIndex hL q)
@[simp] theorem detQuantFinKernel_apply {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (x : ℝ) :
    detQuantFinKernel hL q x = Measure.dirac (detQuantIndex hL q x) :=
  Kernel.deterministic_apply _ _
instance instIsMarkovKernelDetQuantFinKernel {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) :
    IsMarkovKernel (detQuantFinKernel hL q) := by delta detQuantFinKernel; infer_instance
/-- Real-valued deterministic quantizer map sending `x` to `t (detQuantIndex hL q x)`. -/
noncomputable def detQuantMap {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (t : Fin L → ℝ)
    (x : ℝ) : ℝ := t (detQuantIndex hL q x)
@[simp] theorem detQuantMap_apply {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (t : Fin L → ℝ)
    (x : ℝ) : detQuantMap hL q t x = t (detQuantIndex hL q x) := by rfl
@[fun_prop] theorem measurable_detQuantMap {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ)
    (t : Fin L → ℝ) : Measurable (detQuantMap hL q t) :=
  (measurable_of_countable t).comp (measurable_detQuantIndex hL q)
/-- Deterministic Markov kernel on `ℝ` induced by `detQuantMap hL q t`. -/
noncomputable def detQuantKernel {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (t : Fin L → ℝ) :
    Kernel ℝ ℝ := Kernel.deterministic (detQuantMap hL q t) (measurable_detQuantMap hL q t)
@[simp] theorem detQuantKernel_apply {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (t : Fin L → ℝ)
    (x : ℝ) : detQuantKernel hL q t x = Measure.dirac (detQuantMap hL q t x) :=
  Kernel.deterministic_apply _ _
instance instIsMarkovKernelDetQuantKernel {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ)
    (t : Fin L → ℝ) : IsMarkovKernel (detQuantKernel hL q t) := by
  delta detQuantKernel; infer_instance
private lemma detQuantKernel_eq_map {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) (t : Fin L → ℝ) :
    detQuantKernel hL q t = (detQuantFinKernel hL q).map t := by
  ext x s hs; rw [detQuantKernel_apply, Kernel.map_apply' _ (measurable_of_countable t) x hs,
    detQuantFinKernel_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (measurable_of_countable t hs)]; rfl
private lemma exists_measurable_leftInverse_fin {L : ℕ} (hL : 0 < L) {t : Fin L → ℝ}
    (ht : Function.Injective t) : ∃ r : ℝ → Fin L, Measurable r ∧ Function.LeftInverse r t := by
  let idx : ℝ → ℕ := fun y ↦ ∑ k : Fin L, ({t k} : Set ℝ).indicator (fun _ ↦ k.val) y
  refine ⟨(fun k ↦ if hk : k < L then ⟨k, hk⟩ else ⟨0, hL⟩) ∘ idx, (measurable_of_countable _).comp
    (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.indicator (measurableSet_singleton (t k))), fun j ↦ ?_⟩
  have hsum : idx (t j) = j.val := (Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [show t j ≠ t k from fun heq ↦ hkj (ht heq).symm])
    (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp)
  dsimp; rw [hsum]; split_ifs with hk <;> [rfl; exact absurd j.isLt hk]
/-- For a deterministic finite-level quantizer, $I(X; T) = H(T)$. -/
theorem ibComplexity_detQuantFinKernel (β : ℝ) {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ) :
    ibComplexity β (detQuantFinKernel hL q) =
      ENNReal.ofReal (shannonEntropyReal ((gmmMeasure β).map (detQuantIndex hL q))) := by
  set ν := (gmmMeasure β).map (detQuantIndex hL q)
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply (measurable_detQuantIndex hL q) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  set ρ := ν ⊗ₘ (Kernel.id : Kernel (Fin L) (Fin L))
  have hc : condEntropyReal ρ = 0 := by
    rw [show ρ = ν.map fun ω ↦ (ω, ω) from Measure.compProd_deterministic measurable_id,
      ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self (g := id) (V := id) (P := ν) measurable_id aemeasurable_id
  rw [show detQuantFinKernel hL q = (Kernel.id : Kernel (Fin L) (Fin L)).comap
      (detQuantIndex hL q) (measurable_detQuantIndex hL q) by
    ext x s hs; rw [detQuantFinKernel_apply, Kernel.comap_apply, Kernel.id_apply],
    ibComplexity_comap_eq β (measurable_detQuantIndex hL q) Kernel.id,
    ← ENNReal.ofReal_toReal (mutualInfo_ne_top_of_fintype ρ)]
  exact congrArg ENNReal.ofReal (by
    rw [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_snd_add_condEntropyReal ρ, hc,
      Measure.fst_compProd ν Kernel.id]; ring)
theorem ibComplexity_detQuantKernel (β : ℝ) {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ)
    {t : Fin L → ℝ} (ht : Function.Injective t) : ibComplexity β (detQuantKernel hL q t) =
      ENNReal.ofReal (shannonEntropyReal ((gmmMeasure β).map (detQuantIndex hL q))) := by
  rcases exists_measurable_leftInverse_fin hL ht with ⟨r, hr, hrt⟩
  rw [detQuantKernel_eq_map, ibComplexity_map_of_leftInverse β (detQuantFinKernel hL q)
    (measurable_of_countable t) hr hrt, ibComplexity_detQuantFinKernel]
theorem ibRelevance_detQuantKernel (β : ℝ) {L : ℕ} (hL : 0 < L) (q : Fin (L - 1) → ℝ)
    {t : Fin L → ℝ} (ht : Function.Injective t) :
    ibRelevance β (detQuantKernel hL q t) = ibRelevance β (detQuantFinKernel hL q) := by
  rcases exists_measurable_leftInverse_fin hL ht with ⟨r, hr, hrt⟩
  rw [detQuantKernel_eq_map,
    ibRelevance_map_of_leftInverse β (detQuantFinKernel hL q) (measurable_of_countable t) hr hrt]
/-- Achievable relevance values $I(Y; T)$ for $L$-level monotone deterministic quantizers. -/
def ibDetQuantAchievableSet (β : ℝ) (L : ℕ) (hL : 0 < L) (R : ℝ) : Set ℝ :=
  {v | ∃ q : Fin (L - 1) → ℝ, Monotone q ∧
    shannonEntropyReal ((gmmMeasure β).map (detQuantIndex hL q)) ≤ R ∧
    v = ibRelevance β (detQuantFinKernel hL q)}
/-- Optimal relevance curve of the $L$-level deterministic quantization IB subproblem. -/
noncomputable def ibDetQuantOptimalRate (β : ℝ) (L : ℕ) (hL : 0 < L) (R : ℝ) : ℝ :=
  sSup (ibDetQuantAchievableSet β L hL R)
theorem bddAbove_ibDetQuantAchievableSet (β : ℝ) (L : ℕ) (hL : 0 < L) (R : ℝ) :
    BddAbove (ibDetQuantAchievableSet β L hL R) :=
  ⟨mutualInfoYX β, fun _ ⟨q, _, _, h⟩ ↦ h ▸ ibRelevance_le_mutualInfoYX β (detQuantFinKernel hL q)⟩
/-- Restricting the IB problem to $L$-level deterministic quantizers lower-bounds $I^\star$. -/
theorem ibDetQuantOptimalRate_le_ibOptimalRate (β : ℝ) (L : ℕ) (hL : 0 < L) (R : ℝ) :
    ibDetQuantOptimalRate β L hL R ≤ ibOptimalRate β R := by
  rcases eq_empty_or_nonempty (ibDetQuantAchievableSet β L hL R) with hempty | hne
  · simp [ibDetQuantOptimalRate, hempty, ibOptimalRate_nonneg]
  · refine csSup_le hne fun v ⟨q, _, hqR, hv⟩ ↦ ?_; subst hv
    rcases exists_measurable_leftInverse_fin hL
      (fun a b (hab : (a.val : ℝ) = b.val) ↦ Fin.ext (Nat.cast_injective hab)) with ⟨r, hr, hrt⟩
    exact ibRelevance_le_ibOptimalRate_of_leftInverse β R (detQuantFinKernel hL q)
      (measurable_of_countable _) hr hrt
      ((ibComplexity_detQuantFinKernel β hL q).trans_le (ENNReal.ofReal_le_ofReal hqR))

/-! ### Analytic $\lceil e^R \rceil$-level probability design and Gaussian mixture quantiles -/
/-- Number of quantization levels $L(R) = \lceil e^R \rceil$. -/
noncomputable def detQuantLevels (R : ℝ) : ℕ := Nat.ceil (Real.exp R)
theorem detQuantLevels_pos (R : ℝ) : 0 < detQuantLevels R := Nat.ceil_pos.mpr (exp_pos R)
@[simp] theorem detQuantLevels_zero : detQuantLevels 0 = 1 := by simp [detQuantLevels]
theorem two_le_detQuantLevels {R : ℝ} (hR : 0 < R) : 2 ≤ detQuantLevels R := by
  rw [detQuantLevels]; have hexp := one_lt_exp_iff.mpr hR; by_contra hlt
  have hle : (⌈exp R⌉₊ : ℝ) ≤ 1 := by exact_mod_cast (show ⌈exp R⌉₊ ≤ 1 by omega)
  linarith [Nat.le_ceil (exp R)]
theorem detQuantLevels_eq_two {R : ℝ} (hR0 : 0 < R) (hR2 : R ≤ Real.log 2) :
    detQuantLevels R = 2 := by
  refine le_antisymm ?_ (two_le_detQuantLevels hR0); rw [detQuantLevels, Nat.ceil_le]
  exact (exp_le_exp.mpr hR2).trans_eq (by rw [exp_log two_pos]; norm_num)
theorem log_detQuantLevels_sub_one_lt {R : ℝ} (hR : 0 < R) :
    Real.log ((detQuantLevels R : ℝ) - 1) < R := by
  have h2 : (2 : ℝ) ≤ detQuantLevels R := by exact_mod_cast two_le_detQuantLevels hR
  rw [log_lt_iff_lt_exp (by linarith), detQuantLevels]
  linarith [Nat.ceil_lt_add_one (exp_nonneg R)]
theorem le_log_detQuantLevels (R : ℝ) : R ≤ Real.log (detQuantLevels R) :=
  (le_log_iff_exp_le (by exact_mod_cast detQuantLevels_pos R)).mpr (Nat.le_ceil (exp R))
/-- Target bin probability profile $p_j(R, \Delta)$ on `Fin (detQuantLevels R)`. -/
noncomputable def detQuantTargetProb (R Δ : ℝ) (j : Fin (detQuantLevels R)) : ℝ :=
  if j.val = 0 then 1 / (detQuantLevels R : ℝ) - Δ
  else 1 / (detQuantLevels R : ℝ) + Δ / ((detQuantLevels R : ℝ) - 1)
/-- Discrete Shannon entropy of `detQuantTargetProb R Δ`. -/
noncomputable def detQuantTargetEntropy (R Δ : ℝ) : ℝ :=
  ∑ j : Fin (detQuantLevels R), Real.negMulLog (detQuantTargetProb R Δ j)
private lemma sum_fin_ite_zero {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (∑ j : Fin n, if j.val = 0 then a else b) = a + ((n - 1 : ℕ) : ℝ) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
    Finset.sum_congr rfl (g := fun _ ↦ b) fun j hj ↦ by
      have : j.val ≠ 0 := fun hv ↦ (Finset.ne_of_mem_erase hj) (Fin.ext hv); simp [this]]
  simp [Finset.card_erase_of_mem]
@[simp] theorem detQuantTargetEntropy_zero_zero : detQuantTargetEntropy 0 0 = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    have hj : j.val = 0 := by have := j.isLt.trans_eq detQuantLevels_zero; omega
    simp [detQuantTargetProb, hj]
theorem detQuantTargetEntropy_eq {R : ℝ} (hR : 0 < R) (Δ : ℝ) :
    detQuantTargetEntropy R Δ = Real.negMulLog (1 / (detQuantLevels R : ℝ) - Δ) +
      ((detQuantLevels R : ℝ) - 1) *
        Real.negMulLog (1 / (detQuantLevels R : ℝ) + Δ / ((detQuantLevels R : ℝ) - 1)) := by
  have := two_le_detQuantLevels hR; let L : ℝ := detQuantLevels R; rw [detQuantTargetEntropy]
  simp_rw [show ∀ j : Fin (detQuantLevels R), negMulLog (detQuantTargetProb R Δ j) =
    if j.val = 0 then negMulLog (1 / L - Δ) else negMulLog (1 / L + Δ / (L - 1)) from
    fun j ↦ by rw [detQuantTargetProb]; split_ifs <;> rfl]
  rw [sum_fin_ite_zero (detQuantLevels_pos R), Nat.cast_sub (by omega), Nat.cast_one]
@[fun_prop] theorem continuous_detQuantTargetEntropy (R : ℝ) :
    Continuous (detQuantTargetEntropy R) := by
  unfold detQuantTargetEntropy
  have (j : Fin (detQuantLevels R)) : Continuous fun Δ ↦ negMulLog (detQuantTargetProb R Δ j) := by
    refine continuous_negMulLog.comp ?_; unfold detQuantTargetProb; split_ifs <;> fun_prop
  fun_prop
theorem detQuantTargetEntropy_at_zero (R : ℝ) :
    detQuantTargetEntropy R 0 = Real.log (detQuantLevels R) := by
  have hpos : (0 : ℝ) < detQuantLevels R := by exact_mod_cast detQuantLevels_pos R
  rw [detQuantTargetEntropy]; simp_rw [show ∀ j : Fin (detQuantLevels R),
    detQuantTargetProb R 0 j = (detQuantLevels R : ℝ)⁻¹ from fun j ↦ by
      simp only [detQuantTargetProb, sub_zero, zero_div, add_zero, one_div]; split_ifs <;> rfl]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, negMulLog, log_inv]
  field_simp
theorem detQuantTargetEntropy_at_one_div {R : ℝ} (hR : 0 < R) :
    detQuantTargetEntropy R (1 / (detQuantLevels R : ℝ)) =
      Real.log ((detQuantLevels R : ℝ) - 1) := by
  rw [detQuantTargetEntropy_eq hR]
  have h2 : (2 : ℝ) ≤ detQuantLevels R := by exact_mod_cast two_le_detQuantLevels hR
  set L := (detQuantLevels R : ℝ); have : 0 < L := by linarith
  have : 0 < L - 1 := by linarith
  rw [sub_self, negMulLog_zero, zero_add,
    show 1 / L + (1 / L) / (L - 1) = (L - 1)⁻¹ by field_simp; ring, negMulLog, log_inv]; field_simp
theorem strictAntiOn_detQuantTargetEntropy {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (detQuantTargetEntropy R) (Set.Icc 0 (1 / (detQuantLevels R : ℝ))) := by
  have h2 : (2 : ℝ) ≤ detQuantLevels R := by exact_mod_cast two_le_detQuantLevels hR
  set L := (detQuantLevels R : ℝ); have hL1 : 0 < L - 1 := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / L))
    (continuous_detQuantTargetEntropy R).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; have hp0 : 0 < 1 / L - x := by linarith [hx.2]
  have hp1 : 0 < 1 / L + x / (L - 1) := by have := div_pos hx.1 hL1; positivity
  have hs0 : HasDerivAt (fun u : ℝ ↦ negMulLog (1 / L - u)) ((-log (1 / L - x) - 1) * (0 - 1)) x :=
    (hasDerivAt_negMulLog hp0.ne').comp x ((hasDerivAt_const x (1 / L)).sub (hasDerivAt_id' x))
  have hs1 : HasDerivAt (fun u : ℝ ↦ (L - 1) * negMulLog (1 / L + u / (L - 1)))
      ((L - 1) * ((-log (1 / L + x / (L - 1)) - 1) * (0 + 1 / (L - 1)))) x :=
    ((hasDerivAt_negMulLog hp1.ne').comp x
      ((hasDerivAt_const x (1 / L)).add ((hasDerivAt_id' x).div_const (L - 1)))).const_mul (L - 1)
  have hder : HasDerivAt (detQuantTargetEntropy R)
      (log (1 / L - x) - log (1 / L + x / (L - 1))) x := by
    rw [show detQuantTargetEntropy R = fun u : ℝ ↦
      negMulLog (1 / L - u) + (L - 1) * negMulLog (1 / L + u / (L - 1)) from
        funext (detQuantTargetEntropy_eq hR)]
    convert hs0.add hs1 using 1; field_simp [hL1.ne']; ring
  rw [hder.deriv]; linarith [log_lt_log hp0
    (show 1 / L - x < 1 / L + x / (L - 1) by linarith [hx.1, div_pos hx.1 hL1])]
/-- Unique shift `Δ ∈ [0, 1 / L]` solving `detQuantTargetEntropy R Δ = R` for `0 < R`. -/
theorem existsUnique_detQuantTargetEntropy_eq {R : ℝ} (hR : 0 < R) :
    ∃! Δ : ℝ, Δ ∈ Set.Icc (0 : ℝ) (1 / (detQuantLevels R : ℝ)) ∧
      detQuantTargetEntropy R Δ = R := by
  have : (0 : ℝ) < detQuantLevels R := by exact_mod_cast detQuantLevels_pos R
  obtain ⟨Δ, hΔIcc, hΔeq⟩ := intermediate_value_Icc'
    (by positivity : 0 ≤ 1 / (detQuantLevels R : ℝ))
    (continuous_detQuantTargetEntropy R).continuousOn (by
      rw [detQuantTargetEntropy_at_one_div hR, detQuantTargetEntropy_at_zero]
      exact ⟨(log_detQuantLevels_sub_one_lt hR).le, le_log_detQuantLevels R⟩)
  exact ⟨Δ, ⟨hΔIcc, hΔeq⟩, fun _ ⟨hI, he⟩ ↦
    (strictAntiOn_detQuantTargetEntropy hR).injOn hI hΔIcc (he.trans hΔeq.symm)⟩
/-- Probability shift $\Delta(R)$ solving $H(T) = R$ for $R > 0$, and `0` for $R \le 0$. -/
noncomputable def detQuantShift (R : ℝ) : ℝ :=
  if hR : 0 < R then (existsUnique_detQuantTargetEntropy_eq hR).choose else 0
theorem detQuantShift_of_nonpos {R : ℝ} (hR : R ≤ 0) : detQuantShift R = 0 := by
  rw [detQuantShift]; split_ifs with hpos <;> [linarith; rfl]
@[simp] theorem detQuantShift_zero : detQuantShift 0 = 0 := detQuantShift_of_nonpos le_rfl
theorem detQuantShift_nonneg (R : ℝ) : 0 ≤ detQuantShift R := by
  rw [detQuantShift]; split_ifs with hR <;>
    [exact (existsUnique_detQuantTargetEntropy_eq hR).choose_spec.1.1.1; exact le_rfl]
theorem detQuantShift_lt_one_div (R : ℝ) : detQuantShift R < 1 / (detQuantLevels R : ℝ) := by
  rw [detQuantShift]; split_ifs with hR
  · rcases (existsUnique_detQuantTargetEntropy_eq hR).choose_spec.1 with ⟨⟨_, hle⟩, heq⟩
    exact lt_of_le_of_ne hle fun htop ↦ (log_detQuantLevels_sub_one_lt hR).ne
      ((detQuantTargetEntropy_at_one_div hR).symm.trans (htop ▸ heq))
  · have : (0 : ℝ) < detQuantLevels R := by exact_mod_cast detQuantLevels_pos R
    positivity
theorem detQuantTargetEntropy_detQuantShift {R : ℝ} (hR : 0 ≤ R) :
    detQuantTargetEntropy R (detQuantShift R) = R := by
  rcases eq_or_lt_of_le hR with rfl | hpos; · simp
  rw [detQuantShift]; split_ifs with h <;>
    [exact (existsUnique_detQuantTargetEntropy_eq h).choose_spec.1.2; exact absurd hpos h]
theorem detQuantTargetProb_detQuantShift_pos (R : ℝ) (j : Fin (detQuantLevels R)) :
    0 < detQuantTargetProb R (detQuantShift R) j := by
  rw [detQuantTargetProb]; split_ifs with hj; · linarith [detQuantShift_lt_one_div R]
  have h2 : (2 : ℝ) ≤ detQuantLevels R := by
    exact_mod_cast (show 2 ≤ detQuantLevels R by have := j.isLt; omega)
  linarith [div_nonneg (detQuantShift_nonneg R) (by linarith : 0 ≤ (detQuantLevels R : ℝ) - 1),
    show 0 < 1 / (detQuantLevels R : ℝ) by positivity]
theorem sum_detQuantTargetProb_detQuantShift (R : ℝ) :
    ∑ j : Fin (detQuantLevels R), detQuantTargetProb R (detQuantShift R) j = 1 := by
  simp_rw [detQuantTargetProb]
  rw [sum_fin_ite_zero (detQuantLevels_pos R), Nat.cast_sub (detQuantLevels_pos R), Nat.cast_one]
  by_cases hR : 0 < R
  · have h2 : (2 : ℝ) ≤ detQuantLevels R := by exact_mod_cast two_le_detQuantLevels hR
    set L := (detQuantLevels R : ℝ)
    field_simp [show L ≠ 0 by linarith, show L - 1 ≠ 0 by linarith]; ring
  · have hLne : (detQuantLevels R : ℝ) ≠ 0 := by exact_mod_cast (detQuantLevels_pos R).ne'
    rw [detQuantShift_of_nonpos (not_lt.mp hR)]; field_simp [hLne]; ring

/-! ### Gaussian mixture CDF properties and quantile thresholds -/
@[fun_prop] theorem continuous_gmmCDF (β : ℝ) : Continuous (gmmCDF β) := by
  rw [funext (gmmCDF_eq_one_sub_gaussianQ β)]
  exact continuous_const.sub (((continuous_gaussianQ.comp (continuous_id.sub continuous_const)).add
    (continuous_gaussianQ.comp (continuous_id.add continuous_const))).div_const 2)
theorem strictMono_gmmCDF (β : ℝ) : StrictMono (gmmCDF β) := fun x y hxy ↦ by
  rw [gmmCDF_eq_one_sub_gaussianQ, gmmCDF_eq_one_sub_gaussianQ]
  linarith [strictAnti_gaussianQ (show x - β < y - β by linarith),
    strictAnti_gaussianQ (show x + β < y + β by linarith)]
private lemma gmmCDF_eq_add (β : ℝ) :
    gmmCDF β = fun x ↦ 1 - (gaussianQ (x + -β) + gaussianQ (x + β)) / 2 :=
  funext fun x ↦ by rw [gmmCDF_eq_one_sub_gaussianQ, sub_eq_add_neg x β]
theorem tendsto_gmmCDF_atBot (β : ℝ) : Tendsto (gmmCDF β) atBot (𝓝 0) := by
  rw [gmmCDF_eq_add]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_gaussianQ_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)).add
      (tendsto_gaussianQ_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds))).div_const 2)
theorem tendsto_gmmCDF_atTop (β : ℝ) : Tendsto (gmmCDF β) atTop (𝓝 1) := by
  rw [gmmCDF_eq_add]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_gaussianQ_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)).add
      (tendsto_gaussianQ_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))).div_const 2)
/-- The Gaussian mixture CDF maps `ℝ` onto `(0, 1)`. -/
theorem surjOn_gmmCDF (β : ℝ) : Set.SurjOn (gmmCDF β) Set.univ (Set.Ioo 0 1) := by
  rintro p ⟨hp0, hp1⟩
  rcases ((tendsto_gmmCDF_atBot β).eventually (gt_mem_nhds hp0)).exists with ⟨a, ha⟩
  rcases eventually_atTop.mp ((tendsto_gmmCDF_atTop β).eventually (lt_mem_nhds hp1)) with ⟨b₀, hb₀⟩
  rcases intermediate_value_Icc (le_max_left a b₀) (continuous_gmmCDF β).continuousOn
    ⟨ha.le, (hb₀ _ (le_max_right a b₀)).le⟩ with ⟨x, _, hx⟩
  exact ⟨x, mem_univ x, hx⟩
theorem existsUnique_detQuantThreshold (β R : ℝ) (i : Fin (detQuantLevels R - 1)) :
    ∃! x : ℝ, gmmCDF β x = ∑ j : Fin (detQuantLevels R) with j.val ≤ i.val,
      detQuantTargetProb R (detQuantShift R) j := by
  set S := Finset.univ.filter fun j : Fin (detQuantLevels R) ↦ j.val ≤ i.val
  have hp := detQuantTargetProb_detQuantShift_pos R
  let j0 : Fin (detQuantLevels R) := ⟨0, detQuantLevels_pos R⟩
  let jlast : Fin (detQuantLevels R) := ⟨detQuantLevels R - 1, by have := i.isLt; omega⟩
  have htot := sum_detQuantTargetProb_detQuantShift R; rw [← Finset.sum_add_sum_compl S] at htot
  have hmem : (∑ j ∈ S, detQuantTargetProb R (detQuantShift R) j) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hp j0).trans_le (Finset.single_le_sum (fun j _ ↦ (hp j).le) (by simp [S, j0])), by
      linarith [(hp jlast).trans_le (Finset.single_le_sum (fun j _ ↦ (hp j).le) (show jlast ∈ Sᶜ by
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S, jlast]
        have := i.isLt; omega))]⟩
  rcases surjOn_gmmCDF β hmem with ⟨x, _, hx⟩
  exact ⟨x, hx, fun _ hy ↦ (strictMono_gmmCDF β).injective (hy.trans hx.symm)⟩
/-- Quantile thresholds $q_i(\beta, R)$ uniquely matching cumulative target bin probabilities. -/
noncomputable def detQuantThresholds (β R : ℝ) (i : Fin (detQuantLevels R - 1)) : ℝ :=
  (existsUnique_detQuantThreshold β R i).choose
@[simp] theorem gmmCDF_detQuantThresholds (β R : ℝ) (i : Fin (detQuantLevels R - 1)) :
    gmmCDF β (detQuantThresholds β R i) = ∑ j : Fin (detQuantLevels R) with j.val ≤ i.val,
      detQuantTargetProb R (detQuantShift R) j :=
  (existsUnique_detQuantThreshold β R i).choose_spec.1
theorem strictMono_detQuantThresholds (β R : ℝ) : StrictMono (detQuantThresholds β R) := by
  intro i₁ i₂ hi; refine (strictMono_gmmCDF β).lt_iff_lt.mp ?_
  rw [gmmCDF_detQuantThresholds, gmmCDF_detQuantThresholds]
  set S₁ := Finset.univ.filter fun j : Fin (detQuantLevels R) ↦ j.val ≤ i₁.val
  set S₂ := Finset.univ.filter fun j : Fin (detQuantLevels R) ↦ j.val ≤ i₂.val
  have hsub : S₁ ⊆ S₂ := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hj ⊢
    exact hj.trans (Fin.le_def.mp hi.le)
  let j₂ : Fin (detQuantLevels R) := ⟨i₂.val, by have := i₂.isLt; omega⟩
  have hp := detQuantTargetProb_detQuantShift_pos R
  rw [← Finset.sum_sdiff hsub]; linarith [(hp j₂).trans_le (Finset.single_le_sum
    (fun j _ ↦ (hp j).le) (show j₂ ∈ S₂ \ S₁ by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, j₂,
        le_rfl, not_le]; exact hi))]
private lemma gmmMeasure_real_Ioc_eq_sub_gmmCDF (β a b : ℝ) (hab : a ≤ b) :
    (gmmMeasure β).real (Ioc a b) = gmmCDF β b - gmmCDF β a := by
  rw [← show Iic b \ Iic a = Ioc a b by ext u; simp [mem_Ioc],
    measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic, gmmCDF_def, gmmCDF_def]
/-- Every quantile bin has exact Gaussian mixture probability `detQuantTargetProb`. -/
theorem gmmMeasure_real_detQuantIndex_eq (β R : ℝ) (j : Fin (detQuantLevels R)) :
    (gmmMeasure β).real
        {x : ℝ | detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) x = j} =
      detQuantTargetProb R (detQuantShift R) j := by
  let L := detQuantLevels R; have hpos := detQuantLevels_pos R
  have hmono := (strictMono_detQuantThresholds β R).monotone
  by_cases hL2 : 2 ≤ L
  · by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, hpos⟩ from Fin.ext hj0, setOf_detQuantIndex_eq_zero hpos hL2 hmono,
        ← gmmCDF_def, gmmCDF_detQuantThresholds, show (Finset.univ.filter fun k : Fin L ↦
          k.val ≤ 0) = {⟨0, hpos⟩} by ext k; simp [Fin.ext_iff], Finset.sum_singleton]
    · by_cases hj1 : j.val + 1 < L
      · rw [setOf_detQuantIndex_eq_Ioc hpos hmono j (Nat.pos_of_ne_zero hj0) hj1,
          gmmMeasure_real_Ioc_eq_sub_gmmCDF β _ _ (hmono (Fin.mk_le_mk.mpr (by omega))),
          gmmCDF_detQuantThresholds, gmmCDF_detQuantThresholds,
          show (Finset.univ.filter fun k : Fin L ↦ k.val ≤ j.val) =
            insert j (Finset.univ.filter fun k ↦ k.val ≤ j.val - 1) by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega, Finset.sum_insert (by simp; omega)]; ring
      · rw [setOf_detQuantIndex_eq_last hpos hL2 hmono j (by have := j.isLt; omega), ← compl_Iic,
          probReal_compl_eq measurableSet_Iic, ← gmmCDF_def, gmmCDF_detQuantThresholds,
          ← sum_detQuantTargetProb_detQuantShift R,
          show (Finset.univ.filter fun k : Fin L ↦ k.val ≤ L - 2) = Finset.univ.erase j by
            ext k; have := k.isLt; have := j.isLt
            simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ,
              true_and, and_true]; omega,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
  · have hL1 : L = 1 := by omega
    rw [show {x : ℝ | detQuantIndex hpos (detQuantThresholds β R) x = j} = univ by
      ext x; have := (detQuantIndex hpos (detQuantThresholds β R) x).isLt; have := j.isLt
      simp only [mem_ofPred_eq, mem_univ, iff_true, Fin.ext_iff]; omega, probReal_univ,
      detQuantShift_of_nonpos (le_of_not_gt fun h ↦ by have := two_le_detQuantLevels h; omega),
      detQuantTargetProb]
    simp [show j.val = 0 by have := j.isLt; omega, show detQuantLevels R = 1 from hL1]
theorem gmmMeasure_real_Icc_detQuantThresholds (β R : ℝ) (j : Fin (detQuantLevels R))
    (hj0 : 1 ≤ j.val) (hj1 : j.val + 1 < detQuantLevels R) :
    (gmmMeasure β).real (Set.Icc (detQuantThresholds β R ⟨j.val - 1, by omega⟩)
      (detQuantThresholds β R ⟨j.val, by omega⟩)) =
      detQuantTargetProb R (detQuantShift R) j := by
  rw [gmmMeasure_real_Icc_eq_Ioc, ← setOf_detQuantIndex_eq_Ioc (detQuantLevels_pos R)
    (strictMono_detQuantThresholds β R).monotone j hj0 hj1, gmmMeasure_real_detQuantIndex_eq]
/-- Achievable relevance $I_2(\Delta) = I(Y; T)$ of the $\lceil e^R \rceil$-level quantizer. -/
noncomputable def detQuantAchievableRate (β R : ℝ) : ℝ :=
  ibRelevance β (detQuantFinKernel (detQuantLevels_pos R) (detQuantThresholds β R))
lemma detQuantAchievableRate_def (β R : ℝ) :
    detQuantAchievableRate β R =
      ibRelevance β (detQuantFinKernel (detQuantLevels_pos R) (detQuantThresholds β R)) := by rfl
/-- If `0 ≤ R`, the $\lceil e^R \rceil$-level quantizer gives $I(X; T) = R$ and bounds $I^\star$. -/
theorem prop_det_quant (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ibComplexity β (detQuantFinKernel (detQuantLevels_pos R) (detQuantThresholds β R)) =
      ENNReal.ofReal R ∧ detQuantAchievableRate β R ≤
        ibDetQuantOptimalRate β (detQuantLevels R) (detQuantLevels_pos R) R ∧
      detQuantAchievableRate β R ≤ ibOptimalRate β R := by
  let hpos := detQuantLevels_pos R; let q := detQuantThresholds β R
  have hent : shannonEntropyReal ((gmmMeasure β).map (detQuantIndex hpos q)) = R := by
    refine (?_ : _ = detQuantTargetEntropy R (detQuantShift R)).trans
      (detQuantTargetEntropy_detQuantShift hR)
    rw [shannonEntropyReal_def, detQuantTargetEntropy]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg negMulLog <|
      (map_measureReal_apply (measurable_detQuantIndex _ _) (measurableSet_singleton _)).trans
        (gmmMeasure_real_detQuantIndex_eq β R j)
  have hle : detQuantAchievableRate β R ≤ ibDetQuantOptimalRate β (detQuantLevels R) hpos R :=
    le_csSup (bddAbove_ibDetQuantAchievableSet β _ _ R)
      ⟨q, (strictMono_detQuantThresholds β R).monotone, hent.le, rfl⟩
  exact ⟨by rw [ibComplexity_detQuantFinKernel, hent], hle,
    hle.trans (ibDetQuantOptimalRate_le_ibOptimalRate β _ _ R)⟩

/-! ### Boundary behavior at $R = 0$ and asymptotic consistency as $R \to \infty$ -/
/-- At zero compression budget $R = 0$, `detQuantAchievableRate β 0 = 0`. -/
@[simp] theorem detQuantAchievableRate_zero (β : ℝ) : detQuantAchievableRate β 0 = 0 :=
  le_antisymm ((prop_det_quant β le_rfl).2.2.trans_eq (ibOptimalRate_zero β))
    (ibRelevance_nonneg β _)
/-- Posterior probability $\mathbb{P}(Y = 1 \mid X = x) = \frac{\varphi_\beta(x)}{2 g_\beta(x)}$. -/
noncomputable def gmmPosterior (β x : ℝ) : ℝ := gaussianPDFReal β 1 x / (2 * gmmDensity β x)
theorem gmmPosterior_pos (β x : ℝ) : 0 < gmmPosterior β x :=
  div_pos (gaussianPDFReal_pos β 1 x one_ne_zero) (by linarith [gmmDensity_pos β x])
theorem gmmPosterior_lt_one (β x : ℝ) : gmmPosterior β x < 1 := by
  rw [gmmPosterior, div_lt_one (by linarith [gmmDensity_pos β x]), gmmDensity_def]
  linarith [gaussianPDFReal_pos (-β) 1 x one_ne_zero]
theorem one_sub_gmmPosterior (β x : ℝ) :
    1 - gmmPosterior β x = gaussianPDFReal (-β) 1 x / (2 * gmmDensity β x) := by
  rw [gmmPosterior, sub_div' (by linarith [gmmDensity_pos β x]), gmmDensity_def]; ring
@[fun_prop] theorem continuous_gmmPosterior (β : ℝ) : Continuous (gmmPosterior β) := by
  unfold gmmPosterior
  have hpdf : Continuous (gaussianPDFReal β 1) := by unfold gaussianPDFReal; fun_prop
  exact hpdf.div (continuous_const.mul (continuous_gmmDensity β)) fun x ↦
    by linarith [gmmDensity_pos β x]
private lemma integrable_comp_gmmPosterior (β : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ g (gmmPosterior β x)) (gmmMeasure β) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hg.norm.continuousOn
  exact Integrable.of_bound (hg.comp (continuous_gmmPosterior β)).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC ⟨_, ⟨(gmmPosterior_pos β x).le, (gmmPosterior_lt_one β x).le⟩,
      rfl⟩)
private lemma gmmMeasure_real_eq (β : ℝ) (s : Set ℝ) :
    (gmmMeasure β).real s = ((gaussianReal (-β) 1).real s + (gaussianReal β 1).real s) / 2 := by
  have hf (m : ℝ) : (2⁻¹ : ℝ≥0) • gaussianReal m 1 s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [measureReal_def, gmmMeasure_eq_smul_add, add_apply, smul_apply, smul_apply,
    ENNReal.toReal_add (hf (-β)) (hf β), ENNReal.toReal_smul, ENNReal.toReal_smul]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_two, ← measureReal_def]; ring
private lemma setIntegral_gmmPosterior (β : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, gmmPosterior β x ∂gmmMeasure β = (1 / 2) * (gaussianReal β 1).real s := by
  rw [← integral_indicator hs, integral_gmmMeasure, gaussianReal_of_var_ne_zero β one_ne_zero,
    measureReal_def, withDensity_apply _ hs]
  simp_rw [show ∀ x : ℝ, gmmDensity β x • s.indicator (gmmPosterior β) x =
      (1 / 2) * s.indicator (gaussianPDFReal β 1) x from fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx, smul_eq_mul, gmmPosterior]
    field_simp [(gmmDensity_pos β x).ne']]
  rw [integral_const_mul, ← integral_toReal (measurable_gaussianPDF β 1).aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator hs]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hn := ENNReal.toReal_ofReal (gaussianPDFReal_nonneg β 1 x)
  by_cases hx : x ∈ s <;> simp [hx, gaussianPDF, hn]
private lemma half_klFun_two_add_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2) * klFun (2 * (1 - p)) + (1 / 2) * klFun (2 * p) = log 2 - binEntropy p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'; · simp [klFun_apply]; ring
  rcases eq_or_lt_of_le hp1 with rfl | hp1'; · simp [klFun_apply]; ring
  rw [klFun_apply, klFun_apply, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog,
    log_mul two_ne_zero (by linarith), log_mul two_ne_zero hp0'.ne']; ring
/-- Integral representation $I(Y; X) = \ln 2 - \mathbb{E}[h_2(\mathbb{P}(Y = 1 \mid X))]$. -/
theorem mutualInfoYX_eq_log_two_sub_integral_binEntropy (β : ℝ) :
    mutualInfoYX β = Real.log 2 - ∫ x, Real.binEntropy (gmmPosterior β x) ∂gmmMeasure β := by
  have hac_vol : volume ≪ gmmMeasure β := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [gmmMeasure_eq_withDensity, withDensity_apply _ hs, lintegral_eq_zero_iff
      (continuous_gmmDensity β).measurable.ennreal_ofReal] at h0
    simpa [Measure.restrict_apply_univ, gmmDensity_pos β] using ae_iff.mp h0
  have hac_gmm : gmmMeasure β ≪ volume :=
    gmmMeasure_eq_withDensity β ▸ withDensity_absolutelyContinuous _ _
  have hkl (m : ℝ) : (klDiv (gaussianReal m 1) (gmmMeasure β)).toReal =
      ∫ x, klFun (gaussianPDFReal m 1 x / gmmDensity β x) ∂gmmMeasure β := by
    rw [toReal_klDiv_eq_integral_klFun ((gaussianReal_absolutelyContinuous m one_ne_zero).trans
      hac_vol)]; refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_eq_div (ξ := volume)
      (gaussianReal_absolutelyContinuous m one_ne_zero) hac_gmm,
      hac_gmm.ae_le (rnDeriv_gaussianReal m 1), hac_gmm.ae_le (gmmMeasure_eq_withDensity β ▸
        Measure.rnDeriv_withDensity volume (continuous_gmmDensity β).measurable.ennreal_ofReal)]
      with x hdiv h1 h2
    rw [hdiv, h1, h2, gaussianPDF, ← ENNReal.ofReal_div_of_pos (gmmDensity_pos β x),
      ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg m 1 x) (gmmDensity_nonneg β x))]
  have hfin (b : Bool) : (2⁻¹ : ℝ≥0) • klDiv (awgnBpskKernel β b) (gmmMeasure β) ≠ ∞ := by
    rw [gmmMeasure_def]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (((klDiv_apply_comp_uniformBoolMeasure_le_log_two _ b).trans_lt ENNReal.ofReal_lt_top).ne)
  rw [mutualInfoYX_def, bpskAwgnJoint_def, ← channelMutualInfo_def,
    channelMutualInfo_eq_lintegral_klDiv, ← gmmMeasure_def, uniformBoolMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, ENNReal.toReal_add (hfin false) (hfin true), ENNReal.toReal_smul,
    ENNReal.toReal_smul]
  simp only [NNReal.smul_def, smul_eq_mul, show ((2⁻¹ : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
    awgnBpskKernel_false, awgnBpskKernel_true, hkl (-β), hkl β,
    show ∀ x, gaussianPDFReal (-β) 1 x / gmmDensity β x = 2 * (1 - gmmPosterior β x) from
      fun x ↦ by rw [one_sub_gmmPosterior]; ring,
    show ∀ x, gaussianPDFReal β 1 x / gmmDensity β x = 2 * gmmPosterior β x from
      fun x ↦ by rw [gmmPosterior]; ring]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_comp_gmmPosterior β (g := fun p ↦ klFun (2 * (1 - p))) (by fun_prop)).const_mul _)
    ((integrable_comp_gmmPosterior β (g := fun p ↦ klFun (2 * p)) (by fun_prop)).const_mul _)]
  simp_rw [fun x ↦ half_klFun_two_add_eq _ (gmmPosterior_pos β x).le (gmmPosterior_lt_one β x).le]
  rw [integral_sub (integrable_const _) (integrable_comp_gmmPosterior β binEntropy_continuous),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
private lemma gmmMeasure_real_preimage_detQuantIndex_pos (β R : ℝ) (j : Fin (detQuantLevels R)) :
    0 < (gmmMeasure β).real
      (detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) ⁻¹' {j}) :=
  (gmmMeasure_real_detQuantIndex_eq β R j).symm ▸ detQuantTargetProb_detQuantShift_pos R j
private noncomputable def detQuantBinPosterior (β R : ℝ) (j : Fin (detQuantLevels R)) : ℝ :=
  (∫ u in detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) ⁻¹' {j},
    gmmPosterior β u ∂gmmMeasure β) /
    (gmmMeasure β).real (detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) ⁻¹' {j})
private lemma detQuantBinPosterior_mem_Icc (β R : ℝ) (j : Fin (detQuantLevels R)) :
    detQuantBinPosterior β R j ∈ Icc (0 : ℝ) 1 := by
  have hpos := gmmMeasure_real_preimage_detQuantIndex_pos β R j
  rw [detQuantBinPosterior, setIntegral_gmmPosterior β
    (measurable_detQuantIndex _ _ (measurableSet_singleton j))]
  exact ⟨div_nonneg (by positivity) hpos.le, (div_le_one hpos).mpr (by
    rw [gmmMeasure_real_eq]; linarith [measureReal_nonneg (μ := gaussianReal (-β) 1)
      (s := detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) ⁻¹' {j})])⟩
private lemma detQuantAchievableRate_eq_log_two_sub_integral (β R : ℝ) :
    detQuantAchievableRate β R = log 2 - ∫ x, binEntropy
      (detQuantBinPosterior β R (detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) x))
        ∂gmmMeasure β := by
  set f := detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R)
  set κ := detQuantFinKernel (detQuantLevels_pos R) (detQuantThresholds β R)
  set ρ := uniformBoolMeasure ⊗ₘ (κ ∘ₖ awgnBpskKernel β)
  have hf := measurable_detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R)
  have hκ : κ = Kernel.deterministic f hf := rfl
  rw [show detQuantAchievableRate β R = log 2 - condEntropyReal ρ by
    rw [detQuantAchievableRate]; linarith [condEntropyReal_bpsk_eq_log_two_sub_ibRelevance β κ]]
  congr 1; have hsnd_eq : ρ.snd = (gmmMeasure β).map f := by
    rw [Measure.snd_compProd, ← Measure.comp_assoc, ← gmmMeasure_def, hκ,
      Measure.deterministic_comp_eq_map]
  have hsing (b : Bool) (j : Fin (detQuantLevels R)) :
      ρ.real {(b, j)} = (1 / 2) * (awgnBpskKernel β b).real (f ⁻¹' {j}) := by
    rw [measureReal_def, ← singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton b) (measurableSet_singleton j),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      uniformBoolMeasure_singleton, hκ, Kernel.deterministic_comp_eq_map,
      Kernel.map_apply' _ hf _ (measurableSet_singleton j), smul_eq_mul, ENNReal.toReal_mul,
      measureReal_def]; norm_num; ring
  have : IsFiniteMeasure ((gmmMeasure β).map f) := hsnd_eq ▸ inferInstance
  rw [condEntropyReal_def, ← integral_map hf.aemeasurable
    (Measurable.of_discrete (f := fun j ↦ binEntropy (detQuantBinPosterior β R j))
      |>.aestronglyMeasurable), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, hsnd_eq, map_measureReal_apply hf (measurableSet_singleton _),
    hsing true j, hsing false j, awgnBpskKernel_true, awgnBpskKernel_false, smul_eq_mul]
  set M := (gmmMeasure β).real (f ⁻¹' {j}); set p := detQuantBinPosterior β R j
  have hM : 0 < M := gmmMeasure_real_preimage_detQuantIndex_pos β R j
  have hp : (1 / 2) * (gaussianReal β 1).real (f ⁻¹' {j}) = M * p := by
    dsimp only [p, detQuantBinPosterior]
    rw [setIntegral_gmmPosterior β (hf (measurableSet_singleton j)), mul_div_cancel₀ _ hM.ne']
  have hterm (u : ℝ) : M * u * log (M / (M * u)) = M * negMulLog u := by
    by_cases hu : u = 0 <;> [simp [hu];
      (rw [div_mul_eq_div_div, div_self hM.ne', one_div, log_inv, negMulLog]; ring)]
  rw [hp, show (1 / 2) * (gaussianReal (-β) 1).real (f ⁻¹' {j}) = M * (1 - p) by
      linarith [gmmMeasure_real_eq β (f ⁻¹' {j})],
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, hterm p, hterm (1 - p), mul_add]
private lemma tendsto_detQuantPointwisePosterior_atTop (β x : ℝ) :
    Tendsto (fun R : ℝ ↦ detQuantBinPosterior β R
      (detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) x))
      atTop (𝓝 (gmmPosterior β x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    ((continuous_gmmPosterior β).continuousAt (x := x)) (ε / 2) (half_pos hε)
  set η := min (gmmCDF β x - gmmCDF β (x - δ / 2)) (gmmCDF β (x + δ / 2) - gmmCDF β x)
  have hη : 0 < η := lt_min (sub_pos.mpr (strictMono_gmmCDF β (by linarith)))
    (sub_pos.mpr (strictMono_gmmCDF β (by linarith)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_const_nhds.div_atTop
    (tendsto_exp_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun R : ℝ ↦ 1 / (exp R - 1)) atTop (𝓝 0)).eventually (gt_mem_nhds hη)]
    with R hR0 hRη
  let μ := gmmMeasure β
  have h2 : (2 : ℝ) ≤ detQuantLevels R := by exact_mod_cast two_le_detQuantLevels hR0
  set L := (detQuantLevels R : ℝ); have hL1 : 0 < L - 1 := by linarith
  have hmono_f := monotone_detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R)
  set f := detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R); set j := f x
  let B := f ⁻¹' {j}; have hMpos : 0 < μ.real B := gmmMeasure_real_preimage_detQuantIndex_pos β R j
  have hbin_lt : μ.real B < η := by
    change μ.real {u | f u = j} < η; rw [gmmMeasure_real_detQuantIndex_eq]
    have hprob : detQuantTargetProb R (detQuantShift R) j ≤ 1 / (L - 1) := by
      rw [detQuantTargetProb]; split_ifs
      · exact (sub_le_self _ (detQuantShift_nonneg R)).trans
          (one_div_le_one_div_of_le hL1 (by linarith))
      · linarith [div_le_div_of_nonneg_right (detQuantShift_lt_one_div R).le hL1.le,
          show 1 / L + (1 / L) / (L - 1) = 1 / (L - 1) by field_simp; ring]
    exact (hprob.trans (one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr hR0))
      (sub_le_sub_right (Nat.le_ceil (exp R)) 1))).trans_lt hRη
  have hno (a b : ℝ) (hab : a ≤ b) (hsub : Ioc a b ⊆ B) (hge : η ≤ gmmCDF β b - gmmCDF β a) :
      False := by
    have hm := measureReal_mono (μ := μ) hsub (measure_ne_top _ _)
    rw [gmmMeasure_real_Ioc_eq_sub_gmmCDF β a b hab] at hm; linarith
  have hu_dist {u : ℝ} (hu : u ∈ B) : dist u x < δ := by
    have hfu : f u = j := hu
    have hge : x - δ / 2 ≤ u := le_of_not_gt fun hlt ↦ hno (x - δ / 2) x (by linarith)
      (fun w hw ↦ le_antisymm (hmono_f hw.2) (hfu ▸ hmono_f (hlt.trans hw.1).le)) (min_le_left _ _)
    have hle : u ≤ x + δ / 2 := le_of_not_gt fun hgt ↦ hno x (x + δ / 2) (by linarith)
      (fun w hw ↦ le_antisymm (hfu ▸ hmono_f (hw.2.trans_lt hgt).le) (hmono_f hw.1.le))
      (min_le_right _ _)
    rw [dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hdiff : detQuantBinPosterior β R j - gmmPosterior β x =
      (∫ u in B, (gmmPosterior β u - gmmPosterior β x) ∂μ) / μ.real B := by
    change (∫ u in B, gmmPosterior β u ∂μ) / μ.real B - gmmPosterior β x = _
    rw [integral_sub ((integrable_comp_gmmPosterior β (g := fun y ↦ y) continuous_id).integrableOn)
      ((integrable_const (μ := μ) (gmmPosterior β x)).integrableOn),
      setIntegral_const, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hMpos.ne']
  have hnorm : ‖∫ u in B, (gmmPosterior β u - gmmPosterior β x) ∂μ‖ ≤ (ε / 2) * μ.real B :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun u hu ↦ by
      simpa [dist_eq] using (hcont (hu_dist hu)).le
  rw [dist_eq, hdiff, abs_div, abs_of_pos hMpos]
  exact ((div_le_div_of_nonneg_right (by simpa [norm_eq_abs] using hnorm) hMpos.le).trans_eq
    (mul_div_cancel_right₀ _ hMpos.ne')).trans_lt (half_lt_self hε)
/-- As $R \to \infty$, `detQuantAchievableRate β R` converges to `mutualInfoYX β`. -/
theorem tendsto_detQuantAchievableRate_atTop (β : ℝ) :
    Tendsto (detQuantAchievableRate β) atTop (𝓝 (mutualInfoYX β)) := by
  rw [funext (detQuantAchievableRate_eq_log_two_sub_integral β),
    mutualInfoYX_eq_log_two_sub_integral_binEntropy]
  refine tendsto_const_nhds.sub (tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ log 2) (Eventually.of_forall fun R ↦ ?_)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const (log 2)) (Eventually.of_forall fun x ↦
      (binEntropy_continuous.tendsto _).comp (tendsto_detQuantPointwisePosterior_atTop β x)))
  · exact (binEntropy_continuous.measurable.comp
      ((measurable_of_countable (detQuantBinPosterior β R)).comp
        (measurable_detQuantIndex _ _))).aestronglyMeasurable
  · rcases detQuantBinPosterior_mem_Icc β R
      (detQuantIndex (detQuantLevels_pos R) (detQuantThresholds β R) x) with ⟨hp0, hp1⟩
    rw [norm_eq_abs, abs_of_nonneg (binEntropy_nonneg hp0 hp1)]; exact binEntropy_le_log_two

/-! ### Closed-form binary classification error for multi-level deterministic quantization -/
/-- Closed-form misclassification rate under sign rule $\widehat{Y} = \mathbf{1}_{T \ge 0}$. -/
theorem misclassProb_detQuantKernel (β : ℝ) {L : ℕ} (hL : 2 ≤ L) {q : Fin (L - 1) → ℝ}
    (hq : Monotone q) {t : Fin L → ℝ} (ht : Monotone t) (s : Fin (L - 1))
    (hs_neg : t ⟨s.val, by omega⟩ < 0) (hs_nonneg : 0 ≤ t ⟨s.val + 1, by omega⟩) :
    misclassProb β (detQuantKernel (by omega) q t) (fun v : ℝ ↦ decide (0 ≤ v)) =
      (gaussianQ (-q s + β) + gaussianQ (q s + β)) / 2 := by
  let est : ℝ → Bool := fun v ↦ decide (0 ≤ v); have hL0 : 0 < L := by omega
  have hm := measurable_detQuantMap hL0 q t
  have hest : Measurable est := by
    rw [show est = fun v : ℝ ↦ if v ∈ Ici (0 : ℝ) then true else false by
      ext v; by_cases hv : 0 ≤ v <;> simp [est, hv]]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hcut (j : Fin L) : 0 ≤ t j ↔ s.val < j.val :=
    ⟨fun hj ↦ lt_of_not_ge fun h ↦ by linarith [ht (Fin.mk_le_mk.mpr h : j ≤ ⟨s.val, by omega⟩)],
     fun hj ↦ hs_nonneg.trans (ht (Fin.mk_le_mk.mpr hj : ⟨s.val + 1, by omega⟩ ≤ j))⟩
  have hcomp (b : Bool) (A : Set ℝ) (hA : MeasurableSet A) :
      ((detQuantKernel hL0 q t ∘ₖ awgnBpskKernel β) b).real A =
        (awgnBpskKernel β b).real (detQuantMap hL0 q t ⁻¹' A) := by
    rw [detQuantKernel, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hm,
      map_measureReal_apply hm hA]
  rw [misclassProb_eq_half_add_half β (detQuantKernel hL0 q t) hest,
    hcomp false {v : ℝ | est v = true} (hest (measurableSet_singleton true)),
    hcomp true {v : ℝ | est v = false} (hest (measurableSet_singleton false)),
    show detQuantMap hL0 q t ⁻¹' {v : ℝ | est v = true} = Ioi (q s) by
      ext x; change decide (0 ≤ t (detQuantIndex hL0 q x)) = true ↔ x ∈ Ioi (q s)
      rw [decide_eq_true_eq, hcut, lt_val_detQuantIndex_iff hL0 hq s.isLt, mem_Ioi],
    show detQuantMap hL0 q t ⁻¹' {v : ℝ | est v = false} = Iic (q s) by
      ext x; change decide (0 ≤ t (detQuantIndex hL0 q x)) = false ↔ x ∈ Iic (q s)
      rw [decide_eq_false_iff_not, hcut, not_lt, val_detQuantIndex_le_iff hL0 hq s.isLt, mem_Iic],
    awgnBpskKernel_false, awgnBpskKernel_true, gaussianReal_real_Ioi_one, gaussianReal_real_Iic_one,
    sub_neg_eq_add, show 1 - gaussianQ (q s - β) = gaussianQ (-q s + β) by
      rw [← gaussianQ_neg (q s - β)]; ring_nf]; ring
end Papers.arxiv_2302_03549
