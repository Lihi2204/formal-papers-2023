module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_11386.InformationMeasures
public import Papers.arxiv_2302_11386.SequentialAlgorithm

import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Theoretic Error Bounds for Sampled Belief Entropy Search

Single-step information-gain optimality and Pinsker error bounds for the Sampled Belief Entropy
Search (SBES) policy of Xiaohe Luo and Warren B. Powell (`arXiv:2302.11386v1`, Section 4):
optimality of SBES for predictive mutual information, the `L¹` and Pinsker
error bounds between SBES and the oracle policy, the repaired one-step
lower bounds on mutual information (Corollary 4.1.1), and a joint intended-domain witness on
`[0, 1]`.

## Main declarations

* **SBES predictive mutual information optimality (Section A)**:
  `predictiveMI_le_sbes`, `isMaxOn_predictiveMI_iff_isMinOn_condEntropy`,
  `predictiveMI_le_of_isMinOn_condEntropy`.
* **Single-step `L¹` and Pinsker error bounds (Section B)**:
  `abs_perfectMICond_sub_predictiveMI_le`, `l1_sub_dirac_eq_two_mul_prob_ne`,
  `abs_perfectMICond_sub_le_four_mul_prob_ne`, `prob_ne_le_sqrt_half_klDiv`,
  `abs_perfectMICond_sub_le_pinsker`, `abs_perfectMICond_sub_le_pinsker_bits`.
* **Repaired lower bounds on one-step mutual information (Section C)**:
  `perfectMICond_sub_pinsker_le_sbes`, `max_zero_perfectMICond_sub_le_predictiveMI_sbes`.
* **Intended-domain joint witness on `[0, 1]` (Section D)**:
  `predictiveMI_gaussianComparisonKernel_pos_of_strictUnimodal`, `sampleUpdatedPMF`,
  `sampleUpdatedPMF_ne_zero`, `exists_sampleQuadratic_quantizerPartition`, `sampleActions`,
  `sampleActionSet`, `sampleActionSet_mem_Icc`, `sample_sbes_theory_witness`.

## Source correspondence

Formalizes the main theoretical results in Section 4 of
`main.tex` (`arXiv:2302.11386v1`):
* Lemma 4.1: `predictiveMI_le_sbes`,
  `isMaxOn_predictiveMI_iff_isMinOn_condEntropy`, `predictiveMI_le_of_isMinOn_condEntropy`.
* Theorem 4.1 (`\label{bound_error}`, `\eqref{measure_x}`–`\eqref{holder}`):
  `abs_perfectMICond_sub_predictiveMI_le`, `l1_sub_dirac_eq_two_mul_prob_ne`,
  `abs_perfectMICond_sub_le_four_mul_prob_ne`, `prob_ne_le_sqrt_half_klDiv`,
  `abs_perfectMICond_sub_le_pinsker`, `abs_perfectMICond_sub_le_pinsker_bits`.
* Corollary 4.1.1 (repaired one-step lower bounds): `perfectMICond_sub_pinsker_le_sbes`,
  `max_zero_perfectMICond_sub_le_predictiveMI_sbes`.

## Formalization Notes

* Section 4, Corollary 4.1.1 (`arXiv:2302.11386v1`, lines 532–539): clamping `perfectMICond` at `0`
  in `max {I*(\pi*) - 4 \sqrt{2 D_{KL}(p*_\theta || p^n_\theta)}, 0} \le I*(SBES)` can fail because
  `perfectMICond` can be negative (refuted in `Counterexamples.lean`). The unclamped bound on
  `perfectMICond` (`perfectMICond_sub_pinsker_le_sbes`) and the clamped bound on the non-negative
  predictive mutual information `predictiveMI` (`max_zero_perfectMICond_sub_le_predictiveMI_sbes`)
  both hold unconditionally.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_11386

/-! ### Section A: SBES Predictive Mutual Information Optimality (Lemma 4.1) -/

/-- Any action `aSBES` maximizing `predictiveMI` on `S` dominates the predictive mutual information
of every candidate action `a ∈ S`. -/
theorem predictiveMI_le_sbes {ι α : Type*} [MeasurableSpace ι] (pTheta : PMF ι)
    (obsKernel : α → ι → PMF Bool) {S : Set α} {aSBES a : α}
    (hMax : IsMaxOn (fun b ↦ predictiveMI pTheta (obsKernel b)) S aSBES) (ha : a ∈ S) :
    predictiveMI pTheta (obsKernel a) ≤ predictiveMI pTheta (obsKernel aSBES) :=
  hMax ha

/-- Maximizing `predictiveMI` over an action set `S` is equivalent to minimizing expected posterior
conditional entropy `condEntropyBase2RV Prod.fst Prod.snd` over `S`. -/
theorem isMaxOn_predictiveMI_iff_isMinOn_condEntropy {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : α → ι → PMF Bool)
    (S : Set α) (aSBES : α) :
    IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a)) S aSBES ↔
      IsMinOn (fun a ↦ condEntropyBase2RV Prod.fst Prod.snd
        (sbesJointMeasure pTheta (obsKernel a))) S aSBES := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hle : predictiveMI pTheta (obsKernel a) ≤ predictiveMI pTheta (obsKernel aSBES) := h ha
    change condEntropyBase2RV Prod.fst Prod.snd (sbesJointMeasure pTheta (obsKernel aSBES)) ≤
      condEntropyBase2RV Prod.fst Prod.snd (sbesJointMeasure pTheta (obsKernel a))
    rw [predictiveMI_eq_thetaEntropy_sub, predictiveMI_eq_thetaEntropy_sub,
      shannonEntropyBase2RV_fst_sbesJointMeasure,
      shannonEntropyBase2RV_fst_sbesJointMeasure] at hle
    linarith
  · have hle : condEntropyBase2RV Prod.fst Prod.snd (sbesJointMeasure pTheta (obsKernel aSBES)) ≤
        condEntropyBase2RV Prod.fst Prod.snd (sbesJointMeasure pTheta (obsKernel a)) := h ha
    change predictiveMI pTheta (obsKernel a) ≤ predictiveMI pTheta (obsKernel aSBES)
    rw [predictiveMI_eq_thetaEntropy_sub, predictiveMI_eq_thetaEntropy_sub,
      shannonEntropyBase2RV_fst_sbesJointMeasure,
      shannonEntropyBase2RV_fst_sbesJointMeasure]
    linarith

/-- Any action minimizing expected posterior conditional entropy on `S` maximizes `predictiveMI`
over all candidate actions `a ∈ S`. -/
theorem predictiveMI_le_of_isMinOn_condEntropy {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (obsKernel : α → ι → PMF Bool)
    {S : Set α} {aSBES a : α}
    (hMin : IsMinOn (fun b ↦ condEntropyBase2RV Prod.fst Prod.snd
      (sbesJointMeasure pTheta (obsKernel b))) S aSBES)
    (ha : a ∈ S) :
    predictiveMI pTheta (obsKernel a) ≤ predictiveMI pTheta (obsKernel aSBES) :=
  ((isMaxOn_predictiveMI_iff_isMinOn_condEntropy pTheta obsKernel S aSBES).mpr hMin) ha

/-! ### Section B: Single-Step `L¹` and Pinsker Error Bounds (Theorem 4.1) -/

/-- Single-action `L¹` bound between `perfectMICond` and `predictiveMI`: their absolute difference
is at most the `ℓ¹` distance between `pTheta` and the Dirac mass at `kStar`. -/
theorem abs_perfectMICond_sub_predictiveMI_le {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] (pTheta : PMF ι) (kStar : ι)
    (obsKernel : ι → PMF Bool) :
    |perfectMICond pTheta kStar obsKernel - predictiveMI pTheta obsKernel| ≤
      ∑ k : ι, |(pTheta k).toReal - if k = kStar then 1 else 0| := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpoint : Real.binEntropy ((obsKernel kStar true).toReal) =
      ∑ k : ι, (if k = kStar then (1 : ℝ) else 0) *
        Real.binEntropy ((obsKernel k true).toReal) := by
    simp
  have hdiff : perfectMICond pTheta kStar obsKernel - predictiveMI pTheta obsKernel =
      ∑ k : ι, ((pTheta k).toReal - if k = kStar then 1 else 0) *
        (Real.binEntropy ((obsKernel k true).toReal) / Real.log 2) := by
    rw [perfectMICond_eq_binEntropy_sub, predictiveMI_eq_binEntropy_sub, ← sub_div,
      sub_sub_sub_comm, sub_self, zero_sub, neg_sub, hpoint, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  have hq0 : 0 ≤ (obsKernel k true).toReal := ENNReal.toReal_nonneg
  have hq1 : (obsKernel k true).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((obsKernel k).coe_le_one true)
  have hb_nn : 0 ≤ Real.binEntropy ((obsKernel k true).toReal) / Real.log 2 :=
    div_nonneg (Real.binEntropy_nonneg hq0 hq1) hlog_pos.le
  have hb_le : Real.binEntropy ((obsKernel k true).toReal) / Real.log 2 ≤ 1 :=
    (div_le_one hlog_pos).mpr Real.binEntropy_le_log_two
  rw [abs_of_nonneg hb_nn]
  exact mul_le_of_le_one_right (abs_nonneg _) hb_le

/-- The `ℓ¹` distance between `pTheta` and the Dirac indicator at `kStar` equals
`2 * (1 - (pTheta kStar).toReal)`. -/
theorem l1_sub_dirac_eq_two_mul_prob_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pTheta : PMF ι) (kStar : ι) :
    (∑ k : ι, |(pTheta k).toReal - if k = kStar then 1 else 0|) =
      2 * (1 - (pTheta kStar).toReal) := by
  have hsum := PMF.sum_toReal_eq_one pTheta
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kStar)] at hsum ⊢
  have hk_le : (pTheta kStar).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (pTheta.coe_le_one kStar)
  have hhead : |(pTheta kStar).toReal - if kStar = kStar then (1 : ℝ) else 0| =
      1 - (pTheta kStar).toReal := by
    rw [ite_eq_left rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk_le)]
  have htail : (∑ k ∈ Finset.univ.erase kStar,
        |(pTheta k).toReal - if k = kStar then (1 : ℝ) else 0|) =
      ∑ k ∈ Finset.univ.erase kStar, (pTheta k).toReal := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hk), sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [hhead, htail]
  linarith

/-- Single-step information-gain error bound in terms of the misclassification probability
`1 - (pTheta kStar).toReal`: between an oracle maximizer `aOpt` of `perfectMICond` and an SBES
maximizer `aSBES` of `predictiveMI`, the `perfectMICond` gap is at most
`4 * (1 - (pTheta kStar).toReal)`. -/
theorem abs_perfectMICond_sub_le_four_mul_prob_ne {ι α : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (pTheta : PMF ι) (kStar : ι) (obsKernel : α → ι → PMF Bool)
    {S : Set α} {aOpt aSBES : α} (haOpt : aOpt ∈ S) (haSBES : aSBES ∈ S)
    (hOpt : IsMaxOn (fun a ↦ perfectMICond pTheta kStar (obsKernel a)) S aOpt)
    (hSBES : IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a)) S aSBES) :
    |perfectMICond pTheta kStar (obsKernel aOpt) -
        perfectMICond pTheta kStar (obsKernel aSBES)| ≤
      4 * (1 - (pTheta kStar).toReal) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hle_opt : perfectMICond pTheta kStar (obsKernel aSBES) ≤
      perfectMICond pTheta kStar (obsKernel aOpt) := hOpt haSBES
  have hle_sbes : predictiveMI pTheta (obsKernel aOpt) ≤
      predictiveMI pTheta (obsKernel aSBES) := hSBES haOpt
  have h1 := (abs_perfectMICond_sub_predictiveMI_le pTheta kStar (obsKernel aOpt)).trans_eq
    (l1_sub_dirac_eq_two_mul_prob_ne pTheta kStar)
  have h2 := (abs_perfectMICond_sub_predictiveMI_le pTheta kStar (obsKernel aSBES)).trans_eq
    (l1_sub_dirac_eq_two_mul_prob_ne pTheta kStar)
  rw [abs_of_nonneg (sub_nonneg.mpr hle_opt)]
  linarith [(abs_sub_le_iff.mp h1).1, (abs_sub_le_iff.mp h2).2]

/-- Event Pinsker bound for the belief misclassification probability: when `pTheta kStar ≠ 0`,
`1 - (pTheta kStar).toReal ≤ √(D_KL(δ_{kStar} ‖ pTheta) / 2)`. -/
theorem prob_ne_le_sqrt_half_klDiv {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0) :
    1 - (pTheta kStar).toReal ≤
      Real.sqrt
        ((InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal / 2) := by
  have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := (PMF.pure kStar).toMeasure) (ν := pTheta.toMeasure) (measurableSet_singleton kStar)
  have hpure : (PMF.pure kStar).toMeasure.real {kStar} = 1 := by
    rw [Measure.real, (PMF.pure kStar).toMeasure_apply_singleton kStar
      (measurableSet_singleton kStar), PMF.pure_apply_self, ENNReal.toReal_one]
  have hp : pTheta.toMeasure.real {kStar} = (pTheta kStar).toReal := by
    rw [Measure.real, pTheta.toMeasure_apply_singleton kStar (measurableSet_singleton kStar)]
  rw [hpure, hp] at hpin
  have hreal := ENNReal.toReal_mono (klDivBase2_ne_top_of_pmf_ne_zero hk) hpin
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hk_le : (pTheta kStar).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (pTheta.coe_le_one kStar)
  have hsq : (1 - (pTheta kStar).toReal) ^ 2 ≤
      (InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal / 2 := by
    linarith
  simpa [Real.sqrt_sq (sub_nonneg.mpr hk_le)] using Real.sqrt_le_sqrt hsq

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have hlt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr hlt |>.le

private lemma prob_ne_le_sqrt_two_mul_klDiv {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0) :
    1 - (pTheta kStar).toReal ≤
      Real.sqrt
        (2 * (InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal) := by
  refine (prob_ne_le_sqrt_half_klDiv hk).trans (Real.sqrt_le_sqrt ?_)
  have hnn : 0 ≤ (InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal :=
    ENNReal.toReal_nonneg
  linarith

private lemma prob_ne_le_sqrt_two_mul_klDivBase2 {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0) :
    1 - (pTheta kStar).toReal ≤
      Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure) := by
  refine (prob_ne_le_sqrt_two_mul_klDiv hk).trans (Real.sqrt_le_sqrt ?_)
  rw [klDivBase2_def]
  have hnn : 0 ≤ (InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal :=
    ENNReal.toReal_nonneg
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : (InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal ≤
      (InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal /
        Real.log 2 :=
    le_div_self hnn hlog log_two_le_one
  linarith

/-- Single-step Pinsker error bound (with `klDiv` in nats) between the oracle policy `aOpt` and the
SBES policy `aSBES` when `pTheta kStar ≠ 0`. -/
theorem abs_perfectMICond_sub_le_pinsker {ι α : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0)
    (obsKernel : α → ι → PMF Bool) {S : Set α} {aOpt aSBES : α}
    (haOpt : aOpt ∈ S) (haSBES : aSBES ∈ S)
    (hOpt : IsMaxOn (fun a ↦ perfectMICond pTheta kStar (obsKernel a)) S aOpt)
    (hSBES : IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a)) S aSBES) :
    |perfectMICond pTheta kStar (obsKernel aOpt) -
        perfectMICond pTheta kStar (obsKernel aSBES)| ≤
      4 * Real.sqrt
        (2 * (InformationTheory.klDiv (PMF.pure kStar).toMeasure pTheta.toMeasure).toReal) :=
  (abs_perfectMICond_sub_le_four_mul_prob_ne pTheta kStar obsKernel haOpt haSBES hOpt hSBES).trans
    (mul_le_mul_of_nonneg_left (prob_ne_le_sqrt_two_mul_klDiv hk) (by norm_num))

/-- Single-step Pinsker error bound (with base-2 `klDivBase2` in bits) between the oracle policy
`aOpt` and the SBES policy `aSBES` when `pTheta kStar ≠ 0`. -/
theorem abs_perfectMICond_sub_le_pinsker_bits {ι α : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0)
    (obsKernel : α → ι → PMF Bool) {S : Set α} {aOpt aSBES : α}
    (haOpt : aOpt ∈ S) (haSBES : aSBES ∈ S)
    (hOpt : IsMaxOn (fun a ↦ perfectMICond pTheta kStar (obsKernel a)) S aOpt)
    (hSBES : IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a)) S aSBES) :
    |perfectMICond pTheta kStar (obsKernel aOpt) -
        perfectMICond pTheta kStar (obsKernel aSBES)| ≤
      4 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure) :=
  (abs_perfectMICond_sub_le_four_mul_prob_ne pTheta kStar obsKernel haOpt haSBES hOpt hSBES).trans
    (mul_le_mul_of_nonneg_left (prob_ne_le_sqrt_two_mul_klDivBase2 hk) (by norm_num))

/-! ### Section C: Repaired Lower Bounds on One-Step Mutual Information (Corollary 4.1.1) -/

/-- Lower bound on the single-step perfect mutual information `perfectMICond` achieved by the SBES
policy in terms of the oracle optimum and `klDivBase2`. -/
theorem perfectMICond_sub_pinsker_le_sbes {ι α : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0)
    (obsKernel : α → ι → PMF Bool) {S : Set α} {aOpt aSBES : α}
    (haOpt : aOpt ∈ S) (haSBES : aSBES ∈ S)
    (hOpt : IsMaxOn (fun a ↦ perfectMICond pTheta kStar (obsKernel a)) S aOpt)
    (hSBES : IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a)) S aSBES) :
    perfectMICond pTheta kStar (obsKernel aOpt) -
        4 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure) ≤
      perfectMICond pTheta kStar (obsKernel aSBES) := by
  have h := abs_perfectMICond_sub_le_pinsker_bits hk obsKernel haOpt haSBES hOpt hSBES
  linarith [(abs_sub_le_iff.mp h).1]

/-- Nonnegative lower bound on the SBES predictive mutual information `predictiveMI` in terms of
`perfectMICond` at any candidate action `aOpt ∈ S` and `klDivBase2`. -/
theorem max_zero_perfectMICond_sub_le_predictiveMI_sbes {ι α : Type*} [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι}
    (hk : pTheta kStar ≠ 0) (obsKernel : α → ι → PMF Bool) {S : Set α} {aOpt aSBES : α}
    (haOpt : aOpt ∈ S)
    (hSBES : IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a)) S aSBES) :
    max (perfectMICond pTheta kStar (obsKernel aOpt) -
        2 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure)) 0 ≤
      predictiveMI pTheta (obsKernel aSBES) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine max_le ?_ (predictiveMI_nonneg pTheta (obsKernel aSBES))
  have h1 := (abs_perfectMICond_sub_predictiveMI_le pTheta kStar (obsKernel aOpt)).trans_eq
    (l1_sub_dirac_eq_two_mul_prob_ne pTheta kStar)
  have hpin := mul_le_mul_of_nonneg_left (prob_ne_le_sqrt_two_mul_klDivBase2 hk)
    (by norm_num : (0 : ℝ) ≤ 2)
  have hsbes : predictiveMI pTheta (obsKernel aOpt) ≤
      predictiveMI pTheta (obsKernel aSBES) := hSBES haOpt
  linarith [(abs_sub_le_iff.mp h1).1]

/-! ### Section D: Intended-Domain Joint Theory Witness on `[0, 1]` -/

private lemma predictiveMI_pos_of_true_prob_ne {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {obsKernel : ι → PMF Bool} {i j : ι}
    (hi : pTheta i ≠ 0) (hj : pTheta j ≠ 0)
    (hne : (obsKernel i true).toReal ≠ (obsKernel j true).toReal) :
    0 < predictiveMI pTheta obsKernel := by
  refine lt_of_le_of_ne (predictiveMI_nonneg pTheta obsKernel) ?_
  intro hzero
  set ρ := sbesJointMeasure pTheta obsKernel
  have hρ_eq : ρ = ρ.fst.prod ρ.snd := by
    have hind := (predictiveMI_eq_zero_iff_indepFun pTheta obsKernel).mp hzero.symm
    have hmi := (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr hind
    rw [InformationTheory.mutualInfoRV_def] at hmi
    have hid : (ρ.map fun z : ι × Bool ↦ (z.1, z.2)) = ρ := Measure.map_id
    rw [hid, InformationTheory.mutualInfo_eq_zero_iff] at hmi
    exact hmi
  have hprod : ∀ k : ι, ρ.real {(k, true)} = ρ.fst.real {k} * ρ.snd.real {true} := fun k ↦ by
    conv_lhs => rw [hρ_eq]
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real, ← Measure.real]
  have hi_pos : (pTheta i).toReal ≠ 0 :=
    (ENNReal.toReal_pos hi (pTheta.apply_ne_top i)).ne'
  have hj_pos : (pTheta j).toReal ≠ 0 :=
    (ENNReal.toReal_pos hj (pTheta.apply_ne_top j)).ne'
  have hfst_apply : ∀ k : ι, ρ.fst.real {k} = (pTheta k).toReal := fun k ↦ by
    rw [sbesJointMeasure_fst, Measure.real,
      pTheta.toMeasure_apply_singleton k (measurableSet_singleton k)]
  have hi_eq := hprod i
  have hj_eq := hprod j
  rw [sbesJointMeasure_real_singleton, hfst_apply] at hi_eq hj_eq
  have hqi : (obsKernel i true).toReal = ρ.snd.real {true} :=
    mul_left_cancel₀ hi_pos hi_eq
  have hqj : (obsKernel j true).toReal = ρ.snd.real {true} :=
    mul_left_cancel₀ hj_pos hj_eq
  exact hne (hqi.trans hqj.symm)

/-- Comparing two distinct candidate maximizers `xStar i ≠ xStar j` with positive belief weights
`pTheta i ≠ 0` and `pTheta j ≠ 0` under Gaussian noise `0 < σ` yields strictly positive predictive
mutual information. -/
theorem predictiveMI_gaussianComparisonKernel_pos_of_strictUnimodal {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {pTheta : PMF ι} {fFam : ι → ℝ → ℝ}
    {X : Set ℝ} {xStar : ι → ℝ} {σ : ℝ} {i j : ι} (hσ : 0 < σ)
    (hi_uni : IsStrictUnimodalOn (fFam i) X (xStar i))
    (hj_uni : IsStrictUnimodalOn (fFam j) X (xStar j))
    (hij : xStar i ≠ xStar j) (hi_p : pTheta i ≠ 0) (hj_p : pTheta j ≠ 0) :
    0 < predictiveMI pTheta (gaussianComparisonKernel fFam σ (xStar i) (xStar j)) := by
  refine predictiveMI_pos_of_true_prob_ne hi_p hj_p ?_
  rw [toReal_gaussianComparisonKernel_true, toReal_gaussianComparisonKernel_true]
  have hi_mem : xStar i ∈ X := ((isStrictUnimodalOn_iff _ _ _).mp hi_uni).1
  have hj_mem : xStar j ∈ X := ((isStrictUnimodalOn_iff _ _ _).mp hj_uni).1
  have hfi_lt : fFam i (xStar j) < fFam i (xStar i) := by
    refine lt_of_le_of_ne (hi_uni.isMaxOn hj_mem) fun heq ↦ hij.symm ?_
    exact hi_uni.eq_of_isMaxOn hj_mem fun x hx ↦ (hi_uni.isMaxOn hx).trans_eq heq.symm
  have hfj_lt : fFam j (xStar i) < fFam j (xStar j) := by
    refine lt_of_le_of_ne (hj_uni.isMaxOn hi_mem) fun heq ↦ hij ?_
    exact hj_uni.eq_of_isMaxOn hi_mem fun x hx ↦ (hj_uni.isMaxOn hx).trans_eq heq.symm
  have hden : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [max_eq_right hlt.le, min_eq_left hlt.le]
    have hneg : (fFam i (xStar j) - fFam i (xStar i)) / (√2 * σ) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hfi_lt) hden
    have hpos : 0 < (fFam j (xStar j) - fFam j (xStar i)) / (√2 * σ) :=
      div_pos (sub_pos.mpr hfj_lt) hden
    exact (hmono (hneg.trans hpos)).ne
  · rw [max_eq_left hgt.le, min_eq_right hgt.le]
    have hpos : 0 < (fFam i (xStar i) - fFam i (xStar j)) / (√2 * σ) :=
      div_pos (sub_pos.mpr hfi_lt) hden
    have hneg : (fFam j (xStar i) - fFam j (xStar j)) / (√2 * σ) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hfj_lt) hden
    exact (hmono (hneg.trans hpos)).ne'

/-- Genuine `PMF (Fin 3)` formed from the Bayesian-updated weights `sampleUpdatedWeights`. -/
noncomputable def sampleUpdatedPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (sampleUpdatedWeights k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (sampleUpdatedWeights_pos k).le,
      sum_sampleUpdatedWeights, ENNReal.ofReal_one])

/-- Every curve index has strictly nonzero probability under `sampleUpdatedPMF`. -/
theorem sampleUpdatedPMF_ne_zero (k : Fin 3) : sampleUpdatedPMF k ≠ 0 := by
  change ENNReal.ofReal (sampleUpdatedWeights k) ≠ 0
  exact (ENNReal.ofReal_pos.mpr (sampleUpdatedWeights_pos k)).ne'

/-- Existence of a quantizer partition on `[0, 1]` for `sampleQuadraticCenters`. -/
theorem exists_sampleQuadratic_quantizerPartition :
    ∃ (q : ℝ → Fin 3) (part : Fin 3 → Set ℝ),
      IsQuantizerPartition sampleQuadraticCenters (Set.Icc 0 1) q part :=
  exists_quantizerPartition_of_injective
    (fun k ↦ ((isStrictUnimodalOn_iff _ _ _).mp (isStrictUnimodalOn_sampleQuadraticCurves k)).1)
    injective_sampleQuadraticCenters

/-- Three concrete query pairs on `[0, 1] × [0, 1]` formed from `sampleQuadraticCenters`. -/
noncomputable def sampleActions (i : Fin 3) : ℝ × ℝ :=
  if i = 0 then (sampleQuadraticCenters 0, sampleQuadraticCenters 1)
  else if i = 1 then (sampleQuadraticCenters 1, sampleQuadraticCenters 2)
  else (sampleQuadraticCenters 0, sampleQuadraticCenters 0)

/-- Finite candidate action set `Set.range sampleActions` on `[0, 1] × [0, 1]`. -/
noncomputable def sampleActionSet : Set (ℝ × ℝ) :=
  Set.range sampleActions

/-- Domain inclusion: every action in `sampleActionSet` lies in `[0, 1] × [0, 1]`. -/
theorem sampleActionSet_mem_Icc :
    ∀ a ∈ sampleActionSet, a.1 ∈ Set.Icc (0 : ℝ) 1 ∧ a.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem : ∀ k : Fin 3, sampleQuadraticCenters k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ((isStrictUnimodalOn_iff _ _ _).mp (isStrictUnimodalOn_sampleQuadraticCurves k)).1
  rintro _ ⟨i, rfl⟩
  dsimp only [sampleActions]
  split_ifs
  · exact ⟨hmem 0, hmem 1⟩
  · exact ⟨hmem 1, hmem 2⟩
  · exact ⟨hmem 0, hmem 0⟩

private lemma finite_sbes_witness {ι α : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {pTheta : PMF ι} {kStar : ι} (hk : pTheta kStar ≠ 0)
    (obsKernel : α → ι → PMF Bool) {S : Set α} {n : ℕ} [NeZero n] (act : Fin n → α)
    (hS : S = Set.range act)
    {a₀ : α} (ha₀ : a₀ ∈ S) (hpos₀ : 0 < predictiveMI pTheta (obsKernel a₀)) :
    ∃ aOpt ∈ S,
      ∃ aSBES ∈ S,
        IsMaxOn (fun a ↦ perfectMICond pTheta kStar (obsKernel a)) S aOpt ∧
        IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a)) S aSBES ∧
        0 < predictiveMI pTheta (obsKernel aSBES) ∧
        |perfectMICond pTheta kStar (obsKernel aOpt) -
            perfectMICond pTheta kStar (obsKernel aSBES)| ≤
          4 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure) ∧
        perfectMICond pTheta kStar (obsKernel aOpt) -
            4 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure) ≤
          perfectMICond pTheta kStar (obsKernel aSBES) ∧
        max (perfectMICond pTheta kStar (obsKernel aOpt) -
            2 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure pTheta.toMeasure)) 0 ≤
          predictiveMI pTheta (obsKernel aSBES) := by
  subst hS
  obtain ⟨iOpt, _, hiOpt⟩ := Finset.univ.exists_max_image
    (fun i : Fin n ↦ perfectMICond pTheta kStar (obsKernel (act i))) Finset.univ_nonempty
  obtain ⟨iSBES, _, hiSBES⟩ := Finset.univ.exists_max_image
    (fun i : Fin n ↦ predictiveMI pTheta (obsKernel (act i))) Finset.univ_nonempty
  have haOpt : act iOpt ∈ Set.range act := ⟨iOpt, rfl⟩
  have haSBES : act iSBES ∈ Set.range act := ⟨iSBES, rfl⟩
  have hOpt : IsMaxOn (fun a ↦ perfectMICond pTheta kStar (obsKernel a))
      (Set.range act) (act iOpt) := by
    rintro _ ⟨i, rfl⟩; exact hiOpt i (Finset.mem_univ i)
  have hSBES : IsMaxOn (fun a ↦ predictiveMI pTheta (obsKernel a))
      (Set.range act) (act iSBES) := by
    rintro _ ⟨i, rfl⟩; exact hiSBES i (Finset.mem_univ i)
  have hle0 : predictiveMI pTheta (obsKernel a₀) ≤
      predictiveMI pTheta (obsKernel (act iSBES)) :=
    predictiveMI_le_sbes pTheta obsKernel hSBES ha₀
  exact ⟨act iOpt, haOpt, act iSBES, haSBES, hOpt, hSBES, lt_of_lt_of_le hpos₀ hle0,
    abs_perfectMICond_sub_le_pinsker_bits hk obsKernel haOpt haSBES hOpt hSBES,
    perfectMICond_sub_pinsker_le_sbes hk obsKernel haOpt haSBES hOpt hSBES,
    max_zero_perfectMICond_sub_le_predictiveMI_sbes hk obsKernel haOpt hSBES⟩

private lemma sample_predictiveMI_pos_zero_one :
    0 < predictiveMI sampleUpdatedPMF
      (gaussianComparisonKernel sampleQuadraticCurves 1
        (sampleQuadraticCenters 0) (sampleQuadraticCenters 1)) :=
  predictiveMI_gaussianComparisonKernel_pos_of_strictUnimodal zero_lt_one
    (isStrictUnimodalOn_sampleQuadraticCurves 0) (isStrictUnimodalOn_sampleQuadraticCurves 1)
    (fun h ↦ Fin.zero_ne_one (injective_sampleQuadraticCenters h))
    (sampleUpdatedPMF_ne_zero 0) (sampleUpdatedPMF_ne_zero 1)

/-- Joint intended-domain witness on `sampleQuadraticCenters`, `sampleQuadraticCurves`, and
`sampleUpdatedPMF`: there exist an oracle maximizer `aOpt` and an SBES maximizer `aSBES` in
`sampleActionSet` achieving strictly positive SBES predictive mutual information and satisfying
both the `klDivBase2` Pinsker error bound and the repaired one-step lower bounds. -/
theorem sample_sbes_theory_witness (kStar : Fin 3) :
    ∃ aOpt ∈ sampleActionSet, ∃ aSBES ∈ sampleActionSet,
      IsMaxOn (fun a : ℝ × ℝ ↦ perfectMICond sampleUpdatedPMF kStar
        (gaussianComparisonKernel sampleQuadraticCurves 1 a.1 a.2)) sampleActionSet aOpt ∧
      IsMaxOn (fun a : ℝ × ℝ ↦ predictiveMI sampleUpdatedPMF
        (gaussianComparisonKernel sampleQuadraticCurves 1 a.1 a.2)) sampleActionSet aSBES ∧
      0 < predictiveMI sampleUpdatedPMF
        (gaussianComparisonKernel sampleQuadraticCurves 1 aSBES.1 aSBES.2) ∧
      |perfectMICond sampleUpdatedPMF kStar
          (gaussianComparisonKernel sampleQuadraticCurves 1 aOpt.1 aOpt.2) -
        perfectMICond sampleUpdatedPMF kStar
          (gaussianComparisonKernel sampleQuadraticCurves 1 aSBES.1 aSBES.2)| ≤
        4 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure sampleUpdatedPMF.toMeasure) ∧
      perfectMICond sampleUpdatedPMF kStar
          (gaussianComparisonKernel sampleQuadraticCurves 1 aOpt.1 aOpt.2) -
        4 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure sampleUpdatedPMF.toMeasure) ≤
        perfectMICond sampleUpdatedPMF kStar
          (gaussianComparisonKernel sampleQuadraticCurves 1 aSBES.1 aSBES.2) ∧
      max (perfectMICond sampleUpdatedPMF kStar
          (gaussianComparisonKernel sampleQuadraticCurves 1 aOpt.1 aOpt.2) -
        2 * Real.sqrt (2 * klDivBase2 (PMF.pure kStar).toMeasure sampleUpdatedPMF.toMeasure)) 0 ≤
        predictiveMI sampleUpdatedPMF
          (gaussianComparisonKernel sampleQuadraticCurves 1 aSBES.1 aSBES.2) := by
  have ha0 : (sampleQuadraticCenters 0, sampleQuadraticCenters 1) ∈ sampleActionSet :=
    ⟨0, by rw [sampleActions, ite_eq_left rfl]⟩
  exact finite_sbes_witness (sampleUpdatedPMF_ne_zero kStar)
    (fun a : ℝ × ℝ ↦ gaussianComparisonKernel sampleQuadraticCurves 1 a.1 a.2)
    sampleActions rfl ha0 sample_predictiveMI_pos_zero_one

end Papers.arxiv_2302_11386
