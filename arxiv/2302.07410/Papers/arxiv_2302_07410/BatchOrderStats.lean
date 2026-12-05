module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio D Palomo, Jamol Pender, "Overlap
   Times in the $GI^B/GI/\infty$ Queue", arXiv:2302.07410, https://arxiv.org/abs/2302.07410v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07410/README.md.
-/

public import Papers.arxiv_2302_07410.Defs
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Random-Size Batch Order Statistics and Exponential Laplace Transforms

This module formalizes the tail distributions of the minimum and maximum of a random number $B$
of independent and identically distributed random variables, their specialization to deterministic
unit batches and finitely supported batch sizes, and the Laplace transforms of exponential and
Erlang distributions used for the $M^B/M/\infty$ queue.

## Main declarations

- `Papers.arxiv_2302_07410.probReal_batchMin_gt`,
  `Papers.arxiv_2302_07410.probReal_batchMin_gt_eq_integral`: tail distribution
  $\mathbb{P}(\min(X) > t) = \sum_{j=1}^{\infty} p_j \overline{G}(t)^j =
  \mathbb{E}[\overline{G}(t)^B]$.
- `Papers.arxiv_2302_07410.probReal_batchMax_gt`,
  `Papers.arxiv_2302_07410.probReal_batchMax_gt_eq_integral`: tail distribution
  $\mathbb{P}(\max(X) > t) = 1 - \sum_{j=1}^{\infty} p_j G(t)^j = 1 - \mathbb{E}[G(t)^B]$.
- `Papers.arxiv_2302_07410.probReal_batchMin_gt_dirac_one`,
  `Papers.arxiv_2302_07410.probReal_batchMax_gt_dirac_one`,
  `Papers.arxiv_2302_07410.probReal_batchMin_gt_of_bounded`,
  `Papers.arxiv_2302_07410.probReal_batchMax_gt_of_bounded`: reductions for $B = 1$ a.s. and
  finitely supported batch-size distributions.
- `Papers.arxiv_2302_07410.integral_exp_neg_mul_expMeasure`,
  `Papers.arxiv_2302_07410.integral_exp_neg_mul_convolutionPower_expMeasure`: Laplace transforms
  of exponential and $k$-fold Erlang distributions.

## Source correspondence

Corresponds to Section  (`main.tex:179-208`, equations (7)–(8)) and
the Erlang Laplace transform evaluations in `Corollary \ref{ssdist_max}` and
`Corollary \ref{ssdist_min}` (`main.tex:260-277`, `main.tex:351-371`) of
`main.tex` (`arXiv:2302.07410`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2302_07410

/-! ### 1. Private Helpers for Independence and Countable Expectations -/

section Helpers

private lemma probReal_inter_preimage_eq_mul {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → α} {Z : Ω → β} (hY : Measurable Y) (hZ : Measurable Z)
    (hYZ : IndepFun Y Z P) {A : Set α} {C : Set β}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    P.real (Y ⁻¹' A ∩ Z ⁻¹' C) = P.real (Y ⁻¹' A) * P.real (Z ⁻¹' C) := by
  have hprod := (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hY.aemeasurable)
    (hasLaw_map hZ.aemeasurable)).mp hYZ
  have hset : Y ⁻¹' A ∩ Z ⁻¹' C = {ω | (Y ω, Z ω).1 ∈ A ∧ (Y ω, Z ω).2 ∈ C} := rfl
  have hprod_eq : {x : α × β | x.1 ∈ A ∧ x.2 ∈ C} = A ×ˢ C := rfl
  rw [hset, hprod.measureReal_eq (hA.prod hC), hprod_eq]
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    Measure.map_apply hY hA, Measure.map_apply hZ hC]

private lemma probReal_iInter_finset_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X P) (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    P.real (⋂ i ∈ Finset.range n, X i ⁻¹' S) = ∏ i ∈ Finset.range n, P.real (X i ⁻¹' S) := by
  have hind_fin : iIndepFun (fun k : Fin n ↦ X k.1) P :=
    hX_indep.precomp Fin.val_injective
  have hpi := hind_fin.meas_iInter (fun k ↦ ⟨S, hS, rfl⟩)
  have hset : (⋂ i ∈ Finset.range n, X i ⁻¹' S) = ⋂ k : Fin n, X k.1 ⁻¹' S := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    exact ⟨fun h k ↦ h k.1 k.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [hset, Measure.real, hpi, ENNReal.toReal_prod]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ P.real (X i ⁻¹' S)) n

private lemma measureReal_iUnion_of_pairwise_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint f)) (hmeas : ∀ n, MeasurableSet (f n)) :
    P.real (⋃ n, f n) = ∑' n, P.real (f n) := by
  rw [Measure.real, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top P (f n))]
  rfl

private lemma measureReal_singleton_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → ℕ} {μB : Measure ℕ}
    (hB_law : HasLaw B μB P) (hB_pos : ∀ ω, 1 ≤ B ω) :
    μB.real {0} = 0 := by
  have h0 : ({0} : Set ℕ) = {b : ℕ | b = 0} := rfl
  rw [h0, ← hB_law.measureReal_eq (measurableSet_singleton 0)]
  have hempty : {ω : Ω | B ω = 0} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := hB_pos ω
    omega
  rw [hempty, measureReal_empty]

private lemma integral_pow_eq_tsum_succ {μB : Measure ℕ} [IsProbabilityMeasure μB]
    (h0 : μB.real {0} = 0) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ b, a ^ b ∂μB = ∑' j : ℕ, μB.real {j + 1} * a ^ (j + 1) := by
  have hint : Integrable (fun b : ℕ ↦ a ^ b) μB := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with b
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha0 b)]
    exact pow_le_one₀ ha0 ha1
  rw [integral_countable hint]
  simp only [smul_eq_mul]
  have hsum_one : Summable (fun b : ℕ ↦ μB.real {b}) := by
    have h1 : Integrable (fun _ : ℕ ↦ (1 : ℝ))
        (Measure.sum (fun b : ℕ ↦ μB {b} • Measure.dirac b)) := by
      rw [Measure.sum_smul_dirac]
      exact integrable_const (1 : ℝ)
    simpa [Measure.real] using h1.summable_of_dirac
  have hsum : Summable (fun b : ℕ ↦ μB.real {b} * a ^ b) := by
    refine Summable.of_nonneg_of_le
      (fun b ↦ mul_nonneg measureReal_nonneg (pow_nonneg ha0 b))
      (fun b ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ ha0 ha1))
      hsum_one
  rw [hsum.tsum_eq_zero_add, h0, zero_mul, zero_add]

end Helpers

/-! ### 2. Tail Distributions of Random-Size Batch Minimum and Maximum -/

section BatchOrderStats

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Tail probability of the minimum service time across a random batch of size `B ≥ 1`
(Lemma, equation (7), `main.tex:179-196`). -/
theorem probReal_batchMin_gt {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ} {μB : Measure ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B μB P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) (t : ℝ) :
    P.real {ω | t < batchMin X B ω} =
      ∑' j : ℕ, μB.real {j + 1} * (survivalFun μS t) ^ (j + 1) := by
  have : IsProbabilityMeasure μS := (hX_law 0).isProbabilityMeasure_iff.mp ‹_›
  have hpart : {ω | t < batchMin X B ω} =
      ⋃ j : ℕ, (B ⁻¹' {j + 1} ∩ ⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Ioi t) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_range, Set.mem_Ioi]
    constructor
    · intro ht
      have h1 : 1 ≤ B ω := hB_pos ω
      refine ⟨B ω - 1, by omega, ?_⟩
      have hpos : 0 < B ω := by omega
      have hgt := (batchMin_gt_iff X hpos t).mp ht
      intro i hi
      exact hgt i (Finset.mem_range.mpr (by omega))
    · rintro ⟨j, hj, hall⟩
      have hpos : 0 < B ω := by omega
      refine (batchMin_gt_iff X hpos t).mpr fun i hi ↦ hall i ?_
      have := Finset.mem_range.mp hi
      omega
  have hmeas_piece : ∀ j : ℕ,
      MeasurableSet (B ⁻¹' {j + 1} ∩ ⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Ioi t) := by
    intro j
    refine (hB_meas (measurableSet_singleton (j + 1))).inter ?_
    exact MeasurableSet.biInter (Finset.range (j + 1)).countable_toSet
      fun i _ ↦ hX_meas i measurableSet_Ioi
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦
      B ⁻¹' {j + 1} ∩ ⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Ioi t) := by
    intro j₁ j₂ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h₁ h₂
    omega
  rw [hpart, measureReal_iUnion_of_pairwise_disjoint hdisj hmeas_piece]
  refine tsum_congr fun j ↦ ?_
  have hY_meas : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  let A : Set (ℕ → ℝ) := ⋂ i ∈ Finset.range (j + 1), (fun x : ℕ → ℝ ↦ x i) ⁻¹' Set.Ioi t
  have hA_meas : MeasurableSet A :=
    MeasurableSet.biInter (Finset.range (j + 1)).countable_toSet fun i _ ↦
      (measurable_pi_apply i) measurableSet_Ioi
  have hpre : (⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Ioi t) = (fun ω i ↦ X i ω) ⁻¹' A := by
    ext ω
    simp [A]
  rw [Set.inter_comm, hpre, probReal_inter_preimage_eq_mul hY_meas hB_meas hXB_indep hA_meas
    (measurableSet_singleton (j + 1)), ← hpre]
  rw [probReal_iInter_finset_eq_prod hX_indep (j + 1) measurableSet_Ioi]
  have hterm : ∀ i ∈ Finset.range (j + 1), P.real (X i ⁻¹' Set.Ioi t) = survivalFun μS t := by
    intro i _
    have hset : X i ⁻¹' Set.Ioi t = {ω | t < X i ω} := rfl
    rw [hset, (hX_law i).measureReal_eq measurableSet_Ioi, survivalFun_eq_measureReal_Ioi]
    rfl
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hB_eq : P.real (B ⁻¹' {j + 1}) = μB.real {j + 1} :=
    hB_law.measureReal_eq (measurableSet_singleton (j + 1))
  rw [hB_eq, mul_comm]

/-- Integral representation $\mathbb{P}(\min(X) > t) = \mathbb{E}[\overline{G}(t)^B]$ of the
batch minimum tail probability (Lemma, equation (7), `main.tex:179-196`). -/
theorem probReal_batchMin_gt_eq_integral {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ} {μB : Measure ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B μB P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) (t : ℝ) :
    P.real {ω | t < batchMin X B ω} = ∫ b, (survivalFun μS t) ^ b ∂μB := by
  have : IsProbabilityMeasure μS := (hX_law 0).isProbabilityMeasure_iff.mp ‹_›
  have : IsProbabilityMeasure μB := hB_law.isProbabilityMeasure_iff.mp ‹_›
  rw [probReal_batchMin_gt hX_meas hB_meas hX_law hB_law hX_indep hXB_indep hB_pos t,
    integral_pow_eq_tsum_succ (measureReal_singleton_zero_eq_zero hB_law hB_pos)
      (survivalFun_nonneg μS t) (survivalFun_le_one μS t)]

/-- Tail probability of the maximum service time across a random batch of size `B ≥ 1`
(Lemma, equation (8), `main.tex:179-206`). -/
theorem probReal_batchMax_gt {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ} {μB : Measure ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B μB P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) (t : ℝ) :
    P.real {ω | t < batchMax X B ω} =
      1 - ∑' j : ℕ, μB.real {j + 1} * (cdf μS t) ^ (j + 1) := by
  have : IsProbabilityMeasure μS := (hX_law 0).isProbabilityMeasure_iff.mp ‹_›
  have hcompl : {ω | t < batchMax X B ω} = {ω | batchMax X B ω ≤ t}ᶜ := by
    ext ω
    simp [not_le]
  have hle_meas : MeasurableSet {ω | batchMax X B ω ≤ t} :=
    (measurable_batchMax hX_meas hB_meas) measurableSet_Iic
  have htot := measureReal_add_measureReal_compl (μ := P) hle_meas
  rw [probReal_univ] at htot
  rw [hcompl]
  suffices hle : P.real {ω | batchMax X B ω ≤ t} =
      ∑' j : ℕ, μB.real {j + 1} * (cdf μS t) ^ (j + 1) by
    linarith
  have hpart : {ω | batchMax X B ω ≤ t} =
      ⋃ j : ℕ, (B ⁻¹' {j + 1} ∩ ⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Iic t) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_range, Set.mem_Iic]
    constructor
    · intro hle'
      have h1 : 1 ≤ B ω := hB_pos ω
      refine ⟨B ω - 1, by omega, ?_⟩
      have hpos : 0 < B ω := by omega
      have hmax := (batchMax_le_iff X hpos t).mp hle'
      intro i hi
      exact hmax i (Finset.mem_range.mpr (by omega))
    · rintro ⟨j, hj, hall⟩
      have hpos : 0 < B ω := by omega
      refine (batchMax_le_iff X hpos t).mpr fun i hi ↦ hall i ?_
      have := Finset.mem_range.mp hi
      omega
  have hmeas_piece : ∀ j : ℕ,
      MeasurableSet (B ⁻¹' {j + 1} ∩ ⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Iic t) := by
    intro j
    refine (hB_meas (measurableSet_singleton (j + 1))).inter ?_
    exact MeasurableSet.biInter (Finset.range (j + 1)).countable_toSet
      fun i _ ↦ hX_meas i measurableSet_Iic
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦
      B ⁻¹' {j + 1} ∩ ⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Iic t) := by
    intro j₁ j₂ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h₁ h₂
    omega
  rw [hpart, measureReal_iUnion_of_pairwise_disjoint hdisj hmeas_piece]
  refine tsum_congr fun j ↦ ?_
  have hY_meas : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  let A : Set (ℕ → ℝ) := ⋂ i ∈ Finset.range (j + 1), (fun x : ℕ → ℝ ↦ x i) ⁻¹' Set.Iic t
  have hA_meas : MeasurableSet A :=
    MeasurableSet.biInter (Finset.range (j + 1)).countable_toSet fun i _ ↦
      (measurable_pi_apply i) measurableSet_Iic
  have hpre : (⋂ i ∈ Finset.range (j + 1), X i ⁻¹' Set.Iic t) = (fun ω i ↦ X i ω) ⁻¹' A := by
    ext ω
    simp [A]
  rw [Set.inter_comm, hpre, probReal_inter_preimage_eq_mul hY_meas hB_meas hXB_indep hA_meas
    (measurableSet_singleton (j + 1)), ← hpre]
  rw [probReal_iInter_finset_eq_prod hX_indep (j + 1) measurableSet_Iic]
  have hterm : ∀ i ∈ Finset.range (j + 1), P.real (X i ⁻¹' Set.Iic t) = cdf μS t := by
    intro i _
    have hset : X i ⁻¹' Set.Iic t = {ω | X i ω ≤ t} := rfl
    rw [hset, (hX_law i).measureReal_eq measurableSet_Iic, cdf_eq_real]
    rfl
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hB_eq : P.real (B ⁻¹' {j + 1}) = μB.real {j + 1} :=
    hB_law.measureReal_eq (measurableSet_singleton (j + 1))
  rw [hB_eq, mul_comm]

/-- Integral representation $\mathbb{P}(\max(X) > t) = 1 - \mathbb{E}[G(t)^B]$ of the
batch maximum tail probability (Lemma, equation (8), `main.tex:179-206`). -/
theorem probReal_batchMax_gt_eq_integral {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ} {μB : Measure ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B μB P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) (t : ℝ) :
    P.real {ω | t < batchMax X B ω} = 1 - ∫ b, (cdf μS t) ^ b ∂μB := by
  have : IsProbabilityMeasure μS := (hX_law 0).isProbabilityMeasure_iff.mp ‹_›
  have : IsProbabilityMeasure μB := hB_law.isProbabilityMeasure_iff.mp ‹_›
  rw [probReal_batchMax_gt hX_meas hB_meas hX_law hB_law hX_indep hXB_indep hB_pos t,
    integral_pow_eq_tsum_succ (measureReal_singleton_zero_eq_zero hB_law hB_pos)
      (cdf_nonneg μS t) (cdf_le_one μS t)]

/-! ### 3. Remark Specializations: Deterministic Unit Batch and Finite Support -/

/-- When `B = 1` almost surely (`μB = Measure.dirac 1`), the batch minimum tail reduces to
$\overline{G}(t)$ (Remark, `main.tex:208`). -/
theorem probReal_batchMin_gt_dirac_one {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B (Measure.dirac 1) P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) (t : ℝ) :
    P.real {ω | t < batchMin X B ω} = survivalFun μS t := by
  rw [probReal_batchMin_gt_eq_integral hX_meas hB_meas hX_law hB_law hX_indep hXB_indep hB_pos t,
    integral_dirac, pow_one]

/-- When `B = 1` almost surely (`μB = Measure.dirac 1`), the batch maximum tail reduces to
$\overline{G}(t)$ (Remark, `main.tex:208`). -/
theorem probReal_batchMax_gt_dirac_one {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B (Measure.dirac 1) P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) (t : ℝ) :
    P.real {ω | t < batchMax X B ω} = survivalFun μS t := by
  rw [probReal_batchMax_gt_eq_integral hX_meas hB_meas hX_law hB_law hX_indep hXB_indep hB_pos t,
    integral_dirac, pow_one, survivalFun_def]

/-- Finite-support reduction of the batch minimum tail probability when `μB` is supported on
`{1, ..., N}` (Remark, `main.tex:208`). -/
theorem probReal_batchMin_gt_of_bounded {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ} {μB : Measure ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B μB P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) {N : ℕ} (hsupp : ∀ b, N < b → μB.real {b} = 0) (t : ℝ) :
    P.real {ω | t < batchMin X B ω} =
      ∑ j ∈ Finset.range N, μB.real {j + 1} * (survivalFun μS t) ^ (j + 1) := by
  rw [probReal_batchMin_gt hX_meas hB_meas hX_law hB_law hX_indep hXB_indep hB_pos t]
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [hsupp (j + 1) (by omega), zero_mul]

/-- Finite-support reduction of the batch maximum tail probability when `μB` is supported on
`{1, ..., N}` (Remark, `main.tex:208`). -/
theorem probReal_batchMax_gt_of_bounded {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    {μS : Measure ℝ} {μB : Measure ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hB_meas : Measurable B)
    (hX_law : ∀ i, HasLaw (X i) μS P) (hB_law : HasLaw B μB P)
    (hX_indep : iIndepFun X P) (hXB_indep : IndepFun (fun ω i ↦ X i ω) B P)
    (hB_pos : ∀ ω, 1 ≤ B ω) {N : ℕ} (hsupp : ∀ b, N < b → μB.real {b} = 0) (t : ℝ) :
    P.real {ω | t < batchMax X B ω} =
      1 - ∑ j ∈ Finset.range N, μB.real {j + 1} * (cdf μS t) ^ (j + 1) := by
  rw [probReal_batchMax_gt hX_meas hB_meas hX_law hB_law hX_indep hXB_indep hB_pos t]
  congr 1
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [hsupp (j + 1) (by omega), zero_mul]

end BatchOrderStats

/-! ### 4. Exponential and Erlang Laplace Transforms -/

section LaplaceTransforms

/-- Integrability of `x ↦ exp (-(s * x))` against `expMeasure lam` for `0 < lam` and `0 ≤ s`. -/
theorem integrable_exp_neg_mul_expMeasure {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) :
    Integrable (fun x ↦ Real.exp (-(s * x))) (expMeasure lam) := by
  have heq : (fun x ↦ Real.exp (-(s * x))) = fun x ↦ Real.exp ((-s) * x) := by
    ext x
    ring_nf
  rw [heq, TauCeti.Probability.integrable_exp_mul_expMeasure_iff hlam]
  linarith

/-- Laplace transform $\int e^{-s x} \, d\mathrm{Exp}(\lambda)(x) = \frac{\lambda}{\lambda + s}$
for $\lambda > 0$ and $s \ge 0$. -/
theorem integral_exp_neg_mul_expMeasure {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(expMeasure lam) = lam / (lam + s) := by
  have heq : (fun x ↦ Real.exp (-(s * x))) = fun x ↦ Real.exp ((-s) * x) := by
    ext x
    ring_nf
  rw [heq]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hlam (by linarith : -s < lam)
  dsimp [mgf] at hmgf
  rw [hmgf]
  ring

/-- Integrability of `x ↦ exp (-(s * x))` against the $k$-fold convolution power of
`expMeasure lam` for `0 < lam` and `0 ≤ s`. -/
theorem integrable_exp_neg_mul_convolutionPower_expMeasure {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) (k : ℕ) :
    Integrable (fun x ↦ Real.exp (-(s * x))) ((expMeasure lam).convolutionPower k) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hlaw := Measure.hasLaw_sum_pi_convolutionPower (expMeasure lam) k
  rw [← hlaw.map_eq, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    (by fun_prop)]
  have heq : ((fun x ↦ Real.exp (-(s * x))) ∘ fun x : Fin k → ℝ ↦ ∑ i, x i) =
      fun x : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-(s * x i)) := by
    ext x
    simp only [Function.comp_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y : ℝ ↦ Real.exp (-(s * y)))
    (fun _ ↦ integrable_exp_neg_mul_expMeasure hlam hs)

/-- Laplace transform of the $k$-fold Erlang distribution:
$\int e^{-s x} \, d(\mathrm{Exp}(\lambda)^{*k})(x) = \left(\frac{\lambda}{\lambda + s}\right)^k$
for $\lambda > 0$ and $s \ge 0$. -/
theorem integral_exp_neg_mul_convolutionPower_expMeasure {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) (k : ℕ) :
    ∫ x, Real.exp (-(s * x)) ∂((expMeasure lam).convolutionPower k) = (lam / (lam + s)) ^ k := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have heq : (fun x ↦ Real.exp (-(s * x))) =
      fun x ↦ Real.exp ((-s) * (AddMonoidHom.id ℝ) x) := by
    ext x
    simp only [AddMonoidHom.id_apply]
    ring_nf
  rw [heq]
  have hmgf := Measure.mgf_addMonoidHom_convolutionPower
    (expMeasure lam) (AddMonoidHom.id ℝ) measurable_id k (-s)
  dsimp [mgf] at hmgf
  simp only [AddMonoidHom.id_apply] at hmgf ⊢
  rw [hmgf, ← integral_exp_neg_mul_expMeasure hlam hs]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring_nf

end LaplaceTransforms

end Papers.arxiv_2302_07410
