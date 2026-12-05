module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Arvydas Karbonskis, Jonas
   Šiaulys, "Ruin probability for renewal risk models with neutral net profit condition",
   arXiv:2306.01502, https://arxiv.org/abs/2306.01502, DOI:
   https://doi.org/10.15388/namc.2023.28.33507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.01502/README.md.
-/

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Concentration Bound for Sums of Nonnegative I.I.D. Random Variables

This module formalizes Lemma 1 (`\label{lem:concentration}`) of Grigutis, Karbonskis, and
Šiaulys (*arXiv:2306.01502*), together with a uniform Markov–Laplace geometric bound for
convolution powers of nonnegative probability measures with a uniform right-tail lower bound.

## Main declarations

* `Papers.«arxiv-2306.01502».lem_concentration`: for i.i.d. nonnegative random variables `η` not
  degenerate at zero, `∑_{n=1}^∞ P(η_0 + ⋯ + η_{n-1} ≤ x) < ∞` for every `x ≥ 0`.
* `Papers.«arxiv-2306.01502».measureReal_convolutionPower_Iic_le_of_tail_ge`,
  `Papers.«arxiv-2306.01502».tsum_convolutionPower_Iic_le_of_tail_ge`: uniform geometric upper
  bounds on `μ^{*n}((-∞, x])` and `∑_{n=1}^∞ μ^{*n}((-∞, x])` depending only on `x`, `δ > 0`, and
  a tail lower bound `0 < p ≤ μ((δ, ∞))`.

## Source correspondence

* `sample.tex` (`arXiv:2306.01502`), Section 2, Lemma 1 (`\label{lem:concentration}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2306_01502

/-! ### 1. Markov–Laplace geometric bounds for convolution powers -/

section ConvolutionConcentration

private lemma integrable_exp_neg_of_Iio_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) :
    Integrable (fun y : ℝ ↦ Real.exp (-y)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-y)).aestronglyMeasurable ?_
  have hae : ∀ᵐ y ∂μ, 0 ≤ y := by simpa [ae_iff, Set.Iio_def] using hneg
  filter_upwards [hae] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  linarith

private lemma convolutionPower_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (n : ℕ) :
    (μ.convolutionPower n) (Set.Iio 0) = 0 := by
  induction n with
  | zero =>
      rw [Measure.convolutionPower_zero, Measure.dirac_apply' _ measurableSet_Iio]
      simp [Set.indicator]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.conv,
        Measure.map_apply measurable_add measurableSet_Iio,
        Measure.prod_apply_symm (measurable_add measurableSet_Iio)]
      have hae_n : ∀ᵐ y ∂μ, (μ.convolutionPower n) {x | x + y ∈ Set.Iio 0} = 0 := by
        have hy0 : ∀ᵐ y ∂μ, 0 ≤ y := by simpa [ae_iff, Set.Iio_def] using hneg
        filter_upwards [hy0] with y hy
        exact measure_mono_null (fun x (hx : x + y < 0) ↦ show x < 0 by linarith) ih
      exact lintegral_eq_zero_of_ae_eq_zero hae_n

private lemma integral_exp_neg_convolutionPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (n : ℕ) :
    ∫ y, Real.exp (-y) ∂(μ.convolutionPower n) = (∫ y, Real.exp (-y) ∂μ) ^ n := by
  induction n with
  | zero =>
      rw [Measure.convolutionPower_zero, pow_zero, integral_dirac]
      simp
  | succ n ih =>
      have hconv_neg := convolutionPower_Iio_zero hneg (n + 1)
      have hint_succ := integrable_exp_neg_of_Iio_zero hconv_neg
      rw [Measure.convolutionPower_succ, pow_succ, ← ih]
      rw [Measure.convolutionPower_succ] at hint_succ
      rw [integral_conv hint_succ]
      simp_rw [neg_add, Real.exp_add]
      have hinner : ∀ x : ℝ, ∫ y, Real.exp (-x) * Real.exp (-y) ∂μ =
          Real.exp (-x) * ∫ y, Real.exp (-y) ∂μ :=
        fun x ↦ integral_const_mul _ _
      simp_rw [hinner, integral_mul_const]

theorem integral_exp_neg_le_of_tail_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) {δ p : ℝ} (hδ : 0 < δ) (hp_tail : p ≤ μ.real (Set.Ioi δ)) :
    ∫ y, Real.exp (-y) ∂μ ≤ 1 - p * (1 - Real.exp (-δ)) := by
  have hint_exp := integrable_exp_neg_of_Iio_zero hneg
  let rhs : ℝ → ℝ := fun y ↦ 1 - (1 - Real.exp (-δ)) * (Set.Ioi δ).indicator (fun _ ↦ 1) y
  have hint_rhs : Integrable rhs μ :=
    (integrable_const 1).sub (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul _)
  have hae_le : (fun y ↦ Real.exp (-y)) ≤ᵐ[μ] rhs := by
    have h0 : ∀ᵐ y ∂μ, 0 ≤ y := by simpa [ae_iff, Set.Iio_def] using hneg
    filter_upwards [h0] with y hy
    dsimp only [rhs]
    by_cases hgt : δ < y
    · rw [Set.indicator_of_mem hgt, mul_one, sub_sub_cancel]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Set.indicator_of_notMem hgt, mul_zero, sub_zero, Real.exp_le_one_iff]
      linarith
  have hle_int := integral_mono_ae hint_exp hint_rhs hae_le
  have h_eval : ∫ y, rhs y ∂μ = 1 - (1 - Real.exp (-δ)) * μ.real (Set.Ioi δ) := by
    dsimp only [rhs]
    rw [integral_sub (integrable_const 1)
        (((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
  have hpos_coef : 0 ≤ 1 - Real.exp (-δ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  nlinarith

/-- Uniform Markov–Laplace geometric bound on `(μ.convolutionPower n).real (Set.Iic x)` when
`μ` is a probability measure on `[0, ∞)` with `μ.real (Set.Ioi δ) ≥ p > 0`. -/
theorem measureReal_convolutionPower_Iic_le_of_tail_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) {δ p : ℝ} (hδ : 0 < δ) (hp_pos : 0 < p)
    (hp_tail : p ≤ μ.real (Set.Ioi δ)) (n : ℕ) (x : ℝ) :
    (μ.convolutionPower n).real (Set.Iic x) ≤
      Real.exp x * (1 - p * (1 - Real.exp (-δ))) ^ n := by
  set q : ℝ := 1 - p * (1 - Real.exp (-δ))
  have hp_le_one : p ≤ 1 := hp_tail.trans measureReal_le_one
  have h1_exp : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1_exp_le : 1 - Real.exp (-δ) ≤ 1 := by linarith [Real.exp_pos (-δ)]
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q]
    nlinarith
  have hpow_nonneg : 0 ≤ ∫ y, Real.exp (-y) ∂μ :=
    integral_nonneg fun y ↦ (Real.exp_pos _).le
  have hpow_le : ∫ y, Real.exp (-y) ∂μ ≤ q :=
    integral_exp_neg_le_of_tail_ge hneg hδ hp_tail
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.convolutionPower n)
    (f := fun y : ℝ ↦ Real.exp (-y))
    (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_of_Iio_zero (convolutionPower_Iio_zero hneg n))
    (Real.exp (-x))
  have hmono_set : Set.Iic x ⊆ {y : ℝ | Real.exp (-x) ≤ Real.exp (-y)} := by
    intro y hy
    simp only [Set.mem_Iic] at hy
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    linarith
  have hmeas_le : (μ.convolutionPower n).real (Set.Iic x) ≤
      (μ.convolutionPower n).real {y : ℝ | Real.exp (-x) ≤ Real.exp (-y)} :=
    measureReal_mono hmono_set
  have hmarkov' : Real.exp (-x) * (μ.convolutionPower n).real (Set.Iic x) ≤
      ∫ y, Real.exp (-y) ∂(μ.convolutionPower n) := by
    refine (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans ?_
    simpa [measureReal_def] using hmarkov
  rw [integral_exp_neg_convolutionPower hneg n] at hmarkov'
  have hpow_q : (∫ y, Real.exp (-y) ∂μ) ^ n ≤ q ^ n := pow_le_pow_left₀ hpow_nonneg hpow_le n
  calc
    (μ.convolutionPower n).real (Set.Iic x)
        = Real.exp x * (Real.exp (-x) * (μ.convolutionPower n).real (Set.Iic x)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp x * (∫ y, Real.exp (-y) ∂μ) ^ n :=
          mul_le_mul_of_nonneg_left hmarkov' (Real.exp_pos x).le
    _ ≤ Real.exp x * q ^ n :=
          mul_le_mul_of_nonneg_left hpow_q (Real.exp_pos x).le

/-- Uniform summability and explicit geometric tail bound for
`∑_{n=1}^∞ (μ.convolutionPower n).real (Set.Iic x)`. -/
theorem tsum_convolutionPower_Iic_le_of_tail_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) {δ p : ℝ} (hδ : 0 < δ) (hp_pos : 0 < p)
    (hp_tail : p ≤ μ.real (Set.Ioi δ)) (x : ℝ) :
    Summable (fun n : ℕ ↦ (μ.convolutionPower (n + 1)).real (Set.Iic x)) ∧
      ∑' n : ℕ, (μ.convolutionPower (n + 1)).real (Set.Iic x) ≤
        Real.exp x * (1 - p * (1 - Real.exp (-δ))) / (p * (1 - Real.exp (-δ))) := by
  set q : ℝ := 1 - p * (1 - Real.exp (-δ))
  have hp_le_one : p ≤ 1 := hp_tail.trans measureReal_le_one
  have h1_exp : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1_exp_le : 1 - Real.exp (-δ) ≤ 1 := by linarith [Real.exp_pos (-δ)]
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; nlinarith
  have hq_lt_one : q < 1 := by dsimp only [q]; nlinarith
  have hgeom : Summable fun n : ℕ ↦ (Real.exp x * q) * q ^ n :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left (Real.exp x * q)
  have hle : ∀ n : ℕ, (μ.convolutionPower (n + 1)).real (Set.Iic x) ≤
      (Real.exp x * q) * q ^ n := fun n ↦ by
    have h := measureReal_convolutionPower_Iic_le_of_tail_ge hneg hδ hp_pos hp_tail (n + 1) x
    calc
      (μ.convolutionPower (n + 1)).real (Set.Iic x)
          ≤ Real.exp x * q ^ (n + 1) := h
      _ = (Real.exp x * q) * q ^ n := by rw [pow_succ']; ring
  have hsum : Summable fun n : ℕ ↦ (μ.convolutionPower (n + 1)).real (Set.Iic x) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle hgeom
  refine ⟨hsum, ?_⟩
  have htsum_le : ∑' n : ℕ, (μ.convolutionPower (n + 1)).real (Set.Iic x) ≤
      ∑' n : ℕ, (Real.exp x * q) * q ^ n :=
    hsum.tsum_le_tsum hle hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one] at htsum_le
  have h1q : 1 - q = p * (1 - Real.exp (-δ)) := by dsimp only [q]; ring
  rw [h1q] at htsum_le
  simpa [div_eq_mul_inv, mul_assoc] using htsum_le

end ConvolutionConcentration

/-! ### 2. Lemma 1: Concentration of sums of nonnegative i.i.d. random variables -/

section LemmaOne

/-- **Lemma 1** (`\label{lem:concentration}`): for independent identically distributed nonnegative
random variables `η_0, η_1, …` not degenerate at zero (`P(η_0 = 0) < 1`), the series
`∑_{n=1}^∞ P(η_0 + ⋯ + η_{n-1} ≤ x)` converges for every `x ≥ 0` (indeed for every `x : ℝ`). -/
theorem lem_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun η P) (hident : ∀ n, IdentDistrib (η n) (η 0) P P)
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ η 0 ω) (hnotzero : P {ω | η 0 ω = 0} < 1) (x : ℝ) :
    Summable fun n : ℕ ↦ P.real {ω | ∑ i ∈ Finset.range (n + 1), η i ω ≤ x} := by
  let μ : Measure ℝ := P.map (η 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr inferInstance
  have hneg : μ (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst measurableSet_Iio]
    simpa [ae_iff, Set.preimage] using hnonneg
  have hpos_compl : 0 < μ (Set.Ioi 0) := by
    have hlt_one : μ {0} < 1 := by
      rw [Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst (measurableSet_singleton 0)]
      exact hnotzero
    have hcompl_pos : 0 < μ ({0}ᶜ) := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton (0 : ℝ))]
      exact tsub_pos_of_lt hlt_one
    have hmono : μ ({0}ᶜ) ≤ μ (Set.Ioi 0) := by
      have hae : ({0}ᶜ : Set ℝ) ⊆ Set.Ioi 0 ∪ Set.Iio 0 := fun y hy ↦ by
        rcases lt_trichotomy y 0 with hlt | rfl | hgt
        · exact Or.inr hlt
        · exact (hy rfl).elim
        · exact Or.inl hgt
      calc
        μ ({0}ᶜ) ≤ μ (Set.Ioi 0 ∪ Set.Iio 0) := measure_mono hae
        _ ≤ μ (Set.Ioi 0) + μ (Set.Iio 0) := measure_union_le _ _
        _ = μ (Set.Ioi 0) := by rw [hneg, add_zero]
    exact hcompl_pos.trans_le hmono
  have hIoi_union : Set.Ioi (0 : ℝ) = ⋃ k : ℕ, Set.Ioi (1 / ((k : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hy
      exact ⟨k, by simpa using hk⟩
    · rintro ⟨k, hk⟩
      exact lt_trans (by positivity) hk
  rw [hIoi_union] at hpos_compl
  obtain ⟨k, hk_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null (ne_of_gt hpos_compl)
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  set p : ℝ := μ.real (Set.Ioi δ)
  have hp_pos : 0 < p := ENNReal.toReal_pos hk_pos.ne' (measure_ne_top μ _)
  have hconv_law : ∀ n : ℕ,
      HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, η i ω) (μ.convolutionPower n) P := fun n ↦ by
    have hη_law : ∀ i : ℕ, HasLaw (η i) μ P := fun i ↦
      ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩
    simpa only [Finset.sum_fn, Finset.card_range] using
      hindep.hasLaw_finset_sum_convolutionPower hη_law (Finset.range n)
  have hprob_eq : ∀ n : ℕ,
      P.real {ω | ∑ i ∈ Finset.range (n + 1), η i ω ≤ x} =
        (μ.convolutionPower (n + 1)).real (Set.Iic x) := fun n ↦ by
    have hlaw := hconv_law (n + 1)
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
    rfl
  simp_rw [hprob_eq]
  exact (tsum_convolutionPower_Iic_le_of_tail_ge hneg hδ hp_pos le_rfl x).1

/-- Variant of Lemma 1 assuming everywhere nonnegativity `∀ n ω, 0 ≤ η n ω`. -/
theorem lem_concentration_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun η P) (hident : ∀ n, IdentDistrib (η n) (η 0) P P)
    (hnonneg : ∀ n ω, 0 ≤ η n ω) (hnotzero : P {ω | η 0 ω = 0} < 1) (x : ℝ) :
    Summable fun n : ℕ ↦ P.real {ω | ∑ i ∈ Finset.range (n + 1), η i ω ≤ x} :=
  lem_concentration hindep hident (ae_of_all P fun ω ↦ hnonneg 0 ω) hnotzero x

end LemmaOne

end Papers.arxiv_2306_01502

end
