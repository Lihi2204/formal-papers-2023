module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.LatticeWalk.HeatKernel
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_01368.BesselRatio

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
import Mathlib.Analysis.PSeries

/-!
# Symmetric Unimodal Bessel Expectation Bounds and 1D Random Walk KL Divergence

This module formalizes Lemma 4.2 of Courtade–Fathi (`arXiv:2312.01368`),
the relative entropy bound for shifted one-dimensional continuous-time simple symmetric random
walks on `ℤ`, counterexamples demonstrating the necessity of the repaired hypotheses, and an
intended-domain non-vacuity witness.

## Main declarations

* `Papers.arxiv_2312_01368.isSymmetricIntMeasure`,
  `Papers.arxiv_2312_01368.isUnimodalIntMeasure`,
  `Papers.arxiv_2312_01368.sum_Icc_log_besselI_div_le`,
  `Papers.arxiv_2312_01368.integral_log_besselI_div_le`,
  `Papers.arxiv_2312_01368.expectation_log_besselI_div_le`,
  `Papers.arxiv_2312_01368.integral_log_besselI_div_le_abs`,
  `Papers.arxiv_2312_01368.expectation_log_besselI_div_le_abs`,
  `Papers.arxiv_2312_01368.integrable_log_besselI_div_of_integrable_intCast`: expectation bounds
  for symmetric unimodal integer distributions and first-moment integrability criterion.
* `Papers.arxiv_2312_01368.contSrw1DMeasure`,
  `Papers.arxiv_2312_01368.isProbabilityMeasure_contSrw1DMeasure`,
  `Papers.arxiv_2312_01368.isSymmetricIntMeasure_contSrw1DMeasure`,
  `Papers.arxiv_2312_01368.isUnimodalIntMeasure_contSrw1DMeasure`,
  `Papers.arxiv_2312_01368.integrable_intCast_contSrw1DMeasure`,
  `Papers.arxiv_2312_01368.klDiv_contSrw1DMeasure_eq`,
  `Papers.arxiv_2312_01368.klDiv_contSrw1DMeasure_map_add_le`,
  `Papers.arxiv_2312_01368.klDiv_contSrw1DMeasure_le`: probability distribution of the 1D
  continuous-time simple symmetric random walk and shifted Kullback–Leibler divergence bounds.
* `Papers.arxiv_2312_01368.erratum_cor_bessel_false_neg_time`,
  `Papers.arxiv_2312_01368.erratum_cor_bessel_false_neg_shift`,
  `Papers.arxiv_2312_01368.erratum_cor_bessel_exists_not_integrable`,
  `Papers.arxiv_2312_01368.nonvacuity_cor_bessel_contSrw1D`: counterexamples establishing
  sharpness of each repair hypothesis and joint non-vacuity witness.

## Source correspondence

* `main.tex` (`\label{HWIdiscreteTorus}` proof and
  `\label{cor_bessel}`):
  - Lines 268–270 (1D simple random walk KL divergence identity and bound):
    `Papers.arxiv_2312_01368.contSrw1DMeasure`,
    `Papers.arxiv_2312_01368.klDiv_contSrw1DMeasure_eq`,
    `Papers.arxiv_2312_01368.klDiv_contSrw1DMeasure_map_add_le`,
    `Papers.arxiv_2312_01368.klDiv_contSrw1DMeasure_le`.
  - Lines 281–302: `Papers.arxiv_2312_01368.isSymmetricIntMeasure`,
    `Papers.arxiv_2312_01368.isUnimodalIntMeasure`,
    `Papers.arxiv_2312_01368.sum_Icc_log_besselI_div_le`,
    `Papers.arxiv_2312_01368.integral_log_besselI_div_le`,
    `Papers.arxiv_2312_01368.expectation_log_besselI_div_le`,
    `Papers.arxiv_2312_01368.integral_log_besselI_div_le_abs`,
    `Papers.arxiv_2312_01368.expectation_log_besselI_div_le_abs`,
    `Papers.arxiv_2312_01368.integrable_log_besselI_div_of_integrable_intCast`.

## Formalization Notes

* In `\label{cor_bessel}` (`main.tex` lines 281–284), the hypotheses `0 < t`, `0 ≤ d` (or replacing
  `d + d^2` by `|d| + d^2`), and integrability of `log (I_M(t) / I_{M - d}(t))` are omitted from
  the formal lemma statement:
  - Without `0 < t`, the bound fails at `t = -1, d = 2, M = 0`
    (`Papers.arxiv_2312_01368.erratum_cor_bessel_false_neg_time`).
  - Without `0 ≤ d`, the bound with `d + d^2` fails at `t = 1, d = -1, M = 0`
    (`Papers.arxiv_2312_01368.erratum_cor_bessel_false_neg_shift`); the sharp all-`d : ℤ` bound
    uses `|d| + d^2` (`Papers.arxiv_2312_01368.expectation_log_besselI_div_le_abs`).
  - Without integrability, there exist symmetric unimodal integer probability distributions for
    which `log (I_M(1) / I_{M - 1}(1))` is not integrable
    (`Papers.arxiv_2312_01368.erratum_cor_bessel_exists_not_integrable`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Finset Real Topology

namespace Papers.arxiv_2312_01368

/-! ### Part 4: Symmetric Unimodal Integer Measures and Expectation Bounds -/

/-- A measure `μ` on `ℤ` is symmetric if `μ {-m} = μ {m}` for every `m : ℤ`. -/
def isSymmetricIntMeasure (μ : Measure ℤ) : Prop :=
  ∀ m : ℤ, μ {-m} = μ {m}

/-- Definitional expansion of `isSymmetricIntMeasure`. -/
theorem isSymmetricIntMeasure_def (μ : Measure ℤ) :
    isSymmetricIntMeasure μ = ∀ m : ℤ, μ {-m} = μ {m} := by rfl

/-- Pointwise singleton characterization of `isSymmetricIntMeasure`. -/
@[simp, grind =]
theorem isSymmetricIntMeasure_iff {μ : Measure ℤ} :
    isSymmetricIntMeasure μ ↔ ∀ m : ℤ, μ {-m} = μ {m} := by rw [isSymmetricIntMeasure_def]

/-- A measure `μ` on `ℤ` is unimodal (about `0`) if `m ↦ μ {m}` is non-increasing in `|m|`. -/
def isUnimodalIntMeasure (μ : Measure ℤ) : Prop :=
  ∀ m₁ m₂ : ℤ, m₁.natAbs ≤ m₂.natAbs → μ {m₂} ≤ μ {m₁}

/-- Definitional expansion of `isUnimodalIntMeasure`. -/
theorem isUnimodalIntMeasure_def (μ : Measure ℤ) :
    isUnimodalIntMeasure μ = ∀ m₁ m₂ : ℤ, m₁.natAbs ≤ m₂.natAbs → μ {m₂} ≤ μ {m₁} := by rfl

/-- Pointwise singleton characterization of `isUnimodalIntMeasure`. -/
@[simp, grind =]
theorem isUnimodalIntMeasure_iff {μ : Measure ℤ} :
    isUnimodalIntMeasure μ ↔ ∀ m₁ m₂ : ℤ, m₁.natAbs ≤ m₂.natAbs → μ {m₂} ≤ μ {m₁} := by
  rw [isUnimodalIntMeasure_def]

private lemma besselI_intCast_eq_natAbs (m : ℤ) (t : ℝ) :
    Real.besselI (m : ℝ) t = Real.besselI (m.natAbs : ℝ) t := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Real.besselI_neg_int, Int.cast_natCast]

private lemma measureReal_neg_singleton {μ : Measure ℤ} (hsym : isSymmetricIntMeasure μ) (m : ℤ) :
    μ.real {-m} = μ.real {m} := by
  rw [measureReal_def, measureReal_def, isSymmetricIntMeasure_iff.mp hsym m]

private lemma measureReal_mono_natAbs {μ : Measure ℤ} [IsFiniteMeasure μ]
    (huni : isUnimodalIntMeasure μ) {m₁ m₂ : ℤ} (h : m₁.natAbs ≤ m₂.natAbs) :
    μ.real {m₂} ≤ μ.real {m₁} :=
  ENNReal.toReal_mono (measure_ne_top μ _) (isUnimodalIntMeasure_iff.mp huni m₁ m₂ h)

private lemma map_neg_eq_self_of_isSymmetricIntMeasure {μ : Measure ℤ}
    (hsym : isSymmetricIntMeasure μ) : μ.map Neg.neg = μ := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
  have hpre : Neg.neg ⁻¹' ({m} : Set ℤ) = {-m} := by ext k; simp
  rw [hpre, isSymmetricIntMeasure_iff.mp hsym m]

private lemma sum_Icc_mul_intCast_eq_zero {μ : Measure ℤ}
    (hsym : isSymmetricIntMeasure μ) (K : ℕ) :
    ∑ m ∈ Finset.Icc (-(K : ℤ)) K, μ.real {m} * (m : ℝ) = 0 := by
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) K
  have hneg : ∑ m ∈ S, μ.real {m} * (m : ℝ) = -(∑ m ∈ S, μ.real {m} * (m : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun m : ℤ ↦ -m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro a _ b _ hab; change -a = -b at hab; omega
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_Icc] at hb
      exact ⟨-b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg b⟩
    · intro m _; change μ.real {m} * (m : ℝ) = -(μ.real {-m} * ((-m : ℤ) : ℝ))
      rw [measureReal_neg_singleton hsym m, Int.cast_neg]; ring
  linarith

private lemma sum_finset_measureReal_singleton_le_one (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (S : Finset ℤ) : ∑ m ∈ S, μ.real {m} ≤ 1 := by
  have hset := setIntegral_finset S (integrableOn_const : IntegrableOn (fun _ : ℤ ↦ (1 : ℝ)) S μ)
  simp only [smul_eq_mul, mul_one, setIntegral_const] at hset
  rw [← hset]
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ

private lemma sum_Icc_besselRatioDefect_nonneg {μ : Measure ℤ} [IsFiniteMeasure μ]
    (huni : isUnimodalIntMeasure μ) {t : ℝ} (ht : 0 < t) {d : ℤ} (hd : 0 ≤ d) (K : ℕ) :
    0 ≤ ∑ m ∈ Finset.Icc (-(K : ℤ)) K, μ.real {m} * besselRatioDefect t d m := by
  rcases lt_or_ge (2 * (K : ℤ)) d with hbig | hsmall
  · refine Finset.sum_nonneg fun m hm ↦ mul_nonneg measureReal_nonneg ?_
    rw [Finset.mem_Icc] at hm; exact besselRatioDefect_nonneg hd (by omega) ht
  · let A : Finset ℤ := Finset.Ico (-(K : ℤ)) (-(K : ℤ) + d)
    let B : Finset ℤ := Finset.Icc (-(K : ℤ) + d) K
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun m hmA hmB ↦ by
      rw [Finset.mem_Ico] at hmA; rw [Finset.mem_Icc] at hmB; omega
    have hunion : A ∪ B = Finset.Icc (-(K : ℤ)) K := by
      ext m; simp only [A, B, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun m hm ↦ mul_nonneg measureReal_nonneg ?_
      rw [Finset.mem_Ico] at hm; exact besselRatioDefect_nonneg hd (by omega) ht
    · have hrefl : ∑ m ∈ B, μ.real {m} * besselRatioDefect t d m =
          ∑ m ∈ B, -(μ.real {d - m} * besselRatioDefect t d m) := by
        refine Finset.sum_nbij (fun m : ℤ ↦ d - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        · intro m₁ _ m₂ _ h; change d - m₁ = d - m₂ at h; omega
        · intro b hb
          rw [Finset.mem_coe, Finset.mem_Icc] at hb
          exact ⟨d - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
            by change d - (d - b) = b; omega⟩
        · intro m _
          rw [show d - (d - m) = m by omega, besselRatioDefect_sub_left]; ring
      have hdouble : 2 * ∑ m ∈ B, μ.real {m} * besselRatioDefect t d m =
          ∑ m ∈ B, (μ.real {m} - μ.real {d - m}) * besselRatioDefect t d m := by
        have hsum_add :
            (∑ m ∈ B, μ.real {m} * besselRatioDefect t d m) +
              (∑ m ∈ B, -(μ.real {d - m} * besselRatioDefect t d m)) =
              ∑ m ∈ B, (μ.real {m} - μ.real {d - m}) * besselRatioDefect t d m := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have hB_nn : 0 ≤ ∑ m ∈ B, (μ.real {m} - μ.real {d - m}) * besselRatioDefect t d m := by
        refine Finset.sum_nonneg fun m _ ↦ ?_
        rcases le_or_gt (2 * m) d with hle | hgt
        · exact mul_nonneg (sub_nonneg.mpr (measureReal_mono_natAbs huni (by omega)))
            (besselRatioDefect_nonneg hd hle ht)
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (measureReal_mono_natAbs huni (by omega)))
            (besselRatioDefect_nonpos hd hgt.le ht)
      linarith

/-- Finite symmetric window bound: for any symmetric unimodal probability measure `μ` on `ℤ`,
`0 ≤ d`, `0 < t`, and any `K : ℕ`, the truncated sum over `[-K, K]` of
`μ.real {m} * log(I_m(t) / I_{m - d}(t))` is at most `(d + d^2) / (2 * t)`. -/
theorem sum_Icc_log_besselI_div_le {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hsym : isSymmetricIntMeasure μ) (huni : isUnimodalIntMeasure μ)
    {t : ℝ} (ht : 0 < t) {d : ℤ} (hd : 0 ≤ d) (K : ℕ) :
    ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
      μ.real {m} * Real.log (Real.besselI m t / Real.besselI (m - d) t) ≤
      ((d : ℝ) + (d : ℝ) ^ 2) / (2 * t) := by
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) K
  have hdecomp :
      ∑ m ∈ S, μ.real {m} * Real.log (Real.besselI m t / Real.besselI (m - d) t) =
        (((d : ℝ) + (d : ℝ) ^ 2) / (2 * t)) * (∑ m ∈ S, μ.real {m}) -
          ((1 + (d : ℝ)) / t) * (∑ m ∈ S, μ.real {m} * (m : ℝ)) -
          ∑ m ∈ S, μ.real {m} * besselRatioDefect t d m := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [besselRatioDefect_def]; field_simp [ht.ne']; ring
  rw [hdecomp, sum_Icc_mul_intCast_eq_zero hsym K, mul_zero, sub_zero]
  have hdef := sum_Icc_besselRatioDefect_nonneg huni ht hd K
  have hmass := sum_finset_measureReal_singleton_le_one μ S
  have hc_nn : 0 ≤ ((d : ℝ) + (d : ℝ) ^ 2) / (2 * t) := by
    have hd_real : (0 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  nlinarith

/-- Measure form of the Bessel log-ratio expectation inequality: for a symmetric unimodal
probability measure `μ` on `ℤ`, `0 < t`, and `0 ≤ d`, if
`m ↦ log(I_m(t) / I_{m - d}(t))` is `μ`-integrable, its integral is at most
`(d + d^2) / (2 * t)`. -/
theorem integral_log_besselI_div_le {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hsym : isSymmetricIntMeasure μ) (huni : isUnimodalIntMeasure μ)
    {t : ℝ} (ht : 0 < t) {d : ℤ} (hd : 0 ≤ d)
    (hint : Integrable (fun m : ℤ ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)) μ) :
    ∫ m, Real.log (Real.besselI m t / Real.besselI (m - d) t) ∂μ ≤
      ((d : ℝ) + (d : ℝ) ^ 2) / (2 * t) := by
  let f : ℤ → ℝ := fun m ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)
  let F : ℕ → ℤ → ℝ := fun K ↦ (Finset.Icc (-(K : ℤ)) K : Set ℤ).indicator f
  have htend : Tendsto (fun K : ℕ ↦ ∫ m, F K m ∂μ) atTop (𝓝 (∫ m, f m ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun m ↦ ‖f m‖)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hint.norm
      (fun _ ↦ ae_of_all _ fun m ↦ norm_indicator_le_norm_self _ m)
      (ae_of_all _ fun m ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m.natAbs] with K hK
    have hm : m ∈ (Finset.Icc (-(K : ℤ)) K : Set ℤ) := by
      simp only [Finset.coe_Icc, Set.mem_Icc]; omega
    exact (Set.indicator_of_mem hm f).symm
  have hF_eq (K : ℕ) : ∫ m, F K m ∂μ =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, μ.real {m} * f m := by
    rw [integral_indicator (Finset.measurableSet _), setIntegral_finset _ hint.integrableOn]; rfl
  refine le_of_tendsto htend (Eventually.of_forall fun K ↦ ?_)
  rw [hF_eq K]; exact sum_Icc_log_besselI_div_le hsym huni ht hd K

/-- Random-variable form of the Bessel log-ratio expectation inequality: for a symmetric unimodal
integer-valued random variable `M` on a probability space `(Ω, P)`, `0 < t`, and `0 ≤ d`, if
`ω ↦ log(I_{M(ω)}(t) / I_{M(ω) - d}(t))` is `P`-integrable, its expectation is at most
`(d + d^2) / (2 * t)`. -/
theorem expectation_log_besselI_div_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℤ} (hM : Measurable M)
    (hsym : isSymmetricIntMeasure (P.map M)) (huni : isUnimodalIntMeasure (P.map M))
    {t : ℝ} (ht : 0 < t) {d : ℤ} (hd : 0 ≤ d)
    (hint : Integrable (fun ω ↦ Real.log (Real.besselI (M ω) t / Real.besselI (M ω - d) t)) P) :
    ∫ ω, Real.log (Real.besselI (M ω) t / Real.besselI (M ω - d) t) ∂P ≤
      ((d : ℝ) + (d : ℝ) ^ 2) / (2 * t) := by
  let g : ℤ → ℝ := fun m ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)
  have hg_meas : AEStronglyMeasurable g (P.map M) := Measurable.of_discrete.aestronglyMeasurable
  have hint_map : Integrable g (P.map M) :=
    (integrable_map_measure hg_meas hM.aemeasurable).mpr hint
  rw [show (∫ ω, Real.log (Real.besselI (M ω) t / Real.besselI (M ω - d) t) ∂P) =
      ∫ m, g m ∂(P.map M) from (integral_map hM.aemeasurable hg_meas).symm]
  exact integral_log_besselI_div_le hsym huni ht hd hint_map

/-- All-shift measure generalization of the Bessel log-ratio expectation inequality: for any
`d : ℤ` (positive, zero, or negative), `0 < t`, and a symmetric unimodal probability measure `μ`
on `ℤ`, the integral of `log(I_m(t) / I_{m - d}(t))` is at most `(|d| + d^2) / (2 * t)`. -/
theorem integral_log_besselI_div_le_abs {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hsym : isSymmetricIntMeasure μ) (huni : isUnimodalIntMeasure μ)
    {t : ℝ} (ht : 0 < t) (d : ℤ)
    (hint : Integrable (fun m : ℤ ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)) μ) :
    ∫ m, Real.log (Real.besselI m t / Real.besselI (m - d) t) ∂μ ≤
      (((|d| : ℤ) : ℝ) + (d : ℝ) ^ 2) / (2 * t) := by
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd]; exact integral_log_besselI_div_le hsym huni ht hd hint
  · have hmap := map_neg_eq_self_of_isSymmetricIntMeasure hsym
    let f : ℤ → ℝ := fun m ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)
    let f' : ℤ → ℝ := fun m ↦ Real.log (Real.besselI m t / Real.besselI (m - (-d : ℤ)) t)
    have hf_eq (m : ℤ) : f (-m) = f' m := by
      dsimp [f, f']
      have h1 : Real.besselI ((-m : ℤ) : ℝ) t = Real.besselI (m : ℝ) t := by
        rw [Int.cast_neg, Real.besselI_neg_int]
      have h2 : Real.besselI ((-m : ℤ) - (d : ℝ)) t =
          Real.besselI ((m : ℝ) - ((-d : ℤ) : ℝ)) t := by
        have hc1 : ((-m : ℤ) : ℝ) - (d : ℝ) = ((-((m - (-d : ℤ))) : ℤ) : ℝ) := by
          push_cast; ring
        have hc2 : (m : ℝ) - ((-d : ℤ) : ℝ) = ((m - (-d : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rw [hc1, hc2, Int.cast_neg, Real.besselI_neg_int]
      rw [h1, h2]
    have hint' : Integrable f' μ := by
      have h1 : Integrable f (μ.map Neg.neg) := by rwa [hmap]
      rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable] at h1
      exact h1.congr (ae_of_all _ hf_eq)
    have hint_eq : ∫ m, f m ∂μ = ∫ m, f' m ∂μ := by
      conv_lhs => rw [← hmap]
      rw [integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ hf_eq)
    rw [show ∫ m, Real.log (Real.besselI m t / Real.besselI (m - d) t) ∂μ = ∫ m, f m ∂μ from rfl,
      hint_eq, abs_of_neg hd]
    refine (integral_log_besselI_div_le hsym huni ht (by omega : 0 ≤ -d) hint').trans_eq ?_
    push_cast; ring

/-- All-shift random-variable generalization of the Bessel log-ratio expectation inequality with
sharp right-hand side `(|d| + d^2) / (2 * t)` for arbitrary `d : ℤ`. -/
theorem expectation_log_besselI_div_le_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℤ} (hM : Measurable M)
    (hsym : isSymmetricIntMeasure (P.map M)) (huni : isUnimodalIntMeasure (P.map M))
    {t : ℝ} (ht : 0 < t) (d : ℤ)
    (hint : Integrable (fun ω ↦ Real.log (Real.besselI (M ω) t / Real.besselI (M ω - d) t)) P) :
    ∫ ω, Real.log (Real.besselI (M ω) t / Real.besselI (M ω - d) t) ∂P ≤
      (((|d| : ℤ) : ℝ) + (d : ℝ) ^ 2) / (2 * t) := by
  let g : ℤ → ℝ := fun m ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)
  have hg_meas : AEStronglyMeasurable g (P.map M) := Measurable.of_discrete.aestronglyMeasurable
  have hint_map : Integrable g (P.map M) :=
    (integrable_map_measure hg_meas hM.aemeasurable).mpr hint
  rw [show (∫ ω, Real.log (Real.besselI (M ω) t / Real.besselI (M ω - d) t) ∂P) =
      ∫ m, g m ∂(P.map M) from (integral_map hM.aemeasurable hg_meas).symm]
  exact integral_log_besselI_div_le_abs hsym huni ht d hint_map

private lemma besselI_succ_lt_self (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.besselI ((k + 1 : ℕ) : ℝ) t < Real.besselI (k : ℝ) t := by
  have hpos : 0 < Real.besselI (k : ℝ) t :=
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) ht
  have hseg := Real.besselI_div_besselI_lt_div_add_sqrt (ν := (k : ℝ) + 1 / 2)
    (by positivity) ht
  rw [show (k : ℝ) + 1 / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    show (k : ℝ) + 1 / 2 - 1 / 2 = (k : ℝ) by ring] at hseg
  have hden : t < ((k : ℝ) + 1 / 2) + Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) := by
    have hsq : t ≤ Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq ht.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((k : ℝ) + 1 / 2)])
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt1 : Real.besselI ((k + 1 : ℕ) : ℝ) t / Real.besselI (k : ℝ) t < 1 :=
    hseg.trans ((div_lt_one (by positivity)).mpr hden)
  exact (div_lt_one hpos).mp hlt1

private lemma besselI_natCast_anti {a b : ℕ} (hab : a ≤ b) {t : ℝ} (ht : 0 < t) :
    Real.besselI (b : ℝ) t ≤ Real.besselI (a : ℝ) t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => simp
  | succ r ih => exact (besselI_succ_lt_self (a + r) ht).le.trans (ih (Nat.le_add_right a r))

private lemma besselI_natCast_log_telescope_upper (a r : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (Real.besselI (a : ℝ) t / Real.besselI ((a + r : ℕ) : ℝ) t) ≤
      ((r : ℝ) + 1) * (((a + r : ℕ) : ℝ) + 1) / t := by
  have hinv_log :
      Real.log (Real.besselI (a : ℝ) t / Real.besselI ((a + r : ℕ) : ℝ) t) =
        -Real.log (Real.besselI ((a + r : ℕ) : ℝ) t / Real.besselI (a : ℝ) t) := by
    rw [← inv_div, Real.log_inv]
  have h1 := besselI_log_ratio_ge (n := (a + r : ℕ)) (d := (r : ℕ))
    (Nat.cast_nonneg r) (by omega) ht
  have heq1 : (((a + r : ℕ) : ℤ) : ℝ) - ((r : ℤ) : ℝ) = (a : ℝ) := by push_cast; ring
  rw [heq1, Int.cast_natCast] at h1
  push_cast at h1
  have halg :
      -((1 + (r : ℝ)) * ((r : ℝ) - 2 * ((a + r : ℕ) : ℝ))) / (2 * t) ≤
        ((r : ℝ) + 1) * (((a + r : ℕ) : ℝ) + 1) / t := by
    rw [show ((r : ℝ) + 1) * (((a + r : ℕ) : ℝ) + 1) / t =
      (2 * ((r : ℝ) + 1) * (((a + r : ℕ) : ℝ) + 1)) / (2 * t) by field_simp [ht.ne']]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    push_cast; nlinarith
  rw [hinv_log]; rw [neg_div] at halg; push_cast at halg ⊢; linarith

private lemma abs_log_besselI_natCast_div_le (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    |Real.log (Real.besselI (a : ℝ) t / Real.besselI (b : ℝ) t)| ≤
      (|(a : ℝ) - (b : ℝ)| + 1) * ((max a b : ℝ) + 1) / t := by
  wlog hab : a ≤ b generalizing a b
  · push Not at hab
    have h := this b a hab.le
    have hlog : |Real.log (Real.besselI (a : ℝ) t / Real.besselI (b : ℝ) t)| =
        |Real.log (Real.besselI (b : ℝ) t / Real.besselI (a : ℝ) t)| := by
      rw [← inv_div, Real.log_inv, abs_neg]
    rwa [← hlog, abs_sub_comm (b : ℝ) (a : ℝ), max_comm (b : ℝ) (a : ℝ)] at h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hpos_ar : 0 < Real.besselI ((a + r : ℕ) : ℝ) t :=
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) (a + r)]) ht
  have hge_one : 1 ≤ Real.besselI (a : ℝ) t / Real.besselI ((a + r : ℕ) : ℝ) t :=
    (one_le_div hpos_ar).mpr (besselI_natCast_anti (Nat.le_add_right a r) ht)
  rw [abs_of_nonneg (Real.log_nonneg hge_one)]
  have hmax : max (a : ℝ) ((a + r : ℕ) : ℝ) = ((a + r : ℕ) : ℝ) :=
    max_eq_right (by exact_mod_cast Nat.le_add_right a r)
  have habs_r : |(a : ℝ) - ((a + r : ℕ) : ℝ)| = (r : ℝ) := by
    rw [Nat.cast_add, show (a : ℝ) - ((a : ℝ) + (r : ℝ)) = -(r : ℝ) by ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg r)]
  rw [hmax, habs_r]
  exact besselI_natCast_log_telescope_upper a r ht

/-- Finite first moment implies integrability of `m ↦ log(I_m(t) / I_{m - d}(t))` for every finite
measure `μ` on `ℤ`, `0 < t`, and `d : ℤ`. -/
theorem integrable_log_besselI_div_of_integrable_intCast {μ : Measure ℤ} [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (d : ℤ) (hmom : Integrable (fun m : ℤ ↦ (m : ℝ)) μ) :
    Integrable (fun m : ℤ ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)) μ := by
  let C₁ : ℝ := (|(d : ℝ)| + 1) / t
  let C₀ : ℝ := (|(d : ℝ)| + 1) * (|(d : ℝ)| + 1) / t
  have hdom : Integrable (fun m : ℤ ↦ C₁ * ‖(m : ℝ)‖ + C₀) μ :=
    (hmom.norm.const_mul C₁).add (integrable_const C₀)
  refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
  have hm_eq := besselI_intCast_eq_natAbs m t
  have hmd_eq : Real.besselI ((m : ℝ) - (d : ℝ)) t = Real.besselI ((m - d).natAbs : ℝ) t := by
    rw [show (m : ℝ) - (d : ℝ) = ((m - d : ℤ) : ℝ) by push_cast; ring,
      besselI_intCast_eq_natAbs (m - d) t]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hm_eq, hmd_eq]
  refine (abs_log_besselI_natCast_div_le m.natAbs (m - d).natAbs ht).trans ?_
  have hn1 : (m.natAbs : ℝ) = |(m : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hn2 : ((m - d).natAbs : ℝ) = |(m : ℝ) - (d : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
  have hdiff : |(m.natAbs : ℝ) - ((m - d).natAbs : ℝ)| ≤ |(d : ℝ)| := by
    rw [hn1, hn2]
    have h1 := abs_sub_abs_le_abs_sub (m : ℝ) ((m : ℝ) - (d : ℝ))
    have h2 := abs_sub_abs_le_abs_sub ((m : ℝ) - (d : ℝ)) (m : ℝ)
    rw [show (m : ℝ) - ((m : ℝ) - (d : ℝ)) = (d : ℝ) by ring] at h1
    rw [show ((m : ℝ) - (d : ℝ)) - (m : ℝ) = -(d : ℝ) by ring, abs_neg] at h2
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  have hmax : max (m.natAbs : ℝ) ((m - d).natAbs : ℝ) ≤ |(m : ℝ)| + |(d : ℝ)| := by
    rw [hn1, hn2]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (abs_sub (m : ℝ) (d : ℝ))
  have hprod : (|(m.natAbs : ℝ) - ((m - d).natAbs : ℝ)| + 1) *
      (max (m.natAbs : ℝ) ((m - d).natAbs : ℝ) + 1) ≤
      (|(d : ℝ)| + 1) * (|(m : ℝ)| + |(d : ℝ)| + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  calc (|(m.natAbs : ℝ) - ((m - d).natAbs : ℝ)| + 1) *
        (max (m.natAbs : ℝ) ((m - d).natAbs : ℝ) + 1) / t
      ≤ (|(d : ℝ)| + 1) * (|(m : ℝ)| + |(d : ℝ)| + 1) / t :=
        div_le_div_of_nonneg_right hprod ht.le
    _ = C₁ * |(m : ℝ)| + C₀ := by dsimp [C₁, C₀]; field_simp [ht.ne']; ring

/-! ### Simple Random Walk Specialization (`contSrw1DMeasure` and `klDiv`) -/

/-- Probability distribution on `ℤ` of the one-dimensional continuous-time simple symmetric random
walk at time `t` started at `0`, with counting-measure density `TauCeti.Probability.contSrw1D t`. -/
def contSrw1DMeasure (t : ℝ) : Measure ℤ :=
  Measure.count.withDensity fun k ↦ ENNReal.ofReal (TauCeti.Probability.contSrw1D t k)

/-- Definitional expansion of `contSrw1DMeasure`. -/
theorem contSrw1DMeasure_def (t : ℝ) :
    contSrw1DMeasure t =
      Measure.count.withDensity fun k ↦ ENNReal.ofReal (TauCeti.Probability.contSrw1D t k) := by
  rfl

/-- Singleton mass of `contSrw1DMeasure t` at `k : ℤ`. -/
@[simp, grind =]
theorem contSrw1DMeasure_singleton (t : ℝ) (k : ℤ) :
    contSrw1DMeasure t {k} = ENNReal.ofReal (TauCeti.Probability.contSrw1D t k) := by
  rw [contSrw1DMeasure_def, withDensity_apply _ (measurableSet_singleton k),
    lintegral_singleton, Measure.count_singleton, mul_one]

/-- Real singleton mass of `contSrw1DMeasure t` at `k : ℤ` for `0 ≤ t`. -/
@[simp, grind =]
theorem contSrw1DMeasure_real_singleton {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    (contSrw1DMeasure t).real {k} = TauCeti.Probability.contSrw1D t k := by
  rw [measureReal_def, contSrw1DMeasure_singleton,
    ENNReal.toReal_ofReal (TauCeti.Probability.contSrw1D_nonneg ht k)]

/-- For `0 ≤ t`, `contSrw1DMeasure t` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_contSrw1DMeasure {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (contSrw1DMeasure t) := by
  refine ⟨?_⟩
  rw [contSrw1DMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  let w : ℕ → ℝ := fun m ↦ Real.exp (-t) * (t ^ m / (m.factorial : ℝ))
  let p : ℕ → ℤ → ℝ := fun m k ↦
    ((PaperLib.ProbabilityTheory.latticeWalk 1 ^ m) 0).real {fun _ ↦ k}
  have hw_nn (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  have hterm (k : ℤ) :
      ENNReal.ofReal (TauCeti.Probability.contSrw1D t k) =
        ∑' m : ℕ, ENNReal.ofReal (w m * p m k) := by
    rw [TauCeti.Probability.contSrw1D_eq_tsum_latticeWalk_one t k]
    exact ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hw_nn m) measureReal_nonneg)
      (TauCeti.Probability.hasSum_contSrw1D_poisson t k).summable
  simp_rw [hterm]
  rw [tsum_comm]
  have hinner (m : ℕ) : ∑' k : ℤ, ENNReal.ofReal (w m * p m k) = ENNReal.ofReal (w m) := by
    let νm : Measure (Fin 1 → ℤ) := (PaperLib.ProbabilityTheory.latticeWalk 1 ^ m) 0
    have hmul (k : ℤ) :
        ENNReal.ofReal (w m * p m k) = ENNReal.ofReal (w m) * νm {fun _ ↦ k} := by
      rw [ENNReal.ofReal_mul (hw_nn m)]
      congr 1; dsimp [p, νm]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top νm _)]
    simp_rw [hmul, ENNReal.tsum_mul_left]
    have hbij : ∑' k : ℤ, νm {fun _ ↦ k} = ∑' x : Fin 1 → ℤ, νm {x} :=
      Equiv.tsum_eq (Equiv.funUnique (Fin 1) ℤ).symm fun x ↦ νm {x}
    have htot : ∑' x : Fin 1 → ℤ, νm {x} = 1 := by
      rw [← measure_iUnion (fun x y hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
    rw [hbij, htot, mul_one]
  simp_rw [hinner]
  have hexp : HasSum w 1 := by
    have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
    simpa only [w, ← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hexp.summable, hexp.tsum_eq, ENNReal.ofReal_one]

/-- Symmetry of `contSrw1DMeasure t` on `ℤ` for every `t : ℝ`. -/
theorem isSymmetricIntMeasure_contSrw1DMeasure (t : ℝ) :
    isSymmetricIntMeasure (contSrw1DMeasure t) := by
  rw [isSymmetricIntMeasure_iff]; intro m; simp

/-- Unimodality of `contSrw1DMeasure t` on `ℤ` for every `0 ≤ t`. -/
theorem isUnimodalIntMeasure_contSrw1DMeasure {t : ℝ} (ht : 0 ≤ t) :
    isUnimodalIntMeasure (contSrw1DMeasure t) := by
  rw [isUnimodalIntMeasure_iff]
  intro m₁ m₂ hm
  simp only [contSrw1DMeasure_singleton]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [TauCeti.Probability.contSrw1D_zero_time]
    by_cases h2 : m₂ = 0
    · have h1 : m₁ = 0 := Int.natAbs_eq_zero.mp (by simpa [h2] using hm)
      simp [h1, h2]
    · by_cases h1 : m₁ = 0 <;> simp [h1, h2]
  · rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI,
      TauCeti.Probability.contSrw1D_eq_exp_mul_besselI]
    exact mul_le_mul_of_nonneg_left (besselI_natCast_anti hm ht_pos) (Real.exp_pos _).le

/-- Finite first moment of `contSrw1DMeasure t` for every `0 ≤ t`. -/
theorem integrable_intCast_contSrw1DMeasure {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun m : ℤ ↦ (m : ℝ)) (contSrw1DMeasure t) := by
  rw [contSrw1DMeasure_def, integrable_withDensity_iff
    ((Measurable.of_discrete (f := TauCeti.Probability.contSrw1D t)).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsum : Summable (fun m : ℤ ↦ |(m : ℝ)| * TauCeti.Probability.contSrw1D t m) := by
    let C : ℝ := 2 * Real.exp (t * (Real.cosh 1 - 1))
    let r : ℝ := Real.exp (-1 / 2)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom_nat : Summable (fun n : ℕ ↦ C * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left C
    have hgeom_int : Summable (fun m : ℤ ↦ C * r ^ m.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hgeom_nat.congr fun n ↦ by simp, hgeom_nat.congr fun n ↦ by simp⟩
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (abs_nonneg _) (TauCeti.Probability.contSrw1D_nonneg ht m))
      (fun m ↦ ?_) hgeom_int
    have hch := TauCeti.Probability.contSrw1D_le_exp_chernoff ht m 1
    have habs_le : |(m : ℝ)| ≤ 2 * Real.exp (|(m : ℝ)| / 2) := by
      linarith [Real.add_one_le_exp (|(m : ℝ)| / 2)]
    have habs_nat : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    calc |(m : ℝ)| * TauCeti.Probability.contSrw1D t m
        ≤ (2 * Real.exp (|(m : ℝ)| / 2)) *
            Real.exp (-1 * |(m : ℝ)| + t * (Real.cosh 1 - 1)) :=
          mul_le_mul habs_le hch (TauCeti.Probability.contSrw1D_nonneg ht m) (by positivity)
      _ = C * r ^ m.natAbs := by
          dsimp [C, r]
          rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, habs_nat]
          congr 2; ring
  have hint_count : Integrable (fun m : ℤ ↦ |(m : ℝ)| * TauCeti.Probability.contSrw1D t m)
      Measure.count := integrable_count_iff.mpr
        (hsum.congr fun m ↦ (Real.norm_of_nonneg
          (mul_nonneg (abs_nonneg _) (TauCeti.Probability.contSrw1D_nonneg ht m))).symm)
  refine hint_count.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
  rw [norm_mul, ENNReal.toReal_ofReal (TauCeti.Probability.contSrw1D_nonneg ht m),
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (TauCeti.Probability.contSrw1D_nonneg ht m)]

private lemma contSrw1DMeasure_map_add (t : ℝ) (x₀ : ℤ) :
    (contSrw1DMeasure t).map (· + x₀) =
      Measure.count.withDensity
        fun k ↦ ENNReal.ofReal (TauCeti.Probability.contSrw1D t (k - x₀)) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    withDensity_apply _ (measurableSet_singleton k), lintegral_singleton,
    Measure.count_singleton, mul_one]
  have hpre : (· + x₀) ⁻¹' ({k} : Set ℤ) = {k - x₀} := by
    ext m; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
  rw [hpre, contSrw1DMeasure_singleton]

private lemma ac_contSrw1DMeasure_map_add {t : ℝ} (ht : 0 < t) (x₀ y₀ : ℤ) :
    (contSrw1DMeasure t).map (· + x₀) ≪ (contSrw1DMeasure t).map (· + y₀) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hempty : s = ∅ := by
    ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hk
    have hpos : 0 < ((contSrw1DMeasure t).map (· + y₀)) {k} := by
      rw [contSrw1DMeasure_map_add, withDensity_apply _ (measurableSet_singleton k),
        lintegral_singleton, Measure.count_singleton, mul_one, ENNReal.ofReal_pos]
      exact TauCeti.Probability.contSrw1D_pos ht (k - y₀)
    have hle0 := (measure_mono (Set.singleton_subset_iff.mpr hk)).trans_eq hs
    exact hpos.ne' (nonpos_iff_eq_zero.mp hle0)
  simp [hempty]

private lemma llr_contSrw1DMeasure_map_add {t : ℝ} (ht : 0 < t) (x₀ y₀ : ℤ) :
    ∀ k : ℤ, MeasureTheory.llr ((contSrw1DMeasure t).map (· + x₀))
        ((contSrw1DMeasure t).map (· + y₀)) k =
      Real.log (Real.besselI (k - x₀ : ℤ) t / Real.besselI (k - y₀ : ℤ) t) := by
  let fp : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (TauCeti.Probability.contSrw1D t (k - x₀))
  let fq : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (TauCeti.Probability.contSrw1D t (k - y₀))
  have hfp_meas : Measurable fp := Measurable.of_discrete
  have hfq_meas : Measurable fq := Measurable.of_discrete
  have h1 := Measure.ae_count_iff.mp
    (Measure.rnDeriv_withDensity_right (Measure.count.withDensity fp) Measure.count
      hfq_meas.aemeasurable
      (ae_of_all _ fun k ↦ (ENNReal.ofReal_pos.mpr
        (TauCeti.Probability.contSrw1D_pos ht (k - y₀))).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top))
  have h2 := Measure.ae_count_iff.mp (Measure.rnDeriv_withDensity Measure.count hfp_meas)
  intro k
  rw [contSrw1DMeasure_map_add t x₀, contSrw1DMeasure_map_add t y₀, MeasureTheory.llr_def]
  dsimp only [fp, fq] at h1 h2 ⊢
  have hp_pos := TauCeti.Probability.contSrw1D_pos ht (k - x₀)
  have hq_pos := TauCeti.Probability.contSrw1D_pos ht (k - y₀)
  rw [h1 k, h2 k, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hq_pos,
    ENNReal.toReal_ofReal (div_nonneg hp_pos.le hq_pos.le),
    TauCeti.Probability.contSrw1D_eq_exp_mul_besselI,
    TauCeti.Probability.contSrw1D_eq_exp_mul_besselI,
    ← besselI_intCast_eq_natAbs (k - x₀) t, ← besselI_intCast_eq_natAbs (k - y₀) t,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Exact Bessel-series representation of the Kullback–Leibler divergence between the 1D
continuous-time simple random walk at time `t > 0` started at `0` and started at `d : ℤ`. -/
theorem klDiv_contSrw1DMeasure_eq {t : ℝ} (ht : 0 < t) (d : ℤ) :
    InformationTheory.klDiv (contSrw1DMeasure t) ((contSrw1DMeasure t).map (· + d)) =
      ENNReal.ofReal (∫ n, Real.log (Real.besselI n t / Real.besselI (n - d) t)
        ∂(contSrw1DMeasure t)) := by
  have : IsProbabilityMeasure (contSrw1DMeasure t) := isProbabilityMeasure_contSrw1DMeasure ht.le
  have h0 : (contSrw1DMeasure t).map (· + (0 : ℤ)) = contSrw1DMeasure t := by simp
  have hac : contSrw1DMeasure t ≪ (contSrw1DMeasure t).map (· + d) := by
    simpa only [h0] using ac_contSrw1DMeasure_map_add ht 0 d
  have hllr : MeasureTheory.llr (contSrw1DMeasure t) ((contSrw1DMeasure t).map (· + d)) =
      fun n : ℤ ↦ Real.log (Real.besselI n t / Real.besselI (n - d) t) := by
    ext n
    have h := llr_contSrw1DMeasure_map_add ht 0 d n
    rw [h0, sub_zero] at h; rw [h]; push_cast; rfl
  have hint : Integrable (MeasureTheory.llr (contSrw1DMeasure t)
      ((contSrw1DMeasure t).map (· + d))) (contSrw1DMeasure t) := by
    rw [hllr]
    exact integrable_log_besselI_div_of_integrable_intCast ht d
      (integrable_intCast_contSrw1DMeasure ht.le)
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, hllr,
    probReal_univ, probReal_univ, add_sub_cancel_right]

/-- Kullback–Leibler divergence bound between two one-dimensional continuous-time simple symmetric
random walks on `ℤ` at time `t > 0` started at arbitrary positions `x₀, y₀ : ℤ`. -/
theorem klDiv_contSrw1DMeasure_map_add_le {t : ℝ} (ht : 0 < t) (x₀ y₀ : ℤ) :
    InformationTheory.klDiv ((contSrw1DMeasure t).map (· + x₀))
      ((contSrw1DMeasure t).map (· + y₀)) ≤
      ENNReal.ofReal ((((|(x₀ - y₀ : ℤ)| : ℤ) : ℝ) + ((x₀ - y₀ : ℤ) : ℝ) ^ 2) / (2 * t)) := by
  have : IsProbabilityMeasure (contSrw1DMeasure t) := isProbabilityMeasure_contSrw1DMeasure ht.le
  have hac := ac_contSrw1DMeasure_map_add ht x₀ y₀
  let d : ℤ := y₀ - x₀
  have hllr_eq (k : ℤ) :
      MeasureTheory.llr ((contSrw1DMeasure t).map (· + x₀))
        ((contSrw1DMeasure t).map (· + y₀)) k =
      Real.log (Real.besselI (k - x₀ : ℤ) t / Real.besselI ((k - x₀ : ℤ) - d) t) := by
    rw [llr_contSrw1DMeasure_map_add ht x₀ y₀ k]
    have hsub : ((k - y₀ : ℤ) : ℝ) = ((k - x₀ : ℤ) : ℝ) - (d : ℝ) := by dsimp [d]; push_cast; ring
    rw [hsub]
  have hint_base : Integrable
      (fun m : ℤ ↦ Real.log (Real.besselI m t / Real.besselI (m - d) t)) (contSrw1DMeasure t) :=
    integrable_log_besselI_div_of_integrable_intCast ht d
      (integrable_intCast_contSrw1DMeasure ht.le)
  have hint : Integrable (MeasureTheory.llr ((contSrw1DMeasure t).map (· + x₀))
      ((contSrw1DMeasure t).map (· + y₀))) ((contSrw1DMeasure t).map (· + x₀)) := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    refine hint_base.congr (ae_of_all _ fun m ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hllr_eq (m + x₀), add_sub_cancel_right]
  have hint_eval : ∫ k, MeasureTheory.llr ((contSrw1DMeasure t).map (· + x₀))
      ((contSrw1DMeasure t).map (· + y₀)) k ∂((contSrw1DMeasure t).map (· + x₀)) =
      ∫ m, Real.log (Real.besselI m t / Real.besselI (m - d) t) ∂(contSrw1DMeasure t) := by
    rw [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    dsimp only; rw [hllr_eq (m + x₀), add_sub_cancel_right]
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, hint_eval,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (integral_log_besselI_div_le_abs (isSymmetricIntMeasure_contSrw1DMeasure t)
    (isUnimodalIntMeasure_contSrw1DMeasure ht.le) ht d hint_base).trans_eq ?_
  have habs : |d| = |x₀ - y₀| := by dsimp [d]; rw [abs_sub_comm]
  rw [habs]; dsimp [d]; push_cast; ring

/-- Specialization of the shifted 1D simple random walk Kullback–Leibler divergence bound to initial
positions `0` and `d ≥ 0` at time `t > 0`. -/
theorem klDiv_contSrw1DMeasure_le {t : ℝ} (ht : 0 < t) {d : ℤ} (hd : 0 ≤ d) :
    InformationTheory.klDiv (contSrw1DMeasure t) ((contSrw1DMeasure t).map (· + d)) ≤
      ENNReal.ofReal (((d : ℝ) + (d : ℝ) ^ 2) / (2 * t)) := by
  have h0 : (contSrw1DMeasure t).map (· + (0 : ℤ)) = contSrw1DMeasure t := by simp
  have h := klDiv_contSrw1DMeasure_map_add_le ht 0 d
  rw [h0, zero_sub, abs_neg, abs_of_nonneg hd] at h
  refine h.trans_eq ?_; congr 1; push_cast; ring

/-! ### Part 5: Errata Counterexamples and Intended-Domain Non-Vacuity Witness -/

private lemma dirac_zero_sym_and_unimodal :
    isSymmetricIntMeasure ((Measure.dirac ()).map (fun _ : Unit ↦ (0 : ℤ))) ∧
      isUnimodalIntMeasure ((Measure.dirac ()).map (fun _ : Unit ↦ (0 : ℤ))) := by
  have hmap : (Measure.dirac ()).map (fun _ : Unit ↦ (0 : ℤ)) = Measure.dirac 0 := by simp
  rw [hmap, isSymmetricIntMeasure_iff, isUnimodalIntMeasure_iff]
  refine ⟨fun m ↦ by by_cases hm : m = 0 <;> simp [hm], fun m₁ m₂ hm ↦ ?_⟩
  by_cases h2 : m₂ = 0
  · have h1 : m₁ = 0 := Int.natAbs_eq_zero.mp (by simpa [h2] using hm)
    simp [h1, h2]
  · simp [h2]

/-- Counterexample showing that the Bessel log-ratio expectation bound fails without the hypothesis
`0 < t`: at `t = -1`, `d = 2 ≥ 0`, and `M = 0` on `Measure.dirac ()`, all remaining hypotheses hold
while the inequality is false. -/
theorem erratum_cor_bessel_false_neg_time :
    let P : Measure Unit := Measure.dirac ()
    let M : Unit → ℤ := fun _ ↦ 0
    Measurable M ∧
      isSymmetricIntMeasure (P.map M) ∧
      isUnimodalIntMeasure (P.map M) ∧
      (0 : ℤ) ≤ 2 ∧
      Integrable (fun ω ↦ Real.log (Real.besselI (M ω) (-1) / Real.besselI (M ω - 2) (-1))) P ∧
      ¬ (∫ ω, Real.log (Real.besselI (M ω) (-1) / Real.besselI (M ω - 2) (-1)) ∂P ≤
          ((2 : ℝ) + (2 : ℝ) ^ 2) / (2 * (-1))) := by
  dsimp only
  obtain ⟨hsym, huni⟩ := dirac_zero_sym_and_unimodal
  refine ⟨measurable_const, hsym, huni, by omega, integrable_dirac (by simp), ?_⟩
  rw [integral_dirac]; push_cast
  have hb0 : Real.besselI (0 : ℝ) (-1) = Real.besselI (0 : ℝ) 1 := by
    simpa using Real.besselI_int_neg 0 1
  have hb2 : Real.besselI (0 - 2 : ℝ) (-1) = Real.besselI ((2 : ℕ) : ℝ) 1 := by
    rw [show (0 - 2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Int.cast_neg,
      Real.besselI_neg_int, Real.besselI_int_neg 2 1]
    norm_num
  rw [hb0, hb2]
  have h2_pos : 0 < Real.besselI ((2 : ℕ) : ℝ) 1 := Real.besselI_pos (by norm_num) zero_lt_one
  have hlt1 : Real.besselI ((2 : ℕ) : ℝ) 1 < Real.besselI (1 : ℝ) 1 := by
    simpa using besselI_succ_lt_self 1 zero_lt_one
  have hlt0 : Real.besselI (1 : ℝ) 1 < Real.besselI (0 : ℝ) 1 := by
    simpa using besselI_succ_lt_self 0 zero_lt_one
  have hlt : Real.besselI ((2 : ℕ) : ℝ) 1 < Real.besselI (0 : ℝ) 1 := hlt1.trans hlt0
  have hlog_pos : 0 < Real.log (Real.besselI (0 : ℝ) 1 / Real.besselI ((2 : ℕ) : ℝ) 1) :=
    Real.log_pos ((one_lt_div h2_pos).mpr hlt)
  linarith [show ((2 : ℝ) + (2 : ℝ) ^ 2) / (2 * (-1)) = -3 by norm_num]

/-- Counterexample showing that the Bessel log-ratio expectation bound with numerator `d + d^2`
fails without `0 ≤ d`: at `t = 1 > 0`, `d = -1`, and `M = 0` on `Measure.dirac ()`, all remaining
hypotheses hold while the inequality is false. -/
theorem erratum_cor_bessel_false_neg_shift :
    let P : Measure Unit := Measure.dirac ()
    let M : Unit → ℤ := fun _ ↦ 0
    Measurable M ∧
      isSymmetricIntMeasure (P.map M) ∧
      isUnimodalIntMeasure (P.map M) ∧
      (0 : ℝ) < 1 ∧
      Integrable
        (fun ω ↦ Real.log (Real.besselI (M ω) 1 / Real.besselI (M ω - (-1 : ℤ)) 1)) P ∧
      ¬ (∫ ω, Real.log (Real.besselI (M ω) 1 / Real.besselI (M ω - (-1 : ℤ)) 1) ∂P ≤
          ((-1 : ℝ) + (-1 : ℝ) ^ 2) / (2 * 1)) := by
  dsimp only
  obtain ⟨hsym, huni⟩ := dirac_zero_sym_and_unimodal
  refine ⟨measurable_const, hsym, huni, zero_lt_one, integrable_dirac (by simp), ?_⟩
  rw [integral_dirac]; push_cast; rw [sub_neg_eq_add, zero_add]
  have h1_pos : 0 < Real.besselI (1 : ℝ) 1 := Real.besselI_pos (by norm_num) zero_lt_one
  have hlt : Real.besselI (1 : ℝ) 1 < Real.besselI (0 : ℝ) 1 := by
    simpa using besselI_succ_lt_self 0 zero_lt_one
  have hlog_pos : 0 < Real.log (Real.besselI (0 : ℝ) 1 / Real.besselI (1 : ℝ) 1) :=
    Real.log_pos ((one_lt_div h1_pos).mpr hlt)
  linarith [show ((-1 : ℝ) + (-1 : ℝ) ^ 2) / (2 * 1) = 0 by norm_num]

private def heavyUnimodalSeq (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2)

private lemma heavyUnimodalSeq_pos (n : ℕ) : 0 < heavyUnimodalSeq n := by
  dsimp [heavyUnimodalSeq]
  have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  positivity

private lemma heavyUnimodalSeq_anti {m n : ℕ} (hmn : m ≤ n) :
    heavyUnimodalSeq n ≤ heavyUnimodalSeq m := by
  dsimp [heavyUnimodalSeq]
  have hm2 : 0 < (m : ℝ) + 2 := by positivity
  have hmn_cast : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
  have hlog_m : 0 < Real.log ((m : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hmn_cast (pow_le_pow_left₀ hlog_m.le (Real.log_le_log hm2 hmn_cast) 2)
      (by positivity) (by positivity))

private lemma summable_heavyUnimodalSeq : Summable heavyUnimodalSeq := by
  rw [← summable_condensed_iff_of_nonneg (fun n ↦ (heavyUnimodalSeq_pos n).le)
    (fun m n _ hmn ↦ heavyUnimodalSeq_anti hmn)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp2 : Summable (fun k : ℕ ↦ (1 / (Real.log 2) ^ 2) * ((k : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  rw [← summable_nat_add_iff 1] at hp2 ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (heavyUnimodalSeq_pos _).le) (fun k ↦ ?_) hp2
  dsimp [heavyUnimodalSeq]
  have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpow_le : (2 : ℝ) ^ (k + 1) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) + 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; linarith
  have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)) hpow_le
    rwa [Real.log_pow] at h
  have hden : (2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (((2 ^ (k + 1) : ℕ) : ℝ) + 2) * (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ 2 :=
    mul_le_mul hpow_le (pow_le_pow_left₀ (by positivity) hlog_ge 2) (by positivity) (by positivity)
  calc (2 : ℝ) ^ (k + 1) *
        (1 / ((((2 ^ (k + 1) : ℕ) : ℝ) + 2) * (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ 2))
      ≤ (2 : ℝ) ^ (k + 1) *
          (1 / ((2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden) (by positivity)
    _ = (1 / (Real.log 2) ^ 2) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        field_simp [h2ne, hlog2.ne', hk1.ne']

private lemma not_summable_inv_nat_mul_log :
    ¬ Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))) := by
  let g : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
    dsimp [g]
    have hlog : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have hg_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → g n ≤ g m := fun m n _ hmn ↦ by
    dsimp [g]
    have hm2 : 0 < (m : ℝ) + 2 := by positivity
    have hmn_cast : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hlog_m : 0 < Real.log ((m : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hmn_cast (Real.log_le_log hm2 hmn_cast) hlog_m.le (by positivity))
  rw [← summable_condensed_iff_of_nonneg hg_nn hg_anti]
  intro hsum
  rw [← summable_nat_add_iff 1] at hsum
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hharm : Summable (fun k : ℕ ↦ (1 / (2 * Real.log 2)) * (((k + 2 : ℕ) : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
    dsimp [g]
    have hk2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ one_le_two (Nat.le_add_left 1 k)
    have hpow_ub : ((2 ^ (k + 1) : ℕ) : ℝ) + 2 ≤ 2 * (2 : ℝ) ^ (k + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; linarith
    have hpow_ub' : ((2 ^ (k + 1) : ℕ) : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 2) := by
      simpa [pow_succ'] using hpow_ub
    have hlog_pos_k : 0 < Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) :=
      Real.log_pos (by rw [Nat.cast_pow, Nat.cast_ofNat]; linarith)
    have hlog_ub : Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) ≤ ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_le_log (by positivity) hpow_ub'
      rwa [Real.log_pow] at h
    have hden : (((2 ^ (k + 1) : ℕ) : ℝ) + 2) * Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) ≤
        (2 * (2 : ℝ) ^ (k + 1)) * (((k + 2 : ℕ) : ℝ) * Real.log 2) :=
      mul_le_mul hpow_ub hlog_ub hlog_pos_k.le (by positivity)
    have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : (1 / (2 * Real.log 2)) * (((k + 2 : ℕ) : ℝ))⁻¹ =
        (2 : ℝ) ^ (k + 1) *
          (1 / ((2 * (2 : ℝ) ^ (k + 1)) * (((k + 2 : ℕ) : ℝ) * Real.log 2))) := by
      field_simp [h2ne, hk2_ne, hlog2.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (mul_pos (by positivity) hlog_pos_k) hden) (by positivity)
  have hharm' : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
    have h1 := hharm.mul_left (2 * Real.log 2)
    have h2 : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) :=
      h1.congr fun k ↦ by field_simp [hlog2.ne']
    exact (summable_nat_add_iff 2).mp h2
  exact Real.not_summable_natCast_inv hharm'

/-- Counterexample showing that there exists a symmetric unimodal probability measure `μ` on `ℤ`
such that at `t = 1 > 0` and `d = 1 ≥ 0`, the function `m ↦ log(I_m(1) / I_{m - 1}(1))` is not
`μ`-integrable. -/
theorem erratum_cor_bessel_exists_not_integrable :
    ∃ μ : Measure ℤ,
      IsProbabilityMeasure μ ∧
      isSymmetricIntMeasure μ ∧
      isUnimodalIntMeasure μ ∧
      ¬ Integrable (fun m : ℤ ↦ Real.log (Real.besselI m 1 / Real.besselI (m - 1) 1)) μ := by
  let w : ℤ → ℝ := fun m ↦ heavyUnimodalSeq m.natAbs
  have hw_pos (m : ℤ) : 0 < w m := heavyUnimodalSeq_pos m.natAbs
  have hw_sum : Summable w := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨summable_heavyUnimodalSeq.congr (fun n ↦ by simp [w]),
      summable_heavyUnimodalSeq.congr (fun n ↦ by simp [w])⟩
  let Z : ℝ := ∑' m : ℤ, w m
  have hZ_pos : 0 < Z := hw_sum.tsum_pos (fun m ↦ (hw_pos m).le) 0 (hw_pos 0)
  let μ : Measure ℤ := Measure.count.withDensity fun m ↦ ENNReal.ofReal (w m / Z)
  have hμ_sing (m : ℤ) : μ {m} = ENNReal.ofReal (w m / Z) := by
    dsimp [μ]
    rw [withDensity_apply _ (measurableSet_singleton m), lintegral_singleton,
      Measure.count_singleton, mul_one]
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    dsimp [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ div_nonneg (hw_pos m).le hZ_pos.le)
        (hw_sum.div_const Z), tsum_div_const, div_self hZ_pos.ne', ENNReal.ofReal_one]
  · rw [isSymmetricIntMeasure_iff]; intro m; simp [hμ_sing, w]
  · rw [isUnimodalIntMeasure_iff]
    intro m₁ m₂ hm
    rw [hμ_sing, hμ_sing]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (heavyUnimodalSeq_anti hm) hZ_pos.le)
  · intro hint
    dsimp [μ] at hint
    rw [integrable_withDensity_iff Measurable.of_discrete
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
    have hsum_count := integrable_count_iff.mp hint
    have hpull := (hsum_count.comp_injective
      (fun a b (hab : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) ↦ by omega)).mul_left Z
    have hdiv : Summable (fun n : ℕ ↦
        1 / ((((n + 1 : ℕ) : ℝ) + 2) * Real.log (((n + 1 : ℕ) : ℝ) + 2))) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by
        have hlog : 0 < Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
          Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
        positivity) (fun n ↦ ?_) hpull
      let k : ℕ := n + 1
      have hseg := Real.besselI_div_besselI_lt_div_add_sqrt (ν := (k : ℝ) + 1 / 2)
        (by positivity) zero_lt_one
      rw [show (k : ℝ) + 1 / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        show (k : ℝ) + 1 / 2 - 1 / 2 = (k : ℝ) by ring] at hseg
      have hk_pos : 0 < Real.besselI (k : ℝ) 1 :=
        Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one
      have hk1_pos : 0 < Real.besselI ((k + 1 : ℕ) : ℝ) 1 :=
        Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) zero_lt_one
      have hden_ge : (k : ℝ) + 2 ≤
          ((k : ℝ) + 1 / 2) + Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + 1 ^ 2) := by
        have hsq : (k : ℝ) + 1 / 2 ≤ Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + 1 ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ (k : ℝ) + 1 / 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        linarith
      have hrat_gt :
          (k : ℝ) + 2 < Real.besselI (k : ℝ) 1 / Real.besselI ((k + 1 : ℕ) : ℝ) 1 := by
        have h1 : Real.besselI ((k + 1 : ℕ) : ℝ) 1 / Real.besselI (k : ℝ) 1 < 1 / ((k : ℝ) + 2) :=
          hseg.trans_le (one_div_le_one_div_of_le (by positivity) hden_ge)
        have h2 := (div_lt_div_iff₀ hk_pos (by positivity : 0 < (k : ℝ) + 2)).mp h1
        rw [one_mul] at h2
        exact (lt_div_iff₀ hk1_pos).mpr (by linarith)
      have hlog_ge : Real.log ((k : ℝ) + 2) ≤
          Real.log (Real.besselI (-(k : ℝ)) 1 / Real.besselI (-(k : ℝ) - 1) 1) := by
        have hb1 : Real.besselI (-(k : ℝ)) 1 = Real.besselI (k : ℝ) 1 := by
          rw [show -(k : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
            besselI_intCast_eq_natAbs]
          simp
        have hb2 : Real.besselI (-(k : ℝ) - 1) 1 = Real.besselI ((k + 1 : ℕ) : ℝ) 1 := by
          rw [show -(k : ℝ) - 1 = -(((k + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring,
            Real.besselI_neg_int, Int.cast_natCast]
        rw [hb1, hb2]; exact Real.log_le_log (by positivity) hrat_gt.le
      have hlog_pos : 0 < Real.log ((k : ℝ) + 2) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hwn : w (-(k : ℤ)) = heavyUnimodalSeq k := by simp [w]
      dsimp only [Function.comp_apply]
      change 1 / (((k : ℝ) + 2) * Real.log ((k : ℝ) + 2)) ≤
        Z * ‖Real.log (Real.besselI ((-(k : ℤ) : ℤ) : ℝ) 1 /
            Real.besselI (((-(k : ℤ) : ℤ) : ℝ) - 1) 1) *
          (ENNReal.ofReal (w (-(k : ℤ)) / Z)).toReal‖
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        ENNReal.toReal_ofReal (div_nonneg (hw_pos _).le hZ_pos.le),
        abs_of_nonneg (div_nonneg (hw_pos _).le hZ_pos.le), hwn, Int.cast_neg, Int.cast_natCast]
      have habs_ge' := hlog_ge.trans (le_abs_self _)
      calc 1 / (((k : ℝ) + 2) * Real.log ((k : ℝ) + 2))
          = Z * (Real.log ((k : ℝ) + 2) * (heavyUnimodalSeq k / Z)) := by
              dsimp [heavyUnimodalSeq]; field_simp [hZ_pos.ne', hlog_pos.ne']
        _ ≤ Z * (|Real.log (Real.besselI (-(k : ℝ)) 1 / Real.besselI (-(k : ℝ) - 1) 1)| *
              (heavyUnimodalSeq k / Z)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right habs_ge'
                (div_nonneg (heavyUnimodalSeq_pos k).le hZ_pos.le))
              hZ_pos.le
    exact not_summable_inv_nat_mul_log ((summable_nat_add_iff 1).mp hdiv)

/-- Intended-domain joint non-vacuity witness: at `t = 1` and `d = 1`, `contSrw1DMeasure 1` is a
non-degenerate (non-Dirac), symmetric, unimodal probability measure on `ℤ` with integrable Bessel
log-ratio satisfying the expectation bound. -/
theorem nonvacuity_cor_bessel_contSrw1D :
    IsProbabilityMeasure (contSrw1DMeasure 1) ∧
      (∀ x : ℤ, contSrw1DMeasure 1 {x} < 1) ∧
      isSymmetricIntMeasure (contSrw1DMeasure 1) ∧
      isUnimodalIntMeasure (contSrw1DMeasure 1) ∧
      Integrable (fun m : ℤ ↦ Real.log (Real.besselI m 1 / Real.besselI (m - 1) 1))
        (contSrw1DMeasure 1) ∧
      ∫ m, Real.log (Real.besselI m 1 / Real.besselI (m - 1) 1) ∂(contSrw1DMeasure 1) ≤
        ((1 : ℝ) + (1 : ℝ) ^ 2) / (2 * 1) := by
  have hprob := isProbabilityMeasure_contSrw1DMeasure zero_le_one
  have hsym := isSymmetricIntMeasure_contSrw1DMeasure 1
  have huni := isUnimodalIntMeasure_contSrw1DMeasure zero_le_one
  have hint := integrable_log_besselI_div_of_integrable_intCast zero_lt_one (1 : ℤ)
    (integrable_intCast_contSrw1DMeasure zero_le_one)
  have hint' : Integrable (fun m : ℤ ↦ Real.log (Real.besselI m 1 / Real.besselI (m - 1) 1))
      (contSrw1DMeasure 1) := by simpa using hint
  refine ⟨hprob, ?_, hsym, huni, hint', ?_⟩
  · intro x
    have hdisj : Disjoint ({x} : Set ℤ) {x + 1} := Set.disjoint_singleton.mpr (by omega)
    have hsum_le : contSrw1DMeasure 1 {x} + contSrw1DMeasure 1 {x + 1} ≤ 1 := by
      rw [← measure_union hdisj (measurableSet_singleton _),
        ← measure_univ (μ := contSrw1DMeasure 1)]
      exact measure_mono (Set.subset_univ _)
    have hpos : 0 < contSrw1DMeasure 1 {x + 1} := by
      rw [contSrw1DMeasure_singleton, ENNReal.ofReal_pos]
      exact TauCeti.Probability.contSrw1D_pos zero_lt_one (x + 1)
    have hlt_top : contSrw1DMeasure 1 {x} < ⊤ := by
      rw [contSrw1DMeasure_singleton]; exact ENNReal.ofReal_lt_top
    exact lt_of_lt_of_le (ENNReal.lt_add_right hlt_top.ne hpos.ne') hsum_le
  · simpa using integral_log_besselI_div_le hsym huni zero_lt_one zero_le_one hint

end Papers.arxiv_2312_01368

end
