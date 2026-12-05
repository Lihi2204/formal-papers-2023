module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18161.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Convexity Inequalities and Brownian Gaussian Moments

Develops the measure-theoretic Jensen inequalities (with equality rigidity) for power,
exponential, and logarithmic utilities on `erealIntegral`, together with Gaussian moment
generating function and linear expectation identities for filtered Brownian motion.

## Main declarations

* `Papers.«arxiv-2303.18161».lintegral_rpow_le_one_of_integral_le_one`
* `Papers.«arxiv-2303.18161».lintegral_rpow_ge_one_of_gt_one`
* `Papers.«arxiv-2303.18161».lintegral_rpow_ge_one_of_neg`
* `Papers.«arxiv-2303.18161».lintegral_exp_ge_one_of_integral_eq_zero`
* `Papers.«arxiv-2303.18161».erealIntegral_le_zero_of_mul_eq_log`
* `Papers.«arxiv-2303.18161».erealIntegral_add_integrable_of_lintegral_pos_lt_top`
* `Papers.«arxiv-2303.18161».integrable_exp_linear_brownian`
* `Papers.«arxiv-2303.18161».integral_exp_linear_brownian`
* `Papers.«arxiv-2303.18161».integrable_linear_brownian`
* `Papers.«arxiv-2303.18161».integral_linear_brownian`

## Source correspondence

* Supporting infrastructure for `revision.tex`
  (`arXiv:2303.18161v2`), Sections 3–5 (`\label{lemma:loesung_hilfsproblem}`,
  `\label{prop:nonlinear_price_impact}`, `\label{thm:price impact power constant}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 1. Sharp Power, Exponential, and Extended-Integral Jensen Inequalities -/

section JensenTools

private lemma rpow_le_tangent_of_unit {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : 0 ≤ z) :
    z ^ q ≤ (1 - q) + q * z := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hsum : (1 - q) + q = 1 := by ring
  simpa only [Real.one_rpow, one_mul, mul_one] using
    Real.geom_mean_le_arith_mean2_weighted h1q hq0.le zero_le_one hz hsum

private lemma rpow_eq_tangent_iff_of_unit {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : 0 ≤ z) :
    z ^ q = (1 - q) + q * z ↔ z = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · rw [Real.zero_rpow hq0.ne', mul_zero, add_zero] at heq; linarith
  have hsum : (1 - q) + q = 1 := by ring
  have hiff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos
    (sub_pos.mpr hq1) hq0 zero_le_one hzpos.le hsum
  simp only [Real.one_rpow, one_mul, mul_one] at hiff
  exact (hiff.mp heq).symm

private lemma tangent_le_rpow_of_gt_one {q z : ℝ} (hq : 1 < q) (hz : 0 ≤ z) :
    (1 - q) + q * z ≤ z ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hw1 : 0 ≤ 1 - 1 / q := sub_nonneg.mpr (div_le_one_of_le₀ hq.le hq0.le)
  have hw2 : 0 ≤ 1 / q := div_nonneg zero_le_one hq0.le
  have hsum : (1 - 1 / q) + 1 / q = 1 := by ring
  have hineq := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 zero_le_one
    (Real.rpow_nonneg hz q) hsum
  rw [Real.one_rpow, one_mul, mul_one, ← Real.rpow_mul hz, mul_one_div_cancel hq0.ne',
    Real.rpow_one] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq hq0.le
  rw [mul_add, ← mul_assoc, mul_one_div_cancel hq0.ne', one_mul] at hmul
  have hcoeff : q * (1 - 1 / q) = q - 1 := by field_simp [hq0.ne']
  rw [hcoeff] at hmul
  linarith

private lemma tangent_eq_rpow_iff_of_gt_one {q z : ℝ} (hq : 1 < q) (hz : 0 ≤ z) :
    (1 - q) + q * z = z ^ q ↔ z = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · rw [Real.zero_rpow hq0.ne', mul_zero, add_zero] at heq; linarith
  have hw1 : 0 < 1 - 1 / q := sub_pos.mpr (div_lt_one hq0 |>.mpr hq)
  have hw2 : 0 < 1 / q := div_pos zero_lt_one hq0
  have hsum : (1 - 1 / q) + 1 / q = 1 := by ring
  have hiff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2 zero_le_one
    (Real.rpow_pos_of_pos hzpos q).le hsum
  rw [Real.one_rpow, one_mul, mul_one, ← Real.rpow_mul hzpos.le, mul_one_div_cancel hq0.ne',
    Real.rpow_one] at hiff
  have hmeq : z = (1 - 1 / q) + (1 / q) * z ^ q := by
    have hcoeff : q * ((1 - 1 / q) + (1 / q) * z ^ q) = (q - 1) + z ^ q := by
      field_simp [hq0.ne']
    nlinarith
  have hzq : 1 = z ^ q := hiff.mp hmeq
  have hinv := congrArg (fun x : ℝ ↦ x ^ (1 / q)) hzq.symm
  rwa [Real.one_rpow, ← Real.rpow_mul hzpos.le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hinv

private lemma tangent_le_rpow_of_neg {q z : ℝ} (hq : q < 0) (hz : 0 < z) :
    (1 - q) + q * z ≤ z ^ q := by
  have hden : 0 < 1 - q := by linarith
  have hw1 : 0 ≤ 1 / (1 - q) := div_nonneg zero_le_one hden.le
  have hw2 : 0 ≤ -q / (1 - q) := div_nonneg (neg_nonneg.mpr hq.le) hden.le
  have hsum : 1 / (1 - q) + -q / (1 - q) = 1 := by field_simp [hden.ne']; ring
  have hineq := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_pos_of_pos hz q).le hz.le hsum
  have hexp : (z ^ q) ^ (1 / (1 - q)) * z ^ (-q / (1 - q)) = 1 := by
    rw [← Real.rpow_mul hz.le, ← Real.rpow_add hz]
    have h0 : q * (1 / (1 - q)) + -q / (1 - q) = 0 := by field_simp [hden.ne']; ring
    rw [h0, Real.rpow_zero]
  rw [hexp] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq hden.le
  have hcoef : (1 - q) * (1 / (1 - q) * z ^ q + -q / (1 - q) * z) = z ^ q - q * z := by
    field_simp [hden.ne']; ring
  linarith

private lemma tangent_eq_rpow_iff_of_neg {q z : ℝ} (hq : q < 0) (hz : 0 < z) :
    (1 - q) + q * z = z ^ q ↔ z = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  have hden : 0 < 1 - q := by linarith
  have hw1 : 0 < 1 / (1 - q) := div_pos zero_lt_one hden
  have hw2 : 0 < -q / (1 - q) := div_pos (neg_pos.mpr hq) hden
  have hsum : 1 / (1 - q) + -q / (1 - q) = 1 := by field_simp [hden.ne']; ring
  have hiff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
    (Real.rpow_pos_of_pos hz q).le hz.le hsum
  have hexp : (z ^ q) ^ (1 / (1 - q)) * z ^ (-q / (1 - q)) = 1 := by
    rw [← Real.rpow_mul hz.le, ← Real.rpow_add hz]
    have h0 : q * (1 / (1 - q)) + -q / (1 - q) = 0 := by field_simp [hden.ne']; ring
    rw [h0, Real.rpow_zero]
  rw [hexp] at hiff
  have hmeq : 1 = 1 / (1 - q) * z ^ q + -q / (1 - q) * z := by
    apply mul_left_cancel₀ hden.ne'
    have hcoef : (1 - q) * (1 / (1 - q) * z ^ q + -q / (1 - q) * z) = z ^ q - q * z := by
      field_simp [hden.ne']; ring
    linarith
  have hzq : z ^ q = z := hiff.mp hmeq
  have h1 : z ^ (q - 1) = 1 := by
    rw [Real.rpow_sub hz, Real.rpow_one, hzq, div_self hz.ne']
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt1 : 1 < z ^ (q - 1) := by
      have : 1 < z⁻¹ ^ (1 - q) := Real.one_lt_rpow ((one_lt_inv₀ hz).mpr hlt) (by linarith)
      rwa [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, neg_sub] at this
    linarith
  · have hlt1 : z ^ (q - 1) < 1 := by
      have := Real.rpow_lt_one_of_one_lt_of_neg hgt (by linarith : q - 1 < 0)
      exact this
    linarith

/-- Sharp concave power inequality: for `0 < q < 1` and nonnegative `Z ∈ L¹(P)` with
`∫ Z ∂P ≤ 1`, `∫⁻ ofReal (Z ^ q) ∂P ≤ 1`, with equality forcing `Z =ᵐ[P] 1`. -/
theorem lintegral_rpow_le_one_of_integral_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Z : Ω → ℝ} (hZ_int : Integrable Z P) (hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (hZ_le : ∫ ω, Z ω ∂P ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂P ≤ 1) ∧
      (∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂P = 1 → Z =ᵐ[P] 1) := by
  have hZ_asm := hZ_int.aestronglyMeasurable
  have hrpow_asm : AEStronglyMeasurable (fun ω ↦ (Z ω) ^ q) P :=
    (Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable hZ_asm
  have hrpow_nn : ∀ᵐ ω ∂P, 0 ≤ (Z ω) ^ q :=
    hZ_nn.mono fun ω hω ↦ Real.rpow_nonneg hω q
  have hle_ae : ∀ᵐ ω ∂P, (Z ω) ^ q ≤ (1 - q) + q * Z ω :=
    hZ_nn.mono fun ω hω ↦ rpow_le_tangent_of_unit hq0 hq1 hω
  have hlin_int : Integrable (fun ω ↦ (1 - q) + q * Z ω) P :=
    (integrable_const (1 - q)).add (hZ_int.const_mul q)
  have hrpow_int : Integrable (fun ω ↦ (Z ω) ^ q) P := by
    refine hlin_int.mono' hrpow_asm ?_
    filter_upwards [hrpow_nn, hle_ae] with ω hnn hle
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hint_le : ∫ ω, (Z ω) ^ q ∂P ≤ 1 := by
    calc ∫ ω, (Z ω) ^ q ∂P ≤ ∫ ω, ((1 - q) + q * Z ω) ∂P :=
          integral_mono_ae hrpow_int hlin_int hle_ae
      _ = (1 - q) + q * ∫ ω, Z ω ∂P := by
        rw [integral_add (integrable_const _) (hZ_int.const_mul q), integral_const,
          integral_const_mul, smul_eq_mul, probReal_univ, one_mul]
      _ ≤ (1 - q) + q * 1 := by linarith [mul_le_mul_of_nonneg_left hZ_le hq0.le]
      _ = 1 := by ring
  have hof_eq : ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂P = ENNReal.ofReal (∫ ω, (Z ω) ^ q ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hrpow_int hrpow_nn).symm
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [hof_eq]; exact ENNReal.ofReal_le_one.mpr hint_le
  · have hint_eq : ∫ ω, (Z ω) ^ q ∂P = 1 := by
      have h1 : ENNReal.ofReal (∫ ω, (Z ω) ^ q ∂P) = ENNReal.ofReal 1 := by
        simpa [hof_eq] using heq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hrpow_nn) zero_le_one).mp h1
    have hdiff_int : Integrable (fun ω ↦ ((1 - q) + q * Z ω) - (Z ω) ^ q) P :=
      hlin_int.sub hrpow_int
    have hdiff_nn : ∀ᵐ ω ∂P, 0 ≤ ((1 - q) + q * Z ω) - (Z ω) ^ q :=
      hle_ae.mono fun ω hle ↦ sub_nonneg.mpr hle
    have hdiff_le : ∫ ω, (((1 - q) + q * Z ω) - (Z ω) ^ q) ∂P ≤ 0 := by
      rw [integral_sub hlin_int hrpow_int,
        integral_add (integrable_const _) (hZ_int.const_mul q), integral_const,
        integral_const_mul, smul_eq_mul, probReal_univ, one_mul, hint_eq]
      nlinarith
    have hdiff_zero : (fun ω ↦ ((1 - q) + q * Z ω) - (Z ω) ^ q) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp
        (le_antisymm hdiff_le (integral_nonneg_of_ae hdiff_nn))
    filter_upwards [hZ_nn, hdiff_zero] with ω hZ0 h0
    have heq' : (Z ω) ^ q = (1 - q) + q * Z ω := by
      have : (1 - q) + q * Z ω - (Z ω) ^ q = 0 := h0
      linarith
    exact (rpow_eq_tangent_iff_of_unit hq0 hq1 hZ0).mp heq'

private lemma lintegral_ofReal_ge_one_of_tangent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g L : Ω → ℝ}
    (hg_asm : AEStronglyMeasurable g P) (hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (hL_int : Integrable L P) (hle_ae : ∀ᵐ ω ∂P, L ω ≤ g ω) (hL_ge : 1 ≤ ∫ ω, L ω ∂P) :
    (1 ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ∧
      (∫⁻ ω, ENNReal.ofReal (g ω) ∂P = 1 → g =ᵐ[P] L) := by
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P = ⊤
  · rw [htop]; exact ⟨le_top, fun h ↦ absurd h ENNReal.top_ne_one⟩
  have hg_fin : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P < ⊤ := lt_top_iff_ne_top.mpr htop
  have hg_int : Integrable g P := ⟨hg_asm, hasFiniteIntegral_iff_eNorm.mpr <| by
    rwa [lintegral_congr_ae (hg_nn.mono fun ω hω ↦ Real.eNorm_eq_ofReal hω)]⟩
  have hint_ge : 1 ≤ ∫ ω, g ω ∂P := hL_ge.trans (integral_mono_ae hL_int hg_int hle_ae)
  have hof_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P = ENNReal.ofReal (∫ ω, g ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
  refine ⟨by rw [hof_eq]; exact ENNReal.one_le_ofReal.mpr hint_ge, fun heq ↦ ?_⟩
  have hint_eq : ∫ ω, g ω ∂P = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_nn) zero_le_one).mp
      (by simpa [hof_eq] using heq)
  have hdiff_zero : (fun ω ↦ g ω - L ω) =ᵐ[P] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (hle_ae.mono fun ω h ↦ sub_nonneg.mpr h)
      (hg_int.sub hL_int)).mp ?_
    exact le_antisymm
      (by rw [integral_sub hg_int hL_int, hint_eq]; linarith)
      (integral_nonneg_of_ae (hle_ae.mono fun ω h ↦ sub_nonneg.mpr h))
  exact hdiff_zero.mono fun ω h ↦ sub_eq_zero.mp h

/-- Sharp convex power inequality for `1 < q`: for nonnegative `Z ∈ L¹(P)` with `∫ Z ∂P = 1`,
`1 ≤ ∫⁻ ofReal (Z ^ q) ∂P`, with equality forcing `Z =ᵐ[P] 1`. -/
theorem lintegral_rpow_ge_one_of_gt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} (hq : 1 < q)
    {Z : Ω → ℝ} (hZ_int : Integrable Z P) (hZ_nn : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (hZ_eq : ∫ ω, Z ω ∂P = 1) :
    (1 ≤ ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂P) ∧
      (∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂P = 1 → Z =ᵐ[P] 1) := by
  have hlin_int : Integrable (fun ω ↦ (1 - q) + q * Z ω) P :=
    (integrable_const (1 - q)).add (hZ_int.const_mul q)
  have hL_ge : 1 ≤ ∫ ω, ((1 - q) + q * Z ω) ∂P := by
    rw [integral_add (integrable_const _) (hZ_int.const_mul q), integral_const,
      integral_const_mul, smul_eq_mul, probReal_univ, one_mul, hZ_eq]
    linarith
  obtain ⟨hle, heq⟩ := lintegral_ofReal_ge_one_of_tangent
    ((Real.continuous_rpow_const (zero_lt_one.trans hq).le).comp_aestronglyMeasurable
      hZ_int.aestronglyMeasurable)
    (hZ_nn.mono fun ω hω ↦ Real.rpow_nonneg hω q) hlin_int
    (hZ_nn.mono fun ω hω ↦ tangent_le_rpow_of_gt_one hq hω) hL_ge
  refine ⟨hle, fun h1 ↦ ?_⟩
  filter_upwards [hZ_nn, heq h1] with ω hZ0 hω
  exact (tangent_eq_rpow_iff_of_gt_one hq hZ0).mp hω.symm

/-- Sharp convex power inequality for `q < 0`: for strictly positive `Z ∈ L¹(P)` with
`∫ Z ∂P ≤ 1`, `1 ≤ ∫⁻ ofReal (Z ^ q) ∂P`, with equality forcing `Z =ᵐ[P] 1`. -/
theorem lintegral_rpow_ge_one_of_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} (hq : q < 0)
    {Z : Ω → ℝ} (hZ_int : Integrable Z P) (hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω)
    (hZ_le : ∫ ω, Z ω ∂P ≤ 1) :
    (1 ≤ ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂P) ∧
      (∫⁻ ω, ENNReal.ofReal ((Z ω) ^ q) ∂P = 1 → Z =ᵐ[P] 1) := by
  have hrpow_asm : AEStronglyMeasurable (fun ω ↦ (Z ω) ^ q) P :=
    ((Real.continuous_exp.measurable.comp (Real.measurable_log.mul_const q)).comp_aemeasurable
      hZ_int.aemeasurable).aestronglyMeasurable.congr
      (hZ_pos.mono fun ω hpos ↦ (Real.rpow_def_of_pos hpos q).symm)
  have hlin_int : Integrable (fun ω ↦ (1 - q) + q * Z ω) P :=
    (integrable_const (1 - q)).add (hZ_int.const_mul q)
  have hL_ge : 1 ≤ ∫ ω, ((1 - q) + q * Z ω) ∂P := by
    rw [integral_add (integrable_const _) (hZ_int.const_mul q), integral_const,
      integral_const_mul, smul_eq_mul, probReal_univ, one_mul]
    nlinarith
  obtain ⟨hle, heq⟩ := lintegral_ofReal_ge_one_of_tangent hrpow_asm
    (hZ_pos.mono fun ω hω ↦ (Real.rpow_pos_of_pos hω q).le) hlin_int
    (hZ_pos.mono fun ω hω ↦ tangent_le_rpow_of_neg hq hω) hL_ge
  refine ⟨hle, fun h1 ↦ ?_⟩
  filter_upwards [hZ_pos, heq h1] with ω hZ0 hω
  exact (tangent_eq_rpow_iff_of_neg hq hZ0).mp hω.symm

/-- Sharp exponential Jensen inequality: for `I ∈ L¹(P)` with `∫ I ∂P = 0`,
`1 ≤ ∫⁻ ofReal (exp I) ∂P`, with equality forcing `I =ᵐ[P] 0`. -/
theorem lintegral_exp_ge_one_of_integral_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Ω → ℝ}
    (hI_int : Integrable I P) (hI_zero : ∫ ω, I ω ∂P = 0) :
    (1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (I ω)) ∂P) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (I ω)) ∂P = 1 → I =ᵐ[P] 0) := by
  have hL_ge : 1 ≤ ∫ ω, (I ω + 1) ∂P := by
    rw [integral_add hI_int (integrable_const 1), hI_zero, integral_const, smul_eq_mul,
      probReal_univ, mul_one, zero_add]
  obtain ⟨hle, heq⟩ := lintegral_ofReal_ge_one_of_tangent
    (Real.continuous_exp.comp_aestronglyMeasurable hI_int.aestronglyMeasurable)
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (hI_int.add (integrable_const 1))
    (.of_forall fun ω ↦ Real.add_one_le_exp (I ω)) hL_ge
  refine ⟨hle, fun h1 ↦ ?_⟩
  filter_upwards [heq h1] with ω hω
  by_contra hne
  exact (Real.add_one_lt_exp hne).ne hω.symm

/-- Logarithmic Jensen inequality on `erealIntegral`: if `c * R =ᵐ[P] Real.log Z` with `c > 0`,
`Z > 0` a.e., and `∫ Z ∂P ≤ 1`, then `erealIntegral P R ≤ 0` and equality forces `Z =ᵐ[P] 1`. -/
theorem erealIntegral_le_zero_of_mul_eq_log {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {R Z : Ω → ℝ}
    (hZ_int : Integrable Z P) (hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω) (hZ_le : ∫ ω, Z ω ∂P ≤ 1)
    (hR_asm : AEStronglyMeasurable R P) (hrel : ∀ᵐ ω ∂P, c * R ω = Real.log (Z ω)) :
    (erealIntegral P R ≤ 0) ∧ (erealIntegral P R = 0 → Z =ᵐ[P] 1) := by
  have hpos_le : ∀ᵐ ω ∂P, ENNReal.ofReal (R ω) ≤ ENNReal.ofReal (c⁻¹ * max 0 (Z ω - 1)) := by
    filter_upwards [hZ_pos, hrel] with ω hpos heq
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hRle : R ω ≤ c⁻¹ * max 0 (Z ω - 1) := by
      calc R ω = c⁻¹ * Real.log (Z ω) := by rw [← heq, inv_mul_cancel_left₀ hc.ne']
        _ ≤ c⁻¹ * (Z ω - 1) := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hc).le
        _ ≤ c⁻¹ * max 0 (Z ω - 1) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_pos.mpr hc).le
    exact ENNReal.ofReal_le_ofReal hRle
  have hmax_int : Integrable (fun ω ↦ c⁻¹ * max 0 (Z ω - 1)) P := by
    have : Integrable (fun ω ↦ |Z ω| + 1) P := hZ_int.abs.add (integrable_const 1)
    refine (this.const_mul c⁻¹).mono' ?_ ?_
    · exact ((measurable_const.sup
          (continuous_id.sub continuous_const).measurable).comp_aemeasurable
        hZ_int.aemeasurable).aestronglyMeasurable.const_mul c⁻¹
    · refine .of_forall fun ω ↦ ?_
      have hm0 : 0 ≤ max 0 (Z ω - 1) := le_max_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_pos.mpr hc).le hm0)]
      exact mul_le_mul_of_nonneg_left (max_le (by positivity)
        (by linarith [le_abs_self (Z ω)])) (inv_pos.mpr hc).le
  have hRp_lt : ∫⁻ ω, ENNReal.ofReal (R ω) ∂P < ⊤ := by
    refine (lintegral_mono_ae hpos_le).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hmax_int
      (.of_forall fun _ ↦ mul_nonneg (inv_pos.mpr hc).le (le_max_left _ _))]
    exact ENNReal.ofReal_lt_top
  by_cases hRn_top : ∫⁻ ω, ENNReal.ofReal (-R ω) ∂P = ⊤
  · have hbot : erealIntegral P R = ⊥ := by
      rw [erealIntegral_def, hRn_top, EReal.coe_ennreal_top, EReal.sub_top]
    rw [hbot]
    exact ⟨bot_le, fun h ↦ absurd h (by simp)⟩
  have hRn_lt : ∫⁻ ω, ENNReal.ofReal (-R ω) ∂P < ⊤ := lt_top_iff_ne_top.mpr hRn_top
  have hR_int : Integrable R P := by
    refine ⟨hR_asm, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have hbound : ∀ ω, ‖R ω‖ₑ ≤ ENNReal.ofReal (R ω) + ENNReal.ofReal (-R ω) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      rcases le_total 0 (R ω) with h0 | h0
      · simp [abs_of_nonneg h0]
      · simp [abs_of_nonpos h0]
    have hsum_lt : ∫⁻ ω, (ENNReal.ofReal (R ω) + ENNReal.ofReal (-R ω)) ∂P < ⊤ :=
      (lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (R ω))
        (ENNReal.measurable_ofReal.comp_aemeasurable hR_asm.aemeasurable) _).symm ▸
        ENNReal.add_lt_top.mpr ⟨hRp_lt, hRn_lt⟩
    exact (lintegral_mono hbound).trans_lt hsum_lt
  have hRle_ae : ∀ᵐ ω ∂P, R ω ≤ c⁻¹ * (Z ω - 1) := by
    filter_upwards [hZ_pos, hrel] with ω hpos heq
    calc R ω = c⁻¹ * Real.log (Z ω) := by rw [← heq, inv_mul_cancel_left₀ hc.ne']
      _ ≤ c⁻¹ * (Z ω - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos)
        (inv_pos.mpr hc).le
  have hrhs_int : Integrable (fun ω ↦ c⁻¹ * (Z ω - 1)) P :=
    (hZ_int.sub (integrable_const 1)).const_mul c⁻¹
  have hRint_le : ∫ ω, R ω ∂P ≤ 0 := by
    calc ∫ ω, R ω ∂P ≤ ∫ ω, c⁻¹ * (Z ω - 1) ∂P := integral_mono_ae hR_int hrhs_int hRle_ae
      _ = c⁻¹ * ((∫ ω, Z ω ∂P) - 1) := by
        rw [integral_const_mul, integral_sub hZ_int (integrable_const 1), integral_const,
          smul_eq_mul, probReal_univ, mul_one]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc).le (sub_nonpos.mpr hZ_le)
  rw [erealIntegral_eq_integral hR_int]
  refine ⟨EReal.coe_le_coe_iff.mpr hRint_le, fun heq ↦ ?_⟩
  have hRint_eq : ∫ ω, R ω ∂P = 0 := EReal.coe_eq_coe_iff.mp (by simpa using heq)
  have hdiff_int : Integrable (fun ω ↦ c⁻¹ * (Z ω - 1) - R ω) P := hrhs_int.sub hR_int
  have hdiff_nn : ∀ᵐ ω ∂P, 0 ≤ c⁻¹ * (Z ω - 1) - R ω := hRle_ae.mono fun ω h ↦ sub_nonneg.mpr h
  have hdiff_le : ∫ ω, (c⁻¹ * (Z ω - 1) - R ω) ∂P ≤ 0 := by
    rw [integral_sub hrhs_int hR_int, integral_const_mul, integral_sub hZ_int (integrable_const 1),
      integral_const, smul_eq_mul, probReal_univ, mul_one, hRint_eq, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc).le (sub_nonpos.mpr hZ_le)
  have hdiff_zero : (fun ω ↦ c⁻¹ * (Z ω - 1) - R ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp
      (le_antisymm hdiff_le (integral_nonneg_of_ae hdiff_nn))
  filter_upwards [hZ_pos, hrel, hdiff_zero] with ω hpos hcr h0
  have heqR : R ω = c⁻¹ * (Z ω - 1) := by
    have : c⁻¹ * (Z ω - 1) - R ω = 0 := h0
    linarith
  have hlogeq : Real.log (Z ω) = Z ω - 1 := by
    rw [← hcr, heqR, mul_inv_cancel_left₀ hc.ne']
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos hpos hne]

/-- Compatibility of `erealIntegral` with addition of a Bochner-integrable term `g` when the
positive part of `f` has finite `lintegral`. -/
theorem erealIntegral_add_integrable_of_lintegral_pos_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf_asm : AEStronglyMeasurable f P)
    (hf_pos : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P < ⊤) (hg : Integrable g P) :
    erealIntegral P (f + g) = erealIntegral P f + ((∫ ω, g ω ∂P : ℝ) : EReal) := by
  have hg_pos : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P < ⊤ := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self (g ω)).trans_eq (Real.norm_eq_abs _).symm)).trans_lt ?_
    simpa only [← Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm g).mp hg.hasFiniteIntegral
  have hg_neg : ∫⁻ ω, ENNReal.ofReal (-g ω) ∂P < ⊤ := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      ((neg_le_abs (g ω)).trans_eq (Real.norm_eq_abs _).symm)).trans_lt ?_
    simpa only [← Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm g).mp hg.hasFiniteIntegral
  have hfg_pos : ∫⁻ ω, ENNReal.ofReal ((f + g) ω) ∂P < ⊤ := by
    have hle (ω : Ω) :
        ENNReal.ofReal ((f + g) ω) ≤ ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω) := by
      rw [Pi.add_apply]
      exact (ENNReal.ofReal_add_le).trans (add_le_add le_rfl le_rfl)
    refine (lintegral_mono hle).trans_lt ?_
    have hsum_lt : ∫⁻ ω, (ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) ∂P < ⊤ :=
      (lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (f ω))
        (ENNReal.measurable_ofReal.comp_aemeasurable hf_asm.aemeasurable) _).symm ▸
        ENNReal.add_lt_top.mpr ⟨hf_pos, hg_pos⟩
    exact hsum_lt
  by_cases hfn : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P = ⊤
  · have hbot_f : erealIntegral P f = ⊥ := by
      rw [erealIntegral_def, hfn, EReal.coe_ennreal_top, EReal.sub_top]
    have hfgn : ∫⁻ ω, ENNReal.ofReal (-(f + g) ω) ∂P = ⊤ := by
      by_contra hfin
      have hfin' : ∫⁻ ω, ENNReal.ofReal (-(f + g) ω) ∂P < ⊤ := lt_top_iff_ne_top.mpr hfin
      have hle (ω : Ω) :
          ENNReal.ofReal (-f ω) ≤ ENNReal.ofReal (-(f + g) ω) + ENNReal.ofReal (g ω) := by
        have hsum : -f ω = -(f + g) ω + g ω := by simp [Pi.add_apply]
        rw [hsum]
        exact ENNReal.ofReal_add_le
      have hneg_lt : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P < ⊤ := by
        refine (lintegral_mono hle).trans_lt ?_
        have hsum_lt : ∫⁻ ω, (ENNReal.ofReal (-(f + g) ω) + ENNReal.ofReal (g ω)) ∂P < ⊤ :=
          (lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (-(f + g) ω))
            (ENNReal.measurable_ofReal.comp_aemeasurable
              (hf_asm.add hg.aestronglyMeasurable).neg.aemeasurable) _).symm ▸
            ENNReal.add_lt_top.mpr ⟨hfin', hg_pos⟩
        exact hsum_lt
      exact hneg_lt.ne hfn
    have hbot_fg : erealIntegral P (f + g) = ⊥ := by
      rw [erealIntegral_def, hfgn, EReal.coe_ennreal_top, EReal.sub_top]
    rw [hbot_fg, hbot_f, EReal.bot_add]
  · have hf_neg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P < ⊤ := lt_top_iff_ne_top.mpr hfn
    have hf_int : Integrable f P := by
      refine ⟨hf_asm, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      have hle (ω : Ω) : ‖f ω‖ₑ ≤ ENNReal.ofReal (f ω) + ENNReal.ofReal (-f ω) := by
        rw [Real.eNorm_eq_ofReal_abs]
        rcases le_total 0 (f ω) with h0 | h0
        · simp [abs_of_nonneg h0]
        · simp [abs_of_nonpos h0]
      exact (lintegral_mono hle).trans_lt
        ((lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (f ω))
          (ENNReal.measurable_ofReal.comp_aemeasurable hf_asm.aemeasurable) _).symm ▸
          ENNReal.add_lt_top.mpr ⟨hf_pos, hf_neg⟩)
    rw [erealIntegral_eq_integral (hf_int.add hg), erealIntegral_eq_integral hf_int]
    simp only [Pi.add_apply]
    rw [integral_add hf_int hg, EReal.coe_add]

end JensenTools

/-! ### 2. Gaussian Moments and Filtered Brownian Expectations -/

section BrownianGaussianTools

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Exponential of any affine function of `W T` is `P`-integrable. -/
theorem integrable_exp_linear_brownian (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (a b : ℝ) : Integrable (fun ω ↦ Real.exp (a + b * W T ω)) P := by
  have hlaw := hW.hasLaw_eval T
  have hint : Integrable (fun x : ℝ ↦ Real.exp (b * x)) (gaussianReal 0 T) :=
    integrable_exp_mul_gaussianReal b
  have hcomp : Integrable (fun ω ↦ Real.exp (b * W T ω)) P :=
    hlaw.integrable_comp hint
  simpa only [Real.exp_add] using hcomp.const_mul (Real.exp a)

/-- Explicit Gaussian exponential moment:
`∫ ω, Real.exp (a + b * W T ω) ∂P = Real.exp (a + b ^ 2 * (T : ℝ) / 2)`. -/
theorem integral_exp_linear_brownian (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (a b : ℝ) :
    ∫ ω, Real.exp (a + b * W T ω) ∂P = Real.exp (a + b ^ 2 * (T : ℝ) / 2) := by
  have hlaw := hW.hasLaw_eval T
  have hf_aem : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (b * x)) (gaussianReal 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  simp_rw [Real.exp_add]
  rw [integral_const_mul, show (fun ω ↦ Real.exp (b * W T ω)) =
    (fun x : ℝ ↦ Real.exp (b * x)) ∘ W T from rfl, hlaw.integral_comp hf_aem]
  have hmgf : ∫ x : ℝ, Real.exp (b * x) ∂gaussianReal 0 T = Real.exp (b ^ 2 * (T : ℝ) / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := T)) b
    change (∫ x : ℝ, Real.exp (b * x) ∂gaussianReal 0 T) =
      Real.exp (0 * b + (T : ℝ) * b ^ 2 / 2) at h
    rw [h]
    congr 1
    ring
  rw [hmgf, ← Real.exp_add]

/-- Any affine function of `W T` is `P`-integrable. -/
theorem integrable_linear_brownian (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (a b : ℝ) :
    Integrable (fun ω ↦ a + b * W T ω) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWint : Integrable (W T) P :=
    (hW.hasLaw_eval T).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  exact (integrable_const a).add (hWint.const_mul b)

/-- Explicit expectation `∫ ω, (a + b * W T ω) ∂P = a` under `IsFilteredPreBrownianReal`. -/
theorem integral_linear_brownian (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (a b : ℝ) :
    ∫ ω, (a + b * W T ω) ∂P = a := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hlaw := hW.hasLaw_eval T
  have hWint : Integrable (W T) P :=
    hlaw.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hWmean : ∫ ω, W T ω ∂P = 0 := by
    rw [hlaw.integral_eq, integral_id_gaussianReal]
  rw [integral_add (integrable_const a) (hWint.const_mul b), integral_const,
    integral_const_mul, hWmean, mul_zero, add_zero, smul_eq_mul, probReal_univ, one_mul]

end BrownianGaussianTools

end Papers.arxiv_2303_18161

end
