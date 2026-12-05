/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar F. Bandtlow, Wolfram Just, Julia
   Slipantschuk, "EDMD for expanding circle maps and their complex perturbations",
   arXiv:2308.01467, https://arxiv.org/abs/2308.01467, DOI:
   https://doi.org/10.1016/j.acha.2024.101690. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Papers.arxiv_2308_01467.ExpansiveMaps

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Blaschke Product Perturbation Family

This module formalizes Section 3 of Bandtlow--Just--Slipantschuk (*EDMD for expanding circle maps
and their complex perturbations*, `arXiv:2308.01467`,
`mistwon_final.tex`), treating the two-parameter Blaschke product
perturbation family
$$\tau(z) = b_a(z) b_b(z) + c, \qquad b_\mu(z) = \frac{z - \mu}{1 - \overline{\mu} z}.$$

## Main declarations

* `blaschkePerturbMap`, `blaschkePerturbMap_def`, `blaschkePerturbMap_apply`,
  `blaschkePerturbMap_eq_blaschkeProduct_add`, `blaschkePerturbMap_zero_zero`: definition,
  identification with `Complex.blaschkeProduct 1 {a, b} + c`, and quadratic specialization.
* `analyticOnNhd_blaschkePerturbMap`, `analyticOnNhd_blaschkePerturbMap_openAnnulus`,
  `analyticOnNhd_blaschkePerturbMap_closedAnnulus`: holomorphy away from poles and on symmetric
  open/closed annuli containing the parameters inside the inner radius.
* `hasDerivAt_blaschkeFactor`, `deriv_blaschkeFactor`,
  `circleAngularDeriv_blaschkePerturbMap_zero`, `norm_deriv_blaschkePerturbMap_zero`,
  `isExpandingCircleMap_blaschkePerturbMap_zero`,
  `circleDerivModMin_blaschkePerturbMap_zero_diag`,
  `circleDerivModMax_blaschkePerturbMap_zero_diag`, `surjOn_sphere_blaschkePerturbMap_zero`,
  `not_mapsTo_sphere_blaschkePerturbMap_of_ne_zero`: exact angular derivative, sharp extremal
  derivative modulus formulas, surjectivity on $S^1$ for $c = 0$, and breakdown of circle
  invariance for $c \ne 0$.
* `witness_section31_circle`: verification that the Section 3.1 parameters
  $a = b = 0.33 \exp(i \pi / 25)$, $c = 0$ satisfy `IsExpandingCircleMap` and
  `IsOrientationPreservingCircleMap` with `circleDerivModMin = 134 / 133`,
  `circleDerivModMax = 266 / 67`, and `circleDerivModMin + circleDerivModMax < 5`.
* `norm_blaschkeFactor_le_of_norm_eq`, `le_norm_blaschkeFactor_of_norm_eq`,
  `le_norm_blaschkeFactor_of_one_le_norm`, `norm_blaschkeFactor_le_of_one_le_norm`,
  `le_norm_blaschkeFactor_of_mem_closedAnnulus`: sharp radial bounds for single Blaschke factors.
* `isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap_of_bounds`,
  `exists_isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap`,
  `exists_isNonvanishingHolomorphicallyExpansive_quadratic_half`,
  `exists_sq_sub_one_norm_lt_one_of_norm_lt_quarter`: general
  `IsNonvanishingHolomorphicallyExpansive` criteria for the non-circle-preserving regime
  $c \ne 0$ and the quadratic cardioid family.
* `witness_quadratic_eighth`, `witness_blaschke_nonzero_perturb`,
  `witness_section32_quasicircle`: concrete non-degenerate $c \ne 0$ non-circle-preserving
  witnesses, including the exact Section 3.2 parameters $a = 0.11 + 0.25 i$, $b = 0.078$,
  $c = 0.164$ on $A_{0.554}$.

## Source correspondence

In `mistwon_final.tex`:
* `\eqref{eq:mab_abc}` (lines 970--975): `blaschkePerturbMap`.
* Section 3.1 (lines 977--1035): `circleAngularDeriv_blaschkePerturbMap_zero`,
  `isExpandingCircleMap_blaschkePerturbMap_zero`, `witness_section31_circle`.
* Section 3.2 and Footnote 2 (lines 1037--1066):
  `not_mapsTo_sphere_blaschkePerturbMap_of_ne_zero`,
  `exists_isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap`,
  `exists_isNonvanishingHolomorphicallyExpansive_quadratic_half`, `witness_quadratic_eighth`,
  `witness_blaschke_nonzero_perturb`, `witness_section32_quasicircle`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2308_01467

/-! ### 1. Definition, Blaschke Product Representation, and Annular Analyticity -/

section DefinitionAndAnalyticity

/-- Two-factor Blaschke product perturbation family
$\tau(z) = b_a(z) b_b(z) + c$, where $b_\mu(z) = (z - \mu) / (1 - \overline{\mu} z)$ is
`Complex.blaschkeFactor`. -/
def blaschkePerturbMap (a b c z : ℂ) : ℂ :=
  Complex.blaschkeFactor a z * Complex.blaschkeFactor b z + c

/-- Definitional formula for `blaschkePerturbMap`. -/
theorem blaschkePerturbMap_def (a b c : ℂ) :
    blaschkePerturbMap a b c = fun z ↦
      Complex.blaschkeFactor a z * Complex.blaschkeFactor b z + c := by rfl

/-- Pointwise evaluation formula for `blaschkePerturbMap`. -/
@[simp]
theorem blaschkePerturbMap_apply (a b c z : ℂ) :
    blaschkePerturbMap a b c z =
      Complex.blaschkeFactor a z * Complex.blaschkeFactor b z + c := by rfl

/-- Identification of `blaschkePerturbMap a b c` with the degree-$2$ Blaschke product
`Complex.blaschkeProduct 1 {a, b}` shifted by `c`. -/
theorem blaschkePerturbMap_eq_blaschkeProduct_add (a b c z : ℂ) :
    blaschkePerturbMap a b c z = Complex.blaschkeProduct 1 ({a, b} : Multiset ℂ) z + c := by
  simp [blaschkePerturbMap_apply, Complex.blaschkeProduct_cons, Complex.blaschkeProduct_singleton]

/-- Specialization of `blaschkePerturbMap` at $a = b = 0$ to the quadratic family
$z \mapsto z^2 + c$. -/
theorem blaschkePerturbMap_zero_zero (c z : ℂ) :
    blaschkePerturbMap 0 0 c z = z ^ 2 + c := by
  simp [blaschkePerturbMap_apply, sq]

/-- Nonvanishing of `1 - starRingEnd ℂ a * z` whenever `‖a‖ < r` and `‖z‖ < r⁻¹` (`0 < r`). -/
theorem one_sub_conj_mul_ne_zero_of_norm_lt_inv {a z : ℂ} {r : ℝ}
    (hr0 : 0 < r) (ha : ‖a‖ < r) (hz : ‖z‖ < r⁻¹) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  have hnorm : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖a‖ * ‖z‖
        ≤ r * ‖z‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg z)
      _ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hr0
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  intro hzero
  rw [sub_eq_zero] at hzero
  rw [← hzero, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Nonvanishing of `1 - starRingEnd ℂ a * z` on `Complex.closedAnnulus r₁ r₁⁻¹` whenever
`‖a‖ < r₁` (`0 < r₁`). -/
theorem one_sub_conj_mul_ne_zero_of_mem_closedAnnulus {a z : ℂ} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (ha : ‖a‖ < r₁) (hz : z ∈ Complex.closedAnnulus r₁ r₁⁻¹) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  rw [Complex.mem_closedAnnulus] at hz
  have hnorm : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖a‖ * ‖z‖
        ≤ ‖a‖ * r₁⁻¹ := mul_le_mul_of_nonneg_left hz.2 (norm_nonneg a)
      _ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_right ha (inv_pos.mpr hr₁)
      _ = 1 := mul_inv_cancel₀ hr₁.ne'
  intro hzero
  rw [sub_eq_zero] at hzero
  rw [← hzero, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- `blaschkePerturbMap a b c` is analytic on neighborhoods of every point away from the poles
of $b_a$ and $b_b$. -/
theorem analyticOnNhd_blaschkePerturbMap (a b c : ℂ) :
    AnalyticOnNhd ℂ (blaschkePerturbMap a b c)
      {z : ℂ | starRingEnd ℂ a * z ≠ 1 ∧ starRingEnd ℂ b * z ≠ 1} := by
  intro z hz
  have ha : AnalyticAt ℂ (Complex.blaschkeFactor a) z :=
    Complex.analyticOnNhd_blaschkeFactor a z hz.1
  have hb : AnalyticAt ℂ (Complex.blaschkeFactor b) z :=
    Complex.analyticOnNhd_blaschkeFactor b z hz.2
  have heq : blaschkePerturbMap a b c =
      fun w ↦ Complex.blaschkeFactor a w * Complex.blaschkeFactor b w + c :=
    blaschkePerturbMap_def a b c
  rw [heq]
  exact (ha.mul hb).add analyticAt_const

/-- `blaschkePerturbMap a b c` is analytic on `Complex.openAnnulus r r⁻¹` whenever `0 < r`,
`‖a‖ < r`, and `‖b‖ < r`. -/
theorem analyticOnNhd_blaschkePerturbMap_openAnnulus {a b : ℂ} (c : ℂ) {r : ℝ}
    (hr0 : 0 < r) (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    AnalyticOnNhd ℂ (blaschkePerturbMap a b c) (Complex.openAnnulus r r⁻¹) := by
  refine (analyticOnNhd_blaschkePerturbMap a b c).mono fun z hz ↦ ?_
  rw [Complex.mem_openAnnulus] at hz
  exact ⟨fun h ↦ one_sub_conj_mul_ne_zero_of_norm_lt_inv hr0 ha hz.2 (by rw [h, sub_self]),
    fun h ↦ one_sub_conj_mul_ne_zero_of_norm_lt_inv hr0 hb hz.2 (by rw [h, sub_self])⟩

/-- `blaschkePerturbMap a b c` is analytic on `Complex.closedAnnulus r₁ r₁⁻¹` whenever `0 < r₁`,
`‖a‖ < r₁`, and `‖b‖ < r₁`. -/
theorem analyticOnNhd_blaschkePerturbMap_closedAnnulus {a b : ℂ} (c : ℂ) {r₁ : ℝ}
    (hr₁ : 0 < r₁) (ha : ‖a‖ < r₁) (hb : ‖b‖ < r₁) :
    AnalyticOnNhd ℂ (blaschkePerturbMap a b c) (Complex.closedAnnulus r₁ r₁⁻¹) := by
  refine (analyticOnNhd_blaschkePerturbMap a b c).mono fun z hz ↦ ?_
  exact ⟨fun h ↦ one_sub_conj_mul_ne_zero_of_mem_closedAnnulus hr₁ ha hz (by rw [h, sub_self]),
    fun h ↦ one_sub_conj_mul_ne_zero_of_mem_closedAnnulus hr₁ hb hz (by rw [h, sub_self])⟩

end DefinitionAndAnalyticity

/-! ### 2. Circle-Preserving Regime (`c = 0`, Section 3.1) and Circle Breakdown (`c ≠ 0`) -/

section CirclePreservingRegime

/-- When `c = 0` and `‖a‖ < 1`, `‖b‖ < 1`, `blaschkePerturbMap a b 0` maps the unit circle
`Metric.sphere 0 1` into itself. -/
theorem mapsTo_sphere_blaschkePerturbMap_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Set.MapsTo (blaschkePerturbMap a b 0) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
  intro z hz
  rw [mem_sphere_zero_iff_norm, blaschkePerturbMap_apply, add_zero, norm_mul,
    Complex.norm_blaschkeFactor_eq_one ha hz, Complex.norm_blaschkeFactor_eq_one hb hz, mul_one]

/-- Surjectivity of `blaschkePerturbMap a b 0` on `Metric.sphere 0 1` whenever `‖a‖ < 1` and
`‖b‖ < 1`. -/
theorem surjOn_sphere_blaschkePerturbMap_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Set.SurjOn (blaschkePerturbMap a b 0) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
  intro ζ hζ
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let A : ℂ := 1 - ζ * starRingEnd ℂ a * starRingEnd ℂ b
  let B : ℂ := -(a + b) + ζ * (starRingEnd ℂ a + starRingEnd ℂ b)
  let C : ℂ := a * b - ζ
  have hA_ne : A ≠ 0 := by
    have hnorm : ‖ζ * starRingEnd ℂ a * starRingEnd ℂ b‖ < 1 := by
      rw [norm_mul, norm_mul, hζ1, one_mul, Complex.norm_conj, Complex.norm_conj]
      calc ‖a‖ * ‖b‖
          ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg b)
        _ < 1 * 1 := by linarith
        _ = 1 := one_mul 1
    intro h0
    have h1 : ζ * starRingEnd ℂ a * starRingEnd ℂ b = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  obtain ⟨δ, hδ⟩ := Complex.isSquare (B ^ 2 - 4 * A * C)
  let z : ℂ := (-B + δ) / (2 * A)
  have hquad : A * z ^ 2 + B * z + C = 0 := by
    have h2A : (2 : ℂ) * A ≠ 0 := mul_ne_zero two_ne_zero hA_ne
    have hsq : δ ^ 2 = B ^ 2 - 4 * A * C := by rw [sq, ← hδ]
    calc A * z ^ 2 + B * z + C
        = (4 * A * C - B ^ 2 + δ ^ 2) / (4 * A) := by
            dsimp only [z]
            field_simp [hA_ne, h2A]
            ring
      _ = 0 := by rw [hsq]; ring
  have hprod_eq :
      (z - a) * (z - b) = ζ * ((1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ b * z)) := by
    have hdiff :
        (z - a) * (z - b) - ζ * ((1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ b * z)) =
          A * z ^ 2 + B * z + C := by
      dsimp only [A, B, C]
      ring
    rw [hquad] at hdiff
    exact sub_eq_zero.mp hdiff
  have hdena : 1 - starRingEnd ℂ a * z ≠ 0 := by
    intro h0
    have haz : starRingEnd ℂ a * z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖a‖ * ‖z‖ = 1 := by
      simpa only [norm_mul, Complex.norm_conj, norm_one] using congrArg norm haz
    have hz_gt : 1 < ‖z‖ := by nlinarith [norm_nonneg a, norm_nonneg z]
    have hmul0 : (z - a) * (z - b) = 0 := by rw [hprod_eq, h0, zero_mul, mul_zero]
    rcases mul_eq_zero.mp hmul0 with hza | hzb
    · rw [sub_eq_zero.mp hza] at hz_gt; exact lt_asymm ha hz_gt
    · rw [sub_eq_zero.mp hzb] at hz_gt; exact lt_asymm hb hz_gt
  have hdenb : 1 - starRingEnd ℂ b * z ≠ 0 := by
    intro h0
    have hbz : starRingEnd ℂ b * z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖b‖ * ‖z‖ = 1 := by
      simpa only [norm_mul, Complex.norm_conj, norm_one] using congrArg norm hbz
    have hz_gt : 1 < ‖z‖ := by nlinarith [norm_nonneg b, norm_nonneg z]
    have hmul0 : (z - a) * (z - b) = 0 := by rw [hprod_eq, h0, mul_zero, mul_zero]
    rcases mul_eq_zero.mp hmul0 with hza | hzb
    · rw [sub_eq_zero.mp hza] at hz_gt; exact lt_asymm ha hz_gt
    · rw [sub_eq_zero.mp hzb] at hz_gt; exact lt_asymm hb hz_gt
  have hval : blaschkePerturbMap a b 0 z = ζ := by
    rw [blaschkePerturbMap_apply, add_zero, Complex.blaschkeFactor_def,
      Complex.blaschkeFactor_def, div_mul_div_comm, div_eq_iff (mul_ne_zero hdena hdenb)]
    exact hprod_eq
  have hz1 : ‖z‖ = 1 := by
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · have hnorm_lt : ‖blaschkePerturbMap a b 0 z‖ < 1 := by
        rw [blaschkePerturbMap_apply, add_zero, norm_mul]
        have hba := Complex.norm_blaschkeFactor_lt_one ha (mem_ball_zero_iff.mpr hlt)
        have hbb := Complex.norm_blaschkeFactor_lt_one hb (mem_ball_zero_iff.mpr hlt)
        exact (mul_le_mul_of_nonneg_left hbb.le (norm_nonneg _)).trans_lt (by simpa using hba)
      rw [hval, hζ1] at hnorm_lt
      exact False.elim (lt_irrefl 1 hnorm_lt)
    · exact heq
    · have hdena' : starRingEnd ℂ a * z ≠ 1 := fun h ↦ hdena (by rw [h, sub_self])
      have hdenb' : starRingEnd ℂ b * z ≠ 1 := fun h ↦ hdenb (by rw [h, sub_self])
      have hba := Complex.one_lt_norm_blaschkeFactor ha hgt hdena'
      have hbb := Complex.one_lt_norm_blaschkeFactor hb hgt hdenb'
      have hnorm_gt : 1 < ‖blaschkePerturbMap a b 0 z‖ := by
        rw [blaschkePerturbMap_apply, add_zero, norm_mul]
        exact one_lt_mul_of_lt_of_le hba hbb.le
      rw [hval, hζ1] at hnorm_gt
      exact False.elim (lt_irrefl 1 hnorm_gt)
  exact ⟨z, mem_sphere_zero_iff_norm.mpr hz1, hval⟩

/-- Whenever `‖a‖ < 1`, `‖b‖ < 1`, and `c ≠ 0`, the perturbed map `blaschkePerturbMap a b c`
does not preserve the unit circle `Metric.sphere 0 1`. -/
theorem not_mapsTo_sphere_blaschkePerturbMap_of_ne_zero {a b c : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : c ≠ 0) :
    ¬ Set.MapsTo (blaschkePerturbMap a b c)
        (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
  intro hmaps
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let ζ : ℂ := ((‖c‖ : ℂ)⁻¹) * c
  have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
    simp only [ζ, mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
    exact inv_mul_cancel₀ hc_pos.ne'
  obtain ⟨z, hz_sph, hz_val⟩ := surjOn_sphere_blaschkePerturbMap_zero ha hb hζ_sph
  have hτ_val : blaschkePerturbMap a b c z = (((‖c‖⁻¹ + 1 : ℝ) : ℂ) * c) := by
    have h0 : Complex.blaschkeFactor a z * Complex.blaschkeFactor b z = ζ := by
      simpa [blaschkePerturbMap_apply] using hz_val
    rw [blaschkePerturbMap_apply, h0]
    simp only [ζ, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_one]
    ring
  have hnorm : ‖blaschkePerturbMap a b c z‖ = 1 + ‖c‖ := by
    rw [hτ_val, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      add_mul, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have h1 : ‖blaschkePerturbMap a b c z‖ = 1 := mem_sphere_zero_iff_norm.mp (hmaps hz_sph)
  linarith

/-- Derivative of a single Blaschke factor `Complex.blaschkeFactor a` away from its pole. -/
theorem hasDerivAt_blaschkeFactor (a z : ℂ) (hz : 1 - starRingEnd ℂ a * z ≠ 0) :
    HasDerivAt (Complex.blaschkeFactor a)
      ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have heq : Complex.blaschkeFactor a = fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w) :=
    funext (Complex.blaschkeFactor_def a)
  have hcon : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  simpa only [heq, hcon] using TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hz

/-- Formula for `deriv (Complex.blaschkeFactor a) z` away from the pole. -/
theorem deriv_blaschkeFactor (a z : ℂ) (hz : 1 - starRingEnd ℂ a * z ≠ 0) :
    deriv (Complex.blaschkeFactor a) z =
      (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2 :=
  (hasDerivAt_blaschkeFactor a z hz).deriv

private lemma unit_sphere_log_deriv_blaschkeFactor {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    z * deriv (Complex.blaschkeFactor a) z / Complex.blaschkeFactor a z =
      (((1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 : ℝ) : ℂ) := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  obtain ⟨hza, hden⟩ :=
    TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha hz1
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz_conj : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one]
  have hden_factor : 1 - starRingEnd ℂ a * z = z * starRingEnd ℂ (z - a) := by
    calc 1 - starRingEnd ℂ a * z
        = z * starRingEnd ℂ z - starRingEnd ℂ a * z := by rw [hz_conj]
      _ = z * (starRingEnd ℂ z - starRingEnd ℂ a) := by ring
      _ = z * starRingEnd ℂ (z - a) := by rw [map_sub]
  have hnorm_sq : (z - a) * starRingEnd ℂ (z - a) = ((‖z - a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [deriv_blaschkeFactor a z hden, Complex.blaschkeFactor_def]
  have hdiv :
      z * ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) /
          ((z - a) / (1 - starRingEnd ℂ a * z)) =
        z * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / ((z - a) * (1 - starRingEnd ℂ a * z)) := by
    field_simp [hden, hza]
  rw [hdiv, hden_factor, show (z - a) * (z * starRingEnd ℂ (z - a)) =
      z * ((z - a) * starRingEnd ℂ (z - a)) by ring, hnorm_sq,
    mul_div_mul_left _ _ hz_ne]
  push_cast
  rfl

/-- Exact angular derivative of `blaschkePerturbMap a b 0` along the unit circle
`Metric.sphere 0 1`. -/
theorem circleAngularDeriv_blaschkePerturbMap_zero {a b z : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    circleAngularDeriv (blaschkePerturbMap a b 0) z =
      (1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 + (1 - ‖b‖ ^ 2) / ‖z - b‖ ^ 2 := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  obtain ⟨hza, hdena⟩ :=
    TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha hz1
  obtain ⟨hzb, hdenb⟩ :=
    TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one hb hz1
  have hfa_ne : Complex.blaschkeFactor a z ≠ 0 := by
    rw [Complex.blaschkeFactor_def, div_ne_zero_iff]; exact ⟨hza, hdena⟩
  have hfb_ne : Complex.blaschkeFactor b z ≠ 0 := by
    rw [Complex.blaschkeFactor_def, div_ne_zero_iff]; exact ⟨hzb, hdenb⟩
  have hda := hasDerivAt_blaschkeFactor a z hdena
  have hdb := hasDerivAt_blaschkeFactor b z hdenb
  have heq : blaschkePerturbMap a b 0 =
      fun w ↦ Complex.blaschkeFactor a w * Complex.blaschkeFactor b w := by
    ext w; simp [blaschkePerturbMap_apply]
  have hprod :
      HasDerivAt (blaschkePerturbMap a b 0)
        (deriv (Complex.blaschkeFactor a) z * Complex.blaschkeFactor b z +
          Complex.blaschkeFactor a z * deriv (Complex.blaschkeFactor b) z) z := by
    rw [hda.deriv, hdb.deriv, heq]
    exact hda.fun_mul hdb
  have hlog :
      z * deriv (blaschkePerturbMap a b 0) z / blaschkePerturbMap a b 0 z =
        z * deriv (Complex.blaschkeFactor a) z / Complex.blaschkeFactor a z +
          z * deriv (Complex.blaschkeFactor b) z / Complex.blaschkeFactor b z := by
    rw [hprod.deriv, blaschkePerturbMap_apply, add_zero]
    field_simp [hfa_ne, hfb_ne]
  rw [circleAngularDeriv_def, hlog, unit_sphere_log_deriv_blaschkeFactor ha hz,
    unit_sphere_log_deriv_blaschkeFactor hb hz, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Exact derivative modulus of `blaschkePerturbMap a b 0` on the unit circle
`Metric.sphere 0 1`. -/
theorem norm_deriv_blaschkePerturbMap_zero {a b z : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖deriv (blaschkePerturbMap a b 0) z‖ =
      (1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 + (1 - ‖b‖ ^ 2) / ‖z - b‖ ^ 2 := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  obtain ⟨hza, hdena⟩ :=
    TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha hz1
  obtain ⟨hzb, hdenb⟩ :=
    TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one hb hz1
  have hfa_ne : Complex.blaschkeFactor a z ≠ 0 := by
    rw [Complex.blaschkeFactor_def, div_ne_zero_iff]; exact ⟨hza, hdena⟩
  have hfb_ne : Complex.blaschkeFactor b z ≠ 0 := by
    rw [Complex.blaschkeFactor_def, div_ne_zero_iff]; exact ⟨hzb, hdenb⟩
  have hda := hasDerivAt_blaschkeFactor a z hdena
  have hdb := hasDerivAt_blaschkeFactor b z hdenb
  have heq : blaschkePerturbMap a b 0 =
      fun w ↦ Complex.blaschkeFactor a w * Complex.blaschkeFactor b w := by
    ext w; simp [blaschkePerturbMap_apply]
  have hprod :
      HasDerivAt (blaschkePerturbMap a b 0)
        (deriv (Complex.blaschkeFactor a) z * Complex.blaschkeFactor b z +
          Complex.blaschkeFactor a z * deriv (Complex.blaschkeFactor b) z) z := by
    rw [hda.deriv, hdb.deriv, heq]
    exact hda.fun_mul hdb
  have hlog :
      z * deriv (blaschkePerturbMap a b 0) z / blaschkePerturbMap a b 0 z =
        (((1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 + (1 - ‖b‖ ^ 2) / ‖z - b‖ ^ 2 : ℝ) : ℂ) := by
    rw [hprod.deriv, blaschkePerturbMap_apply, add_zero,
      show z * (deriv (Complex.blaschkeFactor a) z * Complex.blaschkeFactor b z +
          Complex.blaschkeFactor a z * deriv (Complex.blaschkeFactor b) z) /
          (Complex.blaschkeFactor a z * Complex.blaschkeFactor b z) =
        z * deriv (Complex.blaschkeFactor a) z / Complex.blaschkeFactor a z +
          z * deriv (Complex.blaschkeFactor b) z / Complex.blaschkeFactor b z by
        field_simp [hfa_ne, hfb_ne],
      unit_sphere_log_deriv_blaschkeFactor ha hz,
      unit_sphere_log_deriv_blaschkeFactor hb hz, Complex.ofReal_add]
  have hτ1 : ‖blaschkePerturbMap a b 0 z‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (mapsTo_sphere_blaschkePerturbMap_zero ha hb hz)
  have hnorm_eq : ‖deriv (blaschkePerturbMap a b 0) z‖ =
      ‖z * deriv (blaschkePerturbMap a b 0) z / blaschkePerturbMap a b 0 z‖ := by
    rw [norm_div, norm_mul, hz1, hτ1, one_mul, div_one]
  have hpos : 0 < (1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2 + (1 - ‖b‖ ^ 2) / ‖z - b‖ ^ 2 :=
    add_pos
      (div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha)
        (sq_pos_of_pos (norm_pos_iff.mpr hza)))
      (div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hb)
        (sq_pos_of_pos (norm_pos_iff.mpr hzb)))
  rw [hnorm_eq, hlog, Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma single_factor_angular_bounds {μ z : ℂ}
    (hμ : ‖μ‖ < 1) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    (1 - ‖μ‖) / (1 + ‖μ‖) ≤ (1 - ‖μ‖ ^ 2) / ‖z - μ‖ ^ 2 ∧
      (1 - ‖μ‖ ^ 2) / ‖z - μ‖ ^ 2 ≤ (1 + ‖μ‖) / (1 - ‖μ‖) := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have h1m : 0 < 1 - ‖μ‖ := sub_pos.mpr hμ
  have h1p : 0 < 1 + ‖μ‖ := by linarith [norm_nonneg μ]
  have h1msq : 0 < 1 - ‖μ‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hμ
  have hlo : 1 - ‖μ‖ ≤ ‖z - μ‖ := by
    calc 1 - ‖μ‖ = ‖z‖ - ‖μ‖ := by rw [hz1]
      _ ≤ ‖z - μ‖ := norm_sub_norm_le z μ
  have hhi : ‖z - μ‖ ≤ 1 + ‖μ‖ := by
    calc ‖z - μ‖ ≤ ‖z‖ + ‖μ‖ := norm_sub_le z μ
      _ = 1 + ‖μ‖ := by rw [hz1]
  have hsq_lo : (1 - ‖μ‖) ^ 2 ≤ ‖z - μ‖ ^ 2 := by nlinarith
  have hsq_hi : ‖z - μ‖ ^ 2 ≤ (1 + ‖μ‖) ^ 2 := by nlinarith [norm_nonneg (z - μ)]
  have hid_lo : (1 - ‖μ‖) / (1 + ‖μ‖) = (1 - ‖μ‖ ^ 2) / (1 + ‖μ‖) ^ 2 := by
    field_simp [h1p.ne']
    ring
  have hid_hi : (1 + ‖μ‖) / (1 - ‖μ‖) = (1 - ‖μ‖ ^ 2) / (1 - ‖μ‖) ^ 2 := by
    field_simp [h1m.ne']
    ring
  exact ⟨hid_lo ▸ div_le_div_of_nonneg_left h1msq.le
      (sq_pos_of_pos (lt_of_lt_of_le h1m hlo)) hsq_hi,
    hid_hi ▸ div_le_div_of_nonneg_left h1msq.le (sq_pos_of_pos h1m) hsq_lo⟩

/-- Sharp pointwise bounds for `‖deriv (blaschkePerturbMap a b 0) z‖` on `Metric.sphere 0 1`. -/
theorem norm_deriv_blaschkePerturbMap_zero_bounds {a b z : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    (1 - ‖a‖) / (1 + ‖a‖) + (1 - ‖b‖) / (1 + ‖b‖) ≤ ‖deriv (blaschkePerturbMap a b 0) z‖ ∧
      ‖deriv (blaschkePerturbMap a b 0) z‖ ≤ (1 + ‖a‖) / (1 - ‖a‖) + (1 + ‖b‖) / (1 - ‖b‖) := by
  rw [norm_deriv_blaschkePerturbMap_zero ha hb hz]
  obtain ⟨ha_lo, ha_hi⟩ := single_factor_angular_bounds ha hz
  obtain ⟨hb_lo, hb_hi⟩ := single_factor_angular_bounds hb hz
  exact ⟨add_le_add ha_lo hb_lo, add_le_add ha_hi hb_hi⟩

/-- Sufficient condition for `blaschkePerturbMap a b 0` to be an orientation-preserving analytic
expanding circle map, together with explicit bounds on `circleDerivModMin` and
`circleDerivModMax`. -/
theorem isExpandingCircleMap_blaschkePerturbMap_zero {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hexp : 1 < (1 - ‖a‖) / (1 + ‖a‖) + (1 - ‖b‖) / (1 + ‖b‖)) :
    IsExpandingCircleMap (blaschkePerturbMap a b 0) ∧
      IsOrientationPreservingCircleMap (blaschkePerturbMap a b 0) ∧
      (1 - ‖a‖) / (1 + ‖a‖) + (1 - ‖b‖) / (1 + ‖b‖) ≤
        circleDerivModMin (blaschkePerturbMap a b 0) ∧
      circleDerivModMax (blaschkePerturbMap a b 0) ≤
        (1 + ‖a‖) / (1 - ‖a‖) + (1 + ‖b‖) / (1 - ‖b‖) := by
  let r := (max ‖a‖ ‖b‖ + 1) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
    dsimp only [r]; linarith
  have hr_lt : r < 1 := by
    have : max ‖a‖ ‖b‖ < 1 := max_lt ha hb
    dsimp only [r]; linarith
  have har : ‖a‖ < r := by
    have : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
    have : max ‖a‖ ‖b‖ < 1 := max_lt ha hb
    dsimp only [r]; linarith
  have hbr : ‖b‖ < r := by
    have : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
    have : max ‖a‖ ‖b‖ < 1 := max_lt ha hb
    dsimp only [r]; linarith
  have his : IsExpandingCircleMap (blaschkePerturbMap a b 0) :=
    ⟨⟨r, ⟨hr_pos, hr_lt⟩, analyticOnNhd_blaschkePerturbMap_openAnnulus 0 hr_pos har hbr⟩,
      mapsTo_sphere_blaschkePerturbMap_zero ha hb,
      fun z hz ↦ hexp.trans_le (norm_deriv_blaschkePerturbMap_zero_bounds ha hb hz).1⟩
  have hor : IsOrientationPreservingCircleMap (blaschkePerturbMap a b 0) := by
    intro z hz
    rw [circleAngularDeriv_blaschkePerturbMap_zero ha hb hz]
    exact lt_trans zero_lt_one
      (hexp.trans_le ((norm_deriv_blaschkePerturbMap_zero ha hb hz).symm ▸
        (norm_deriv_blaschkePerturbMap_zero_bounds ha hb hz).1))
  have hmin : (1 - ‖a‖) / (1 + ‖a‖) + (1 - ‖b‖) / (1 + ‖b‖) ≤
      circleDerivModMin (blaschkePerturbMap a b 0) := by
    obtain ⟨z, hz, hz_eq⟩ := exists_mem_sphere_norm_deriv_eq_circleDerivModMin his
    exact hz_eq ▸ (norm_deriv_blaschkePerturbMap_zero_bounds ha hb hz).1
  have hmax : circleDerivModMax (blaschkePerturbMap a b 0) ≤
      (1 + ‖a‖) / (1 - ‖a‖) + (1 + ‖b‖) / (1 - ‖b‖) := by
    obtain ⟨z, hz, hz_eq⟩ := exists_mem_sphere_norm_deriv_eq_circleDerivModMax his
    exact hz_eq ▸ (norm_deriv_blaschkePerturbMap_zero_bounds ha hb hz).2
  exact ⟨his, hor, hmin, hmax⟩

/-- Exact value of `circleDerivModMin (blaschkePerturbMap a a 0)` when `‖a‖ < 1`. -/
theorem circleDerivModMin_blaschkePerturbMap_zero_diag {a : ℂ} (ha : ‖a‖ < 1) :
    circleDerivModMin (blaschkePerturbMap a a 0) = 2 * ((1 - ‖a‖) / (1 + ‖a‖)) := by
  have hlo : 2 * ((1 - ‖a‖) / (1 + ‖a‖)) ≤ circleDerivModMin (blaschkePerturbMap a a 0) := by
    refine le_csInf ⟨‖deriv (blaschkePerturbMap a a 0) 1‖, 1, by simp, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    linarith [(norm_deriv_blaschkePerturbMap_zero_bounds ha ha hz).1]
  let z₀ : ℂ := if a = 0 then 1 else -(((‖a‖ : ℂ)⁻¹) * a)
  have hz₀_sph : z₀ ∈ Metric.sphere (0 : ℂ) 1 := by
    by_cases ha0 : a = 0
    · simp [z₀, ha0]
    · simp only [z₀, ha0, ↓reduceIte, mem_sphere_zero_iff_norm, norm_neg, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)
  have hz₀_sub : ‖z₀ - a‖ = 1 + ‖a‖ := by
    by_cases ha0 : a = 0
    · simp [z₀, ha0]
    · have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
      have hfac : z₀ - a = (((-(‖a‖⁻¹ + 1) : ℝ) : ℂ) * a) := by
        simp only [z₀, ha0, ↓reduceIte]
        push_cast
        ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity), add_mul, inv_mul_cancel₀ hna, one_mul]
  have hval : ‖deriv (blaschkePerturbMap a a 0) z₀‖ = 2 * ((1 - ‖a‖) / (1 + ‖a‖)) := by
    rw [norm_deriv_blaschkePerturbMap_zero ha ha hz₀_sph, hz₀_sub]
    have h1p : (1 + ‖a‖) ≠ 0 := by linarith [norm_nonneg a]
    field_simp [h1p]
    ring
  exact le_antisymm (hval ▸ circleDerivModMin_le hz₀_sph) hlo

/-- Exact value of `circleDerivModMax (blaschkePerturbMap a a 0)` when `‖a‖ < 1` and
`IsExpandingCircleMap (blaschkePerturbMap a a 0)`. -/
theorem circleDerivModMax_blaschkePerturbMap_zero_diag {a : ℂ} (ha : ‖a‖ < 1)
    (hτ : IsExpandingCircleMap (blaschkePerturbMap a a 0)) :
    circleDerivModMax (blaschkePerturbMap a a 0) = 2 * ((1 + ‖a‖) / (1 - ‖a‖)) := by
  obtain ⟨zmax, hzmax, hmax_eq⟩ := exists_mem_sphere_norm_deriv_eq_circleDerivModMax hτ
  have hhi : circleDerivModMax (blaschkePerturbMap a a 0) ≤ 2 * ((1 + ‖a‖) / (1 - ‖a‖)) := by
    rw [← hmax_eq]
    linarith [(norm_deriv_blaschkePerturbMap_zero_bounds ha ha hzmax).2]
  let z₁ : ℂ := if a = 0 then 1 else ((‖a‖ : ℂ)⁻¹) * a
  have hz₁_sph : z₁ ∈ Metric.sphere (0 : ℂ) 1 := by
    by_cases ha0 : a = 0
    · simp [z₁, ha0]
    · simp only [z₁, ha0, ↓reduceIte, mem_sphere_zero_iff_norm, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)
  have hz₁_sub : ‖z₁ - a‖ = 1 - ‖a‖ := by
    by_cases ha0 : a = 0
    · simp [z₁, ha0]
    · have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
      have hfac : z₁ - a = ((((‖a‖⁻¹ - 1) : ℝ) : ℂ) * a) := by
        simp only [z₁, ha0, ↓reduceIte]
        push_cast
        ring
      have hinv_ge : 0 ≤ ‖a‖⁻¹ - 1 :=
        sub_nonneg.mpr ((one_le_inv₀ (norm_pos_iff.mpr ha0)).mpr ha.le)
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hinv_ge, sub_mul,
        inv_mul_cancel₀ hna, one_mul]
  have hval : ‖deriv (blaschkePerturbMap a a 0) z₁‖ = 2 * ((1 + ‖a‖) / (1 - ‖a‖)) := by
    rw [norm_deriv_blaschkePerturbMap_zero ha ha hz₁_sph, hz₁_sub]
    have h1m : (1 - ‖a‖) ≠ 0 := (sub_pos.mpr ha).ne'
    field_simp [h1m]
    ring
  exact le_antisymm hhi (hval ▸ le_circleDerivModMax hτ hz₁_sph)

/-- Section 3.1 exact circle witness: for
$a = b = \frac{33}{100} \exp(i \pi / 25)$ and $c = 0$, the map `blaschkePerturbMap a a 0` is an
orientation-preserving analytic expanding circle map with
`circleDerivModMin = 134 / 133`, `circleDerivModMax = 266 / 67`, and
`circleDerivModMin + circleDerivModMax = 44356 / 8911 < 5`. -/
theorem witness_section31_circle :
    let a : ℂ := (33 / 100 : ℂ) * Complex.exp ((Real.pi / 25 : ℂ) * Complex.I)
    IsExpandingCircleMap (blaschkePerturbMap a a 0) ∧
      IsOrientationPreservingCircleMap (blaschkePerturbMap a a 0) ∧
      circleDerivModMin (blaschkePerturbMap a a 0) = 134 / 133 ∧
      circleDerivModMax (blaschkePerturbMap a a 0) = 266 / 67 ∧
      circleDerivModMin (blaschkePerturbMap a a 0) +
        circleDerivModMax (blaschkePerturbMap a a 0) < 5 := by
  intro a
  have hnorm_a : ‖a‖ = 33 / 100 := by
    have hexp_eq :
        ((Real.pi / 25 : ℂ) * Complex.I) = (((Real.pi / 25 : ℝ) : ℂ) * Complex.I) := by
      push_cast; rfl
    have h33 : ‖(33 / 100 : ℂ)‖ = 33 / 100 := by
      rw [show (33 / 100 : ℂ) = ((33 / 100 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [show a = (33 / 100 : ℂ) * Complex.exp ((Real.pi / 25 : ℂ) * Complex.I) from rfl,
      norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one, h33]
  have ha : ‖a‖ < 1 := by rw [hnorm_a]; norm_num
  have hexp : 1 < (1 - ‖a‖) / (1 + ‖a‖) + (1 - ‖a‖) / (1 + ‖a‖) := by
    rw [hnorm_a]; norm_num
  obtain ⟨hτ, hor, _, _⟩ := isExpandingCircleMap_blaschkePerturbMap_zero ha ha hexp
  have hmin : circleDerivModMin (blaschkePerturbMap a a 0) = 134 / 133 := by
    rw [circleDerivModMin_blaschkePerturbMap_zero_diag ha, hnorm_a]; norm_num
  have hmax : circleDerivModMax (blaschkePerturbMap a a 0) = 266 / 67 := by
    rw [circleDerivModMax_blaschkePerturbMap_zero_diag ha hτ, hnorm_a]; norm_num
  refine ⟨hτ, hor, hmin, hmax, ?_⟩
  rw [hmin, hmax]
  norm_num

end CirclePreservingRegime

/-! ### 3. Sharp Radial Bounds for Single Blaschke Factors -/

section RadialBlaschkeBounds

private lemma norm_sq_blaschkeFactor_eq_one_sub {a z : ℂ} (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    1 - ‖Complex.blaschkeFactor a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  have hden_norm : ‖1 - starRingEnd ℂ a * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  rw [Complex.blaschkeFactor_def, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_norm),
    Complex.norm_one_sub_conj_mul_sq_sub_norm_sub_sq a z]

/-- Upper bound `‖Complex.blaschkeFactor a z‖ ≤ (ρ + ‖a‖) / (1 + ‖a‖ * ρ)` when `‖a‖ < 1` and
`‖z‖ = ρ ≤ 1` (`0 ≤ ρ`). -/
theorem norm_blaschkeFactor_le_of_norm_eq {a z : ℂ} {ρ : ℝ}
    (ha : ‖a‖ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : ‖z‖ = ρ) :
    ‖Complex.blaschkeFactor a z‖ ≤ (ρ + ‖a‖) / (1 + ‖a‖ * ρ) := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz.symm ▸ hρ1) ha
  have hden_le : ‖1 - starRingEnd ℂ a * z‖ ≤ 1 + ‖a‖ * ρ := by
    calc ‖1 - starRingEnd ℂ a * z‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a * z‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ρ := by rw [norm_one, norm_mul, Complex.norm_conj, hz]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr hden
  have hnum_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) :=
    mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le
      (sub_nonneg.mpr (by nlinarith))
  have hden_sq : ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≤ (1 + ‖a‖ * ρ) ^ 2 := by nlinarith
  have hdiv_le :
      (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) / (1 + ‖a‖ * ρ) ^ 2 ≤
        (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 :=
    div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hden_pos) hden_sq
  have hsq : ‖Complex.blaschkeFactor a z‖ ^ 2 ≤ ((ρ + ‖a‖) / (1 + ‖a‖ * ρ)) ^ 2 := by
    have h1 : 1 - (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) / (1 + ‖a‖ * ρ) ^ 2 =
        ((ρ + ‖a‖) / (1 + ‖a‖ * ρ)) ^ 2 := by
      have hpos : 0 < 1 + ‖a‖ * ρ := by nlinarith [norm_nonneg a]
      field_simp [hpos.ne']
      ring
    rw [← h1]
    have hbf := norm_sq_blaschkeFactor_eq_one_sub hden
    rw [hz] at hbf
    linarith
  have hnonneg : 0 ≤ (ρ + ‖a‖) / (1 + ‖a‖ * ρ) := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq

/-- Lower bound `(ρ - ‖a‖) / (1 - ‖a‖ * ρ) ≤ ‖Complex.blaschkeFactor a z‖` when `‖a‖ ≤ ρ ≤ 1`
and `‖z‖ = ρ` (`‖a‖ < 1`). -/
theorem le_norm_blaschkeFactor_of_norm_eq {a z : ℂ} {ρ : ℝ}
    (ha : ‖a‖ < 1) (haρ : ‖a‖ ≤ ρ) (hρ1 : ρ ≤ 1) (hz : ‖z‖ = ρ) :
    (ρ - ‖a‖) / (1 - ‖a‖ * ρ) ≤ ‖Complex.blaschkeFactor a z‖ := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz.symm ▸ hρ1) ha
  have h1m_pos : 0 < 1 - ‖a‖ * ρ := by nlinarith [norm_nonneg a]
  have hden_ge : 1 - ‖a‖ * ρ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    calc 1 - ‖a‖ * ρ = ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * z‖ := by
          rw [norm_one, norm_mul, Complex.norm_conj, hz]
      _ ≤ ‖1 - starRingEnd ℂ a * z‖ := norm_sub_norm_le _ _
  have hnum_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) :=
    mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le
      (sub_nonneg.mpr (by nlinarith [norm_nonneg a]))
  have hden_sq : (1 - ‖a‖ * ρ) ^ 2 ≤ ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by nlinarith
  have hdiv_le :
      (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≤
        (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) / (1 - ‖a‖ * ρ) ^ 2 :=
    div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos h1m_pos) hden_sq
  have hsq : ((ρ - ‖a‖) / (1 - ‖a‖ * ρ)) ^ 2 ≤ ‖Complex.blaschkeFactor a z‖ ^ 2 := by
    have h1 : 1 - (1 - ‖a‖ ^ 2) * (1 - ρ ^ 2) / (1 - ‖a‖ * ρ) ^ 2 =
        ((ρ - ‖a‖) / (1 - ‖a‖ * ρ)) ^ 2 := by
      field_simp [h1m_pos.ne']
      ring
    rw [← h1]
    have hbf := norm_sq_blaschkeFactor_eq_one_sub hden
    rw [hz] at hbf
    linarith
  have hnonneg : 0 ≤ (ρ - ‖a‖) / (1 - ‖a‖ * ρ) := div_nonneg (sub_nonneg.mpr haρ) h1m_pos.le
  exact (sq_le_sq₀ hnonneg (norm_nonneg _)).mp hsq

/-- Lower bound `(R + ‖a‖) / (1 + ‖a‖ * R) ≤ ‖Complex.blaschkeFactor a z‖` in the exterior
`1 ≤ R`, `‖a‖ * R < 1`, `‖a‖ < 1`, `‖z‖ = R`. -/
theorem le_norm_blaschkeFactor_of_one_le_norm {a z : ℂ} {R : ℝ}
    (ha : ‖a‖ < 1) (hR1 : 1 ≤ R) (haR : ‖a‖ * R < 1) (hz : ‖z‖ = R) :
    (R + ‖a‖) / (1 + ‖a‖ * R) ≤ ‖Complex.blaschkeFactor a z‖ := by
  have hden_pos : 0 < 1 - ‖a‖ * R := sub_pos.mpr haR
  have hden_ge : 1 - ‖a‖ * R ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    calc 1 - ‖a‖ * R = ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * z‖ := by
          rw [norm_one, norm_mul, Complex.norm_conj, hz]
      _ ≤ ‖1 - starRingEnd ℂ a * z‖ := norm_sub_norm_le _ _
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 := norm_pos_iff.mp (hden_pos.trans_le hden_ge)
  have hden_le : ‖1 - starRingEnd ℂ a * z‖ ≤ 1 + ‖a‖ * R := by
    calc ‖1 - starRingEnd ℂ a * z‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a * z‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * R := by rw [norm_one, norm_mul, Complex.norm_conj, hz]
  have hden_sq : ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≤ (1 + ‖a‖ * R) ^ 2 := by
    nlinarith [hden_pos.trans_le hden_ge]
  have hnum_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) :=
    mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le (by nlinarith)
  have hdiv_le :
      (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / (1 + ‖a‖ * R) ^ 2 ≤
        (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 :=
    div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos (hden_pos.trans_le hden_ge)) hden_sq
  have hbf : ‖Complex.blaschkeFactor a z‖ ^ 2 - 1 =
      (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    have h0 := norm_sq_blaschkeFactor_eq_one_sub hden
    rw [hz] at h0
    linarith [show (1 - ‖a‖ ^ 2) * (1 - R ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 =
        -((1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) by ring]
  have hsq : ((R + ‖a‖) / (1 + ‖a‖ * R)) ^ 2 ≤ ‖Complex.blaschkeFactor a z‖ ^ 2 := by
    have h1 : 1 + (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / (1 + ‖a‖ * R) ^ 2 =
        ((R + ‖a‖) / (1 + ‖a‖ * R)) ^ 2 := by
      have hpos : 0 < 1 + ‖a‖ * R := by nlinarith [norm_nonneg a]
      field_simp [hpos.ne']
      ring
    rw [← h1]
    linarith
  have hnonneg : 0 ≤ (R + ‖a‖) / (1 + ‖a‖ * R) := by positivity
  exact (sq_le_sq₀ hnonneg (norm_nonneg _)).mp hsq

/-- Upper bound `‖Complex.blaschkeFactor a z‖ ≤ (R - ‖a‖) / (1 - ‖a‖ * R)` in the exterior
`1 ≤ R`, `‖a‖ * R < 1`, `‖a‖ < 1`, `‖z‖ = R`. -/
theorem norm_blaschkeFactor_le_of_one_le_norm {a z : ℂ} {R : ℝ}
    (ha : ‖a‖ < 1) (hR1 : 1 ≤ R) (haR : ‖a‖ * R < 1) (hz : ‖z‖ = R) :
    ‖Complex.blaschkeFactor a z‖ ≤ (R - ‖a‖) / (1 - ‖a‖ * R) := by
  have hden_pos : 0 < 1 - ‖a‖ * R := sub_pos.mpr haR
  have hden_ge : 1 - ‖a‖ * R ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    calc 1 - ‖a‖ * R = ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * z‖ := by
          rw [norm_one, norm_mul, Complex.norm_conj, hz]
      _ ≤ ‖1 - starRingEnd ℂ a * z‖ := norm_sub_norm_le _ _
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 := norm_pos_iff.mp (hden_pos.trans_le hden_ge)
  have hden_sq : (1 - ‖a‖ * R) ^ 2 ≤ ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by nlinarith
  have hnum_nonneg : 0 ≤ (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) :=
    mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le (by nlinarith)
  have hdiv_le :
      (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≤
        (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / (1 - ‖a‖ * R) ^ 2 :=
    div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hden_pos) hden_sq
  have hbf : ‖Complex.blaschkeFactor a z‖ ^ 2 - 1 =
      (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    have h0 := norm_sq_blaschkeFactor_eq_one_sub hden
    rw [hz] at h0
    linarith [show (1 - ‖a‖ ^ 2) * (1 - R ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 =
        -((1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) by ring]
  have hsq : ‖Complex.blaschkeFactor a z‖ ^ 2 ≤ ((R - ‖a‖) / (1 - ‖a‖ * R)) ^ 2 := by
    have h1 : 1 + (1 - ‖a‖ ^ 2) * (R ^ 2 - 1) / (1 - ‖a‖ * R) ^ 2 =
        ((R - ‖a‖) / (1 - ‖a‖ * R)) ^ 2 := by
      field_simp [hden_pos.ne']
      ring
    rw [← h1]
    linarith
  have hnonneg : 0 ≤ (R - ‖a‖) / (1 - ‖a‖ * R) :=
    div_nonneg (sub_nonneg.mpr (ha.le.trans hR1)) hden_pos.le
  exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq

/-- Uniform lower bound `(r₁ - ‖a‖) / (1 - ‖a‖ * r₁) ≤ ‖Complex.blaschkeFactor a z‖` on the
entire closed annulus `Complex.closedAnnulus r₁ r₁⁻¹` when `‖a‖ < r₁` and `r₁ < 1`. -/
theorem le_norm_blaschkeFactor_of_mem_closedAnnulus {a z : ℂ} {r₁ : ℝ}
    (ha : ‖a‖ < r₁) (hr₁ : r₁ < 1) (hz : z ∈ Complex.closedAnnulus r₁ r₁⁻¹) :
    (r₁ - ‖a‖) / (1 - ‖a‖ * r₁) ≤ ‖Complex.blaschkeFactor a z‖ := by
  have hr₁_pos : 0 < r₁ := (norm_nonneg a).trans_lt ha
  have ha1 : ‖a‖ < 1 := ha.trans hr₁
  have hden_r1 : 0 < 1 - ‖a‖ * r₁ := by nlinarith [norm_nonneg a]
  rw [Complex.mem_closedAnnulus] at hz
  by_cases hz1 : ‖z‖ ≤ 1
  · have hden_z : 0 < 1 - ‖a‖ * ‖z‖ := by nlinarith [norm_nonneg a]
    have hden_z' : 1 - ‖z‖ * ‖a‖ ≠ 0 := by linarith
    have hmono : (r₁ - ‖a‖) / (1 - ‖a‖ * r₁) ≤ (‖z‖ - ‖a‖) / (1 - ‖a‖ * ‖z‖) := by
      rw [← sub_nonneg]
      have hdiff :
          (‖z‖ - ‖a‖) / (1 - ‖a‖ * ‖z‖) - (r₁ - ‖a‖) / (1 - ‖a‖ * r₁) =
            (1 - ‖a‖ ^ 2) * (‖z‖ - r₁) / ((1 - ‖a‖ * ‖z‖) * (1 - ‖a‖ * r₁)) := by
        field_simp [hden_z.ne', hden_z', hden_r1.ne']
        ring
      rw [hdiff]
      exact div_nonneg
        (mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha1).le (sub_nonneg.mpr hz.1))
        (mul_pos hden_z hden_r1).le
    exact hmono.trans (le_norm_blaschkeFactor_of_norm_eq ha1 (ha.le.trans hz.1) hz1 rfl)
  · have hz_gt : 1 < ‖z‖ := lt_of_not_ge hz1
    have hden_ne : starRingEnd ℂ a * z ≠ 1 := fun h ↦
      one_sub_conj_mul_ne_zero_of_mem_closedAnnulus hr₁_pos ha (Complex.mem_closedAnnulus.mpr hz)
        (by rw [h, sub_self])
    have hlt1 : (r₁ - ‖a‖) / (1 - ‖a‖ * r₁) ≤ 1 := by
      rw [div_le_one hden_r1]
      nlinarith [norm_nonneg a]
    exact hlt1.trans (Complex.one_lt_norm_blaschkeFactor ha1 hz_gt hden_ne).le

end RadialBlaschkeBounds

/-! ### 4. General `IsNonvanishingHolomorphicallyExpansive` Criteria for `c ≠ 0` -/

section NonCirclePreservingCriteria

/-- Explicit boundary-separation sufficiency criterion proving
`IsNonvanishingHolomorphicallyExpansive (blaschkePerturbMap a b c) r₁ r₂ r₃` from sharp radial
bounds on `Complex.blaschkeFactor`. -/
theorem isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap_of_bounds
    {a b c : ℂ} {r₁ r₂ r₃ : ℝ}
    (hr₃_pos : 0 < r₃) (hr₃₂ : r₃ < r₂) (hr₂₁ : r₂ < r₁) (hr₁_lt : r₁ < 1)
    (ha : ‖a‖ < r₁) (hb : ‖b‖ < r₁)
    (hin_lo : r₃ < ((r₁ - ‖a‖) / (1 - ‖a‖ * r₁)) * ((r₁ - ‖b‖) / (1 - ‖b‖ * r₁)) - ‖c‖)
    (hin_hi : ((r₁ + ‖a‖) / (1 + ‖a‖ * r₁)) * ((r₁ + ‖b‖) / (1 + ‖b‖ * r₁)) + ‖c‖ < r₂)
    (hout_lo :
      r₂⁻¹ < ((r₁⁻¹ + ‖a‖) / (1 + ‖a‖ * r₁⁻¹)) * ((r₁⁻¹ + ‖b‖) / (1 + ‖b‖ * r₁⁻¹)) - ‖c‖)
    (hout_hi :
      ((r₁⁻¹ - ‖a‖) / (1 - ‖a‖ * r₁⁻¹)) * ((r₁⁻¹ - ‖b‖) / (1 - ‖b‖ * r₁⁻¹)) + ‖c‖ < r₃⁻¹) :
    IsNonvanishingHolomorphicallyExpansive (blaschkePerturbMap a b c) r₁ r₂ r₃ := by
  have hr₁_pos : 0 < r₁ := (norm_nonneg a).trans_lt ha
  have ha1 : ‖a‖ < 1 := ha.trans hr₁_lt
  have hb1 : ‖b‖ < 1 := hb.trans hr₁_lt
  have hr₁_inv_gt : 1 ≤ r₁⁻¹ := ((one_lt_inv₀ hr₁_pos).mpr hr₁_lt).le
  have har_inv : ‖a‖ * r₁⁻¹ < 1 := by
    calc ‖a‖ * r₁⁻¹ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_right ha (inv_pos.mpr hr₁_pos)
      _ = 1 := mul_inv_cancel₀ hr₁_pos.ne'
  have hbr_inv : ‖b‖ * r₁⁻¹ < 1 := by
    calc ‖b‖ * r₁⁻¹ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_right hb (inv_pos.mpr hr₁_pos)
      _ = 1 := mul_inv_cancel₀ hr₁_pos.ne'
  have han : AnalyticOnNhd ℂ (blaschkePerturbMap a b c) (Complex.closedAnnulus r₁ r₁⁻¹) :=
    analyticOnNhd_blaschkePerturbMap_closedAnnulus c hr₁_pos ha hb
  have ha_lo_nn : 0 ≤ (r₁ - ‖a‖) / (1 - ‖a‖ * r₁) :=
    div_nonneg (sub_nonneg.mpr ha.le) (by nlinarith [norm_nonneg a])
  have hb_lo_nn : 0 ≤ (r₁ - ‖b‖) / (1 - ‖b‖ * r₁) :=
    div_nonneg (sub_nonneg.mpr hb.le) (by nlinarith [norm_nonneg b])
  refine ⟨⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt, han, Or.inl ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩,
    fun z hz ↦ ?_⟩
  · have hz1 : ‖z‖ = r₁ := mem_sphere_zero_iff_norm.mp hz
    have hba_lo := le_norm_blaschkeFactor_of_norm_eq ha1 ha.le hr₁_lt.le hz1
    have hbb_lo := le_norm_blaschkeFactor_of_norm_eq hb1 hb.le hr₁_lt.le hz1
    have hba_hi := norm_blaschkeFactor_le_of_norm_eq ha1 hr₁_pos.le hr₁_lt.le hz1
    have hbb_hi := norm_blaschkeFactor_le_of_norm_eq hb1 hr₁_pos.le hr₁_lt.le hz1
    have hprod_lo : ((r₁ - ‖a‖) / (1 - ‖a‖ * r₁)) * ((r₁ - ‖b‖) / (1 - ‖b‖ * r₁)) ≤
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ := by
      rw [norm_mul]; exact mul_le_mul hba_lo hbb_lo hb_lo_nn (norm_nonneg _)
    have hprod_hi : ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ ≤
        ((r₁ + ‖a‖) / (1 + ‖a‖ * r₁)) * ((r₁ + ‖b‖) / (1 + ‖b‖ * r₁)) := by
      rw [norm_mul]; exact mul_le_mul hba_hi hbb_hi (norm_nonneg _) (by positivity)
    have hrev : ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ - ‖c‖ ≤
        ‖blaschkePerturbMap a b c z‖ := by
      rw [blaschkePerturbMap_apply,
        show Complex.blaschkeFactor a z * Complex.blaschkeFactor b z + c =
          Complex.blaschkeFactor a z * Complex.blaschkeFactor b z - (-c) by ring]
      simpa only [norm_neg] using
        norm_sub_norm_le (Complex.blaschkeFactor a z * Complex.blaschkeFactor b z) (-c)
    have htri : ‖blaschkePerturbMap a b c z‖ ≤
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ + ‖c‖ := by
      rw [blaschkePerturbMap_apply]; exact norm_add_le _ _
    exact ⟨hin_lo.trans_le (by linarith), (htri.trans (by linarith)).trans_lt hin_hi⟩
  · have hz1 : ‖z‖ = r₁⁻¹ := mem_sphere_zero_iff_norm.mp hz
    have hba_lo := le_norm_blaschkeFactor_of_one_le_norm ha1 hr₁_inv_gt har_inv hz1
    have hbb_lo := le_norm_blaschkeFactor_of_one_le_norm hb1 hr₁_inv_gt hbr_inv hz1
    have hba_hi := norm_blaschkeFactor_le_of_one_le_norm ha1 hr₁_inv_gt har_inv hz1
    have hbb_hi := norm_blaschkeFactor_le_of_one_le_norm hb1 hr₁_inv_gt hbr_inv hz1
    have hprod_lo : ((r₁⁻¹ + ‖a‖) / (1 + ‖a‖ * r₁⁻¹)) * ((r₁⁻¹ + ‖b‖) / (1 + ‖b‖ * r₁⁻¹)) ≤
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ := by
      rw [norm_mul]; exact mul_le_mul hba_lo hbb_lo (by positivity) (norm_nonneg _)
    have hprod_hi : ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ ≤
        ((r₁⁻¹ - ‖a‖) / (1 - ‖a‖ * r₁⁻¹)) * ((r₁⁻¹ - ‖b‖) / (1 - ‖b‖ * r₁⁻¹)) := by
      rw [norm_mul]
      exact mul_le_mul hba_hi hbb_hi (norm_nonneg _)
        (div_nonneg (sub_nonneg.mpr (ha1.le.trans hr₁_inv_gt)) (sub_pos.mpr har_inv).le)
    have hrev : ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ - ‖c‖ ≤
        ‖blaschkePerturbMap a b c z‖ := by
      rw [blaschkePerturbMap_apply,
        show Complex.blaschkeFactor a z * Complex.blaschkeFactor b z + c =
          Complex.blaschkeFactor a z * Complex.blaschkeFactor b z - (-c) by ring]
      simpa only [norm_neg] using
        norm_sub_norm_le (Complex.blaschkeFactor a z * Complex.blaschkeFactor b z) (-c)
    have htri : ‖blaschkePerturbMap a b c z‖ ≤
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ + ‖c‖ := by
      rw [blaschkePerturbMap_apply]; exact norm_add_le _ _
    exact ⟨hout_lo.trans_le (by linarith), (htri.trans (by linarith)).trans_lt hout_hi⟩
  · have hz_cl : z ∈ Complex.closedAnnulus r₁ r₁⁻¹ :=
      Complex.openAnnulus_symm_subset_closedAnnulus r₁ hz
    have hba_lo := le_norm_blaschkeFactor_of_mem_closedAnnulus ha hr₁_lt hz_cl
    have hbb_lo := le_norm_blaschkeFactor_of_mem_closedAnnulus hb hr₁_lt hz_cl
    have hprod_lo : ((r₁ - ‖a‖) / (1 - ‖a‖ * r₁)) * ((r₁ - ‖b‖) / (1 - ‖b‖ * r₁)) ≤
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ := by
      rw [norm_mul]; exact mul_le_mul hba_lo hbb_lo hb_lo_nn (norm_nonneg _)
    have hrev : ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ - ‖c‖ ≤
        ‖blaschkePerturbMap a b c z‖ := by
      rw [blaschkePerturbMap_apply,
        show Complex.blaschkeFactor a z * Complex.blaschkeFactor b z + c =
          Complex.blaschkeFactor a z * Complex.blaschkeFactor b z - (-c) by ring]
      simpa only [norm_neg] using
        norm_sub_norm_le (Complex.blaschkeFactor a z * Complex.blaschkeFactor b z) (-c)
    exact norm_pos_iff.mp (by linarith)

/-- Small-perturbation sufficiency criterion on `Complex.openAnnulus r₁ r₁⁻¹`: whenever
`‖a‖ < r₁`, `‖b‖ < r₁`, `r₁ < 1`, and `‖c‖` satisfies the three sharp radial inequalities below,
there exist `0 < r₃ < r₂ < r₁` making `blaschkePerturbMap a b c` nonvanishing holomorphically
$(r_2, r_3)$-expansive on $A_{r_1}$. -/
theorem exists_isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap
    {a b c : ℂ} {r₁ : ℝ} (hr₁_lt : r₁ < 1) (ha : ‖a‖ < r₁) (hb : ‖b‖ < r₁)
    (hc_nonvan : ‖c‖ < ((r₁ - ‖a‖) / (1 - ‖a‖ * r₁)) * ((r₁ - ‖b‖) / (1 - ‖b‖ * r₁)))
    (hc_in : ((r₁ + ‖a‖) / (1 + ‖a‖ * r₁)) * ((r₁ + ‖b‖) / (1 + ‖b‖ * r₁)) + ‖c‖ < r₁)
    (hc_out :
      r₁⁻¹ < ((r₁⁻¹ + ‖a‖) / (1 + ‖a‖ * r₁⁻¹)) * ((r₁⁻¹ + ‖b‖) / (1 + ‖b‖ * r₁⁻¹)) - ‖c‖) :
    ∃ r₂ r₃ : ℝ, IsNonvanishingHolomorphicallyExpansive (blaschkePerturbMap a b c) r₁ r₂ r₃ := by
  have hr₁_pos : 0 < r₁ := (norm_nonneg a).trans_lt ha
  let m_in := ((r₁ - ‖a‖) / (1 - ‖a‖ * r₁)) * ((r₁ - ‖b‖) / (1 - ‖b‖ * r₁)) - ‖c‖
  let M_in := ((r₁ + ‖a‖) / (1 + ‖a‖ * r₁)) * ((r₁ + ‖b‖) / (1 + ‖b‖ * r₁)) + ‖c‖
  let m_out := ((r₁⁻¹ + ‖a‖) / (1 + ‖a‖ * r₁⁻¹)) * ((r₁⁻¹ + ‖b‖) / (1 + ‖b‖ * r₁⁻¹)) - ‖c‖
  let M_out := ((r₁⁻¹ - ‖a‖) / (1 - ‖a‖ * r₁⁻¹)) * ((r₁⁻¹ - ‖b‖) / (1 - ‖b‖ * r₁⁻¹)) + ‖c‖
  have hm_in_pos : 0 < m_in := sub_pos.mpr hc_nonvan
  have hm_out_pos : 0 < m_out := (inv_pos.mpr hr₁_pos).trans hc_out
  have hm_out_inv : m_out⁻¹ < r₁ := by
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hr₁_pos) hc_out
  have hM_out_pos : 0 < M_out := by
    have har : ‖a‖ * r₁⁻¹ < 1 := by
      calc ‖a‖ * r₁⁻¹ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_right ha (inv_pos.mpr hr₁_pos)
        _ = 1 := mul_inv_cancel₀ hr₁_pos.ne'
    have hbr : ‖b‖ * r₁⁻¹ < 1 := by
      calc ‖b‖ * r₁⁻¹ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_right hb (inv_pos.mpr hr₁_pos)
        _ = 1 := mul_inv_cancel₀ hr₁_pos.ne'
    have hr₁_inv_gt : 1 < r₁⁻¹ := (one_lt_inv₀ hr₁_pos).mpr hr₁_lt
    have h1 : 0 < (r₁⁻¹ - ‖a‖) / (1 - ‖a‖ * r₁⁻¹) :=
      div_pos (sub_pos.mpr ((ha.trans hr₁_lt).trans hr₁_inv_gt)) (sub_pos.mpr har)
    have h2 : 0 < (r₁⁻¹ - ‖b‖) / (1 - ‖b‖ * r₁⁻¹) :=
      div_pos (sub_pos.mpr ((hb.trans hr₁_lt).trans hr₁_inv_gt)) (sub_pos.mpr hbr)
    exact add_pos_of_pos_of_nonneg (mul_pos h1 h2) (norm_nonneg c)
  let r₂ := (max M_in m_out⁻¹ + r₁) / 2
  have hr₂_gt : max M_in m_out⁻¹ < r₂ := by dsimp only [r₂]; linarith [max_lt hc_in hm_out_inv]
  have hr₂_lt : r₂ < r₁ := by dsimp only [r₂]; linarith [max_lt hc_in hm_out_inv]
  have hr₂_pos : 0 < r₂ :=
    (inv_pos.mpr hm_out_pos).trans ((le_max_right M_in m_out⁻¹).trans_lt hr₂_gt)
  let bound₃ := min m_in (min r₂ M_out⁻¹)
  have hbound₃_pos : 0 < bound₃ := lt_min hm_in_pos (lt_min hr₂_pos (inv_pos.mpr hM_out_pos))
  let r₃ := bound₃ / 2
  have hr₃_pos : 0 < r₃ := half_pos hbound₃_pos
  have hr₃_lt : r₃ < bound₃ := half_lt_self hbound₃_pos
  have hr₃₂ : r₃ < r₂ := hr₃_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hin_lo : r₃ < m_in := hr₃_lt.trans_le (min_le_left _ _)
  have hin_hi : M_in < r₂ := (le_max_left M_in m_out⁻¹).trans_lt hr₂_gt
  have hout_lo : r₂⁻¹ < m_out := by
    simpa [inv_inv] using
      inv_strictAnti₀ (inv_pos.mpr hm_out_pos) ((le_max_right M_in m_out⁻¹).trans_lt hr₂_gt)
  have hout_hi : M_out < r₃⁻¹ := by
    simpa [inv_inv] using
      inv_strictAnti₀ hr₃_pos (hr₃_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨r₂, r₃, isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap_of_bounds
    hr₃_pos hr₃₂ hr₂_lt hr₁_lt ha hb hin_lo hin_hi hout_lo hout_hi⟩

/-- For the quadratic family $z \mapsto z^2 + c = \mathrm{blaschkePerturbMap}\ 0\ 0\ c\ z$
(Section 3.2, Footnote 2), every $c \in \mathbb{C}$ with $\lVert c \rVert < 1 / 4$ gives a
nonvanishing holomorphically expansive map on $A_{1/2}$. -/
theorem exists_isNonvanishingHolomorphicallyExpansive_quadratic_half {c : ℂ} (hc : ‖c‖ < 1 / 4) :
    ∃ r₂ r₃ : ℝ,
      IsNonvanishingHolomorphicallyExpansive (blaschkePerturbMap 0 0 c) (1 / 2) r₂ r₃ := by
  refine exists_isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith

/-- Every $c \in \mathbb{C}$ with $\lVert c \rVert < 1 / 4$ lies in the main hyperbolic cardioid
$\{c \in \mathbb{C} \mid \exists w \in \mathbb{C},\; w^2 = 1 - 4c \wedge \lVert 1 - w \rVert < 1\}$
of the quadratic family (Section 3.2, Footnote 2). -/
theorem exists_sq_sub_one_norm_lt_one_of_norm_lt_quarter {c : ℂ} (hc : ‖c‖ < 1 / 4) :
    ∃ w : ℂ, w ^ 2 = 1 - 4 * c ∧ ‖1 - w‖ < 1 := by
  obtain ⟨u, hu⟩ := Complex.isSquare (1 - 4 * c)
  have hprod : ‖1 - u‖ * ‖1 + u‖ < 1 := by
    rw [← norm_mul, show (1 - u) * (1 + u) = 1 - u * u by ring, ← hu,
      show 1 - (1 - 4 * c) = (4 : ℂ) * c by ring, norm_mul,
      show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    linarith
  by_cases h1 : ‖1 - u‖ < 1
  · exact ⟨u, by rw [sq, ← hu], h1⟩
  · have h1ge : 1 ≤ ‖1 - u‖ := not_lt.mp h1
    have h2 : ‖1 - (-u)‖ < 1 := by
      rw [sub_neg_eq_add]
      by_contra hge
      have hge' : 1 ≤ ‖1 + u‖ := not_lt.mp hge
      have : 1 ≤ ‖1 - u‖ * ‖1 + u‖ := one_le_mul_of_one_le_of_one_le h1ge hge'
      linarith
    exact ⟨-u, by rw [sq, neg_mul_neg, ← hu], h2⟩

end NonCirclePreservingCriteria

/-! ### 5. Concrete Non-Degenerate `c ≠ 0` Witnesses and Section 3.2 Quasicircle -/

section NonCirclePreservingWitnesses

/-- Non-degenerate quadratic non-circle-preserving witness $\tau(z) = z^2 + 1 / 8$:
fails unit-circle invariance, is nonvanishing holomorphically $(2/5, 1/10)$-expansive on
$A_{1/2}$, and satisfies $\log(r_2 r_3) / \log(r_1) < 5$. -/
theorem witness_quadratic_eighth :
    ¬ Set.MapsTo (blaschkePerturbMap 0 0 (1 / 8))
        (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) ∧
      IsNonvanishingHolomorphicallyExpansive
        (blaschkePerturbMap 0 0 (1 / 8)) (1 / 2) (2 / 5) (1 / 10) ∧
      Real.log ((2 / 5 : ℝ) * (1 / 10)) / Real.log (1 / 2) < 5 := by
  have hnot : ¬ Set.MapsTo (blaschkePerturbMap 0 0 (1 / 8))
      (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
    intro hmaps
    have h1 := hmaps (by simp : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
    rw [mem_sphere_zero_iff_norm, blaschkePerturbMap_zero_zero] at h1
    norm_num at h1
  have hnorm_c : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  have hexp : IsNonvanishingHolomorphicallyExpansive
      (blaschkePerturbMap 0 0 (1 / 8)) (1 / 2) (2 / 5) (1 / 10) := by
    refine isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap_of_bounds
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
    · rw [hnorm_c]; norm_num
  have hlog : Real.log ((2 / 5 : ℝ) * (1 / 10)) / Real.log (1 / 2) < 5 := by
    have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlt : 5 * Real.log (1 / 2 : ℝ) < Real.log ((2 / 5 : ℝ) * (1 / 10)) := by
      simpa [Real.log_pow] using Real.log_lt_log (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) ^ 5)
        (by norm_num : (1 / 2 : ℝ) ^ 5 < (2 / 5 : ℝ) * (1 / 10))
    exact (div_lt_iff_of_neg hlog_neg).mpr hlt
  exact ⟨hnot, hexp, hlog⟩

/-- Non-degenerate Blaschke perturbation witness with all three parameters $a, b, c \ne 0$:
$a = 1 / 20 + (1 / 20) i$, $b = 1 / 20$, $c = 1 / 10$ fails unit-circle invariance and is
nonvanishing holomorphically $(9 / 20, 1 / 10)$-expansive on $A_{1/2}$. -/
theorem witness_blaschke_nonzero_perturb :
    let a : ℂ := 1 / 20 + (1 / 20 : ℝ) * Complex.I
    let b : ℂ := 1 / 20
    let c : ℂ := 1 / 10
    ¬ Set.MapsTo (blaschkePerturbMap a b c) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) ∧
      IsNonvanishingHolomorphicallyExpansive
        (blaschkePerturbMap a b c) (1 / 2) (9 / 20) (1 / 10) := by
  intro a b c
  have ha_sq : ‖a‖ ^ 2 = 1 / 200 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hare : a.re = 1 / 20 := by simp [a]
    have haim : a.im = 1 / 20 := by simp [a]
    rw [hare, haim]
    norm_num
  have ha_lo : 7 / 100 < ‖a‖ := by
    have hsq : (7 / 100 : ℝ) ^ 2 < ‖a‖ ^ 2 := by rw [ha_sq]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  have ha_ub : ‖a‖ < 71 / 1000 := by
    have hsq : ‖a‖ ^ 2 < (71 / 1000 : ℝ) ^ 2 := by rw [ha_sq]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hb_eq : ‖b‖ = 1 / 20 := by
    rw [show b = ((1 / 20 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hc_eq : ‖c‖ = 1 / 10 := by
    rw [show c = ((1 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have ha1 : ‖a‖ < 1 := ha_ub.trans (by norm_num)
  have hb1 : ‖b‖ < 1 := by rw [hb_eq]; norm_num
  have hc0 : c ≠ 0 := by dsimp only [c]; norm_num
  refine ⟨not_mapsTo_sphere_blaschkePerturbMap_of_ne_zero ha1 hb1 hc0, ?_⟩
  refine isNonvanishingHolomorphicallyExpansive_blaschkePerturbMap_of_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ha_ub.trans (by norm_num)) (by rw [hb_eq]; norm_num) ?_ ?_ ?_ ?_
  · rw [hb_eq, hc_eq]
    have hden : 0 < 1 - ‖a‖ * (1 / 2) := by nlinarith [norm_nonneg a]
    have hlo : 44 / 100 ≤ (1 / 2 - ‖a‖) / (1 - ‖a‖ * (1 / 2)) := by
      rw [le_div_iff₀ hden]; nlinarith [ha_ub]
    have hnum :
        (1 / 10 : ℝ) < (44 / 100) * ((1 / 2 - 1 / 20) / (1 - 1 / 20 * (1 / 2))) - 1 / 10 := by
      norm_num
    nlinarith
  · rw [hb_eq, hc_eq]
    have hden : 0 < 1 + ‖a‖ * (1 / 2) := by nlinarith [norm_nonneg a]
    have hhi : (1 / 2 + ‖a‖) / (1 + ‖a‖ * (1 / 2)) < 6 / 10 := by
      rw [div_lt_iff₀ hden]; nlinarith [ha_ub]
    have hnum : (6 / 10 : ℝ) * ((1 / 2 + 1 / 20) / (1 + 1 / 20 * (1 / 2))) + 1 / 10 < 9 / 20 := by
      norm_num
    nlinarith
  · rw [hb_eq, hc_eq]
    have hden : 0 < 1 + ‖a‖ * (1 / 2 : ℝ)⁻¹ := by positivity
    have hlo : 17 / 10 < ((1 / 2 : ℝ)⁻¹ + ‖a‖) / (1 + ‖a‖ * (1 / 2 : ℝ)⁻¹) := by
      rw [lt_div_iff₀ hden]; nlinarith [ha_ub]
    have hnum : (9 / 20 : ℝ)⁻¹ <
        (17 / 10) * (((1 / 2 : ℝ)⁻¹ + 1 / 20) / (1 + (1 / 20 : ℝ) * (1 / 2 : ℝ)⁻¹)) - 1 / 10 := by
      norm_num
    nlinarith
  · rw [hb_eq, hc_eq]
    have hden : 0 < 1 - ‖a‖ * (1 / 2 : ℝ)⁻¹ := by nlinarith [ha_ub]
    have hhi : ((1 / 2 : ℝ)⁻¹ - ‖a‖) / (1 - ‖a‖ * (1 / 2 : ℝ)⁻¹) < 25 / 10 := by
      rw [div_lt_iff₀ hden]; nlinarith [ha_ub]
    have hnum : (25 / 10 : ℝ) *
        (((1 / 2 : ℝ)⁻¹ - 1 / 20) / (1 - (1 / 20 : ℝ) * (1 / 2 : ℝ)⁻¹)) + 1 / 10 <
        (1 / 10 : ℝ)⁻¹ := by
      norm_num
    have h0 : 0 ≤ (1 / 2 : ℝ)⁻¹ - ‖a‖ := by nlinarith [ha_ub]
    nlinarith

private lemma quadForm_pos_of_posDef {m00 m01 m02 m11 m12 m22 x y : ℝ}
    (h1 : 0 < m00)
    (h2 : 0 < m00 * m11 - m01 ^ 2)
    (h3 : 0 < m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
        m02 * (m01 * m12 - m11 * m02)) :
    0 < m00 + 2 * m01 * x + 2 * m02 * y + m11 * x ^ 2 + 2 * m12 * x * y + m22 * y ^ 2 := by
  set d2 := m00 * m11 - m01 ^ 2
  set det3 := m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
    m02 * (m01 * m12 - m11 * m02)
  have hid :
      m00 * d2 *
          (m00 + 2 * m01 * x + 2 * m02 * y + m11 * x ^ 2 + 2 * m12 * x * y + m22 * y ^ 2) =
        d2 * (m00 + m01 * x + m02 * y) ^ 2 +
          (d2 * x + (m00 * m12 - m01 * m02) * y) ^ 2 +
          m00 * det3 * y ^ 2 := by
    dsimp only [d2, det3]; ring
  set s1 := d2 * (m00 + m01 * x + m02 * y) ^ 2
  set s2 := (d2 * x + (m00 * m12 - m01 * m02) * y) ^ 2
  set s3 := m00 * det3 * y ^ 2
  have hs1 : 0 ≤ s1 := mul_nonneg h2.le (sq_nonneg _)
  have hs2 : 0 ≤ s2 := sq_nonneg _
  have hs3 : 0 ≤ s3 := mul_nonneg (mul_nonneg h1.le h3.le) (sq_nonneg _)
  have hrhs : 0 < s1 + s2 + s3 := by
    by_contra hle
    have hsum0 : s1 + s2 + s3 = 0 := le_antisymm (not_lt.mp hle) (by linarith)
    have hs3_0 : s3 = 0 := by linarith
    have hs2_0 : s2 = 0 := by linarith
    have hs1_0 : s1 = 0 := by linarith
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp hs3_0 with hc | hy
      · exact absurd hc (mul_pos h1 h3).ne'
      · exact sq_eq_zero_iff.mp hy
    have hx0 : x = 0 := by
      have hlin := sq_eq_zero_iff.mp hs2_0
      rw [hy0, mul_zero, add_zero] at hlin
      rcases mul_eq_zero.mp hlin with hd | hx
      · exact absurd hd h2.ne'
      · exact hx
    rcases mul_eq_zero.mp hs1_0 with hd | hlin
    · exact absurd hd h2.ne'
    · rw [hx0, hy0, mul_zero, mul_zero, add_zero, add_zero] at hlin
      exact absurd (sq_eq_zero_iff.mp hlin) h1.ne'
  rw [← hid] at hrhs
  exact pos_of_mul_pos_right hrhs (mul_pos h1 h2).le

private lemma normSq_quad_unit {p2 p1 p0 u : ℂ} (hu : ‖u‖ = 1) :
    Complex.normSq (p2 * u ^ 2 + p1 * u + p0) =
      (Complex.normSq p2 + Complex.normSq p1 + Complex.normSq p0) +
        2 * ((p2 * starRingEnd ℂ p1 + p1 * starRingEnd ℂ p0).re * u.re -
          (p2 * starRingEnd ℂ p1 + p1 * starRingEnd ℂ p0).im * u.im) +
        2 * ((p2 * starRingEnd ℂ p0).re * (u.re ^ 2 - u.im ^ 2) -
          (p2 * starRingEnd ℂ p0).im * (2 * u.re * u.im)) := by
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  set W := p2 * u ^ 2 + p1 * u + p0
  have hre : Complex.normSq W = (W * starRingEnd ℂ W).re := by
    have hmul : ((Complex.normSq W : ℝ) : ℂ) = W * starRingEnd ℂ W := by rw [Complex.mul_conj]
    simpa using congrArg Complex.re hmul
  have hu_re_sq : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hu_im_sq : (u ^ 2).im = 2 * u.re * u.im := by rw [sq, Complex.mul_im]; ring
  have hW_expand :
      W * starRingEnd ℂ W =
        p2 * starRingEnd ℂ p2 + p1 * starRingEnd ℂ p1 + p0 * starRingEnd ℂ p0 +
          ((p2 * starRingEnd ℂ p1 + p1 * starRingEnd ℂ p0) * u +
            starRingEnd ℂ ((p2 * starRingEnd ℂ p1 + p1 * starRingEnd ℂ p0) * u)) +
          ((p2 * starRingEnd ℂ p0) * u ^ 2 +
            starRingEnd ℂ ((p2 * starRingEnd ℂ p0) * u ^ 2)) := by
    dsimp only [W]
    simp only [map_add, map_mul, map_pow, RingHomCompTriple.comp_apply]
    linear_combination
      (p2 * starRingEnd ℂ p2 * (u * starRingEnd ℂ u + 1) +
        p1 * starRingEnd ℂ p1 + p2 * starRingEnd ℂ p1 * u +
        p1 * starRingEnd ℂ p2 * starRingEnd ℂ u) * hu_conj
  have hre_self : ∀ w : ℂ, (w * starRingEnd ℂ w).re = Complex.normSq w := fun w ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re]
  have hre_conj : ∀ w : ℂ, (w + starRingEnd ℂ w).re = 2 * w.re := fun w ↦ by
    rw [Complex.add_re, Complex.conj_re]; ring
  rw [hre, hW_expand]
  simp only [Complex.add_re, hre_self, hre_conj, Complex.mul_re, hu_re_sq, hu_im_sq]

private lemma normSq_lt_of_quad_posDef {p2 p1 p0 q2 q1 q0 : ℂ} {lam m00 m01 m02 m11 m12 m22 : ℝ}
    (hm00 :
      (Complex.normSq q2 + Complex.normSq q1 + Complex.normSq q0) -
        (Complex.normSq p2 + Complex.normSq p1 + Complex.normSq p0) + lam = m00)
    (hm01 :
      ((q2 * starRingEnd ℂ q1 + q1 * starRingEnd ℂ q0) -
        (p2 * starRingEnd ℂ p1 + p1 * starRingEnd ℂ p0)).re = m01)
    (hm02 :
      -((q2 * starRingEnd ℂ q1 + q1 * starRingEnd ℂ q0) -
        (p2 * starRingEnd ℂ p1 + p1 * starRingEnd ℂ p0)).im = m02)
    (hm11 : 2 * (q2 * starRingEnd ℂ q0 - p2 * starRingEnd ℂ p0).re - lam = m11)
    (hm12 : -2 * (q2 * starRingEnd ℂ q0 - p2 * starRingEnd ℂ p0).im = m12)
    (hm22 : -2 * (q2 * starRingEnd ℂ q0 - p2 * starRingEnd ℂ p0).re - lam = m22)
    (h1 : 0 < m00)
    (h2 : 0 < m00 * m11 - m01 ^ 2)
    (h3 : 0 < m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
        m02 * (m01 * m12 - m11 * m02))
    {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.normSq (p2 * u ^ 2 + p1 * u + p0) < Complex.normSq (q2 * u ^ 2 + q1 * u + q0) := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hpos := quadForm_pos_of_posDef (x := u.re) (y := u.im) h1 h2 h3
  have hdiff :
      Complex.normSq (q2 * u ^ 2 + q1 * u + q0) - Complex.normSq (p2 * u ^ 2 + p1 * u + p0) =
        m00 + 2 * m01 * u.re + 2 * m02 * u.im + m11 * u.re ^ 2 +
          2 * m12 * u.re * u.im + m22 * u.im ^ 2 := by
    rw [normSq_quad_unit hu, normSq_quad_unit hu, ← hm00, ← hm01, ← hm02, ← hm11, ← hm12, ← hm22]
    simp only [Complex.sub_re, Complex.sub_im]
    linear_combination lam * hu2
  linarith

private lemma norm_sub_norm_le_blaschkePerturbMap (a b c z : ℂ) :
    ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ - ‖c‖ ≤
      ‖blaschkePerturbMap a b c z‖ := by
  rw [blaschkePerturbMap_apply,
    show Complex.blaschkeFactor a z * Complex.blaschkeFactor b z + c =
      Complex.blaschkeFactor a z * Complex.blaschkeFactor b z - (-c) by ring]
  simpa only [norm_neg] using
    norm_sub_norm_le (Complex.blaschkeFactor a z * Complex.blaschkeFactor b z) (-c)

/-- Section 3.2 exact quasicircle witness: for $a = 11/100 + (25/100) i$, $b = 78/1000$,
$c = 164/1000$, the map `blaschkePerturbMap a b c` fails unit-circle invariance and is
nonvanishing holomorphically $(553/1000, 1/50)$-expansive on $A_{554/1000}$. -/
theorem witness_section32_quasicircle :
    let a : ℂ := ((11 / 100 : ℝ) : ℂ) + ((25 / 100 : ℝ) : ℂ) * Complex.I
    let b : ℂ := ((78 / 1000 : ℝ) : ℂ)
    let c : ℂ := ((164 / 1000 : ℝ) : ℂ)
    ¬ Set.MapsTo (blaschkePerturbMap a b c) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) ∧
      IsNonvanishingHolomorphicallyExpansive
        (blaschkePerturbMap a b c) (554 / 1000) (553 / 1000) (1 / 50) := by
  intro a b c
  have ha_sq : ‖a‖ ^ 2 = 746 / 10000 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hare : a.re = 11 / 100 := by simp [a]
    have haim : a.im = 25 / 100 := by simp [a]
    rw [hare, haim]; norm_num
  have ha_ub : ‖a‖ < 274 / 1000 := by
    have hsq : ‖a‖ ^ 2 < (274 / 1000 : ℝ) ^ 2 := by rw [ha_sq]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hb_eq : ‖b‖ = 78 / 1000 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hc_eq : ‖c‖ = 164 / 1000 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hr₁_pos : (0 : ℝ) < 554 / 1000 := by norm_num
  have hr₁_lt : (554 / 1000 : ℝ) < 1 := by norm_num
  have ha_r1 : ‖a‖ < 554 / 1000 := ha_ub.trans (by norm_num)
  have hb_r1 : ‖b‖ < 554 / 1000 := by rw [hb_eq]; norm_num
  have ha1 : ‖a‖ < 1 := ha_r1.trans hr₁_lt
  have hb1 : ‖b‖ < 1 := hb_r1.trans hr₁_lt
  have hc0 : c ≠ 0 := by dsimp only [c]; norm_num
  have han : AnalyticOnNhd ℂ (blaschkePerturbMap a b c)
      (Complex.closedAnnulus (554 / 1000) (554 / 1000)⁻¹) :=
    analyticOnNhd_blaschkePerturbMap_closedAnnulus c hr₁_pos ha_r1 hb_r1
  have hnonvan_cl : ∀ z ∈ Complex.closedAnnulus (554 / 1000) (554 / 1000)⁻¹,
      blaschkePerturbMap a b c z ≠ 0 := by
    intro z hz
    have hba := le_norm_blaschkeFactor_of_mem_closedAnnulus ha_r1 hr₁_lt hz
    have hbb := le_norm_blaschkeFactor_of_mem_closedAnnulus hb_r1 hr₁_lt hz
    have ha_den : 0 < 1 - ‖a‖ * (554 / 1000) := by nlinarith [norm_nonneg a]
    have ha_ge : (280 / 1000 : ℝ) / (1 - (274 / 1000) * (554 / 1000)) ≤
        (554 / 1000 - ‖a‖) / (1 - ‖a‖ * (554 / 1000)) := by
      have hd : 0 < 1 - (274 / 1000 : ℝ) * (554 / 1000) := by norm_num
      rw [div_le_div_iff₀ hd ha_den]; nlinarith [ha_ub]
    have hb_ge : (554 / 1000 - ‖b‖) / (1 - ‖b‖ * (554 / 1000)) =
        (476 / 1000 : ℝ) / (1 - (78 / 1000) * (554 / 1000)) := by
      rw [hb_eq]; norm_num
    have hprod_lo : ((280 / 1000 : ℝ) / (1 - (274 / 1000) * (554 / 1000))) *
        ((476 / 1000 : ℝ) / (1 - (78 / 1000) * (554 / 1000))) ≤
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ := by
      rw [norm_mul]
      exact mul_le_mul (ha_ge.trans hba) (hb_ge ▸ hbb) (by norm_num) (norm_nonneg _)
    have hrev := norm_sub_norm_le_blaschkePerturbMap a b c z
    have hnum : (164 / 1000 : ℝ) <
        ((280 / 1000 : ℝ) / (1 - (274 / 1000) * (554 / 1000))) *
          ((476 / 1000 : ℝ) / (1 - (78 / 1000) * (554 / 1000))) := by norm_num
    exact norm_pos_iff.mp (by rw [hc_eq] at hrev; linarith)
  have houter : ∀ z ∈ Metric.sphere (0 : ℂ) (554 / 1000 : ℝ)⁻¹,
      (553 / 1000 : ℝ)⁻¹ < ‖blaschkePerturbMap a b c z‖ ∧
        ‖blaschkePerturbMap a b c z‖ < (1 / 50 : ℝ)⁻¹ := by
    intro z hz
    have hz1 : ‖z‖ = (554 / 1000 : ℝ)⁻¹ := mem_sphere_zero_iff_norm.mp hz
    have hR1 : (1 : ℝ) ≤ (554 / 1000 : ℝ)⁻¹ := by norm_num
    have haR : ‖a‖ * (554 / 1000 : ℝ)⁻¹ < 1 := by nlinarith [ha_ub]
    have hbR : ‖b‖ * (554 / 1000 : ℝ)⁻¹ < 1 := by rw [hb_eq]; norm_num
    have hba_lo := le_norm_blaschkeFactor_of_one_le_norm ha1 hR1 haR hz1
    have hbb_lo := le_norm_blaschkeFactor_of_one_le_norm hb1 hR1 hbR hz1
    have hba_hi := norm_blaschkeFactor_le_of_one_le_norm ha1 hR1 haR hz1
    have hbb_hi := norm_blaschkeFactor_le_of_one_le_norm hb1 hR1 hbR hz1
    have hba_lo' :
        ((554 / 1000 : ℝ)⁻¹ + 274 / 1000) / (1 + (274 / 1000 : ℝ) * (554 / 1000)⁻¹) ≤
          ‖Complex.blaschkeFactor a z‖ := by
      have hd1 : 0 < 1 + (274 / 1000 : ℝ) * (554 / 1000)⁻¹ := by norm_num
      have hd2 : 0 < 1 + ‖a‖ * (554 / 1000 : ℝ)⁻¹ := by positivity
      have hcmp :
          ((554 / 1000 : ℝ)⁻¹ + 274 / 1000) / (1 + (274 / 1000 : ℝ) * (554 / 1000)⁻¹) ≤
            ((554 / 1000 : ℝ)⁻¹ + ‖a‖) / (1 + ‖a‖ * (554 / 1000)⁻¹) := by
        rw [div_le_div_iff₀ hd1 hd2]; nlinarith [ha_ub]
      exact hcmp.trans hba_lo
    have hba_hi' :
        ‖Complex.blaschkeFactor a z‖ ≤
          ((554 / 1000 : ℝ)⁻¹ - 274 / 1000) / (1 - (274 / 1000 : ℝ) * (554 / 1000)⁻¹) := by
      have hd1 : 0 < 1 - ‖a‖ * (554 / 1000 : ℝ)⁻¹ := sub_pos.mpr haR
      have hd2 : 0 < 1 - (274 / 1000 : ℝ) * (554 / 1000)⁻¹ := by norm_num
      have hcmp :
          ((554 / 1000 : ℝ)⁻¹ - ‖a‖) / (1 - ‖a‖ * (554 / 1000)⁻¹) ≤
            ((554 / 1000 : ℝ)⁻¹ - 274 / 1000) / (1 - (274 / 1000 : ℝ) * (554 / 1000)⁻¹) := by
        rw [div_le_div_iff₀ hd1 hd2]; nlinarith [ha_ub]
      exact hba_hi.trans hcmp
    have hprod_lo :
        (((554 / 1000 : ℝ)⁻¹ + 274 / 1000) / (1 + (274 / 1000 : ℝ) * (554 / 1000)⁻¹)) *
            (((554 / 1000 : ℝ)⁻¹ + 78 / 1000) / (1 + (78 / 1000 : ℝ) * (554 / 1000)⁻¹)) ≤
          ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ := by
      rw [norm_mul, hb_eq] at *
      exact mul_le_mul hba_lo' hbb_lo (by norm_num) (norm_nonneg _)
    have hprod_hi :
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ ≤
          (((554 / 1000 : ℝ)⁻¹ - 274 / 1000) / (1 - (274 / 1000 : ℝ) * (554 / 1000)⁻¹)) *
            (((554 / 1000 : ℝ)⁻¹ - 78 / 1000) / (1 - (78 / 1000 : ℝ) * (554 / 1000)⁻¹)) := by
      rw [norm_mul, hb_eq] at *
      exact mul_le_mul hba_hi' hbb_hi (norm_nonneg _) (by norm_num)
    have hrev := norm_sub_norm_le_blaschkePerturbMap a b c z
    have htri : ‖blaschkePerturbMap a b c z‖ ≤
        ‖Complex.blaschkeFactor a z * Complex.blaschkeFactor b z‖ + ‖c‖ := by
      rw [blaschkePerturbMap_apply]; exact norm_add_le _ _
    have hlo_num : (553 / 1000 : ℝ)⁻¹ <
        (((554 / 1000 : ℝ)⁻¹ + 274 / 1000) / (1 + (274 / 1000 : ℝ) * (554 / 1000)⁻¹)) *
            (((554 / 1000 : ℝ)⁻¹ + 78 / 1000) / (1 + (78 / 1000 : ℝ) * (554 / 1000)⁻¹)) -
          164 / 1000 := by norm_num
    have hhi_num :
        (((554 / 1000 : ℝ)⁻¹ - 274 / 1000) / (1 - (274 / 1000 : ℝ) * (554 / 1000)⁻¹)) *
            (((554 / 1000 : ℝ)⁻¹ - 78 / 1000) / (1 - (78 / 1000 : ℝ) * (554 / 1000)⁻¹)) +
          164 / 1000 < (1 / 50 : ℝ)⁻¹ := by norm_num
    rw [hc_eq] at hrev htri
    exact ⟨by linarith, by linarith⟩
  have hinner : ∀ z ∈ Metric.sphere (0 : ℂ) (554 / 1000 : ℝ),
      (1 / 50 : ℝ) < ‖blaschkePerturbMap a b c z‖ ∧
        ‖blaschkePerturbMap a b c z‖ < 553 / 1000 := by
    intro z hz
    have hz_norm : ‖z‖ = 554 / 1000 := mem_sphere_zero_iff_norm.mp hz
    have hz_cl : z ∈ Complex.closedAnnulus (554 / 1000) (554 / 1000)⁻¹ :=
      Complex.mem_closedAnnulus.mpr ⟨hz_norm.ge, hz_norm.le.trans (by norm_num)⟩
    have hdena : 1 - starRingEnd ℂ a * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_mem_closedAnnulus hr₁_pos ha_r1 hz_cl
    have hdenb : 1 - starRingEnd ℂ b * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_mem_closedAnnulus hr₁_pos hb_r1 hz_cl
    let u : ℂ := ((554 / 1000 : ℝ)⁻¹ : ℂ) * z
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hz_norm]
      norm_num
    have hzu : z = ((554 / 1000 : ℝ) : ℂ) * u := by
      dsimp only [u]; rw [← mul_assoc]; norm_num
    let p2 : ℂ := ((960462086381 / 3125000000000 : ℝ) : ℂ) -
      ((122689671 / 125000000000 : ℝ) : ℂ) * Complex.I
    let p1 : ℂ := ((-3788529 / 31250000 : ℝ) : ℂ) - ((57893 / 500000 : ℝ) : ℂ) * Complex.I
    let p0 : ℂ := ((8629 / 50000 : ℝ) : ℂ) + ((39 / 2000 : ℝ) : ℂ) * Complex.I
    let q2 : ℂ := ((18202957773 / 12500000000000 : ℝ) : ℂ) -
      ((1654814343 / 500000000000 : ℝ) : ℂ) * Complex.I
    let q1 : ℂ := ((-7199507 / 125000000 : ℝ) : ℂ) + ((153181 / 2000000 : ℝ) : ℂ) * Complex.I
    let q0 : ℂ := ((553 / 1000 : ℝ) : ℂ)
    let s2 : ℂ := ((32916741 / 625000000000 : ℝ) : ℂ) -
      ((2992431 / 25000000000 : ℝ) : ℂ) * Complex.I
    let s1 : ℂ := ((-13019 / 6250000 : ℝ) : ℂ) + ((277 / 100000 : ℝ) : ℂ) * Complex.I
    let s0 : ℂ := ((1 / 50 : ℝ) : ℂ)
    let num := (z - a) * (z - b) + c * ((1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ b * z))
    let den := (1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ b * z)
    have hden_ne : den ≠ 0 := mul_ne_zero hdena hdenb
    have hnum_eq : num = p2 * u ^ 2 + p1 * u + p0 := by
      have hp2 : p2 = ((554 / 1000 : ℝ) : ℂ) ^ 2 *
          (1 + c * starRingEnd ℂ a * starRingEnd ℂ b) := by
        apply Complex.ext <;>
        · simp only [p2, a, b, c, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
            Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
            Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, sq]
          norm_num
      have hp1 : p1 = ((554 / 1000 : ℝ) : ℂ) *
          (-(a + b + c * (starRingEnd ℂ a + starRingEnd ℂ b))) := by
        apply Complex.ext <;>
        · simp only [p1, a, b, c, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
            Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.I_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
            Complex.ofReal_im, Complex.I_im]
          norm_num
      have hp0 : p0 = a * b + c := by
        apply Complex.ext <;>
        · simp only [p0, a, b, c, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im]
          norm_num
      rw [hp2, hp1, hp0]; dsimp only [num]; rw [hzu]; ring
    have hq_eq : ((553 / 1000 : ℝ) : ℂ) * den = q2 * u ^ 2 + q1 * u + q0 := by
      have hq2 : q2 = ((553 / 1000 : ℝ) : ℂ) * ((554 / 1000 : ℝ) : ℂ) ^ 2 *
          (starRingEnd ℂ a * starRingEnd ℂ b) := by
        apply Complex.ext <;>
        · simp only [q2, a, b, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
            Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
            Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, sq]
          norm_num
      have hq1 : q1 = ((553 / 1000 : ℝ) : ℂ) * ((554 / 1000 : ℝ) : ℂ) *
          (-(starRingEnd ℂ a + starRingEnd ℂ b)) := by
        apply Complex.ext <;>
        · simp only [q1, a, b, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
            Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.I_re, Complex.add_im, Complex.mul_im, Complex.neg_im,
            Complex.ofReal_im, Complex.I_im]
          norm_num
      rw [hq2, hq1]; dsimp only [den, q0]; rw [hzu]; ring
    have hs_eq : ((1 / 50 : ℝ) : ℂ) * den = s2 * u ^ 2 + s1 * u + s0 := by
      have hs2 : s2 = ((1 / 50 : ℝ) : ℂ) * ((554 / 1000 : ℝ) : ℂ) ^ 2 *
          (starRingEnd ℂ a * starRingEnd ℂ b) := by
        apply Complex.ext <;>
        · simp only [s2, a, b, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
            Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
            Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, sq]
          norm_num
      have hs1 : s1 = ((1 / 50 : ℝ) : ℂ) * ((554 / 1000 : ℝ) : ℂ) *
          (-(starRingEnd ℂ a + starRingEnd ℂ b)) := by
        apply Complex.ext <;>
        · simp only [s1, a, b, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
            Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
            Complex.I_re, Complex.add_im, Complex.mul_im, Complex.neg_im,
            Complex.ofReal_im, Complex.I_im]
          norm_num
      rw [hs2, hs1]; dsimp only [den, s0]; rw [hzu]; ring
    have hτ_eq : blaschkePerturbMap a b c z = num / den := by
      dsimp only [num, den]
      rw [blaschkePerturbMap_apply, Complex.blaschkeFactor_def, Complex.blaschkeFactor_def,
        div_mul_div_comm, div_add' _ _ _ hden_ne]
    have hhi_sq : Complex.normSq num < Complex.normSq (((553 / 1000 : ℝ) : ℂ) * den) := by
      rw [hnum_eq, hq_eq]
      refine normSq_lt_of_quad_posDef (lam := -133 / 1000)
        (m00 := 2287022068461802611952789 / 78125000000000000000000000)
        (m01 := 87935197134872933371 / 3125000000000000000000)
        (m02 := -3043295940620022909 / 125000000000000000000)
        (m11 := 4463232325909677 / 156250000000000000)
        (m12 := -54155612787861 / 6250000000000000)
        (m22 := 37099267674090323 / 156250000000000000)
        ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) hu
      all_goals
      · simp only [p2, p1, p0, q2, q1, q0, Complex.normSq_apply, map_add, map_sub, map_mul,
          Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.neg_re, Complex.ofReal_re, Complex.I_re, Complex.add_im, Complex.sub_im,
          Complex.mul_im, Complex.neg_im, Complex.ofReal_im, Complex.I_im]; norm_num
    have hlo_sq : Complex.normSq (((1 / 50 : ℝ) : ℂ) * den) < Complex.normSq num := by
      rw [hnum_eq, hs_eq]
      refine normSq_lt_of_quad_posDef (lam := -123 / 1000)
        (m00 := 17895247247907028549071 / 610351562500000000000000)
        (m01 := -5887220662566337199 / 97656250000000000000)
        (m02 := -70436574984570879 / 3906250000000000000)
        (m11 := 2236755899868253 / 9765625000000000) (m12 := 19250874192459 / 1562500000000000)
        (m22 := 165587850131747 / 9765625000000000)
        ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) hu
      all_goals
      · simp only [p2, p1, p0, s2, s1, s0, Complex.normSq_apply, map_add, map_sub, map_mul,
          Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.neg_re, Complex.ofReal_re, Complex.I_re, Complex.add_im, Complex.sub_im,
          Complex.mul_im, Complex.neg_im, Complex.ofReal_im, Complex.I_im]; norm_num
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)] at hhi_sq hlo_sq
    have hhi_norm : ‖num‖ < (553 / 1000 : ℝ) * ‖den‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hhi_sq
    have hlo_norm : (1 / 50 : ℝ) * ‖den‖ < ‖num‖ :=
      (sq_lt_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)).mp hlo_sq
    have hden_pos : 0 < ‖den‖ := norm_pos_iff.mpr hden_ne
    rw [hτ_eq, norm_div]
    exact ⟨(lt_div_iff₀ hden_pos).mpr hlo_norm, (div_lt_iff₀ hden_pos).mpr hhi_norm⟩
  exact ⟨not_mapsTo_sphere_blaschkePerturbMap_of_ne_zero ha1 hb1 hc0,
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, han, Or.inl ⟨hinner, houter⟩⟩,
      fun z hz ↦ hnonvan_cl z (Complex.openAnnulus_symm_subset_closedAnnulus (554 / 1000) hz)⟩⟩

end NonCirclePreservingWitnesses
end Papers.arxiv_2308_01467
