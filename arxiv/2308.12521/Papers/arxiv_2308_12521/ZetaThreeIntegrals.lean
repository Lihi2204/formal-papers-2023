module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integral Representations for the $\zeta(3)$ Base Integral

This module defines the inverse hyperbolic secant `asech` and proves the unconditional chain of
integral transformations relating the fundamental exponential-rational integral
$$\int_{-\infty}^{+\infty} \frac{e^u (e^u - 1)}{(e^u + 1)^3 u}\,du$$
to its hyperbolic derivative, inverse hyperbolic secant, logarithmic, Fubini double-integral,
Beta/Gamma reflection, and trigonometric sine representations:

- `asech`, `asech_def`, `asech_eq_log`, `asech_one`, `asech_pos_of_mem_Ioo`;
- evenness reduction to $(0, \infty)$ and integrability (`integrable_base_integrand`,
  `integral_base_eq_two_mul_Ioi`);
- the $\mathrm{sech}^2$ derivative and $\sinh / \cosh^3$ representations
  (`deriv_sech_sq`, `two_pi_sq_div_seven_integral_base_eq_deriv_sech_sq`,
  `two_pi_sq_div_seven_integral_base_eq_explicit_sinh_cosh`);
- the $\mathrm{asech}$ integral representation on $[0, 1]$
  (`two_pi_sq_div_seven_integral_base_eq_asech`);
- the logarithmic representation on $(0, \infty)$
  (`two_pi_sq_div_seven_integral_base_eq_log`);
- the Tonelli/Fubini double-integral representation (`integral_Ioi_log_eq_double_integral`,
  `two_pi_sq_div_seven_integral_base_eq_double_integral`);
- the Beta/Gamma evaluation and $\sin x$ integral on $[0, \pi]$ (`beta_integral_eval`,
  `two_pi_sq_div_seven_integral_base_eq_sin_integral`).

## Source correspondence

Formalizes the integral transformation chain of
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`), Section 2, Corollary 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_12521

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Inverse hyperbolic secant and `sech²` derivative -/

/-- The inverse hyperbolic secant function $\mathrm{asech}(u) = \mathrm{arcosh}(u^{-1})$. -/
noncomputable def asech (u : ℝ) : ℝ :=
  Real.arcosh u⁻¹

/-- Definitional unfolding of `asech`. -/
theorem asech_def (u : ℝ) : asech u = Real.arcosh u⁻¹ := by rfl

/-- Evaluation of `asech` at the right endpoint `1`. -/
@[simp]
theorem asech_one : asech 1 = 0 := by
  rw [asech_def, inv_one, Real.arcosh_one]

/-- Logarithmic formula for `asech` on `(0, 1]`. -/
theorem asech_eq_log {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    asech u = Real.log (1 / u + √(1 / u ^ 2 - 1)) := by
  have h1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).mpr hu.2
  rw [asech_def, ← Real.log_exp (Real.arcosh u⁻¹), Real.exp_arcosh h1, one_div, one_div,
    inv_pow]

/-- Strict positivity of `asech` on `(0, 1)`. -/
theorem asech_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < asech u := by
  rw [asech_def]
  exact Real.arcosh_pos (Real.one_lt_inv_of_mem_Ioo hu)

/-- Nonnegativity of `asech` on `(0, 1]`. -/
theorem asech_nonneg_of_mem_Ioc {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ asech u := by
  rw [asech_def]
  exact Real.arcosh_nonneg ((one_le_inv₀ hu.1).mpr hu.2)

/-- Left-inverse identity `asech (cosh v)⁻¹ = v` for `0 ≤ v`. -/
theorem asech_inv_cosh {v : ℝ} (hv : 0 ≤ v) : asech (Real.cosh v)⁻¹ = v := by
  rw [asech_def, inv_inv, Real.arcosh_cosh hv]

/-- Right-inverse identity `(cosh (asech u))⁻¹ = u` for `u ∈ (0, 1]`. -/
theorem cosh_inv_asech {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (Real.cosh (asech u))⁻¹ = u := by
  rw [asech_def, Real.cosh_arcosh ((one_le_inv₀ hu.1).mpr hu.2), inv_inv]

private lemma hasDerivAt_sech (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹) (-Real.sinh u / Real.cosh u ^ 2) u := by
  simpa [neg_div, Pi.inv_def] using (Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne'

/-- Derivative of $\mathrm{sech}^2(t) = (\cosh t)^{-2}$ on $\mathbb{R}$. -/
theorem deriv_sech_sq (u : ℝ) :
    deriv (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2) u = -2 * Real.sinh u / Real.cosh u ^ 3 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2)
      (2 * (Real.cosh u)⁻¹ ^ (2 - 1) * (-Real.sinh u / Real.cosh u ^ 2)) u :=
    (hasDerivAt_sech u).pow 2
  rw [hd.deriv]
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  simp only [Nat.add_one_sub_one, pow_one]
  field_simp [hcosh]

/-! ### 2. Base integrand: algebraic identities, integrability, and evenness reduction -/

/-- Hyperbolic rewriting of $\frac{e^{2v}(e^{2v}-1)}{(e^{2v}+1)^3}$. -/
theorem exp_mul_exp_sub_one_div_exp_add_one_cube (v : ℝ) :
    Real.exp (2 * v) * (Real.exp (2 * v) - 1) / (Real.exp (2 * v) + 1) ^ 3 =
      Real.sinh v / (4 * Real.cosh v ^ 3) := by
  have hexp : Real.exp v ≠ 0 := Real.exp_ne_zero v
  have h2 : Real.exp (2 * v) = Real.exp v ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hsinh : Real.sinh v = (Real.exp v - (Real.exp v)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hcosh : Real.cosh v = (Real.exp v + (Real.exp v)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  rw [h2, hsinh, hcosh]
  field_simp [hexp]
  ring

private lemma base_integrand_eq_sinh_cosh (u : ℝ) :
    Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      Real.sinh (u / 2) / (4 * Real.cosh (u / 2) ^ 3 * u) := by
  have h1 := exp_mul_exp_sub_one_div_exp_add_one_cube (u / 2)
  have hu2 : 2 * (u / 2) = u := by ring
  rw [hu2] at h1
  rw [div_mul_eq_div_div, h1, ← div_mul_eq_div_div]

/-- Evenness of the base integrand $\frac{e^u (e^u - 1)}{(e^u + 1)^3 u}$ on $\mathbb{R}$. -/
theorem base_integrand_even (u : ℝ) :
    Real.exp (-u) * (Real.exp (-u) - 1) / ((Real.exp (-u) + 1) ^ 3 * (-u)) =
      Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) := by
  rw [base_integrand_eq_sinh_cosh (-u), base_integrand_eq_sinh_cosh u, neg_div,
    Real.sinh_neg, Real.cosh_neg]
  ring

private lemma sinh_div_le_cosh_of_pos_of_le_one {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    Real.sinh v / v ≤ Real.cosh 1 := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hv0
    Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x)
  rw [Real.sinh_zero, sub_zero, sub_zero] at hslope
  rw [← hslope]
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c ≤ 1 := hc.2.le.trans hv1
  exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hc0, abs_of_nonneg zero_le_one]; exact hc1)

private lemma base_integrand_nonneg_of_pos {u : ℝ} (hu : 0 < u) :
    0 ≤ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) := by
  have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu.le
  have hsub : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr hexp1
  positivity

private lemma base_integrand_le_of_mem_Ioc {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 2) :
    ‖Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)‖ ≤ Real.cosh 1 / 8 := by
  have hu0 : 0 < u := hu.1
  have hnn : 0 ≤ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) :=
    base_integrand_nonneg_of_pos hu0
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, base_integrand_eq_sinh_cosh u]
  have hv0 : 0 < u / 2 := by linarith
  have hv1 : u / 2 ≤ 1 := by linarith [hu.2]
  have hsinh : Real.sinh (u / 2) / (u / 2) ≤ Real.cosh 1 :=
    sinh_div_le_cosh_of_pos_of_le_one hv0 hv1
  have hcosh1 : 1 ≤ Real.cosh (u / 2) := Real.one_le_cosh (u / 2)
  have hcosh3 : 1 ≤ Real.cosh (u / 2) ^ 3 := one_le_pow₀ hcosh1
  calc
    Real.sinh (u / 2) / (4 * Real.cosh (u / 2) ^ 3 * u)
      = (Real.sinh (u / 2) / (u / 2)) / (8 * Real.cosh (u / 2) ^ 3) := by
          field_simp [hu0.ne']
          ring
    _ ≤ Real.cosh 1 / (8 * 1) := by
          refine div_le_div₀ (by positivity) hsinh (by positivity) ?_
          linarith
    _ = Real.cosh 1 / 8 := by ring

private lemma base_integrand_le_exp_neg_of_gt_two {u : ℝ} (hu : 2 < u) :
    ‖Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)‖ ≤ Real.exp (-u) := by
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  have hnn : 0 ≤ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) :=
    base_integrand_nonneg_of_pos hu0
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hnum : Real.exp u * (Real.exp u - 1) ≤ Real.exp u * Real.exp u :=
    mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hexp_pos.le
  have hpow : Real.exp u ^ 3 ≤ (Real.exp u + 1) ^ 3 :=
    pow_le_pow_left₀ hexp_pos.le (by linarith) 3
  have hden : Real.exp u ^ 3 ≤ (Real.exp u + 1) ^ 3 * u := by
    calc
      Real.exp u ^ 3 ≤ (Real.exp u + 1) ^ 3 := hpow
      _ = (Real.exp u + 1) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (Real.exp u + 1) ^ 3 * u :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)
      ≤ (Real.exp u * Real.exp u) / (Real.exp u ^ 3) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = Real.exp (-u) := by
          rw [Real.exp_neg]
          field_simp [hexp_pos.ne']

/-- Integrability of the base integrand on `(0, ∞)`. -/
theorem integrableOn_Ioi_base_integrand :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u))
      (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)) volume := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have hIoc : IntegrableOn
      (fun u : ℝ ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u))
      (Set.Ioc 0 2) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ Real.cosh 1 / 8) (Set.Ioc 0 2) :=
      integrableOn_const (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 2)).ne
    refine hconst.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact base_integrand_le_of_mem_Ioc hu
  have hIoi2 : IntegrableOn
      (fun u : ℝ ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u))
      (Set.Ioi 2) := by
    refine (integrableOn_exp_neg_Ioi 2).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact base_integrand_le_exp_neg_of_gt_two hu
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
  exact hIoc.union hIoi2

/-- Global integrability of the base integrand on $\mathbb{R}$. -/
theorem integrable_base_integrand :
    Integrable (fun u : ℝ ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)
  have hIci : IntegrableOn f (Set.Ici 0) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp integrableOn_Ioi_base_integrand
  have hIio : IntegrableOn f (Set.Iio 0) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext u
      simp
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 integrableOn_Ioi_base_integrand
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun u _ ↦ base_integrand_even u) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hIio.union hIci

/-- Evenness reduction of the whole-line integral to $(0, \infty)$. -/
theorem integral_base_eq_two_mul_Ioi :
    (∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)) =
      2 * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)
  have hIci_int : IntegrableOn f (Set.Ici 0) := integrable_base_integrand.integrableOn
  have hIio_int : IntegrableOn f (Set.Iio 0) := integrable_base_integrand.integrableOn
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext u
    simp
  have hIio_eq : ∫ u in Set.Iio (0 : ℝ), f u = ∫ u in Set.Ioi (0 : ℝ), f u := by
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Set.Ioi 0)
    rw [hpre] at hmp
    calc
      ∫ u in Set.Iio (0 : ℝ), f u
        = ∫ u in Set.Iio (0 : ℝ), f (-u) :=
          setIntegral_congr_fun measurableSet_Iio fun u _ ↦ (base_integrand_even u).symm
      _ = ∫ u in Set.Ioi (0 : ℝ), f u := hmp
  calc
    ∫ u : ℝ, f u
      = ∫ u in Set.univ, f u := setIntegral_univ.symm
    _ = ∫ u in Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ), f u := by rw [Set.Iio_union_Ici]
    _ = (∫ u in Set.Iio (0 : ℝ), f u) + ∫ u in Set.Ici (0 : ℝ), f u :=
          setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hIio_int hIci_int
    _ = (∫ u in Set.Ioi (0 : ℝ), f u) + ∫ u in Set.Ioi (0 : ℝ), f u := by
          rw [hIio_eq, integral_Ici_eq_integral_Ioi]
    _ = 2 * ∫ u in Set.Ioi (0 : ℝ), f u := (two_mul _).symm

/-- Strict positivity of the base integral on $\mathbb{R}$. -/
theorem integral_base_pos :
    0 < ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) := by
  rw [integral_base_eq_two_mul_Ioi]
  refine mul_pos zero_lt_two ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ integrableOn_Ioi_base_integrand]
  · have hsupp : Function.support
        (fun u : ℝ ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)) ∩
          Set.Ioi 0 = Set.Ioi 0 := by
      refine Set.inter_eq_right.mpr fun u hu ↦ ?_
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hexp : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu0
      have hpos : 0 < Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) :=
        div_pos (mul_pos (Real.exp_pos u) (sub_pos.mpr hexp)) (by positivity)
      exact hpos.ne'
    rw [hsupp, Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact base_integrand_nonneg_of_pos (mem_Ioi.mp hu)

/-- Rewriting the base integral on $\mathbb{R}$ as
$\frac{1}{2} \int_0^\infty \frac{\sinh u}{u \cosh^3 u}\,du$. -/
theorem integral_base_eq_half_sinh_div_cosh_cube :
    (∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)) =
      (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), Real.sinh u / (Real.cosh u ^ 3 * u) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)
  have hscale : (2 : ℝ) * ∫ v in Set.Ioi (0 : ℝ), f (2 * v) = ∫ u in Set.Ioi (0 : ℝ), f u := by
    simpa [mul_zero, smul_eq_mul] using MeasureTheory.integral_comp_mul_left_Ioi' f 0 zero_lt_two
  have hf2 : ∀ v ∈ Set.Ioi (0 : ℝ),
      f (2 * v) = (1 / 8 : ℝ) * (Real.sinh v / (Real.cosh v ^ 3 * v)) := by
    intro v _
    dsimp [f]
    rw [base_integrand_eq_sinh_cosh (2 * v)]
    have hv : (2 * v) / 2 = v := by ring
    rw [hv]
    ring
  calc
    ∫ u : ℝ, f u
      = 2 * ∫ u in Set.Ioi (0 : ℝ), f u := integral_base_eq_two_mul_Ioi
    _ = 4 * ∫ v in Set.Ioi (0 : ℝ), f (2 * v) := by
          rw [← hscale]
          ring
    _ = 4 * ∫ v in Set.Ioi (0 : ℝ), (1 / 8 : ℝ) * (Real.sinh v / (Real.cosh v ^ 3 * v)) := by
          rw [setIntegral_congr_fun measurableSet_Ioi hf2]
    _ = (1 / 2 : ℝ) * ∫ v in Set.Ioi (0 : ℝ), Real.sinh v / (Real.cosh v ^ 3 * v) := by
          rw [MeasureTheory.integral_const_mul]
          ring

/-- Integrability of $\frac{\sinh u}{u \cosh^3 u}$ on $(0, \infty)$. -/
theorem integrableOn_Ioi_sinh_div_cosh_cube_mul :
    IntegrableOn (fun u : ℝ ↦ Real.sinh u / (Real.cosh u ^ 3 * u)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)
  have himg : (fun v : ℝ ↦ 2 * v) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ by linarith, fun hu ↦ ⟨u / 2, by linarith, by ring⟩⟩
  have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 (Set.Ioi 0) v := by
    intro v _
    simpa using ((hasDerivAt_id v).const_mul (2 : ℝ)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ 2 * t) (Set.Ioi 0) := fun _ _ _ _ h ↦ by linarith
  have hsc : IntegrableOn (fun v : ℝ ↦ |(2 : ℝ)| • f (2 * v)) (Set.Ioi 0) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj, himg]
    exact integrableOn_Ioi_base_integrand
  have hmul : IntegrableOn (fun v : ℝ ↦ 4 * (|(2 : ℝ)| • f (2 * v))) (Set.Ioi 0) :=
    hsc.const_mul 4
  refine hmul.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
  dsimp [f]
  rw [abs_of_pos zero_lt_two, base_integrand_eq_sinh_cosh (2 * v)]
  have hv : (2 * v) / 2 = v := by ring
  rw [hv]
  ring

/-! ### 3. `sech²` derivative and `asech` representations -/

/-- Equivalence between the base integral and the $\sinh u / (u \cosh^3 u)$ integral. -/
theorem two_pi_sq_div_seven_integral_base_eq_pi_sq_div_seven_sinh_cosh :
    (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      (Real.pi ^ 2 / 7) * ∫ u in Set.Ioi (0 : ℝ), Real.sinh u / (Real.cosh u ^ 3 * u) := by
  rw [integral_base_eq_half_sinh_div_cosh_cube]
  ring

/-- Equivalence between the base integral and the explicit $-2 \sinh u / \cosh^3 u$ form. -/
theorem two_pi_sq_div_seven_integral_base_eq_explicit_sinh_cosh :
    (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      -(Real.pi ^ 2 / 14) *
        ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * (-2 * Real.sinh u / Real.cosh u ^ 3) := by
  rw [two_pi_sq_div_seven_integral_base_eq_pi_sq_div_seven_sinh_cosh]
  have hrew : (fun u : ℝ ↦ u⁻¹ * (-2 * Real.sinh u / Real.cosh u ^ 3)) =
      fun u : ℝ ↦ (-2 : ℝ) * (Real.sinh u / (Real.cosh u ^ 3 * u)) := by
    ext u
    ring
  rw [hrew, MeasureTheory.integral_const_mul]
  ring

/-- Equivalence between the base integral and the Stieltjes-derivative $\mathrm{sech}^2$ form. -/
theorem two_pi_sq_div_seven_integral_base_eq_deriv_sech_sq :
    (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      -(Real.pi ^ 2 / 14) *
        ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * deriv (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2) u := by
  rw [two_pi_sq_div_seven_integral_base_eq_explicit_sinh_cosh]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [deriv_sech_sq u]

private lemma image_sech_Ioi :
    (fun v : ℝ ↦ (Real.cosh v)⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext w
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : 1 < Real.cosh v := by
      simpa [Real.cosh_zero] using Real.strictMonoOn_cosh_Ici self_mem_Ici hv.le hv
    exact ⟨inv_pos.mpr (Real.cosh_pos v), inv_lt_one_of_one_lt₀ h1⟩
  · intro hw
    have h1 : 1 < w⁻¹ := Real.one_lt_inv_of_mem_Ioo hw
    refine ⟨Real.arcosh w⁻¹, Real.arcosh_pos h1, ?_⟩
    rw [Real.cosh_arcosh h1.le, inv_inv]

private lemma injOn_sech_Ioi : InjOn (fun v : ℝ ↦ (Real.cosh v)⁻¹) (Set.Ioi (0 : ℝ)) := by
  intro v₁ hv₁ v₂ hv₂ h
  have hc : Real.cosh v₁ = Real.cosh v₂ := inv_injective h
  exact Real.cosh_injOn (mem_Ici.mpr (mem_Ioi.mp hv₁).le)
    (mem_Ici.mpr (mem_Ioi.mp hv₂).le) hc

/-- Change of variables $u = \mathrm{sech}(v)$ identifying
$\int_0^1 \frac{u}{\mathrm{asech}(u)}\,du$ with
$\int_0^\infty \frac{\sinh v}{v \cosh^3 v}\,dv$. -/
theorem integral_interval_div_asech_eq_Ioi_sinh_cosh :
    (∫ u in (0 : ℝ)..1, u / asech u) =
      ∫ v in Set.Ioi (0 : ℝ), Real.sinh v / (Real.cosh v ^ 3 * v) := by
  have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ (Real.cosh t)⁻¹) (-Real.sinh v / Real.cosh v ^ 2)
        (Set.Ioi 0) v :=
    fun v _ ↦ (hasDerivAt_sech v).hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv injOn_sech_Ioi (fun u : ℝ ↦ u / asech u)
  rw [image_sech_Ioi] at hchg
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    hchg]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ ?_)
  have hv0 : 0 < v := mem_Ioi.mp hv
  have hsinh_pos : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv0
  have hcosh_pos : 0 < Real.cosh v := Real.cosh_pos v
  have hneg : -Real.sinh v / Real.cosh v ^ 2 ≤ 0 := by
    have : 0 ≤ Real.sinh v / Real.cosh v ^ 2 := by positivity
    linarith [show -Real.sinh v / Real.cosh v ^ 2 = -(Real.sinh v / Real.cosh v ^ 2) by ring]
  rw [smul_eq_mul, abs_of_nonpos hneg, asech_inv_cosh hv0.le]
  have hsimp : -(-Real.sinh v / Real.cosh v ^ 2) * ((Real.cosh v)⁻¹ / v) =
      Real.sinh v / (Real.cosh v ^ 3 * v) := by
    field_simp [hcosh_pos.ne']
  exact hsimp

/-- Interval integrability of $u / \mathrm{asech}(u)$ on $[0, 1]$. -/
theorem intervalIntegrable_div_asech :
    IntervalIntegrable (fun u : ℝ ↦ u / asech u) volume 0 1 := by
  have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ (Real.cosh t)⁻¹) (-Real.sinh v / Real.cosh v ^ 2)
        (Set.Ioi 0) v :=
    fun v _ ↦ (hasDerivAt_sech v).hasDerivWithinAt
  have hIoi : IntegrableOn
      (fun v : ℝ ↦ |-Real.sinh v / Real.cosh v ^ 2| • ((Real.cosh v)⁻¹ / asech (Real.cosh v)⁻¹))
      (Set.Ioi 0) := by
    refine integrableOn_Ioi_sinh_div_cosh_cube_mul.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hsinh_pos : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv0
    have hcosh_pos : 0 < Real.cosh v := Real.cosh_pos v
    have hneg : -Real.sinh v / Real.cosh v ^ 2 ≤ 0 := by
      have : 0 ≤ Real.sinh v / Real.cosh v ^ 2 := by positivity
      linarith [show -Real.sinh v / Real.cosh v ^ 2 = -(Real.sinh v / Real.cosh v ^ 2) by ring]
    rw [smul_eq_mul, abs_of_nonpos hneg, asech_inv_cosh hv0.le]
    field_simp [hcosh_pos.ne']
  have hIoo : IntegrableOn (fun u : ℝ ↦ u / asech u) (Set.Ioo 0 1) := by
    rw [← image_sech_Ioi,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv injOn_sech_Ioi]
    exact hIoi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hIoo

/-- Equivalence between the base integral and the $\mathrm{asech}$ integral on $[0, 1]$. -/
theorem two_pi_sq_div_seven_integral_base_eq_asech :
    (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      (Real.pi ^ 2 / 7) * ∫ u in (0 : ℝ)..1, u / asech u := by
  rw [two_pi_sq_div_seven_integral_base_eq_pi_sq_div_seven_sinh_cosh,
    integral_interval_div_asech_eq_Ioi_sinh_cosh]

/-! ### 4. Logarithmic integral on `(0, ∞)` and Fubini double integral -/

/-- Substitution $u = \log x$ transforming the whole-line base integral into
$\int_0^\infty \frac{x - 1}{(1 + x)^3 \log x}\,dx$. -/
theorem integral_base_eq_Ioi_sub_one_div_log :
    (∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)) =
      ∫ x in Set.Ioi (0 : ℝ), (x - 1) / ((1 + x) ^ 3 * Real.log x) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)
  rw [← MeasureTheory.integral_comp_log_Ioi_zero f]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  dsimp [f]
  rw [Real.exp_log hx0, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hx0.ne',
    one_mul, add_comm x 1]

/-- Integrability of $\frac{x - 1}{(1 + x)^3 \log x}$ on $(0, \infty)$. -/
theorem integrableOn_Ioi_sub_one_div_log :
    IntegrableOn (fun x : ℝ ↦ (x - 1) / ((1 + x) ^ 3 * Real.log x)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u)
  have hf : IntegrableOn (fun x : ℝ ↦ x⁻¹ • f (Real.log x)) (Set.Ioi 0) :=
    (integrableOn_comp_log_Ioi_zero f).mpr integrable_base_integrand
  refine hf.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  dsimp [f]
  rw [Real.exp_log hx0, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hx0.ne',
    one_mul, add_comm x 1]

/-- Equivalence between the base integral and the logarithmic integral on $(0, \infty)$. -/
theorem two_pi_sq_div_seven_integral_base_eq_log :
    (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      (2 * Real.pi ^ 2 / 7) *
        ∫ x in Set.Ioi (0 : ℝ), (x - 1) / ((1 + x) ^ 3 * Real.log x) := by
  rw [integral_base_eq_Ioi_sub_one_div_log]

/-- Evaluation of $\int_0^1 x^t\,dt = \frac{x - 1}{\log x}$ for $x > 0$, $x \ne 1$. -/
theorem intervalIntegral_rpow_zero_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    (∫ t in (0 : ℝ)..1, x ^ t) = (x - 1) / Real.log x := by
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  have hcont : Continuous (fun t : ℝ ↦ x ^ t) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Real.hasStrictDerivAt_const_rpow hx t).hasDerivAt.continuousAt
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ x ^ s / Real.log x) (x ^ t) t := by
    intro t _
    have hd := (Real.hasStrictDerivAt_const_rpow hx t).hasDerivAt.div_const (Real.log x)
    refine hd.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hlog]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp [Real.rpow_one, Real.rpow_zero, sub_div]

private lemma integrableOn_one_add_inv_sq :
    IntegrableOn (fun x : ℝ ↦ (1 + x) ^ (-2 : ℝ)) (Set.Ioi 0) := by
  have hbeta := TauCeti.integrableOn_rpow_mul_one_add_rpow (a := (1 : ℝ)) (b := 1)
    zero_lt_one zero_lt_one
  refine hbeta.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  have h1 : (1 : ℝ) - 1 = 0 := sub_self 1
  have h2 : -((1 : ℝ) + 1) = -2 := by norm_num
  dsimp
  rw [h1, h2, Real.rpow_zero, one_mul]

/-- Joint product integrability of $(t, x) \mapsto \frac{x^t}{(1 + x)^3}$ on
$(0, 1] \times (0, \infty)$. -/
theorem integrable_uncurry_rpow_div_one_add_cube :
    Integrable (Function.uncurry fun t x : ℝ ↦ x ^ t / (1 + x) ^ 3)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hbound_x : Integrable (fun x : ℝ ↦ (1 + x) ^ (-2 : ℝ)) ν :=
    integrableOn_one_add_inv_sq
  have hbound : Integrable (fun p : ℝ × ℝ ↦ (1 + p.2) ^ (-2 : ℝ)) (μ.prod ν) :=
    hbound_x.comp_snd μ
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t x : ℝ ↦ x ^ t / (1 + x) ^ 3) (μ.prod ν) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (Measurable.pow measurable_snd measurable_fst).div
      ((measurable_const.add measurable_snd).pow_const 3)
  refine hbound.mono' hmeas ?_
  have h_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)]
    exact Eventually.of_forall fun _ h ↦ h
  filter_upwards [h_ae] with p hp
  rcases p with ⟨t, x⟩
  rcases hp with ⟨ht, hx⟩
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t ≤ 1 := ht.2
  have hx0 : 0 < x := hx
  have h1x : 0 < 1 + x := by linarith
  have hrpow_nn : 0 ≤ x ^ t := Real.rpow_nonneg hx0.le t
  have hnum : x ^ t ≤ 1 + x := by
    rcases le_total x 1 with hx_le | hx_ge
    · have : x ^ t ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx_le ht0
      rw [Real.rpow_zero] at this
      linarith
    · have : x ^ t ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge ht1
      rw [Real.rpow_one] at this
      linarith
  have hnn : 0 ≤ x ^ t / (1 + x) ^ 3 := div_nonneg hrpow_nn (by positivity)
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg hnn]
  calc
    x ^ t / (1 + x) ^ 3 ≤ (1 + x) / (1 + x) ^ 3 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (1 + x) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1x.le, Real.rpow_natCast]
        field_simp [h1x.ne']

/-- Tonelli/Fubini swap equating $\int_0^\infty \frac{x-1}{(1+x)^3 \log x}\,dx$ with
$\int_0^1 \int_0^\infty \frac{x^t}{(1+x)^3}\,dx\,dt$. -/
theorem integral_Ioi_log_eq_double_integral :
    (∫ x in Set.Ioi (0 : ℝ), (x - 1) / ((1 + x) ^ 3 * Real.log x)) =
      ∫ t in (0 : ℝ)..1, ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3 := by
  have hint : Integrable (Function.uncurry fun t x : ℝ ↦ x ^ t / (1 + x) ^ 3)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    simpa [Set.uIoc_of_le zero_le_one] using integrable_uncurry_rpow_div_one_add_cube
  rw [MeasureTheory.intervalIntegral_integral_swap hint]
  symm
  have hae : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [hae] with x hx1 hx0
  rw [intervalIntegral.integral_div, intervalIntegral_rpow_zero_one (mem_Ioi.mp hx0) hx1,
    div_div, mul_comm (Real.log x)]

/-- Equivalence between the base integral and the double integral $\int_0^1 \int_0^\infty
\frac{x^t}{(1 + x)^3}\,dx\,dt$. -/
theorem two_pi_sq_div_seven_integral_base_eq_double_integral :
    (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      (2 * Real.pi ^ 2 / 7) *
        ∫ t in (0 : ℝ)..1, ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3 := by
  rw [two_pi_sq_div_seven_integral_base_eq_log, integral_Ioi_log_eq_double_integral]

/-! ### 5. Beta/Gamma evaluation and sine integral representation -/

/-- Beta-function evaluation
$\int_0^\infty 2 (1 + x)^{-3} x^t\,dx = \frac{\pi t (1 - t)}{\sin(\pi t)}$ for $t \in (0, 1)$. -/
theorem beta_integral_eval (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in Set.Ioi (0 : ℝ), 2 * (1 + x) ^ (-3 : ℝ) * x ^ t) =
      Real.pi * t * (1 - t) / Real.sin (Real.pi * t) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ha : 0 < t + 1 := by linarith
  have hb : 0 < 2 - t := by linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hrew : (fun x : ℝ ↦ 2 * (1 + x) ^ (-3 : ℝ) * x ^ t) =
      fun x : ℝ ↦ 2 * (x ^ ((t + 1) - 1) * (1 + x) ^ (-((t + 1) + (2 - t)))) := by
    ext x
    have hsub : (t + 1) - 1 = t := by ring
    have hadd : -((t + 1) + (2 - t)) = -3 := by ring
    rw [hsub, hadd]
    ring
  rw [hrew, MeasureTheory.integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow ha hb]
  have hbeta1 : ProbabilityTheory.beta (t + 1) (2 - t) =
      t / (t + (2 - t)) * ProbabilityTheory.beta t (2 - t) :=
    ProbabilityTheory.beta_add_one_left ht0.ne' (by linarith)
  have hbeta2 : ProbabilityTheory.beta t (2 - t) =
      (1 - t) / ((1 - t) + t) * ProbabilityTheory.beta (1 - t) t := by
    rw [ProbabilityTheory.beta_comm t (2 - t),
      show (2 - t : ℝ) = (1 - t) + 1 by ring]
    exact ProbabilityTheory.beta_add_one_left h1t.ne' (by linarith)
  have hbeta3 : ProbabilityTheory.beta (1 - t) t =
      Real.pi / Real.sin (Real.pi * t) := by
    rw [ProbabilityTheory.beta_comm, ProbabilityTheory.beta_eq_betaIntegralReal t (1 - t) ht0 h1t]
    have ht_re : 0 < (t : ℂ).re := by simpa using ht0
    have h1t_re : 0 < ((1 - t : ℝ) : ℂ).re := by simpa using h1t
    rw [show ((1 - t : ℝ) : ℂ) = 1 - (t : ℂ) by push_cast; ring] at h1t_re ⊢
    rw [Complex.betaIntegral_eq_Gamma_mul_div (t : ℂ) (1 - (t : ℂ)) ht_re h1t_re,
      show (t : ℂ) + (1 - (t : ℂ)) = 1 by ring, Complex.Gamma_one, div_one,
      Complex.Gamma_ofReal, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.Gamma_mul_Gamma_one_sub]
  rw [hbeta1, hbeta2, hbeta3]
  have hadd1 : t + (2 - t) = 2 := by ring
  have hadd2 : (1 - t) + t = 1 := by ring
  rw [hadd1, hadd2]
  ring

/-- Inner integral evaluation $\int_0^\infty \frac{x^t}{(1+x)^3}\,dx =
\frac{\pi t (1 - t)}{2 \sin(\pi t)}$ for $t \in (0, 1)$. -/
theorem integral_Ioi_rpow_div_one_add_cube {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3) =
      Real.pi * t * (1 - t) / (2 * Real.sin (Real.pi * t)) := by
  have hev := beta_integral_eval t ht
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3 =
      (1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), 2 * (1 + x) ^ (-3 : ℝ) * x ^ t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h1x : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
    rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg h1x.le, Real.rpow_natCast]
    ring
  rw [hcongr, hev]
  ring

/-- Substitution $x = \pi t$ transforming the double integral into
$\frac{1}{7} \int_0^\pi \frac{x (\pi - x)}{\sin x}\,dx$. -/
theorem two_pi_sq_div_seven_double_integral_eq_sin_integral :
    (2 * Real.pi ^ 2 / 7) *
        ∫ t in (0 : ℝ)..1, ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3 =
      (1 / 7 : ℝ) * ∫ x in (0 : ℝ)..Real.pi, x * (Real.pi - x) / Real.sin x := by
  have hinner :
      (∫ t in (0 : ℝ)..1, ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3) =
        ∫ t in (0 : ℝ)..1, Real.pi * t * (1 - t) / (2 * Real.sin (Real.pi * t)) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ integral_Ioi_rpow_div_one_add_cube ht),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hsub :
      Real.pi *
          ∫ t in (0 : ℝ)..1, (Real.pi * t) * (Real.pi - Real.pi * t) / Real.sin (Real.pi * t) =
        ∫ x in (0 : ℝ)..Real.pi, x * (Real.pi - x) / Real.sin x := by
    simpa [mul_zero, mul_one] using intervalIntegral.mul_integral_comp_mul_left
      (a := (0 : ℝ)) (b := 1) (c := Real.pi)
      (f := fun x : ℝ ↦ x * (Real.pi - x) / Real.sin x)
  rw [hinner, ← hsub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Interval integrability of $\frac{x (\pi - x)}{\sin x}$ on $[0, \pi]$. -/
theorem intervalIntegrable_mul_sub_div_sin :
    IntervalIntegrable (fun x : ℝ ↦ x * (Real.pi - x) / Real.sin x) volume 0 Real.pi := by
  have hprod_left : Integrable
      (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ t / (1 + x) ^ 3)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_uncurry_rpow_div_one_add_cube.integral_prod_left
  have hIoo_beta : IntegrableOn
      (fun t : ℝ ↦ Real.pi * t * (1 - t) / (2 * Real.sin (Real.pi * t)))
      (Set.Ioo (0 : ℝ) 1) := by
    refine ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr hprod_left).congr_fun
      (fun t ht ↦ integral_Ioi_rpow_div_one_add_cube ht) measurableSet_Ioo
  have himg : (fun t : ℝ ↦ Real.pi * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) Real.pi := by
    ext x
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨mul_pos Real.pi_pos ht0, by nlinarith [Real.pi_pos]⟩
    · intro ⟨hx0, hxpi⟩
      refine ⟨x / Real.pi, ⟨div_pos hx0 Real.pi_pos, (div_lt_one Real.pi_pos).mpr hxpi⟩, ?_⟩
      field_simp [Real.pi_ne_zero]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ Real.pi * s) Real.pi (Set.Ioo 0 1) t := by
    intro t _
    simpa using ((hasDerivAt_id t).const_mul Real.pi).hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ ↦ Real.pi * s) (Set.Ioo (0 : ℝ) 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ Real.pi_ne_zero h
  have hIoo_sin : IntegrableOn
      (fun x : ℝ ↦ x * (Real.pi - x) / Real.sin x) (Set.Ioo (0 : ℝ) Real.pi) := by
    rw [← himg,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine IntegrableOn.congr_fun (hIoo_beta.const_mul (2 * Real.pi ^ 2)) (fun t _ ↦ ?_)
      measurableSet_Ioo
    rw [abs_of_pos Real.pi_pos]
    ring
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hIoo_sin

/-- Equivalence between the base integral and the trigonometric sine integral
$\frac{1}{7} \int_0^\pi \frac{x (\pi - x)}{\sin x}\,dx$. -/
theorem two_pi_sq_div_seven_integral_base_eq_sin_integral :
    (2 * Real.pi ^ 2 / 7) *
        ∫ u : ℝ, Real.exp u * (Real.exp u - 1) / ((Real.exp u + 1) ^ 3 * u) =
      (1 / 7 : ℝ) * ∫ x in (0 : ℝ)..Real.pi, x * (Real.pi - x) / Real.sin x := by
  rw [two_pi_sq_div_seven_integral_base_eq_double_integral,
    two_pi_sq_div_seven_double_integral_eq_sin_integral]

end Papers.arxiv_2308_12521
