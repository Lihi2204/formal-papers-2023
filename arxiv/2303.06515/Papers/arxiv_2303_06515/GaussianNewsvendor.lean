module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Newsvendor Closed Form and Unique Minimizer

Formalizes the single-stage standard normal newsvendor objective
$f(a) = \mathbb{E}_{\epsilon \sim \mathcal{N}(0,1)}[2[a - \epsilon]^+ + [\epsilon - a]^+]$ from
Appendix D (`\eqref{optimum_a}`) of Dimitris Bertsimas and Kimberly Villalobos Carballo,
*"Multistage Stochastic Optimization via Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.gaussianNewsvendorObj`,
  `Papers.arxiv_2303_06515.optimalNewsvendorQuantile`.
* `Papers.arxiv_2303_06515.integrable_gaussianNewsvendorIntegrand`,
  `Papers.arxiv_2303_06515.gaussianNewsvendorObj_eq_add_setIntegral`,
  `Papers.arxiv_2303_06515.gaussianNewsvendorObj_eq_closedForm`.
* `Papers.arxiv_2303_06515.hasDerivAt_gaussianNewsvendorObj`,
  `Papers.arxiv_2303_06515.strictConvexOn_gaussianNewsvendorObj`,
  `Papers.arxiv_2303_06515.optimalNewsvendorQuantile_bounds`,
  `Papers.arxiv_2303_06515.optimalNewsvendorQuantile_ne_min_val`.
* `Papers.arxiv_2303_06515.isMinOn_gaussianNewsvendorObj_iff`,
  `Papers.arxiv_2303_06515.isMinOn_Iic_gaussianNewsvendorObj_iff`.

## Source correspondence

* Appendix D (`\eqref{optimum_a}`, lines 1101–1108): closed-form Gaussian newsvendor formula,
  strict convexity, and global/upper-capped minimizer characterizations.

## Formalization Notes

* Display `\eqref{optimum_a}` (lines 1103–1106) writes $\min_a$ on intermediate lines while
  returning the minimizer $a_0 = -\sqrt{2}\,\mathrm{erf}^{-1}(1/3) < 0$, which is distinct from
  the minimum value $f(a_0) = 3 e^{-a_0^2 / 2} / \sqrt{2\pi} > 0$
  (`optimalNewsvendorQuantile_ne_min_val`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2303_06515

/-- Standard normal newsvendor objective
$f(a) = \mathbb{E}_{\epsilon \sim \mathcal{N}(0, 1)}[2[a - \epsilon]^+ + [\epsilon - a]^+]$. -/
def gaussianNewsvendorObj (a : ℝ) : ℝ :=
  ∫ x, (2 * max (a - x) 0 + max (x - a) 0) ∂(gaussianReal 0 1)

theorem gaussianNewsvendorObj_def (a : ℝ) :
    gaussianNewsvendorObj a =
      ∫ x, (2 * max (a - x) 0 + max (x - a) 0) ∂(gaussianReal 0 1) := by
  rw [gaussianNewsvendorObj]

/-- Critical quantile $a_0 = -\sqrt{2}\,\mathrm{erf}^{-1}(1/3)$ minimizing
`gaussianNewsvendorObj`. -/
def optimalNewsvendorQuantile : ℝ := -√2 * Real.erfInv (1 / 3)

theorem optimalNewsvendorQuantile_def :
    optimalNewsvendorQuantile = -√2 * Real.erfInv (1 / 3) := by
  rw [optimalNewsvendorQuantile]

private lemma integrable_posPart_sub_gaussianReal (a : ℝ) :
    Integrable (fun x : ℝ ↦ max (a - x) 0) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ |a| + |x|) (gaussianReal 0 1) :=
    (integrable_const |a|).add (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (abs_sub a x)) (by positivity)

private lemma integrable_posPart_sub_rev_gaussianReal (a : ℝ) :
    Integrable (fun x : ℝ ↦ max (x - a) 0) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ |x| + |a|) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).add (integrable_const |a|)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (abs_sub x a)) (by positivity)

/-- Integrability of $x \mapsto 2[a - x]^+ + [x - a]^+$ under $\mathcal{N}(0, 1)$ for all $a$. -/
theorem integrable_gaussianNewsvendorIntegrand (a : ℝ) :
    Integrable (fun x : ℝ ↦ 2 * max (a - x) 0 + max (x - a) 0) (gaussianReal 0 1) :=
  ((integrable_posPart_sub_gaussianReal a).const_mul 2).add
    (integrable_posPart_sub_rev_gaussianReal a)

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun x ↦ neg_sq x
  have hquad : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const two_pos)
  have hexp : Tendsto (fun x : ℝ ↦ (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2))) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hquad).const_mul (√(2 * π))⁻¹
  exact hexp.congr fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_one x).symm

private lemma integrable_neg_mul_gaussianPDFReal_zero_one :
    Integrable (fun x : ℝ ↦ -x * gaussianPDFReal 0 1 x) volume := by
  have hg : Integrable (fun x : ℝ ↦ -x) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by simp)
  exact (((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp hg).congr (ae_of_all _ fun x ↦ by simp [mul_comm]))

private lemma integral_Iic_neg_mul_gaussianPDFReal_zero_one (a : ℝ) :
    (∫ x in Iic a, (-x * gaussianPDFReal 0 1 x)) = rexp (-a ^ 2 / 2) / √(2 * π) := by
  have hderiv : ∀ x ∈ Iic a,
      HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := fun x _ ↦ by
    simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    integrable_neg_mul_gaussianPDFReal_zero_one.integrableOn
    tendsto_gaussianPDFReal_zero_one_atBot, sub_zero,
    TauCeti.Probability.gaussianPDFReal_zero_one, show -(a ^ 2 / 2) = -a ^ 2 / 2 by ring]
  ring

private lemma integral_posPart_sub_gaussianReal_zero_one (a : ℝ) :
    (∫ x, max (a - x) 0 ∂(gaussianReal 0 1)) =
      rexp (-a ^ 2 / 2) / √(2 * π) + a * (1 + TauCeti.Real.erf (a / √2)) / 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hind : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • max (a - x) 0) =
      (Iic a).indicator (fun x ↦ (a - x) * gaussianPDFReal 0 1 x) := by
    ext x
    by_cases hx : x ≤ a
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx), smul_eq_mul, max_eq_left (sub_nonneg.mpr hx),
        mul_comm]
    · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hx), smul_eq_mul,
        max_eq_right (sub_nonpos.mpr (le_of_not_ge hx)), mul_zero]
  rw [hind, integral_indicator measurableSet_Iic]
  have hsplit : (fun x : ℝ ↦ (a - x) * gaussianPDFReal 0 1 x) =
      fun x ↦ a * gaussianPDFReal 0 1 x + (-x * gaussianPDFReal 0 1 x) := by ext x; ring
  rw [hsplit, integral_add ((integrable_gaussianPDFReal 0 1).const_mul a).integrableOn
    integrable_neg_mul_gaussianPDFReal_zero_one.integrableOn, integral_const_mul,
    integral_Iic_neg_mul_gaussianPDFReal_zero_one]
  have hcdf := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 (v := 1) one_ne_zero a
  simp only [sub_zero, NNReal.coe_one, mul_one] at hcdf
  rw [hcdf]; ring

/-- Integral decomposition of `gaussianNewsvendorObj` into lower-tail holding and upper-tail
backorder integrals against the standard normal density. -/
theorem gaussianNewsvendorObj_eq_add_setIntegral (a : ℝ) :
    gaussianNewsvendorObj a =
      (∫ x in Iic a, 2 * (a - x) * (rexp (-x ^ 2 / 2) / √(2 * π))) +
        (∫ x in Ioi a, (x - a) * (rexp (-x ^ 2 / 2) / √(2 * π))) := by
  rw [gaussianNewsvendorObj_def,
    integral_add ((integrable_posPart_sub_gaussianReal a).const_mul 2)
      (integrable_posPart_sub_rev_gaussianReal a),
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1
  · rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    by_cases hx : x ≤ a
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx), max_eq_left (sub_nonneg.mpr hx)]; ring
    · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hx),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]; ring
  · rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    by_cases hx : a < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), max_eq_left (sub_nonneg.mpr hx.le)]; ring
    · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx),
        max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]; ring

/-- **Closed-form Gaussian newsvendor formula**: for every $a \in \mathbb{R}$,
$\mathbb{E}_{\epsilon \sim \mathcal{N}(0, 1)}[2[a - \epsilon]^+ + [\epsilon - a]^+] =
\frac{3 e^{-a^2 / 2}}{\sqrt{2\pi}} + \frac{3}{2} a (1 + \mathrm{erf}(a / \sqrt{2})) - a$. -/
theorem gaussianNewsvendorObj_eq_closedForm (a : ℝ) :
    gaussianNewsvendorObj a =
      3 * rexp (-a ^ 2 / 2) / √(2 * π) +
        (3 / 2 : ℝ) * a * (1 + TauCeti.Real.erf (a / √2)) - a := by
  have hdecomp : (fun x : ℝ ↦ 2 * max (a - x) 0 + max (x - a) 0) =
      fun x ↦ 3 * max (a - x) 0 + (x - a) := by
    ext x
    rcases le_total x a with hxa | hax
    · rw [max_eq_left (sub_nonneg.mpr hxa), max_eq_right (sub_nonpos.mpr hxa)]; ring
    · rw [max_eq_right (sub_nonpos.mpr hax), max_eq_left (sub_nonneg.mpr hax)]; ring
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by simp)
  have hint_lin : Integrable (fun x : ℝ ↦ x - a) (gaussianReal 0 1) :=
    (hint_id.sub (integrable_const a)).congr (ae_of_all _ fun _ ↦ rfl)
  rw [gaussianNewsvendorObj_def, hdecomp,
    integral_add ((integrable_posPart_sub_gaussianReal a).const_mul 3) hint_lin,
    integral_const_mul, integral_posPart_sub_gaussianReal_zero_one,
    integral_sub hint_id (integrable_const a), integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul]
  ring

/-- Exact derivative of the standard normal newsvendor objective:
$f'(a) = \frac{1}{2} + \frac{3}{2}\,\mathrm{erf}\left(\frac{a}{\sqrt{2}}\right)$. -/
theorem hasDerivAt_gaussianNewsvendorObj (a : ℝ) :
    HasDerivAt gaussianNewsvendorObj
      ((1 / 2 : ℝ) + (3 / 2 : ℝ) * TauCeti.Real.erf (a / √2)) a := by
  rw [funext gaussianNewsvendorObj_eq_closedForm]
  have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-a) a := by
    convert (((hasDerivAt_id' a).pow 2).neg.div_const 2) using 1; ring
  have hterm1 : HasDerivAt (fun x : ℝ ↦ 3 * rexp (-x ^ 2 / 2) / √(2 * π))
      (3 * (rexp (-a ^ 2 / 2) * (-a)) / √(2 * π)) a := by
    simpa only [mul_div_assoc] using (hsq.exp.const_mul 3).div_const √(2 * π)
  have herf : HasDerivAt (fun x : ℝ ↦ 1 + TauCeti.Real.erf (x / √2))
      ((2 / √π * rexp (-(a / √2) ^ 2)) * (1 / √2)) a := by
    simpa using ((TauCeti.Real.hasDerivAt_erf (a / √2)).comp a
      ((hasDerivAt_id' a).div_const √2)).const_add 1
  have hlin : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x) (3 / 2) a := by
    simpa using (hasDerivAt_id' a).const_mul (3 / 2 : ℝ)
  have hd : HasDerivAt (fun x : ℝ ↦ 3 * rexp (-x ^ 2 / 2) / √(2 * π) +
      (3 / 2 : ℝ) * x * (1 + TauCeti.Real.erf (x / √2)) - x) _ a :=
    (hterm1.add (hlin.mul herf)).sub (hasDerivAt_id' a)
  refine hd.congr_deriv ?_
  have hsq2 : -(a / √2) ^ 2 = -a ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  have hsqrt : √2 * √π = √(2 * π) := (Real.sqrt_mul zero_le_two π).symm
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rw [hsq2, ← hsqrt]; field_simp [hpi, h2]; ring

/-- `deriv` form of `hasDerivAt_gaussianNewsvendorObj`. -/
@[simp, grind =]
theorem deriv_gaussianNewsvendorObj (a : ℝ) :
    deriv gaussianNewsvendorObj a = (1 / 2 : ℝ) + (3 / 2 : ℝ) * TauCeti.Real.erf (a / √2) :=
  (hasDerivAt_gaussianNewsvendorObj a).deriv

/-- Differentiability of `gaussianNewsvendorObj` on $\mathbb{R}$. -/
theorem differentiable_gaussianNewsvendorObj : Differentiable ℝ gaussianNewsvendorObj :=
  fun a ↦ (hasDerivAt_gaussianNewsvendorObj a).differentiableAt

/-- Continuity of `gaussianNewsvendorObj` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gaussianNewsvendorObj : Continuous gaussianNewsvendorObj :=
  differentiable_gaussianNewsvendorObj.continuous

/-- Strict monotonicity of the derivative of `gaussianNewsvendorObj`. -/
theorem strictMono_deriv_gaussianNewsvendorObj : StrictMono (deriv gaussianNewsvendorObj) := by
  intro a b hab; rw [deriv_gaussianNewsvendorObj, deriv_gaussianNewsvendorObj]
  linarith [TauCeti.Real.strictMono_erf (div_lt_div_of_pos_right hab (Real.sqrt_pos.mpr two_pos))]

/-- **Strict convexity of the Gaussian newsvendor objective** on $\mathbb{R}$. -/
theorem strictConvexOn_gaussianNewsvendorObj : StrictConvexOn ℝ Set.univ gaussianNewsvendorObj :=
  strictMono_deriv_gaussianNewsvendorObj.strictConvexOn_univ_of_deriv
    continuous_gaussianNewsvendorObj

/-- Explicit bounds $-1 < a_0 < 0$ on $a_0 = -\sqrt{2}\,\mathrm{erf}^{-1}(1/3)$. -/
theorem optimalNewsvendorQuantile_bounds :
    -1 < optimalNewsvendorQuantile ∧ optimalNewsvendorQuantile < 0 := by
  have hmem : (1 / 3 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < Real.erfInv (1 / 3) := Real.erfInv_pos_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hsqrt4 : √4 = (2 : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine ⟨?_, by rw [optimalNewsvendorQuantile_def]; nlinarith⟩
  have herf_half : (1 / 3 : ℝ) < TauCeti.Real.erf (1 / 2) := by
    have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1 / 2)
      (f := fun _ : ℝ ↦ (3 / 4 : ℝ)) (g := fun t : ℝ ↦ rexp (-t ^ 2))
      (μ := volume) (by norm_num) intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ rexp (-t ^ 2)).intervalIntegrable _ _)
      fun t ht ↦ by
        have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
        linarith [Real.add_one_le_exp (-t ^ 2)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hint : (3 / 8 : ℝ) ≤ ∫ t in (0 : ℝ)..(1 / 2), rexp (-t ^ 2) := by linarith
    have hsqrt_pi : √π < 2 := (Real.sqrt_lt_sqrt pi_pos.le Real.pi_lt_four).trans_eq hsqrt4
    have hcoef : 1 < 2 / √π := (one_lt_div (Real.sqrt_pos.mpr pi_pos)).mpr hsqrt_pi
    rw [TauCeti.Real.erf_def]; nlinarith
  have herfInv_lt : Real.erfInv (1 / 3) < 1 / 2 := (Real.erfInv_lt_iff hmem).mpr herf_half
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt_sqrt zero_le_two (by norm_num)).trans_eq hsqrt4
  rw [optimalNewsvendorQuantile_def]; nlinarith

/-- The critical quantile $a_0 = -\sqrt{2}\,\mathrm{erf}^{-1}(1/3)$ is strictly negative. -/
theorem optimalNewsvendorQuantile_neg : optimalNewsvendorQuantile < 0 :=
  optimalNewsvendorQuantile_bounds.2

private lemma erf_optimalNewsvendorQuantile_div_sqrt_two :
    TauCeti.Real.erf (optimalNewsvendorQuantile / √2) = -(1 / 3 : ℝ) := by
  have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hmem : (1 / 3 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [optimalNewsvendorQuantile_def,
    show -√2 * Real.erfInv (1 / 3) / √2 = -Real.erfInv (1 / 3) by field_simp [h2],
    TauCeti.Real.erf_neg, Real.erf_erfInv hmem]

/-- The derivative of `gaussianNewsvendorObj` vanishes at `optimalNewsvendorQuantile`. -/
theorem deriv_gaussianNewsvendorObj_optimalNewsvendorQuantile :
    deriv gaussianNewsvendorObj optimalNewsvendorQuantile = 0 := by
  rw [deriv_gaussianNewsvendorObj, erf_optimalNewsvendorQuantile_div_sqrt_two]; ring

/-- Closed-form minimum value $f(a_0) = \frac{3 e^{-a_0^2 / 2}}{\sqrt{2\pi}}$. -/
theorem gaussianNewsvendorObj_optimalNewsvendorQuantile :
    gaussianNewsvendorObj optimalNewsvendorQuantile =
      3 * rexp (-optimalNewsvendorQuantile ^ 2 / 2) / √(2 * π) := by
  rw [gaussianNewsvendorObj_eq_closedForm, erf_optimalNewsvendorQuantile_div_sqrt_two]; ring

/-- `gaussianNewsvendorObj` is strictly decreasing on $(-\infty, a_0]$. -/
theorem strictAntiOn_gaussianNewsvendorObj_Iic :
    StrictAntiOn gaussianNewsvendorObj (Iic optimalNewsvendorQuantile) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) continuous_gaussianNewsvendorObj.continuousOn
    fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [← deriv_gaussianNewsvendorObj_optimalNewsvendorQuantile]
  exact strictMono_deriv_gaussianNewsvendorObj hx

/-- `gaussianNewsvendorObj` is strictly increasing on $[a_0, +\infty)$. -/
theorem strictMonoOn_gaussianNewsvendorObj_Ici :
    StrictMonoOn gaussianNewsvendorObj (Ici optimalNewsvendorQuantile) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_gaussianNewsvendorObj.continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [← deriv_gaussianNewsvendorObj_optimalNewsvendorQuantile]
  exact strictMono_deriv_gaussianNewsvendorObj hx

/-- Strict global optimality of `optimalNewsvendorQuantile`: for $a \ne a_0$, $f(a_0) < f(a)$. -/
theorem gaussianNewsvendorObj_strict_min {a : ℝ} (ha : a ≠ optimalNewsvendorQuantile) :
    gaussianNewsvendorObj optimalNewsvendorQuantile < gaussianNewsvendorObj a := by
  rcases lt_trichotomy a optimalNewsvendorQuantile with hlt | rfl | hgt
  · exact strictAntiOn_gaussianNewsvendorObj_Iic hlt.le le_rfl hlt
  · exact (ha rfl).elim
  · exact strictMonoOn_gaussianNewsvendorObj_Ici le_rfl hgt.le hgt

/-- Global lower bound $f(a_0) \le f(a)$ for all $a \in \mathbb{R}$. -/
theorem gaussianNewsvendorObj_optimal_le (a : ℝ) :
    gaussianNewsvendorObj optimalNewsvendorQuantile ≤ gaussianNewsvendorObj a := by
  by_cases ha : a = optimalNewsvendorQuantile
  · subst ha; exact le_rfl
  · exact (gaussianNewsvendorObj_strict_min ha).le

/-- Strict positivity of `gaussianNewsvendorObj` everywhere on $\mathbb{R}$. -/
theorem gaussianNewsvendorObj_pos (a : ℝ) : 0 < gaussianNewsvendorObj a := by
  have hmin : 0 < gaussianNewsvendorObj optimalNewsvendorQuantile := by
    rw [gaussianNewsvendorObj_optimalNewsvendorQuantile]; positivity
  exact hmin.trans_le (gaussianNewsvendorObj_optimal_le a)

/-- The minimizer $a_0 < 0$ is strictly distinct from the minimum value $f(a_0) > 0$. -/
theorem optimalNewsvendorQuantile_ne_min_val :
    optimalNewsvendorQuantile ≠ gaussianNewsvendorObj optimalNewsvendorQuantile ∧
      optimalNewsvendorQuantile ≠ sInf (Set.range gaussianNewsvendorObj) := by
  have hlt : optimalNewsvendorQuantile < gaussianNewsvendorObj optimalNewsvendorQuantile :=
    optimalNewsvendorQuantile_neg.trans (gaussianNewsvendorObj_pos _)
  have hsInf : sInf (Set.range gaussianNewsvendorObj) =
      gaussianNewsvendorObj optimalNewsvendorQuantile := by
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact (gaussianNewsvendorObj_pos a).le⟩
        (Set.mem_range_self optimalNewsvendorQuantile)) ?_
    refine le_csInf ⟨_, Set.mem_range_self optimalNewsvendorQuantile⟩ ?_
    rintro _ ⟨a, rfl⟩
    exact gaussianNewsvendorObj_optimal_le a
  exact ⟨hlt.ne, hsInf ▸ hlt.ne⟩

/-- **Unique global minimizer characterization**: $a$ minimizes `gaussianNewsvendorObj` on
$\mathbb{R}$ if and only if $a = -\sqrt{2}\,\mathrm{erf}^{-1}(1/3)$. -/
theorem isMinOn_gaussianNewsvendorObj_iff {a : ℝ} :
    IsMinOn gaussianNewsvendorObj Set.univ a ↔ a = optimalNewsvendorQuantile :=
  ⟨fun hmin ↦ by_contra fun hne ↦ (gaussianNewsvendorObj_strict_min hne).not_ge (hmin trivial),
    by rintro rfl _ _; exact gaussianNewsvendorObj_optimal_le _⟩

/-- Strict constrained optimality on $(-\infty, M]$: for $a \le M$ with $a \ne \min(a_0, M)$,
$f(\min(a_0, M)) < f(a)$. -/
theorem gaussianNewsvendorObj_min_lt_of_le_of_ne {M a : ℝ} (haM : a ≤ M)
    (hne : a ≠ min optimalNewsvendorQuantile M) :
    gaussianNewsvendorObj (min optimalNewsvendorQuantile M) < gaussianNewsvendorObj a := by
  rcases le_or_gt optimalNewsvendorQuantile M with hle | hgt
  · rw [min_eq_left hle] at hne ⊢
    exact gaussianNewsvendorObj_strict_min hne
  · rw [min_eq_right hgt.le] at hne ⊢
    have ha_lt : a < M := lt_of_le_of_ne haM hne
    exact strictAntiOn_gaussianNewsvendorObj_Iic (ha_lt.trans hgt).le hgt.le ha_lt

/-- Constrained lower bound $f(\min(a_0, M)) \le f(a)$ for all $a \le M$. -/
theorem gaussianNewsvendorObj_min_le_of_le {M a : ℝ} (haM : a ≤ M) :
    gaussianNewsvendorObj (min optimalNewsvendorQuantile M) ≤ gaussianNewsvendorObj a := by
  by_cases hne : a = min optimalNewsvendorQuantile M
  · subst hne; exact le_rfl
  · exact (gaussianNewsvendorObj_min_lt_of_le_of_ne haM hne).le

/-- **Unique upper-capped minimizer characterization**: for any upper bound $M \in \mathbb{R}$,
$\min(a_0, M)$ is the unique minimizer of `gaussianNewsvendorObj` on $(-\infty, M]$. -/
theorem isMinOn_Iic_gaussianNewsvendorObj_iff {M a : ℝ} :
    a ∈ Iic M ∧ IsMinOn gaussianNewsvendorObj (Iic M) a ↔
      a = min optimalNewsvendorQuantile M :=
  ⟨fun ⟨haM, hmin⟩ ↦ by_contra fun hne ↦
    (gaussianNewsvendorObj_min_lt_of_le_of_ne haM hne).not_ge
      (hmin (min_le_right optimalNewsvendorQuantile M)),
    by rintro rfl; exact ⟨min_le_right _ _, fun _ hx ↦ gaussianNewsvendorObj_min_le_of_le hx⟩⟩

end Papers.arxiv_2303_06515
