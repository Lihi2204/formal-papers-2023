module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2303_05942.BrownianKernelSpectral
public import Papers.arxiv_2303_05942.KilledBrownianDensity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Green Functions for Reflected and Killed Brownian Motion on `[-1, 1]`

Section 3.2 (`main.tex:424-455`) of Salminen and Vignat (`arXiv:2303.05942v1`), defining the
Green functions $G_\alpha^X$ and $G_\alpha^Y$, computing the one-dimensional Gaussian heat-kernel
Laplace transform on $(0, \infty)$, and proving both the hyperbolic closed forms and spectral
series forms of $G_\alpha^X$ and $G_\alpha^Y$ (Theorem `t11`: `(RBMG2)` and `(KBMG2)` for both
$-1 \le y \le x \le 1$ and $-1 \le x \le y \le 1$) as well as $G_0^Y(x, y) = (1 - x)(y + 1)/2$
via monotone convergence $\alpha \downarrow 0$.

## Main declarations

* `Papers.«arxiv-2303.05942».greenX`, `Papers.«arxiv-2303.05942».greenY`,
  `Papers.«arxiv-2303.05942».greenX_symm`, `Papers.«arxiv-2303.05942».greenY_symm`: Green
  functions $G_\alpha^X(x, y)$ and $G_\alpha^Y(x, y)$ and their spatial symmetry.
* `Papers.«arxiv-2303.05942».integral_Ioi_exp_mul_gaussianKernel`: Laplace transform of the 1D
  Gaussian heat kernel on $(0, \infty)$.
* `Papers.«arxiv-2303.05942».greenX_eq_hyperbolic`,
  `Papers.«arxiv-2303.05942».greenX_eq_hyperbolic_of_le`,
  `Papers.«arxiv-2303.05942».greenX_eq_spectral`,
  `Papers.«arxiv-2303.05942».greenY_eq_hyperbolic`,
  `Papers.«arxiv-2303.05942».greenY_eq_hyperbolic_of_le`,
  `Papers.«arxiv-2303.05942».greenY_eq_spectral`,
  `Papers.«arxiv-2303.05942».greenY_zero_eq`,
  `Papers.«arxiv-2303.05942».greenY_zero_eq_of_le`: hyperbolic, spectral, and zero-discount
  Green function representations.
* `Papers.«arxiv-2303.05942».theorem_t11_RBMG2`,
  `Papers.«arxiv-2303.05942».theorem_t11_RBMG2_of_le`,
  `Papers.«arxiv-2303.05942».theorem_t11_KBMG2`,
  `Papers.«arxiv-2303.05942».theorem_t11_KBMG2_of_le`: Theorem `t11` (`(RBMG2)` and `(KBMG2)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 3.2,
lines 424–455: `(greenX)` at line 427, `(greenY)` and $G_0^Y$ at line 432, symmetry at line 434,
and Theorem `t11` with `(RBMG2)` at lines 441–447 and `(KBMG2)` at lines 450–454).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Real

namespace Papers.arxiv_2303_05942

/-! ### 1. Green Functions `greenX`, `greenY` and Symmetry -/

/-- Green function $G_\alpha^X(x, y) := \int_0^\infty e^{-\alpha t} p_X(t; x, y)\, dt$ for
reflected Brownian motion on $[-1, 1]$. -/
def greenX (α x y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * pX t x y

/-- Unapplied definitional unfolding of `greenX`. -/
theorem greenX_def :
    greenX = fun α x y : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * pX t x y := by rfl

/-- Pointwise evaluation of `greenX`. -/
@[simp]
theorem greenX_apply (α x y : ℝ) :
    greenX α x y = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * pX t x y := by rfl

/-- Green function $G_\alpha^Y(x, y) := \int_0^\infty e^{-\alpha t} p_Y(t; x, y)\, dt$ for
killed Brownian motion on $(-1, 1)$. -/
def greenY (α x y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * pY t x y

/-- Unapplied definitional unfolding of `greenY`. -/
theorem greenY_def :
    greenY = fun α x y : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * pY t x y := by rfl

/-- Pointwise evaluation of `greenY`. -/
@[simp]
theorem greenY_apply (α x y : ℝ) :
    greenY α x y = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * pY t x y := by rfl

/-- Spatial symmetry $G_\alpha^X(x, y) = G_\alpha^X(y, x)$. -/
theorem greenX_symm (α x y : ℝ) : greenX α x y = greenX α y x := by
  simp_rw [greenX_apply, pX_symm]

/-- Spatial symmetry $G_\alpha^Y(x, y) = G_\alpha^Y(y, x)$. -/
theorem greenY_symm (α x y : ℝ) : greenY α x y = greenY α y x := by
  simp_rw [greenY_apply, pY_symm]

/-! ### 2. 1D Gaussian Heat-Kernel Laplace Transform on `(0, ∞)` -/

private lemma integrableOn_exp_neg_mul_sub_inv_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-a * (u - c / u) ^ 2)) (Set.Ioi 0) := by
  refine ((integrable_exp_neg_mul_sq ha).integrableOn.const_mul
    (Real.exp (2 * a * c))).mono' ?_ ?_
  · exact (ContinuousOn.aestronglyMeasurable
      (ContinuousOn.rexp (continuousOn_const.mul
        ((continuousOn_id.sub (continuousOn_const.div continuousOn_id
          fun u hu ↦ ne_of_gt hu)).pow 2))) measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ c ^ 2 / u ^ 2 := div_nonneg (sq_nonneg c) (sq_nonneg u)
    have hid : -a * (u - c / u) ^ 2 = 2 * a * c - a * u ^ 2 - a * (c ^ 2 / u ^ 2) := by
      field_simp [hu0]; ring
    linarith [mul_nonneg ha.le hsq]

private lemma integral_Ioi_exp_neg_sub_inv_sq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * (u - c / u) ^ 2) =
      Real.sqrt (Real.pi / a) / 2 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a * (u - c / u) ^ 2)
  have hg_int : IntegrableOn g (Set.Ioi 0) := integrableOn_exp_neg_mul_sub_inv_sq ha c
  have hgc_int : IntegrableOn (fun u : ℝ ↦ (c / u ^ 2) * g u) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun v : ℝ ↦ g (c * v)) (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff g 0 hc).mpr (by simpa [mul_zero] using hg_int)
    have h2 : IntegrableOn (fun w : ℝ ↦ w ^ ((-1 : ℝ) - 1) • g (c * w ^ (-1 : ℝ)))
        (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_rpow_iff' (fun v ↦ g (c * v)) (p := -1) (by norm_num)).mpr h1
    have h2c : IntegrableOn (fun w : ℝ ↦ c * (w ^ ((-1 : ℝ) - 1) • g (c * w ^ (-1 : ℝ))))
        (Set.Ioi 0) := h2.const_mul c
    refine IntegrableOn.congr_fun h2c (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    have hpow : u ^ ((-1 : ℝ) - 1) = (u ^ 2)⁻¹ := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_two]
    have harg : c * u ^ (-1 : ℝ) = c / u := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have hgsym : g (c / u) = g u := by
      dsimp only [g]; congr 2
      have : (c / u - c / (c / u)) ^ 2 = (u - c / u) ^ 2 := by
        field_simp [hc.ne', hu0.ne']; ring
      exact this
    rw [smul_eq_mul, hpow, harg, hgsym, div_eq_mul_inv]; ring
  have hsym : ∫ u in Set.Ioi (0 : ℝ), (c / u ^ 2) * g u =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
    have hrpow := integral_comp_rpow_Ioi (fun v : ℝ ↦ g (c * v)) (p := -1) (by norm_num)
    have hmul := integral_comp_mul_left_Ioi g 0 hc
    simp only [mul_zero, smul_eq_mul, abs_neg, abs_one, one_mul] at hmul hrpow
    have heq : (∫ u in Set.Ioi (0 : ℝ), (c / u ^ 2) * g u) =
        c * ∫ x in Set.Ioi (0 : ℝ), x ^ ((-1 : ℝ) - 1) * g (c * x ^ (-1 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      have hpow : u ^ ((-1 : ℝ) - 1) = (u ^ 2)⁻¹ := by
        rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_two]
      have harg : c * u ^ (-1 : ℝ) = c / u := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      have hgsym : g (c / u) = g u := by
        dsimp only [g]; congr 2
        have : (c / u - c / (c / u)) ^ 2 = (u - c / u) ^ 2 := by
          field_simp [hc.ne', hu0.ne']; ring
        exact this
      rw [hpow, harg, hgsym, div_eq_mul_inv]; ring
    rw [heq, hrpow, hmul, mul_inv_cancel_left₀ hc.ne']
  let φ : ℝ → ℝ := fun u ↦ u - c / u
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (1 + c / u ^ 2) (Set.Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hd : HasDerivAt (fun x : ℝ ↦ x - c / x) (1 + c / u ^ 2) u := by
      have hinv := (hasDerivAt_inv hu0).const_mul c
      convert (hasDerivAt_id u).sub hinv using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp [hu0]; ring
    exact hd.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
    refine StrictMonoOn.injOn fun u hu v hv huv ↦ ?_
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    have hdiv : c / v < c / u := div_lt_div_of_pos_left hc hu0 huv
    dsimp only [φ]; linarith
  have hφ_img : φ '' Set.Ioi 0 = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    have hdisc : 0 < y ^ 2 + 4 * c := by positivity
    let u := (y + Real.sqrt (y ^ 2 + 4 * c)) / 2
    have hrt : |y| < Real.sqrt (y ^ 2 + 4 * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    have hu_pos : 0 < u := by
      have := neg_abs_le y
      dsimp only [u]; linarith
    refine ⟨u, hu_pos, ?_⟩
    dsimp only [φ]
    have hsq : Real.sqrt (y ^ 2 + 4 * c) ^ 2 = y ^ 2 + 4 * c := Real.sq_sqrt hdisc.le
    field_simp [hu_pos.ne']
    dsimp only [u]
    nlinarith [hsq]
  have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
    (fun y : ℝ ↦ Real.exp (-a * y ^ 2))
  rw [hφ_img, setIntegral_univ, integral_gaussian a] at himg
  have hsum : ∫ u in Set.Ioi (0 : ℝ), |1 + c / u ^ 2| * g u =
      (∫ u in Set.Ioi (0 : ℝ), g u) + ∫ u in Set.Ioi (0 : ℝ), (c / u ^ 2) * g u := by
    rw [← integral_add hg_int hgc_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    rw [abs_of_pos (by positivity : 0 < 1 + c / u ^ 2)]
    dsimp only [g]; ring
  have himg' : ∫ u in Set.Ioi (0 : ℝ), |1 + c / u ^ 2| * g u = Real.sqrt (Real.pi / a) := by
    simpa [smul_eq_mul, g, φ] using himg.symm
  rw [himg', hsym] at hsum
  linarith

private lemma integral_Ioi_exp_neg_sq_sub_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2 - b / u ^ 2) =
      (Real.sqrt (Real.pi / a) / 2) * Real.exp (-2 * Real.sqrt (a * b)) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_div, sub_zero, mul_zero, Real.sqrt_zero, Real.exp_zero, mul_one]
    exact integral_gaussian_Ioi a
  · let c := Real.sqrt (b / a)
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hb_pos ha)
    have hcsq : c ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb_pos.le ha.le)
    have hac : a * c = Real.sqrt (a * b) := by
      refine ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_).symm
      rw [mul_pow, hcsq]; field_simp [ha.ne']
    have heq : Set.EqOn (fun u : ℝ ↦ Real.exp (-a * u ^ 2 - b / u ^ 2))
        (fun u : ℝ ↦ Real.exp (-2 * Real.sqrt (a * b)) * Real.exp (-a * (u - c / u) ^ 2))
        (Set.Ioi 0) := by
      intro u hu
      dsimp only
      have hu0 : u ≠ 0 := ne_of_gt hu
      rw [← Real.exp_add]; congr 1
      have hpoly : -a * u ^ 2 - b / u ^ 2 =
          -2 * (a * c) + -a * (u - c / u) ^ 2 := by
        have h1 : a * c ^ 2 = b := by rw [hcsq]; field_simp [ha.ne']
        field_simp [hu0]
        linear_combination h1
      rw [hpoly, hac]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_exp_neg_sub_inv_sq ha hc, mul_comm]

/-- Laplace transform of the 1D Gaussian heat kernel on `(0, ∞)`:
for `α > 0` and `d : ℝ`,
$\int_0^\infty e^{-\alpha t} \frac{1}{\sqrt{2\pi t}} e^{-d^2/(2t)}\,dt =
e^{-\sqrt{2\alpha}\,|d|} / \sqrt{2\alpha}$. -/
theorem integral_Ioi_exp_mul_gaussianKernel {α : ℝ} (hα : 0 < α) (d : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-α * t) * ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-d ^ 2 / (2 * t))) =
      Real.exp (-Real.sqrt (2 * α) * |d|) / Real.sqrt (2 * α) := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp (-α * t) * ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-d ^ 2 / (2 * t)))
  have hsub := integral_comp_rpow_Ioi_of_pos (g := f) zero_lt_two
  have heq : Set.EqOn (fun u : ℝ ↦ (2 * u ^ ((2 : ℝ) - 1)) • f (u ^ (2 : ℝ)))
      (fun u : ℝ ↦ (2 / Real.sqrt (2 * Real.pi)) *
        Real.exp (-α * u ^ 2 - (d ^ 2 / 2) / u ^ 2)) (Set.Ioi 0) := by
    intro u hu
    dsimp only
    have hu0 : 0 < u := hu
    have hpow1 : u ^ ((2 : ℝ) - 1) = u := by norm_num
    have hpow2 : u ^ (2 : ℝ) = u ^ 2 := Real.rpow_two u
    have hsqrt : Real.sqrt (2 * Real.pi * u ^ 2) = Real.sqrt (2 * Real.pi) * u := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
    dsimp only [f]
    rw [smul_eq_mul, hpow1, hpow2, hsqrt]
    have hpi0 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    rw [← mul_assoc, ← mul_assoc]
    have hpref : 2 * u * Real.exp (-α * u ^ 2) * (1 / (Real.sqrt (2 * Real.pi) * u)) =
        (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-α * u ^ 2) := by
      field_simp [hu0.ne', hpi0]
    rw [hpref, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_exp_neg_sq_sub_div_sq hα (by positivity)]
  have hsq_d : Real.sqrt (α * (d ^ 2 / 2)) = Real.sqrt (2 * α) * |d| / 2 := by
    rw [show α * (d ^ 2 / 2) = (Real.sqrt (2 * α) * |d| / 2) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring,
      Real.sqrt_sq (by positivity)]
  have hnorm : (2 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (Real.pi / α) / 2) =
      1 / Real.sqrt (2 * α) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    have hp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have ha : Real.sqrt α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα)
    field_simp [hp, h2, ha]
  rw [hsq_d, show -2 * (Real.sqrt (2 * α) * |d| / 2) = -Real.sqrt (2 * α) * |d| by ring,
    ← mul_assoc, hnorm, one_div_mul_eq_div]

private lemma integrableOn_exp_mul_gaussianKernel {α : ℝ} (hα : 0 < α) (d : ℝ) :
    IntegrableOn (fun t : ℝ ↦
      Real.exp (-α * t) * ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-d ^ 2 / (2 * t))))
      (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp (-α * t) * ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-d ^ 2 / (2 * t)))
  rw [← integrableOn_Ioi_comp_rpow_iff f (p := 2) (by norm_num)]
  have hdom : IntegrableOn (fun u : ℝ ↦ (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-α * u ^ 2))
      (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq hα).integrableOn.const_mul _
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hx : 0 < u := hu
    have hcont : ContinuousWithinAt
        (fun x : ℝ ↦ |(2 : ℝ)| * x ^ ((2 : ℝ) - 1) * f (x ^ (2 : ℝ))) (Set.Ioi 0) u := by
      refine ContinuousAt.continuousWithinAt ?_
      have hf1 : ContinuousAt (fun x : ℝ ↦ x ^ ((2 : ℝ) - 1)) u :=
        Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
      have hf2 : ContinuousAt (fun x : ℝ ↦ x ^ (2 : ℝ)) u :=
        Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
      have hmul : ContinuousAt (fun x : ℝ ↦ 2 * Real.pi * (x ^ (2 : ℝ))) u :=
        continuousAt_const.mul hf2
      have hf_at : ContinuousAt (fun x : ℝ ↦ f (x ^ (2 : ℝ))) u := by
        dsimp only [f]
        refine (ContinuousAt.rexp (continuousAt_const.mul hf2)).mul
          ((continuousAt_const.div (hmul.sqrt) (by positivity)).mul
            (ContinuousAt.rexp (continuousAt_const.div (continuousAt_const.mul hf2)
              (by positivity))))
      exact (continuousAt_const.mul hf1).mul hf_at
    simpa [smul_eq_mul] using hcont
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hpow1 : u ^ ((2 : ℝ) - 1) = u := by norm_num
    have hpow2 : u ^ (2 : ℝ) = u ^ 2 := Real.rpow_two u
    have hsqrt : Real.sqrt (2 * Real.pi * u ^ 2) = Real.sqrt (2 * Real.pi) * u := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
    dsimp only [f]
    rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hpow1, hpow2, hsqrt,
      Real.norm_of_nonneg (by positivity)]
    have hpi0 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have heq : 2 * u * (Real.exp (-α * u ^ 2) *
        ((1 / (Real.sqrt (2 * Real.pi) * u)) * Real.exp (-d ^ 2 / (2 * u ^ 2)))) =
        (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-α * u ^ 2) *
          Real.exp (-d ^ 2 / (2 * u ^ 2)) := by
      field_simp [hu0.ne', hpi0]
    rw [heq]
    have hle1 : Real.exp (-d ^ 2 / (2 * u ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d)) (by positivity))
    exact mul_le_of_le_one_right (by positivity) hle1

/-! ### 3. Hyperbolic, Spectral, and `α = 0` Representations -/

private lemma tendsto_Icc_atTop_int :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup Int.natAbs, fun N hN n hn ↦ Finset.mem_Icc.mpr ?_⟩
  have hle : n.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hn
  omega

private lemma aestronglyMeasurable_tsum_Ioi {ι : Type*}
    {F : ι → ℝ → ℝ} (hF_meas : ∀ i, AEStronglyMeasurable (F i) (volume.restrict (Set.Ioi 0)))
    (hF_sum : ∀ t ∈ Set.Ioi (0 : ℝ), Summable fun i ↦ F i t)
    (s : ℕ → Finset ι) (hs : Tendsto s atTop atTop) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∑' i, F i t) (volume.restrict (Set.Ioi 0)) := by
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun N t ↦ ∑ i ∈ s N, F i t)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (s N) fun i _ ↦ hF_meas i) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ((hF_sum t ht).hasSum).comp hs

private lemma integrableOn_tsum_of_summable_integral_norm {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℝ} (hF_int : ∀ i, IntegrableOn (F i) (Set.Ioi 0))
    (hF_sum_norm : Summable fun i ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F i t‖)
    (hF_pt : ∀ t ∈ Set.Ioi (0 : ℝ), Summable fun i ↦ F i t)
    (s : ℕ → Finset ι) (hs : Tendsto s atTop atTop) :
    IntegrableOn (fun t : ℝ ↦ ∑' i, F i t) (Set.Ioi 0) := by
  refine ⟨aestronglyMeasurable_tsum_Ioi (fun i ↦ (hF_int i).aestronglyMeasurable) hF_pt s hs, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    ∫⁻ t in Set.Ioi (0 : ℝ), ‖∑' i, F i t‖ₑ
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' i, ‖F i t‖ₑ :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ∫⁻ t in Set.Ioi (0 : ℝ), ‖F i t‖ₑ :=
        lintegral_tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm
    _ = ∑' i, ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ‖F i t‖) := by
        refine tsum_congr fun i ↦ ?_
        exact (ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)).symm
    _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          hF_sum_norm]
        exact ENNReal.ofReal_lt_top

private lemma summable_exp_neg_mul_abs_shift (r : ℝ) (hr : 0 < r) (c : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-r * |c + 4 * (n : ℝ)|) := by
  have hgeom : Summable fun k : ℕ ↦ Real.exp (-4 * r) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (hgeom.mul_left (Real.exp (r * |c|))).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have htri : (4 : ℝ) * (k : ℝ) - |c| ≤ |c + 4 * (k : ℝ)| := by
      rcases le_total 0 c with hc | hc <;>
        rcases le_total 0 (c + 4 * (k : ℝ)) with hck | hck
      · rw [abs_of_nonneg hc, abs_of_nonneg hck]; linarith
      · rw [abs_of_nonneg hc, abs_of_nonpos hck]; linarith
      · rw [abs_of_nonpos hc, abs_of_nonneg hck]; linarith
      · rw [abs_of_nonpos hc, abs_of_nonpos hck]; linarith
    nlinarith [htri]
  · refine (hgeom.mul_left (Real.exp (r * |c|))).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have htri : (4 : ℝ) * (k : ℝ) - |c| ≤ |c + 4 * -(k : ℝ)| := by
      rcases le_total 0 c with hc | hc <;>
        rcases le_total 0 (c + 4 * -(k : ℝ)) with hck | hck
      · rw [abs_of_nonneg hc, abs_of_nonneg hck]; linarith
      · rw [abs_of_nonpos hck, abs_of_nonneg hc]; linarith
      · rw [abs_of_nonpos hc, abs_of_nonneg hck]; linarith
      · rw [abs_of_nonpos hc, abs_of_nonpos hck]; linarith
    nlinarith [htri]

private lemma tsum_exp_neg_mul_abs_shift (r : ℝ) (hr : 0 < r) {c : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    ∑' n : ℤ, Real.exp (-r * |c + 4 * (n : ℝ)|) =
      (Real.exp (-r * c) + Real.exp (-r * (4 - c))) / (1 - Real.exp (-4 * r)) := by
  let f : ℤ → ℝ := fun n ↦ Real.exp (-r * |c + 4 * (n : ℝ)|)
  have hf : Summable f := summable_exp_neg_mul_abs_shift r hr c
  have hf_nat : Summable fun k : ℕ ↦ f (k : ℤ) := hf.comp_injective Nat.cast_injective
  have hf_neg : Summable fun k : ℕ ↦ f (-(k + 1 : ℤ)) :=
    hf.comp_injective fun a b h ↦ by omega
  change ∑' n : ℤ, f n = _
  rw [tsum_of_nat_of_neg_add_one hf_nat hf_neg]
  have hpos_sum : ∑' k : ℕ, f (k : ℤ) =
      Real.exp (-r * c) * (1 - Real.exp (-4 * r))⁻¹ := by
    have heq : (fun k : ℕ ↦ f (k : ℤ)) =
        fun k : ℕ ↦ Real.exp (-r * c) * Real.exp (-4 * r) ^ k := by
      ext k
      dsimp only [f]
      rw [Int.cast_natCast, abs_of_nonneg (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))]
  have hneg_sum : ∑' k : ℕ, f (-(k + 1 : ℤ)) =
      Real.exp (-r * (4 - c)) * (1 - Real.exp (-4 * r))⁻¹ := by
    have heq : (fun k : ℕ ↦ f (-(k + 1 : ℤ))) =
        fun k : ℕ ↦ Real.exp (-r * (4 - c)) * Real.exp (-4 * r) ^ k := by
      ext k
      dsimp only [f]
      have hle : c + 4 * ((-(k + 1 : ℤ) : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
      rw [abs_of_nonpos hle, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))]
  rw [hpos_sum, hneg_sum, div_eq_mul_inv]
  ring

private lemma integral_image_sum_half_laplace {α : ℝ} (hα : 0 < α) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦
      Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
        ∑' n : ℤ, Real.exp (-(c + 4 * (n : ℝ)) ^ 2 / (2 * t)))) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
        ∑' n : ℤ, Real.exp (-(c + 4 * (n : ℝ)) ^ 2 / (2 * t))) =
      (1 / (2 * Real.sqrt (2 * α))) *
        ∑' n : ℤ, Real.exp (-Real.sqrt (2 * α) * |c + 4 * (n : ℝ)|) := by
  let F : ℤ → ℝ → ℝ := fun n t ↦
    (1 / 2 : ℝ) * (Real.exp (-α * t) *
      ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(c + 4 * (n : ℝ)) ^ 2 / (2 * t))))
  have hF_int : ∀ n : ℤ, IntegrableOn (F n) (Set.Ioi 0) := fun n ↦
    (integrableOn_exp_mul_gaussianKernel hα (c + 4 * (n : ℝ))).const_mul (1 / 2)
  have hF_eval : ∀ n : ℤ, ∫ t in Set.Ioi (0 : ℝ), F n t =
      (1 / (2 * Real.sqrt (2 * α))) * Real.exp (-Real.sqrt (2 * α) * |c + 4 * (n : ℝ)|) := by
    intro n
    dsimp only [F]
    rw [integral_const_mul, integral_Ioi_exp_mul_gaussianKernel hα (c + 4 * (n : ℝ))]
    ring
  have hF_sum_norm : Summable fun n : ℤ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    have hpos : ∀ n : ℤ, ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
        (1 / (2 * Real.sqrt (2 * α))) * Real.exp (-Real.sqrt (2 * α) * |c + 4 * (n : ℝ)|) := by
      intro n
      rw [← hF_eval n]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      dsimp only [F]
      rw [Real.norm_of_nonneg (by positivity)]
    simp_rw [hpos]
    exact (summable_exp_neg_mul_abs_shift (Real.sqrt (2 * α))
      (Real.sqrt_pos.mpr (by positivity)) c).mul_left _
  have hF_pt : ∀ t ∈ Set.Ioi (0 : ℝ), Summable fun n : ℤ ↦ F n t := fun t ht ↦ by
    dsimp only [F]
    have hs := summable_exp_four_shift c ht
    exact (((hs.mul_left _).mul_left _).mul_left _)
  have htsum_eq : Set.EqOn
      (fun t : ℝ ↦ Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
        ∑' n : ℤ, Real.exp (-(c + 4 * (n : ℝ)) ^ 2 / (2 * t))))
      (fun t : ℝ ↦ ∑' n : ℤ, F n t) (Set.Ioi 0) := by
    intro t _
    dsimp only [F]
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ ∑' n : ℤ, F n t) (Set.Ioi 0) :=
    integrableOn_tsum_of_summable_integral_norm hF_int hF_sum_norm hF_pt
      (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) tendsto_Icc_atTop_int
  refine ⟨IntegrableOn.congr_fun hint htsum_eq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
  simp_rw [hF_eval, tsum_mul_left]

/-- Hyperbolic closed form of `greenX` for `-1 ≤ y ≤ x ≤ 1` and `α > 0`:
$G_\alpha^X(x, y) = \frac{\cosh((1-x)\sqrt{2\alpha}) \cosh((1+y)\sqrt{2\alpha})}
{\sqrt{2\alpha} \sinh(2\sqrt{2\alpha})}$. -/
theorem greenX_eq_hyperbolic {α x y : ℝ} (hα : 0 < α) (hy1 : -1 ≤ y) (hyx : y ≤ x)
    (hx1 : x ≤ 1) :
    greenX α x y =
      Real.cosh ((1 - x) * Real.sqrt (2 * α)) * Real.cosh ((1 + y) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) := by
  have h1 := integral_image_sum_half_laplace hα (x - y)
  have h2 := integral_image_sum_half_laplace hα (x + y + 2)
  have hsplit : Set.EqOn (fun t : ℝ ↦ Real.exp (-α * t) * pX t x y)
      (fun t : ℝ ↦
        Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          ∑' n : ℤ, Real.exp (-((x - y) + 4 * (n : ℝ)) ^ 2 / (2 * t))) +
        Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          ∑' n : ℤ, Real.exp (-((x + y + 2) + 4 * (n : ℝ)) ^ 2 / (2 * t)))) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    rw [pX_apply, (summable_exp_sub_image x y ht0).tsum_add (summable_exp_add_image x y ht0)]
    have heq2 : (∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) =
        ∑' n : ℤ, Real.exp (-((x + y + 2) + 4 * (n : ℝ)) ^ 2 / (2 * t)) :=
      tsum_congr fun n ↦ by congr 2; ring
    rw [heq2]; ring
  rw [greenX_apply, setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add h1.1 h2.1,
    h1.2, h2.2]
  set r := Real.sqrt (2 * α)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  rw [tsum_exp_neg_mul_abs_shift r hr (by linarith) (by linarith),
    tsum_exp_neg_mul_abs_shift r hr (by linarith) (by linarith)]
  have h1sub_ne : 1 - Real.exp (-4 * r) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
  have hsh_eq : Real.sinh (2 * r) =
      Real.exp (2 * r) * (1 - Real.exp (-4 * r)) / 2 := by
    rw [Real.sinh_eq, show -(2 * r) = 2 * r + -4 * r by ring, Real.exp_add]
    ring
  have hch_eq : 4 * Real.cosh ((1 - x) * r) * Real.cosh ((1 + y) * r) =
      Real.exp (2 * r) * ((Real.exp (-r * (x - y)) + Real.exp (-r * (4 - (x - y)))) +
        (Real.exp (-r * (x + y + 2)) + Real.exp (-r * (4 - (x + y + 2))))) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have ha : Real.exp (2 * r) * Real.exp (-r * (x - y)) =
        Real.exp ((1 - x) * r) * Real.exp ((1 + y) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp (2 * r) * Real.exp (-r * (4 - (x - y))) =
        Real.exp (-((1 - x) * r)) * Real.exp (-((1 + y) * r)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hc' : Real.exp (2 * r) * Real.exp (-r * (x + y + 2)) =
        Real.exp ((1 - x) * r) * Real.exp (-((1 + y) * r)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hd : Real.exp (2 * r) * Real.exp (-r * (4 - (x + y + 2))) =
        Real.exp (-((1 - x) * r)) * Real.exp ((1 + y) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination -ha - hb - hc' - hd
  have hsh_ne : Real.sinh (2 * r) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
  rw [eq_div_iff (mul_ne_zero hr.ne' hsh_ne), hsh_eq]
  set E1 := Real.exp (-r * (x - y)) + Real.exp (-r * (4 - (x - y)))
  set E2 := Real.exp (-r * (x + y + 2)) + Real.exp (-r * (4 - (x + y + 2)))
  set D := 1 - Real.exp (-4 * r)
  set E0 := Real.exp (2 * r)
  set C := Real.cosh ((1 - x) * r) * Real.cosh ((1 + y) * r)
  have hrel : 4 * C = E0 * (E1 + E2) := by
    dsimp only [C, E0, E1, E2]; rw [← mul_assoc]; exact hch_eq
  field_simp [hr.ne', h1sub_ne]
  linear_combination -hrel

/-- Symmetric form of `greenX_eq_hyperbolic` for `-1 ≤ x ≤ y ≤ 1` and `α > 0`. -/
theorem greenX_eq_hyperbolic_of_le {α x y : ℝ} (hα : 0 < α) (hx1 : -1 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) :
    greenX α x y =
      Real.cosh ((1 - y) * Real.sqrt (2 * α)) * Real.cosh ((1 + x) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) :=
  (greenX_symm α x y).trans (greenX_eq_hyperbolic hα hx1 hxy hy1)

/-- Hyperbolic closed form of `greenY` for `-1 ≤ y ≤ x ≤ 1` and `α > 0`:
$G_\alpha^Y(x, y) = \frac{\sinh((1-x)\sqrt{2\alpha}) \sinh((y+1)\sqrt{2\alpha})}
{\sqrt{2\alpha} \sinh(2\sqrt{2\alpha})}$. -/
theorem greenY_eq_hyperbolic {α x y : ℝ} (hα : 0 < α) (hy1 : -1 ≤ y) (hyx : y ≤ x)
    (hx1 : x ≤ 1) :
    greenY α x y =
      Real.sinh ((1 - x) * Real.sqrt (2 * α)) * Real.sinh ((y + 1) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) := by
  have h1 := integral_image_sum_half_laplace hα (x - y)
  have h2 := integral_image_sum_half_laplace hα (x + y + 2)
  have hsplit : Set.EqOn (fun t : ℝ ↦ Real.exp (-α * t) * pY t x y)
      (fun t : ℝ ↦
        Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          ∑' n : ℤ, Real.exp (-((x - y) + 4 * (n : ℝ)) ^ 2 / (2 * t))) -
        Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          ∑' n : ℤ, Real.exp (-((x + y + 2) + 4 * (n : ℝ)) ^ 2 / (2 * t)))) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    rw [pY_apply, (summable_exp_sub_image x y ht0).tsum_sub (summable_exp_add_image x y ht0)]
    have heq2 : (∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) =
        ∑' n : ℤ, Real.exp (-((x + y + 2) + 4 * (n : ℝ)) ^ 2 / (2 * t)) :=
      tsum_congr fun n ↦ by congr 2; ring
    rw [heq2]; ring
  rw [greenY_apply, setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub h1.1 h2.1,
    h1.2, h2.2]
  set r := Real.sqrt (2 * α)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  rw [tsum_exp_neg_mul_abs_shift r hr (by linarith) (by linarith),
    tsum_exp_neg_mul_abs_shift r hr (by linarith) (by linarith)]
  have h1sub_ne : 1 - Real.exp (-4 * r) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
  have hsh_eq : Real.sinh (2 * r) =
      Real.exp (2 * r) * (1 - Real.exp (-4 * r)) / 2 := by
    rw [Real.sinh_eq, show -(2 * r) = 2 * r + -4 * r by ring, Real.exp_add]
    ring
  have hsh_prod : 4 * Real.sinh ((1 - x) * r) * Real.sinh ((y + 1) * r) =
      Real.exp (2 * r) * ((Real.exp (-r * (x - y)) + Real.exp (-r * (4 - (x - y)))) -
        (Real.exp (-r * (x + y + 2)) + Real.exp (-r * (4 - (x + y + 2))))) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have ha : Real.exp (2 * r) * Real.exp (-r * (x - y)) =
        Real.exp ((1 - x) * r) * Real.exp ((y + 1) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp (2 * r) * Real.exp (-r * (4 - (x - y))) =
        Real.exp (-((1 - x) * r)) * Real.exp (-((y + 1) * r)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hc' : Real.exp (2 * r) * Real.exp (-r * (x + y + 2)) =
        Real.exp ((1 - x) * r) * Real.exp (-((y + 1) * r)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hd : Real.exp (2 * r) * Real.exp (-r * (4 - (x + y + 2))) =
        Real.exp (-((1 - x) * r)) * Real.exp ((y + 1) * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination -ha - hb + hc' + hd
  have hsh_ne : Real.sinh (2 * r) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
  rw [eq_div_iff (mul_ne_zero hr.ne' hsh_ne), hsh_eq]
  set E1 := Real.exp (-r * (x - y)) + Real.exp (-r * (4 - (x - y)))
  set E2 := Real.exp (-r * (x + y + 2)) + Real.exp (-r * (4 - (x + y + 2)))
  set D := 1 - Real.exp (-4 * r)
  set E0 := Real.exp (2 * r)
  set S := Real.sinh ((1 - x) * r) * Real.sinh ((y + 1) * r)
  have hrel : 4 * S = E0 * (E1 - E2) := by
    dsimp only [S, E0, E1, E2]; rw [← mul_assoc]; exact hsh_prod
  field_simp [hr.ne', h1sub_ne]
  linear_combination -hrel

/-- Symmetric form of `greenY_eq_hyperbolic` for `-1 ≤ x ≤ y ≤ 1` and `α > 0`. -/
theorem greenY_eq_hyperbolic_of_le {α x y : ℝ} (hα : 0 < α) (hx1 : -1 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) :
    greenY α x y =
      Real.sinh ((1 - y) * Real.sqrt (2 * α)) * Real.sinh ((x + 1) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) :=
  (greenY_symm α x y).trans (greenY_eq_hyperbolic hα hx1 hxy hy1)

/-- Integrability of `t ↦ exp (-c * t)` on `(0, ∞)` for `c > 0`. -/
theorem integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ Real.exp (-c * t)) = fun t ↦ Real.exp (-(c * t)) :=
    funext fun t ↦ by congr 1; ring
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u)) 0 hc).mpr
    (by simpa using integrableOn_exp_neg_Ioi 0)
  exact hcomp.congr_fun (fun t _ ↦ by dsimp only; congr 1; ring) measurableSet_Ioi

/-- Integral `∫_{0}^{∞} exp (-c * t) dt = 1 / c` for `c > 0`. -/
theorem integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) = 1 / c := by
  have heq : (fun t : ℝ ↦ Real.exp (-c * t)) = fun t ↦ Real.exp (-(c * t)) :=
    funext fun t ↦ by congr 1; ring
  rw [heq, integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 hc, mul_zero,
    integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one, one_div]

private lemma summable_one_div_add_eigenVal {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ ↦ 1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) := by
  have h2 : Summable fun n : ℕ ↦ (8 / Real.pi ^ 2) * (((n + 1 : ℝ) ^ 2)⁻¹) := by
    have hnat : Summable fun n : ℕ ↦ (((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    exact (hnat.comp_injective Nat.succ_injective).congr
      (fun n ↦ by simp [Nat.cast_succ]) |>.mul_left (8 / Real.pi ^ 2)
  refine h2.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hpos : 0 < (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 := by positivity
  calc
    1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)
      ≤ 1 / ((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) :=
        one_div_le_one_div_of_le hpos (by linarith)
    _ = (8 / Real.pi ^ 2) * (((n + 1 : ℝ) ^ 2)⁻¹) := by
        field_simp [Real.pi_ne_zero]

private lemma spectral_green_tsum_integral {α : ℝ} (hα : 0 < α) (a b : ℕ → ℝ)
    (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    IntegrableOn (fun t : ℝ ↦
      ∑' n : ℕ, Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) * a n * b n)
      (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ),
      ∑' n : ℕ, Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) * a n * b n =
      ∑' n : ℕ, (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) * a n * b n := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) * a n * b n
  have hc : ∀ n : ℕ, 0 < α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 := fun _ ↦ by positivity
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) := fun n ↦ by
    have hexp_int : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t))) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi (hc n)).congr_fun
        (fun t _ ↦ by dsimp only; congr 1; ring) measurableSet_Ioi
    exact (hexp_int.mul_const (a n)).mul_const (b n)
  have hF_sum_norm : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    refine (summable_one_div_add_eigenVal hα).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hbd : ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖F n t‖ ≤ Real.exp (-(α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := fun t _ ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) * |a n| * |b n| ≤
          Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) * 1 * 1 := by
        gcongr
        · exact ha n
        · exact hb n
      refine h1.trans_eq ?_
      rw [mul_one, mul_one]
      congr 1; ring
    exact (setIntegral_mono_on (hF_int n).norm (integrableOn_exp_neg_mul_Ioi (hc n))
      measurableSet_Ioi hbd).trans_eq (integral_Ioi_exp_neg_mul (hc n))
  have hF_pt : ∀ t ∈ Set.Ioi (0 : ℝ), Summable fun n : ℕ ↦ F n t := fun t ht ↦ by
    have ht0 : 0 < t := ht
    refine ((summable_exp_neg_lambda_mul ht0).mul_left (Real.exp (-α * t))).of_norm_bounded
      fun n ↦ ?_
    dsimp only [F]
    have hexp : Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) =
        Real.exp (-α * t) * Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_assoc (Real.exp (-α * t)), mul_assoc (Real.exp (-α * t)), Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_exp_neg_lambda_mul_trig_le t n (ha n) (hb n)) (Real.exp_pos _).le
  refine ⟨integrableOn_tsum_of_summable_integral_norm hF_int hF_sum_norm hF_pt
    Finset.range tendsto_finset_range, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [integral_mul_const, integral_mul_const, show (fun t : ℝ ↦
      Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t))) =
      fun t : ℝ ↦ Real.exp (-(α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) from
    funext fun t ↦ by congr 1; ring, integral_Ioi_exp_neg_mul (hc n)]

/-- Spectral expansion of `greenX` for all `x, y : ℝ` and `α > 0`:
$G_\alpha^X(x, y) = \frac{1}{2}\left(\frac{1}{2\alpha} + \sum_{n=1}^\infty
\frac{1}{\alpha + n^2\pi^2/8} \cos\left(\frac{n\pi(x+1)}{2}\right)
\cos\left(\frac{n\pi(y+1)}{2}\right)\right)$. -/
theorem greenX_eq_spectral {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    greenX α x y =
      (1 / 2) * (1 / (2 * α) + ∑' n : ℕ,
        (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) := by
  have hsp := spectral_green_tsum_integral hα
    (fun n ↦ Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2))
    (fun n ↦ Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))
    (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
  have hconst_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-α * t)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hα).const_mul _
  have heq : Set.EqOn (fun t : ℝ ↦ Real.exp (-α * t) * pX t x y)
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-α * t) + ∑' n : ℕ,
        Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    rw [spectral_rep_RBM x y ht0]
    have hsum : Real.exp (-α * t) * ∑' n : ℕ,
        Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) =
        ∑' n : ℕ, Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 1; congr 1; congr 1; ring
    linear_combination (1 / 2 : ℝ) * hsum
  rw [greenX_apply, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_add hconst_int hsp.1, integral_const_mul, integral_Ioi_exp_neg_mul hα, hsp.2]
  ring

/-- Spectral expansion of `greenY` for all `x, y : ℝ` and `α > 0`:
$G_\alpha^Y(x, y) = \frac{1}{2}\sum_{n=1}^\infty \frac{1}{\alpha + n^2\pi^2/8}
\sin\left(\frac{n\pi(x+1)}{2}\right) \sin\left(\frac{n\pi(y+1)}{2}\right)$. -/
theorem greenY_eq_spectral {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    greenY α x y =
      (1 / 2) * ∑' n : ℕ,
        (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
  have hsp := spectral_green_tsum_integral hα
    (fun n ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2))
    (fun n ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))
    (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
  have heq : Set.EqOn (fun t : ℝ ↦ Real.exp (-α * t) * pY t x y)
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑' n : ℕ,
        Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    rw [spectral_rep_KBM x y ht0]
    have hsum : Real.exp (-α * t) * ∑' n : ℕ,
        Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) =
        ∑' n : ℕ, Real.exp (-((α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 1; congr 1; congr 1; ring
    linear_combination (1 / 2 : ℝ) * hsum
  rw [greenY_apply, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hsp.2]

/-- Integrability of `t ↦ exp (-α * t) * pY t x y` on `(0, ∞)` for `α > 0`. -/
theorem integrableOn_exp_mul_pY {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * pY t x y) (Set.Ioi 0) := by
  have h1 := integral_image_sum_half_laplace hα (x - y)
  have h2 := integral_image_sum_half_laplace hα (x + y + 2)
  have heq : Set.EqOn (fun t : ℝ ↦ Real.exp (-α * t) * pY t x y)
      (fun t : ℝ ↦
        Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          ∑' n : ℤ, Real.exp (-((x - y) + 4 * (n : ℝ)) ^ 2 / (2 * t))) -
        Real.exp (-α * t) * ((1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          ∑' n : ℤ, Real.exp (-((x + y + 2) + 4 * (n : ℝ)) ^ 2 / (2 * t)))) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    rw [pY_apply, (summable_exp_sub_image x y ht0).tsum_sub (summable_exp_add_image x y ht0)]
    have heq2 : (∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) =
        ∑' n : ℤ, Real.exp (-((x + y + 2) + 4 * (n : ℝ)) ^ 2 / (2 * t)) :=
      tsum_congr fun n ↦ by congr 2; ring
    rw [heq2]; ring
  exact IntegrableOn.congr_fun (h1.1.sub h2.1) heq.symm measurableSet_Ioi

private lemma tendsto_sinh_mul_div_zero (c : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.sinh (c * u) / u) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh (c * u)) c 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).const_mul c).sinh).congr_deriv ?_
    simp
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simpa [div_eq_inv_mul] using hd

/-- Zero-discount killed Green function: for `-1 ≤ y ≤ x ≤ 1`,
$G_0^Y(x, y) = \frac{(1 - x)(y + 1)}{2}$, proved via monotone convergence $\alpha \downarrow 0$
from `pY_nonneg_of_mem_Icc` and `greenY_eq_hyperbolic`. -/
theorem greenY_zero_eq {x y : ℝ} (hy1 : -1 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    greenY 0 x y = (1 - x) * (y + 1) / 2 := by
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
  have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy1, by linarith⟩
  let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα_pos : ∀ n : ℕ, 0 < α n := fun n ↦ by positivity
  let F : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (-α n * t) * pY t x y
  have hF_meas : ∀ n : ℕ,
      AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (F n t)) (volume.restrict (Set.Ioi 0)) := fun n ↦
    (integrableOn_exp_mul_pY (hα_pos n) x y).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpY_nonneg : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), 0 ≤ pY t x y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact pY_nonneg_of_mem_Icc ht hxIcc hyIcc
  have hF_mono : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
      Monotone fun n : ℕ ↦ ENNReal.ofReal (F n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hpY0 : 0 ≤ pY t x y := pY_nonneg_of_mem_Icc ht0 hxIcc hyIcc
    intro m n hmn
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hpY0)
    have hα_anti : α n ≤ α m :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    nlinarith
  have hpY_meas : AEStronglyMeasurable (fun t : ℝ ↦ pY t x y) (volume.restrict (Set.Ioi 0)) := by
    have hsp := spectral_green_tsum_integral one_pos
      (fun n ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2))
      (fun n ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))
      (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
    have heq : Set.EqOn (fun t : ℝ ↦ pY t x y)
        (fun t : ℝ ↦ Real.exp (1 * t) * ((1 / 2 : ℝ) * ∑' n : ℕ,
          Real.exp (-((1 + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) *
            Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
            Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      have ht0 : 0 < t := ht
      rw [spectral_rep_KBM x y ht0]
      have hsum : Real.exp (1 * t) * ∑' n : ℕ,
          Real.exp (-((1 + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) *
            Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
            Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) =
          ∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
            Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
            Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
        congr 1; congr 1; congr 1; ring
      linear_combination -(1 / 2 : ℝ) * hsum
    have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (1 * t)) := by fun_prop
    exact (hexp_cont.aestronglyMeasurable.mul
      (hsp.1.aestronglyMeasurable.const_mul _)).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ (heq ht).symm))
  have hF_tendsto : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (F n t)) atTop
        (𝓝 (ENNReal.ofReal (pY t x y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hα_lim : Tendsto α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hα_tendsto : Tendsto (fun n : ℕ ↦ -α n * t) atTop (𝓝 0) := by
      simpa using (hα_lim.neg.mul_const t)
    simpa [F] using (Real.continuous_exp.continuousAt.tendsto.comp hα_tendsto).mul_const (pY t x y)
  have hmct := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono hF_tendsto
  have hlhs_eq : ∀ n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (F n t) =
      ENNReal.ofReal (greenY (α n) x y) := fun n ↦ by
    rw [greenY_apply, ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_pY (hα_pos n) x y)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (pY_nonneg_of_mem_Icc ht hxIcc hyIcc)
  simp_rw [hlhs_eq] at hmct
  have hr_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * α n)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity))⟩
    have hα_lim : Tendsto α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : Tendsto (fun n : ℕ ↦ 2 * α n) atTop (𝓝 0) := by
      simpa using hα_lim.const_mul (2 : ℝ)
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h0
    simpa only [Function.comp_def, Real.sqrt_zero] using hsqrt
  have hgreen_tendsto : Tendsto (fun n : ℕ ↦ greenY (α n) x y) atTop
      (𝓝 ((1 - x) * (y + 1) / 2)) := by
    have heq : (fun n : ℕ ↦ greenY (α n) x y) = fun n : ℕ ↦
        ((Real.sinh ((1 - x) * Real.sqrt (2 * α n)) / Real.sqrt (2 * α n)) *
          (Real.sinh ((y + 1) * Real.sqrt (2 * α n)) / Real.sqrt (2 * α n))) /
          (Real.sinh (2 * Real.sqrt (2 * α n)) / Real.sqrt (2 * α n)) := by
      ext n
      rw [greenY_eq_hyperbolic (hα_pos n) hy1 hyx hx1]
      have hr0 : Real.sqrt (2 * α n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [hr0]
    rw [heq]
    exact (((tendsto_sinh_mul_div_zero (1 - x)).comp hr_tendsto).mul
      ((tendsto_sinh_mul_div_zero (y + 1)).comp hr_tendsto)).div
      ((tendsto_sinh_mul_div_zero 2).comp hr_tendsto) (by norm_num)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgreen_tendsto
  have hlin_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (pY t x y) =
      ENNReal.ofReal ((1 - x) * (y + 1) / 2) := tendsto_nhds_unique hmct hlim
  rw [greenY_apply, show (fun t : ℝ ↦ Real.exp (-0 * t) * pY t x y) = fun t : ℝ ↦ pY t x y from
      funext fun t ↦ by simp,
    integral_eq_lintegral_of_nonneg_ae hpY_nonneg hpY_meas, hlin_eq, ENNReal.toReal_ofReal]
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hy1' : 0 ≤ y + 1 := by linarith
  positivity

/-- Symmetric form of `greenY_zero_eq` for `-1 ≤ x ≤ y ≤ 1`. -/
theorem greenY_zero_eq_of_le {x y : ℝ} (hx1 : -1 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    greenY 0 x y = (1 - y) * (x + 1) / 2 :=
  (greenY_symm 0 x y).trans (greenY_zero_eq hx1 hxy hy1)

/-- Reflected Brownian Green function hyperbolic-spectral identity for `-1 ≤ y ≤ x ≤ 1` and
`α > 0`. -/
theorem theorem_t11_RBMG2 {α x y : ℝ} (hα : 0 < α) (hy1 : -1 ≤ y) (hyx : y ≤ x)
    (hx1 : x ≤ 1) :
    Real.cosh ((1 - x) * Real.sqrt (2 * α)) * Real.cosh ((1 + y) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) =
      (1 / 2) * (1 / (2 * α) + ∑' n : ℕ,
        (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) :=
  (greenX_eq_hyperbolic hα hy1 hyx hx1).symm.trans (greenX_eq_spectral hα x y)

/-- Reflected Brownian Green function hyperbolic-spectral identity in the symmetric ordering
`-1 ≤ x ≤ y ≤ 1` for `α > 0`. -/
theorem theorem_t11_RBMG2_of_le {α x y : ℝ} (hα : 0 < α) (hx1 : -1 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) :
    Real.cosh ((1 - y) * Real.sqrt (2 * α)) * Real.cosh ((1 + x) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) =
      (1 / 2) * (1 / (2 * α) + ∑' n : ℕ,
        (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) :=
  (greenX_eq_hyperbolic_of_le hα hx1 hxy hy1).symm.trans (greenX_eq_spectral hα x y)

/-- Killed Brownian Green function hyperbolic-spectral identity for `-1 ≤ y ≤ x ≤ 1` and
`α > 0`. -/
theorem theorem_t11_KBMG2 {α x y : ℝ} (hα : 0 < α) (hy1 : -1 ≤ y) (hyx : y ≤ x)
    (hx1 : x ≤ 1) :
    Real.sinh ((1 - x) * Real.sqrt (2 * α)) * Real.sinh ((y + 1) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) =
      (1 / 2) * ∑' n : ℕ,
        (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) :=
  (greenY_eq_hyperbolic hα hy1 hyx hx1).symm.trans (greenY_eq_spectral hα x y)

/-- Killed Brownian Green function hyperbolic-spectral identity in the symmetric ordering
`-1 ≤ x ≤ y ≤ 1` for `α > 0`. -/
theorem theorem_t11_KBMG2_of_le {α x y : ℝ} (hα : 0 < α) (hx1 : -1 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) :
    Real.sinh ((1 - y) * Real.sqrt (2 * α)) * Real.sinh ((x + 1) * Real.sqrt (2 * α)) /
        (Real.sqrt (2 * α) * Real.sinh (2 * Real.sqrt (2 * α))) =
      (1 / 2) * ∑' n : ℕ,
        (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) :=
  (greenY_eq_hyperbolic_of_le hα hx1 hxy hy1).symm.trans (greenY_eq_spectral hα x y)

end Papers.arxiv_2303_05942

end
end
