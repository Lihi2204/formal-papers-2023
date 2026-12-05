module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski, "Simple
   proofs of certain inequalities with logarithmic coefficients of univalent functions",
   arXiv:2311.09901v2, https://arxiv.org/abs/2311.09901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.SchlichtSubclasses.Rogosinski
import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic Coefficient Bounds for the Convex Class $\mathcal{K}$

Formalizes Section 3 of Milutin Obradović and Nikola Tuneski, "Simple proofs of certain
inequalities with logarithmic coefficients of univalent functions" (`arXiv:2311.09901v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the paper, $\mathcal{K}$ consists of normalized analytic functions on the unit disc
$\mathbb{D} = \{z : |z| < 1\}$ that map $\mathbb{D}$ univalently onto a convex domain, matching
`Complex.IsSchlicht f ∧ Convex ℝ (f '' Metric.ball 0 1)` and equivalently
`Complex.IsConvexAnalytic f`. We prove Trimble's quadratic coefficient inequality
$|a_3 - a_2^2| \le \frac{1}{3}(1 - |a_2|^2)$ via Pommerenke's Carathéodory inequality, deduce
the bounds $-\frac{1}{\sqrt{10}} \le |\gamma_2| - |\gamma_1| \le \frac{1}{6}$, construct the
extremal family $f_{\lambda}$ by radial integration, verify its convexity and Taylor coefficients,
and establish sharpness of Trimble's bound and of the upper logarithmic coefficient bound
$\frac{1}{6}$ at $\lambda = 0$.

## Main declarations

- `Papers.arxiv_2311_09901.norm_a3_sub_a2_sq_le_of_isConvexAnalytic`,
  `Papers.arxiv_2311_09901.norm_a3_sub_a2_sq_le_of_convex_image`: Trimble's inequality
  $|a_3 - a_2^2| \le \frac{1}{3}(1 - |a_2|^2)$ on $\mathcal{K}$.
- `Papers.arxiv_2311_09901.norm_taylorCoeffZero_le_one_of_isConvexAnalytic`,
  `Papers.arxiv_2311_09901.norm_taylorCoeffZero_le_one_of_convex_image`: coefficient bound
  $|a_n| \le 1$ ($n \ge 1$) for convex univalent functions.
- `Papers.arxiv_2311_09901.extremalConvexFun`: the extremal family $f_{\lambda}$ on
  `Metric.ball (0 : ℂ) 1`, with derivative, convexity, Taylor coefficient, and Trimble sharpness
  theorems.
- `Papers.arxiv_2311_09901.diff_norm_logCoeff_two_one_bounds_of_isConvexAnalytic`,
  `Papers.arxiv_2311_09901.diff_norm_logCoeff_two_one_bounds_of_convex_image`: the bounds
  $-\frac{1}{\sqrt{10}} \le |\gamma_2| - |\gamma_1| \le \frac{1}{6}$ on $\mathcal{K}$.
- `Papers.arxiv_2311_09901.isConvexAnalytic_extremalConvexFun_zero`,
  `Papers.arxiv_2311_09901.diff_norm_logCoeff_two_one_extremalConvexFun_zero`: sharpness of
  the upper bound $\frac{1}{6}$ at $f_0$.

## Source correspondence

In `main.tex` (Section 3, lines 130–185, and line 80):
- Line 80 (`\mathcal{K}` definition): bridged via
  `Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball`.
- Lemma 1 (lines 134–140): `norm_a3_sub_a2_sq_le_of_isConvexAnalytic`,
  `norm_a3_sub_a2_sq_le_of_convex_image`, `extremalConvexFun`, `isConvexAnalytic_extremalConvexFun`,
  `taylorCoeffZero_extremalConvexFun_two`, `taylorCoeffZero_extremalConvexFun_three`,
  `norm_a3_sub_a2_sq_extremalConvexFun`. For the sign discrepancy in the displayed $z^2$-coefficient
  of $f_{\lambda}$ (line 138) and the sign-corrected family `extremalConvexFun (-l)`, see
  `README.md` (`## Formalization Notes`).
- Line 142 ($|a_n| \le 1$): `norm_taylorCoeffZero_le_one_of_isConvexAnalytic`,
  `norm_taylorCoeffZero_le_one_of_convex_image`.
- Theorem 2 (lines 145–180): `diff_norm_logCoeff_two_one_bounds_of_isConvexAnalytic`,
  `diff_norm_logCoeff_two_one_bounds_of_convex_image`,
  `isConvexAnalytic_extremalConvexFun_zero`,
  `isSchlicht_and_convex_image_extremalConvexFun_zero`,
  `diff_norm_logCoeff_two_one_extremalConvexFun_zero`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2311_09901

/-! ### Trimble's quadratic inequality and convex coefficient bound -/

section TrimbleAndCoeffBounds

private lemma deriv_one_two_log_deriv_plus_one {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    let p : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv f) z / deriv f z
    IsNormalizedCaratheodory p ∧
      deriv p 0 = 2 * taylorCoeffZero f 2 ∧
      iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2 / 2 =
        6 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
  intro p
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfA := hf.isNormalizedAnalytic
  have hf0_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := hfA.differentiableOn
  have hf1_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf0_diff.deriv isOpen_ball
  have hf2_diff : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) :=
    hf1_diff.deriv isOpen_ball
  have hf3_diff : DifferentiableOn ℂ (deriv (deriv (deriv f))) (Metric.ball 0 1) :=
    hf2_diff.deriv isOpen_ball
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      ((differentiableOn_id.mul hf2_diff).div hf1_diff fun _ hz ↦ hf.deriv_ne_zero hz)
  have hp_car : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr
        ⟨hp_diff, fun z hz ↦ (hf.re_one_add_mul_deriv_div_pos hz).le⟩, by simp [p]⟩
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hmul_ev : (fun z ↦ p z * deriv f z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv f z + z * deriv (deriv f) z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    dsimp only [p]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hf.deriv_ne_zero hz)]
  have hd1_ev : (fun z ↦ deriv p z * deriv f z + p z * deriv (deriv f) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * deriv (deriv f) z + z * deriv (deriv (deriv f)) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hmul_ev.eventuallyEq_nhds] with z hz heq
    have hL := (hd hp_diff z hz).fun_mul (hd hf1_diff z hz)
    have hR := (hd hf1_diff z hz).fun_add ((hasDerivAt_id' z).fun_mul (hd hf2_diff z hz))
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have hp0 : p 0 = 1 := by simp [p]
  have hf'0 : deriv f 0 = 1 := hfA.deriv_zero
  have hp1 : deriv p 0 = deriv (deriv f) 0 := by
    have h1 := hd1_ev.self_of_nhds
    simp only [hp0, hf'0, mul_one, one_mul, zero_mul, add_zero] at h1
    linear_combination h1
  have hp2 : iteratedDeriv 2 p 0 = 2 * deriv (deriv (deriv f)) 0 - 2 * (deriv (deriv f) 0) ^ 2 := by
    have hp2_d : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hd (hp_diff.deriv isOpen_ball) 0 h0
    have hL := (hp2_d.fun_mul (hd hf1_diff 0 h0)).fun_add
      ((hd hp_diff 0 h0).fun_mul (hd hf2_diff 0 h0))
    have hR := ((hd hf2_diff 0 h0).const_mul 2).fun_add
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hf3_diff 0 h0))
    have hEq := hL.deriv.symm.trans (hd1_ev.deriv_eq.trans hR.deriv)
    simp only [hp0, hf'0, mul_one, one_mul, zero_mul, add_zero, hp1] at hEq
    linear_combination hEq
  have ha2 : deriv (deriv f) 0 = 2 * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have ha3 : deriv (deriv (deriv f)) 0 = 6 * taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; ring
  refine ⟨hp_car, by rw [hp1, ha2], ?_⟩
  rw [hp2, hp1, ha2, ha3]
  ring

/-- **Trimble's quadratic coefficient inequality on `Complex.IsConvexAnalytic`.** For every
`f ∈ Complex.IsConvexAnalytic` with Taylor coefficients $a_2$ and $a_3$ at $0$,
$\|a_3 - a_2^2\| \le \frac{1}{3}(1 - \|a_2\|^2)$. -/
theorem norm_a3_sub_a2_sq_le_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤
      (1 - ‖taylorCoeffZero f 2‖ ^ 2) / 3 := by
  obtain ⟨hp_car, hp1, hp2⟩ := deriv_one_two_log_deriv_plus_one hf
  have hpom := hp_car.norm_coeff_two_sub_half_sq_le
  rw [hp2, hp1, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat] at hpom
  linarith

/-- **Trimble's quadratic coefficient inequality (geometric form).** Every schlicht function `f`
mapping `Metric.ball (0 : ℂ) 1` onto a real-convex set satisfies
$\|a_3 - a_2^2\| \le \frac{1}{3}(1 - \|a_2\|^2)$. -/
theorem norm_a3_sub_a2_sq_le_of_convex_image {f : ℂ → ℂ} (hfS : IsSchlicht f)
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) :
    ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤
      (1 - ‖taylorCoeffZero f 2‖ ^ 2) / 3 :=
  norm_a3_sub_a2_sq_le_of_isConvexAnalytic
    (PaperLib.Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball.mpr ⟨hfS, hconv⟩)

/-- **Taylor coefficient bound on `Complex.IsConvexAnalytic`.** For every
`f ∈ Complex.IsConvexAnalytic` and every $n \ge 1$, $\|a_n\| \le 1$. -/
theorem norm_taylorCoeffZero_le_one_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {n : ℕ} (hn : 1 ≤ n) : ‖taylorCoeffZero f n‖ ≤ 1 :=
  PaperLib.Complex.IsConvexAnalytic.rogosinski_norm_taylorCoeffZero_le_one hf
    (IsSubordinate.refl f) hf.isNormalizedAnalytic.differentiableOn hn

/-- **Taylor coefficient bound (geometric form).** Every schlicht function `f` mapping
`Metric.ball (0 : ℂ) 1` onto a real-convex set satisfies $\|a_n\| \le 1$ for every $n \ge 1$. -/
theorem norm_taylorCoeffZero_le_one_of_convex_image {f : ℂ → ℂ} (hfS : IsSchlicht f)
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ 1 :=
  norm_taylorCoeffZero_le_one_of_isConvexAnalytic
    (PaperLib.Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball.mpr ⟨hfS, hconv⟩) hn

end TrimbleAndCoeffBounds

/-! ### Extremal convex univalent family $f_{\lambda}$ -/

section ExtremalConvexFamily

/-- Extremal convex univalent family
$f_{\lambda}(z) = \int_0^z \left(\frac{1 - t}{1 + t}\right)^{\lambda} \frac{1}{1 - t^2}\,dt$,
represented along the radial segment $t = s z$ ($s \in [0, 1]$). -/
noncomputable def extremalConvexFun (l : ℝ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1,
    z * (((1 - (s : ℂ) * z) / (1 + (s : ℂ) * z)) ^ (l : ℂ) / (1 - ((s : ℂ) * z) ^ 2))

/-- Definitional formula for `extremalConvexFun l` as a function `ℂ → ℂ`. -/
theorem extremalConvexFun_def (l : ℝ) :
    extremalConvexFun l = fun z ↦
      ∫ s in (0 : ℝ)..1,
        z * (((1 - (s : ℂ) * z) / (1 + (s : ℂ) * z)) ^ (l : ℂ) / (1 - ((s : ℂ) * z) ^ 2)) := by
  ext z
  rw [extremalConvexFun]

/-- Pointwise evaluation formula for `extremalConvexFun`. -/
@[simp, grind =]
theorem extremalConvexFun_apply (l : ℝ) (z : ℂ) :
    extremalConvexFun l z =
      ∫ s in (0 : ℝ)..1,
        z * (((1 - (s : ℂ) * z) / (1 + (s : ℂ) * z)) ^ (l : ℂ) / (1 - ((s : ℂ) * z) ^ 2)) := by
  rw [extremalConvexFun]

/-- Every `extremalConvexFun l` vanishes at `0`. -/
theorem extremalConvexFun_zero (l : ℝ) : extremalConvexFun l 0 = 0 := by
  simp [extremalConvexFun_apply]

private lemma one_add_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 + w ≠ 0 := by
  intro h
  have hw1 : w = -1 := by linear_combination h
  have hn := congrArg norm hw1
  rw [norm_neg, norm_one] at hn
  linarith [mem_ball_zero_iff.mp hw]

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - w ≠ 0 := by
  intro h
  have hw1 : w = 1 := by linear_combination -h
  have hn := congrArg norm hw1
  rw [norm_one] at hn
  linarith [mem_ball_zero_iff.mp hw]

private lemma one_sub_sq_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - w ^ 2 ≠ 0 := by
  rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
  exact mul_ne_zero (one_sub_ne_zero_of_mem_ball hw) (one_add_ne_zero_of_mem_ball hw)

private lemma re_one_sub_div_one_add_pos {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 - w) / (1 + w)).re := by
  have h1add : 0 < Complex.normSq (1 + w) :=
    Complex.normSq_pos.mpr (one_add_ne_zero_of_mem_ball hw)
  have hw_sq : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
  rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  have hcalc : (1 - w).re * ((1 + w).re / Complex.normSq (1 + w)) -
      (1 - w).im * (-(1 + w).im / Complex.normSq (1 + w)) =
      (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
      Complex.add_im, zero_sub, zero_add, Complex.normSq_apply]
    ring
  rw [hcalc]
  exact div_pos (sub_pos.mpr hw_sq) h1add

private lemma re_one_add_div_one_sub_pos {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hneg : -w ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hw
  simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using re_one_sub_div_one_add_pos hneg

private lemma one_sub_div_one_add_mem_slitPlane {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (1 - w) / (1 + w) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_sub_div_one_add_pos hw))

private noncomputable def extremalConvexIntegrand (l : ℝ) (w : ℂ) : ℂ :=
  ((1 - w) / (1 + w)) ^ (l : ℂ) / (1 - w ^ 2)

private noncomputable def extremalConvexIntegrandDeriv (l : ℝ) (w : ℂ) : ℂ :=
  extremalConvexIntegrand l w * (2 * (w - (l : ℂ)) / (1 - w ^ 2))

private lemma extremalConvexIntegrand_zero (l : ℝ) : extremalConvexIntegrand l 0 = 1 := by
  simp [extremalConvexIntegrand]

private lemma extremalConvexIntegrand_ne_zero {l : ℝ} {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : extremalConvexIntegrand l w ≠ 0 := by
  have hq : (1 - w) / (1 + w) ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_div_one_add_mem_slitPlane hw)
  have hpow : ((1 - w) / (1 + w)) ^ (l : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  exact div_ne_zero hpow (one_sub_sq_ne_zero_of_mem_ball hw)

private lemma hasDerivAt_extremalConvexIntegrand (l : ℝ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (extremalConvexIntegrand l) (extremalConvexIntegrandDeriv l w) w := by
  have h1sub : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
  have h1add : 1 + w ≠ 0 := one_add_ne_zero_of_mem_ball hw
  have h1sq : 1 - w ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hw
  have hq_slit : (1 - w) / (1 + w) ∈ Complex.slitPlane := one_sub_div_one_add_mem_slitPlane hw
  have hq_ne : (1 - w) / (1 + w) ≠ 0 := Complex.slitPlane_ne_zero hq_slit
  have hq_d : HasDerivAt (fun x : ℂ ↦ (1 - x) / (1 + x)) (-2 / (1 + w) ^ 2) w := by
    refine (((hasDerivAt_id' w).const_sub 1).div ((hasDerivAt_id' w).const_add 1)
      h1add).congr_deriv ?_
    field_simp [h1add]
    ring
  have hpow_d := hq_d.cpow_const (c := (l : ℂ)) hq_slit
  have hden_d : HasDerivAt (fun x : ℂ ↦ 1 - x ^ 2) (-2 * w) w := by
    simpa [mul_comm] using (hasDerivAt_pow 2 w).const_sub (1 : ℂ)
  refine (hpow_d.div hden_d h1sq).congr_deriv ?_
  rw [Complex.cpow_sub _ _ hq_ne, Complex.cpow_one]
  dsimp only [extremalConvexIntegrandDeriv, extremalConvexIntegrand]
  have hsq : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
  rw [hsq]
  field_simp [h1sub, h1add]
  ring

private lemma continuousOn_extremalConvexIntegrand (l : ℝ) :
    ContinuousOn (extremalConvexIntegrand l) (Metric.ball 0 1) :=
  fun _ hw ↦ (hasDerivAt_extremalConvexIntegrand l hw).continuousAt.continuousWithinAt

private lemma continuousOn_extremalConvexIntegrandDeriv (l : ℝ) :
    ContinuousOn (extremalConvexIntegrandDeriv l) (Metric.ball 0 1) :=
  (continuousOn_extremalConvexIntegrand l).mul
    ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
      (continuousOn_const.sub (continuousOn_id.pow 2))
      fun _ hw ↦ one_sub_sq_ne_zero_of_mem_ball hw)

/-- Complex derivative of `extremalConvexFun l` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_extremalConvexFun (l : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (extremalConvexFun l) (((1 - z) / (1 + z)) ^ (l : ℂ) / (1 - z ^ 2)) z := by
  let g := extremalConvexIntegrand l
  let dg := extremalConvexIntegrandDeriv l
  let δ : ℝ := (1 - ‖z‖) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith [mem_ball_zero_iff.mp hz]
  let s : Set ℂ := Metric.closedBall z δ
  have hs : s ∈ 𝓝 z := closedBall_mem_nhds z hδ
  have hs_ball : ∀ w ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hw_norm : ‖w‖ ≤ δ + ‖z‖ := by
      have hdist : ‖w - z‖ ≤ δ := by simpa [s, dist_eq_norm] using mem_closedBall_iff_norm.mp hw
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z) z
      linarith
    have hmul : t * ‖w‖ ≤ 1 * (δ + ‖z‖) := mul_le_mul ht.2 hw_norm (norm_nonneg w) zero_le_one
    have hlt1 : δ + ‖z‖ < 1 := by
      dsimp only [δ]
      linarith [mem_ball_zero_iff.mp hz]
    linarith
  have hw_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hmul : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
    linarith [mem_ball_zero_iff.mp hw]
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * g ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ g ((t : ℂ) * w) + (t : ℂ) * w * dg ((t : ℂ) * w)
  have hF_eq : extremalConvexFun l = fun w ↦ ∫ t in (0 : ℝ)..1, F w t := by
    ext w
    rfl
  have hF_cont : ∀ w ∈ Metric.ball (0 : ℂ) 1, ContinuousOn (F w) (Set.Icc 0 1) := fun w hw ↦ by
    refine continuousOn_const.mul ((continuousOn_extremalConvexIntegrand l).comp ?_ ?_)
    · exact ((continuous_ofReal.continuousOn).mul continuousOn_const)
    · exact fun t ht ↦ hw_ball w hw t ht
  have hF'_cont_prod : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (s ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmul_cont : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) (s ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
    have hmaps : Set.MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1)
        (s ×ˢ Set.Icc (0 : ℝ) 1) (Metric.ball 0 1) :=
      fun p hp ↦ hs_ball p.1 hp.1 p.2 hp.2
    exact ((continuousOn_extremalConvexIntegrand l).comp hmul_cont hmaps).add
      (hmul_cont.mul ((continuousOn_extremalConvexIntegrandDeriv l).comp hmul_cont hmaps))
  have hF'_cont_z : ContinuousOn (F' z) (Set.Icc 0 1) := by
    have hcomp : F' z = (fun p : ℂ × ℝ ↦ F' p.1 p.2) ∘ fun t : ℝ ↦ (z, t) := rfl
    rw [hcomp]
    exact hF'_cont_prod.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨mem_closedBall_self hδ.le, ht⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z δ).prod isCompact_Icc).exists_bound_of_continuousOn
    hF'_cont_prod
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Ι 0 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hu : Ι (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
      rw [Set.uIoc_of_le zero_le_one]
      exact Set.Ioc_subset_Icc_self
    exact ((hF_cont w hw).mono hu).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume 0 1 :=
    (hF_cont z hz).intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ι 0 1)) := by
    have hu : Ι (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
      rw [Set.uIoc_of_le zero_le_one]
      exact Set.Ioc_subset_Icc_self
    exact (hF'_cont_z.mono hu).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, ‖F' w t‖ ≤ C :=
    Eventually.of_forall fun t ht w hw ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hC (w, t) ⟨hw, Set.Ioc_subset_Icc_self ht⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ w ∈ s, HasDerivAt (fun x ↦ F x t) (F' w t) w :=
    Eventually.of_forall fun t ht w hw ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htw : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 :=
        hs_ball w hw t (Set.Ioc_subset_Icc_self ht)
      have hlin : HasDerivAt (fun x : ℂ ↦ (t : ℂ) * x) (t : ℂ) w := by
        simpa using (hasDerivAt_id' w).const_mul (t : ℂ)
      have hcomp := (hasDerivAt_extremalConvexIntegrand l htw).comp w hlin
      refine ((hasDerivAt_id' w).mul hcomp).congr_deriv ?_
      dsimp only [F', Function.comp_apply]
      ring
  obtain ⟨hF'_int, hderiv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have hftc : (∫ t in (0 : ℝ)..1, F' z t) = g z := by
    let G : ℝ → ℂ := fun t ↦ (t : ℂ) * g ((t : ℂ) * z)
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (F' z t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := hw_ball z hz t ht
      have htz_d : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * z) z t := by
        simpa using (hasDerivAt_id' t).ofReal_comp.mul_const z
      have hcomp := (hasDerivAt_extremalConvexIntegrand l htz).scomp t htz_d
      refine ((hasDerivAt_id' t).ofReal_comp.mul hcomp).congr_deriv ?_
      dsimp only [F', Function.comp_apply, g, dg]
      rw [smul_eq_mul, Complex.ofReal_one]
      ring
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hF'_int
    simpa [G] using hsub
  rw [hF_eq]
  exact hderiv.congr_deriv hftc

/-- Every `extremalConvexFun l` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_extremalConvexFun (l : ℝ) :
    IsNormalizedAnalytic (extremalConvexFun l) := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hasDerivAt_extremalConvexFun l hz).differentiableAt.differentiableWithinAt,
      extremalConvexFun_zero l, ?_⟩
  have h0 := (hasDerivAt_extremalConvexFun l (mem_ball_self one_pos)).deriv
  simpa using h0

/-- For every `l ∈ Set.Icc (-1 : ℝ) 1`, `extremalConvexFun l` belongs to
`Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_extremalConvexFun {l : ℝ} (hl : l ∈ Set.Icc (-1 : ℝ) 1) :
    IsConvexAnalytic (extremalConvexFun l) := by
  have hev_all : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (extremalConvexFun l) =ᶠ[𝓝 z] extremalConvexIntegrand l := fun z hz ↦
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ (hasDerivAt_extremalConvexFun l hw).deriv
  refine isConvexAnalytic_iff.mpr ⟨isNormalizedAnalytic_extremalConvexFun l, ?_, ?_⟩
  · intro z hz
    rw [(hev_all z hz).self_of_nhds]
    exact extremalConvexIntegrand_ne_zero hz
  · intro z hz
    have hd1 : deriv (extremalConvexFun l) z = extremalConvexIntegrand l z :=
      (hev_all z hz).self_of_nhds
    have hd2 : deriv (deriv (extremalConvexFun l)) z = extremalConvexIntegrandDeriv l z := by
      rw [(hev_all z hz).deriv_eq, (hasDerivAt_extremalConvexIntegrand l hz).deriv]
    have hne_g : extremalConvexIntegrand l z ≠ 0 := extremalConvexIntegrand_ne_zero hz
    have h1sub : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
    have h1add : 1 + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
    have halg : 1 + z * deriv (deriv (extremalConvexFun l)) z / deriv (extremalConvexFun l) z =
        (((1 + l : ℝ) : ℂ) * ((1 - z) / (1 + z)) +
          ((1 - l : ℝ) : ℂ) * ((1 + z) / (1 - z))) / 2 := by
      rw [hd1, hd2]
      dsimp only [extremalConvexIntegrandDeriv]
      rw [show z * (extremalConvexIntegrand l z * (2 * (z - (l : ℂ)) / (1 - z ^ 2))) /
          extremalConvexIntegrand l z = z * (2 * (z - (l : ℂ)) / (1 - z ^ 2)) by
        field_simp [hne_g] ]
      have hsq : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
      push_cast
      rw [hsq]
      field_simp [h1sub, h1add]
      ring
    rw [halg]
    have hre_split : ((((1 + l : ℝ) : ℂ) * ((1 - z) / (1 + z)) +
        ((1 - l : ℝ) : ℂ) * ((1 + z) / (1 - z))) / 2).re =
        ((1 + l) * ((1 - z) / (1 + z)).re + (1 - l) * ((1 + z) / (1 - z)).re) / 2 := by
      simp only [div_ofNat_re, add_re, re_ofReal_mul]
    rw [hre_split]
    have hp1 : 0 < ((1 - z) / (1 + z)).re := re_one_sub_div_one_add_pos hz
    have hp2 : 0 < ((1 + z) / (1 - z)).re := re_one_add_div_one_sub_pos hz
    have h1l : 0 ≤ 1 + l := by linarith [hl.1]
    have h2l : 0 ≤ 1 - l := by linarith [hl.2]
    rcases eq_or_lt_of_le h1l with hzero | hpos
    · have h2pos : 0 < 1 - l := by linarith
      nlinarith
    · nlinarith

/-- For every `l ∈ Set.Icc (-1 : ℝ) 1`, `extremalConvexFun l` is schlicht. -/
theorem isSchlicht_extremalConvexFun {l : ℝ} (hl : l ∈ Set.Icc (-1 : ℝ) 1) :
    IsSchlicht (extremalConvexFun l) :=
  (isConvexAnalytic_extremalConvexFun hl).isSchlicht

/-- For every `l ∈ Set.Icc (-1 : ℝ) 1`, `extremalConvexFun l` maps `Metric.ball (0 : ℂ) 1` onto
a real-convex domain. -/
theorem convex_image_extremalConvexFun {l : ℝ} (hl : l ∈ Set.Icc (-1 : ℝ) 1) :
    Convex ℝ (extremalConvexFun l '' Metric.ball 0 1) :=
  (isConvexAnalytic_extremalConvexFun hl).convex_image_ball

private lemma deriv_one_two_extremalConvexIntegrand_zero (l : ℝ) :
    deriv (extremalConvexIntegrand l) 0 = -2 * (l : ℂ) ∧
      deriv (deriv (extremalConvexIntegrand l)) 0 = 4 * (l : ℂ) ^ 2 + 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv (extremalConvexIntegrand l) 0 = -2 * (l : ℂ) := by
    rw [(hasDerivAt_extremalConvexIntegrand l h0).deriv]
    simp [extremalConvexIntegrandDeriv, extremalConvexIntegrand_zero]
  have hev : deriv (extremalConvexIntegrand l) =ᶠ[𝓝 (0 : ℂ)] extremalConvexIntegrandDeriv l :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0)
      fun w hw ↦ (hasDerivAt_extremalConvexIntegrand l hw).deriv
  have hr_d : HasDerivAt (fun w : ℂ ↦ 2 * (w - (l : ℂ)) / (1 - w ^ 2)) 2 0 := by
    have hnum : HasDerivAt (fun w : ℂ ↦ 2 * (w - (l : ℂ))) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).sub_const (l : ℂ)).const_mul (2 : ℂ)
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_sub (1 : ℂ)
    refine (hnum.div hden (by norm_num)).congr_deriv ?_
    norm_num
  have hprod : HasDerivAt (extremalConvexIntegrandDeriv l) (4 * (l : ℂ) ^ 2 + 2) 0 := by
    have hg0 := hasDerivAt_extremalConvexIntegrand l h0
    have heq_d : extremalConvexIntegrandDeriv l 0 = -2 * (l : ℂ) := by
      simp [extremalConvexIntegrandDeriv, extremalConvexIntegrand_zero]
    rw [heq_d] at hg0
    refine (hg0.mul hr_d).congr_deriv ?_
    rw [extremalConvexIntegrand_zero]
    ring
  exact ⟨hd0, hev.deriv_eq.trans hprod.deriv⟩

/-- Second Taylor coefficient at `0` of `extremalConvexFun l`:
`taylorCoeffZero (extremalConvexFun l) 2 = -(l : ℂ)`. -/
theorem taylorCoeffZero_extremalConvexFun_two (l : ℝ) :
    taylorCoeffZero (extremalConvexFun l) 2 = -(l : ℂ) := by
  have hev : deriv (extremalConvexFun l) =ᶠ[𝓝 (0 : ℂ)] extremalConvexIntegrand l :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun w hw ↦ (hasDerivAt_extremalConvexFun l hw).deriv
  rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    (deriv_one_two_extremalConvexIntegrand_zero l).1]
  ring

/-- Third Taylor coefficient at `0` of `extremalConvexFun l`:
`taylorCoeffZero (extremalConvexFun l) 3 = (2 * (l : ℂ) ^ 2 + 1) / 3`. -/
theorem taylorCoeffZero_extremalConvexFun_three (l : ℝ) :
    taylorCoeffZero (extremalConvexFun l) 3 = (2 * (l : ℂ) ^ 2 + 1) / 3 := by
  have hev : deriv (extremalConvexFun l) =ᶠ[𝓝 (0 : ℂ)] extremalConvexIntegrand l :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun w hw ↦ (hasDerivAt_extremalConvexFun l hw).deriv
  rw [taylorCoeffZero_three, iteratedDeriv_succ', hev.iteratedDeriv_eq 2,
    iteratedDeriv_succ, iteratedDeriv_one, (deriv_one_two_extremalConvexIntegrand_zero l).2]
  ring

/-- Sharpness of Trimble's inequality: for every `l ∈ Set.Icc (-1 : ℝ) 1`, `extremalConvexFun l`
attains equality `‖a₃ - a₂²‖ = (1 - ‖a₂‖²) / 3`. -/
theorem norm_a3_sub_a2_sq_extremalConvexFun {l : ℝ} (hl : l ∈ Set.Icc (-1 : ℝ) 1) :
    ‖taylorCoeffZero (extremalConvexFun l) 3 - taylorCoeffZero (extremalConvexFun l) 2 ^ 2‖ =
      (1 - ‖taylorCoeffZero (extremalConvexFun l) 2‖ ^ 2) / 3 := by
  rw [taylorCoeffZero_extremalConvexFun_two, taylorCoeffZero_extremalConvexFun_three]
  have hsub : (2 * (l : ℂ) ^ 2 + 1) / 3 - (-(l : ℂ)) ^ 2 =
      (((1 - l ^ 2) / 3 : ℝ) : ℂ) := by
    push_cast
    ring
  have hnonneg : 0 ≤ (1 - l ^ 2) / 3 := by nlinarith [hl.1, hl.2]
  rw [hsub, Complex.norm_real, Real.norm_of_nonneg hnonneg, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Relation between `extremalConvexFun (-l)` and the kernel `((1 + t) / (1 - t)) ^ l / (1 - t ^ 2)`
on `Metric.ball (0 : ℂ) 1`. -/
theorem extremalConvexFun_neg_eq_integral (l : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extremalConvexFun (-l) z =
      ∫ s in (0 : ℝ)..1,
        z * (((1 + (s : ℂ) * z) / (1 - (s : ℂ) * z)) ^ (l : ℂ) / (1 - ((s : ℂ) * z) ^ 2)) := by
  rw [extremalConvexFun_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hsz : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hmul : s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
    linarith [mem_ball_zero_iff.mp hz]
  have hre : 0 < ((1 - (s : ℂ) * z) / (1 + (s : ℂ) * z)).re := re_one_sub_div_one_add_pos hsz
  have harg : ((1 - (s : ℂ) * z) / (1 + (s : ℂ) * z)).arg ≠ Real.pi := by
    intro hpi
    have hlt := (Complex.arg_eq_pi_iff.mp hpi).1
    linarith
  rw [Complex.ofReal_neg, Complex.cpow_neg, ← Complex.inv_cpow _ _ harg, inv_div]

/-- Second Taylor coefficient at `0` of `extremalConvexFun (-l)` equals `(l : ℂ)`. -/
theorem taylorCoeffZero_extremalConvexFun_neg_two (l : ℝ) :
    taylorCoeffZero (extremalConvexFun (-l)) 2 = (l : ℂ) := by
  rw [taylorCoeffZero_extremalConvexFun_two, Complex.ofReal_neg, neg_neg]

/-- Third Taylor coefficient at `0` of `extremalConvexFun (-l)` equals
`(2 * (l : ℂ) ^ 2 + 1) / 3`. -/
theorem taylorCoeffZero_extremalConvexFun_neg_three (l : ℝ) :
    taylorCoeffZero (extremalConvexFun (-l)) 3 = (2 * (l : ℂ) ^ 2 + 1) / 3 := by
  rw [taylorCoeffZero_extremalConvexFun_three]
  simp

/-- At `λ = 1`, `extremalConvexFun 1` is analytic convex with `a₂ = -1 ≠ 1`. -/
theorem extremalConvexFun_one_isConvexAnalytic_and_taylorCoeffZero_two_ne :
    IsConvexAnalytic (extremalConvexFun 1) ∧
      taylorCoeffZero (extremalConvexFun 1) 2 = -1 ∧
      taylorCoeffZero (extremalConvexFun 1) 2 ≠ (1 : ℂ) := by
  refine ⟨isConvexAnalytic_extremalConvexFun (by norm_num), ?_, ?_⟩
  · simpa using taylorCoeffZero_extremalConvexFun_two 1
  · rw [taylorCoeffZero_extremalConvexFun_two]
    norm_num

end ExtremalConvexFamily

/-! ### Bounds for $|\gamma_2| - |\gamma_1|$ on $\mathcal{K}$ and upper-bound sharpness -/

section ConvexLogCoeffBounds

private lemma norm_logCoeff_one_two_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    ‖logCoeff f 1‖ = ‖taylorCoeffZero f 2‖ / 2 ∧
      ‖logCoeff f 2‖ = ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 / 2‖ / 2 := by
  rw [hf.logCoeff_one, hf.logCoeff_two, ← taylorCoeffZero_two, ← taylorCoeffZero_three]
  have h1 : taylorCoeffZero f 2 / 2 = taylorCoeffZero f 2 / (2 : ℂ) := rfl
  have h2 : (2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) / 4 =
      (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 / 2) / 2 := by ring
  rw [h1, h2, norm_div, norm_div, Complex.norm_ofNat]
  exact ⟨rfl, rfl⟩

/-- **Logarithmic coefficient difference bounds on `Complex.IsConvexAnalytic`.** For every
`f ∈ Complex.IsConvexAnalytic`,
$-\frac{1}{\sqrt{10}} \le \|\gamma_2(f)\| - \|\gamma_1(f)\| \le \frac{1}{6}$. -/
theorem diff_norm_logCoeff_two_one_bounds_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) :
    -1 / Real.sqrt 10 ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ∧
      ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / 6 := by
  have htrim := norm_a3_sub_a2_sq_le_of_isConvexAnalytic hf
  have ha2_le : ‖taylorCoeffZero f 2‖ ≤ 1 :=
    norm_taylorCoeffZero_le_one_of_isConvexAnalytic hf (by decide)
  obtain ⟨hg1, hg2⟩ := norm_logCoeff_one_two_eq hf.isNormalizedAnalytic
  set a₂ : ℂ := taylorCoeffZero f 2
  set a₃ : ℂ := taylorCoeffZero f 3
  have ha2_nn : 0 ≤ ‖a₂‖ := norm_nonneg a₂
  constructor
  · rw [hg1, hg2]
    set s : ℝ := Real.sqrt 10
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    by_cases hlt : ‖a₂‖ < 2 / s
    · rw [show (-1 : ℝ) / s = -(1 / s) by ring]
      rw [show (2 : ℝ) / s = 2 * (1 / s) by ring] at hlt
      linarith [norm_nonneg (a₃ - a₂ ^ 2 / 2)]
    · push Not at hlt
      have htri : ‖a₂ ^ 2 / 2‖ - ‖a₃ - a₂ ^ 2‖ ≤ ‖a₃ - a₂ ^ 2 / 2‖ := by
        have hsum := norm_add_le (a₃ - a₂ ^ 2 / 2) (-(a₃ - a₂ ^ 2))
        rw [show a₃ - a₂ ^ 2 / 2 + -(a₃ - a₂ ^ 2) = a₂ ^ 2 / 2 by ring, norm_neg] at hsum
        linarith
      have hsq_half : ‖a₂ ^ 2 / 2‖ = ‖a₂‖ ^ 2 / 2 := by
        rw [norm_div, norm_pow, Complex.norm_ofNat]
      have hquad : 5 / 6 * ‖a₂‖ ^ 2 - 1 / 3 ≤ ‖a₃ - a₂ ^ 2 / 2‖ := by
        linarith [htri, hsq_half, htrim]
      have hid : 5 * ‖a₂‖ ^ 2 - 6 * ‖a₂‖ + 12 / s - 2 =
          (5 * ‖a₂‖ + s - 6) * (‖a₂‖ - 2 / s) := by
        field_simp [hs_pos.ne']
        nlinarith [hs_sq]
      have hfac1 : 0 ≤ 5 * ‖a₂‖ + s - 6 := by
        have h5 : s ≤ 5 * ‖a₂‖ := by
          have hmul : 2 / s * 5 ≤ ‖a₂‖ * 5 := mul_le_mul_of_nonneg_right hlt (by norm_num)
          have heq : 2 / s * 5 = s := by
            field_simp [hs_pos.ne']
            linarith [hs_sq]
          linarith
        have hs6 : 6 < 2 * s := by nlinarith [hs_pos, hs_sq]
        linarith
      have hfac2 : 0 ≤ ‖a₂‖ - 2 / s := sub_nonneg.mpr hlt
      have hpoly : 0 ≤ 5 * ‖a₂‖ ^ 2 - 6 * ‖a₂‖ + 12 / s - 2 := by
        rw [hid]
        exact mul_nonneg hfac1 hfac2
      rw [show (-1 : ℝ) / s = -(1 / s) by ring]
      rw [show (12 : ℝ) / s = 12 * (1 / s) by ring] at hpoly
      linarith [hquad, hpoly]
  · rw [hg1, hg2]
    have htri : ‖a₃ - a₂ ^ 2 / 2‖ ≤ ‖a₃ - a₂ ^ 2‖ + ‖a₂‖ ^ 2 / 2 := by
      have hsum := norm_add_le (a₃ - a₂ ^ 2) (a₂ ^ 2 / 2)
      rw [show a₃ - a₂ ^ 2 + a₂ ^ 2 / 2 = a₃ - a₂ ^ 2 / 2 by ring,
        norm_div, norm_pow, Complex.norm_ofNat] at hsum
      exact hsum
    have hquad_nonpos : ‖a₂‖ ^ 2 - 6 * ‖a₂‖ ≤ 0 := by nlinarith
    linarith [htri, htrim]

/-- **Logarithmic coefficient difference bounds (geometric form).** For every schlicht function `f`
mapping `Metric.ball (0 : ℂ) 1` onto a real-convex set,
$-\frac{1}{\sqrt{10}} \le \|\gamma_2(f)\| - \|\gamma_1(f)\| \le \frac{1}{6}$. -/
theorem diff_norm_logCoeff_two_one_bounds_of_convex_image {f : ℂ → ℂ} (hfS : IsSchlicht f)
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) :
    -1 / Real.sqrt 10 ≤ ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ∧
      ‖logCoeff f 2‖ - ‖logCoeff f 1‖ ≤ 1 / 6 :=
  diff_norm_logCoeff_two_one_bounds_of_isConvexAnalytic
    (PaperLib.Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball.mpr ⟨hfS, hconv⟩)

/-- The extremal function `extremalConvexFun 0` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_extremalConvexFun_zero :
    IsConvexAnalytic (extremalConvexFun 0) :=
  isConvexAnalytic_extremalConvexFun (by norm_num)

/-- The extremal function `extremalConvexFun 0` is schlicht with real-convex image of
`Metric.ball (0 : ℂ) 1`. -/
theorem isSchlicht_and_convex_image_extremalConvexFun_zero :
    IsSchlicht (extremalConvexFun 0) ∧
      Convex ℝ (extremalConvexFun 0 '' Metric.ball 0 1) :=
  PaperLib.Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball.mp
    isConvexAnalytic_extremalConvexFun_zero

/-- Sharpness of the upper bound $\frac{1}{6}$: `extremalConvexFun 0` attains equality
$\|\gamma_2(f_0)\| - \|\gamma_1(f_0)\| = \frac{1}{6}$. -/
theorem diff_norm_logCoeff_two_one_extremalConvexFun_zero :
    ‖logCoeff (extremalConvexFun 0) 2‖ - ‖logCoeff (extremalConvexFun 0) 1‖ = 1 / 6 := by
  obtain ⟨hg1, hg2⟩ := norm_logCoeff_one_two_eq
    isConvexAnalytic_extremalConvexFun_zero.isNormalizedAnalytic
  rw [hg1, hg2, taylorCoeffZero_extremalConvexFun_two, taylorCoeffZero_extremalConvexFun_three]
  norm_num

end ConvexLogCoeffBounds

end Papers.arxiv_2311_09901
