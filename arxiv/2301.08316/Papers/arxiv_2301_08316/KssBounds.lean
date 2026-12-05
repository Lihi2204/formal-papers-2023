module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Bounds and Integral Identities for KSS Propagator Functions

Elementary trigonometric and sinc bounds, pointwise upper bounds on the scalar KSS propagator
functions $f_{ij}(\Delta t, \lambda)$ and divided-difference slopes $M_{ij,\omega}$, a
counterexample to the unscaled $M_{12,\omega}$ bound, and exact Duhamel-type integral
representations linking $f_{ij}$ and $M_{ij,\omega}$.

## Main declarations

* `abs_cos_sub_one_le_sq`, `abs_cos_sub_one_le_abs`, `abs_sin_sub_self_le_cube`,
  `abs_sinc_sub_one_le`: global trigonometric and sinc remainder bounds.
* `abs_kssFun11_le_one`, `abs_kssFun22_le_one`, `abs_kssFun12_le`, `abs_kssFun21_le`,
  `abs_kssFun21_le_sqrt`: pointwise bounds on scalar KSS propagators for $\lambda \ge 0$.
* `abs_kssSlope_kssFun11_le_sq`, `abs_kssSlope_kssFun11_le_div_sqrt`,
  `abs_kssSlope_kssFun11_le_two_div`, `abs_kssSlope_kssFun22_le_sq`,
  `abs_kssSlope_kssFun22_le_div_sqrt`, `abs_kssSlope_kssFun22_le_two_div`,
  `abs_kssSlope_kssFun21_le`, `abs_kssSlope_kssFun21_le_inv_sqrt`,
  `abs_kssSlope_kssFun12_le`, `abs_kssSlope_kssFun12_le_cubed`: global slope bounds for $l > 0$.
* `kssSlope_kssFun12_counterexample`: explicit counterexample showing
  $|M_{12,\omega}| > \Delta t / l$ at $l = 1$ and $\Delta t = 5$.
* `hasDerivAt_kssFun11`, `hasDerivAt_kssFun12`, `hasDerivAt_kssFun21`, `hasDerivAt_kssFun22`,
  `continuous_kssFun11`, `continuous_kssFun12`, `continuous_kssFun21`, `continuous_kssFun22`:
  time-differentiability and continuity of $f_{ij}(\cdot, \lambda)$ for $\lambda \ge 0$.
* `integral_kssFun11_eq_kssFun12`, `integral_kssFun21_eq_kssFun11_sub_one`,
  `integral_sub_mul_kssFun12_eq`, `integral_neg_kssFun11_eq`,
  `integral_neg_kssFun12_mul_eq`, `integral_neg_kssFun11_mul_eq`: exact 1-D Duhamel integral
  representations of $f_{ij}$ and $M_{ij,\omega}$.

## Source correspondence

Corresponds to Section 3 (`lem31`, `lem32`, `thmconsist`) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).

## Formalization notes

* Line 826 of `Rester_Vasilyeva_Lambers_ETNA.tex` states $|M_{12,\omega}| \le \Delta t /
  (\bar{p}\omega^2 + \bar{q})$, which fails at $l = 1$, $\Delta t = 5$
  (`kssSlope_kssFun12_counterexample`); the universal bound $|M_{12,\omega}| \le 2|\Delta t| / l$
  (`abs_kssSlope_kssFun12_le`) and cubic bound $|M_{12,\omega}| \le |\Delta t|^3 / 6$
  (`abs_kssSlope_kssFun12_le_cubed`) hold instead.
-/

public section

noncomputable section

open MeasureTheory Real

namespace Papers.arxiv_2301_08316

/-! ### 1. Elementary Trigonometric and Sinc Bounds -/

section TrigBounds

/-- Quadratic remainder bound $|\cos x - 1| \le x^2 / 2$ for all real $x$. -/
lemma abs_cos_sub_one_le_sq (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  · linarith [Real.cos_le_one x, sq_nonneg x]

/-- Global Lipschitz bound $|\cos x - 1| \le |x|$ for all real $x$. -/
lemma abs_cos_sub_one_le_abs (x : ℝ) : |Real.cos x - 1| ≤ |x| := by
  by_cases hx : |x| ≤ 2
  · calc |Real.cos x - 1| ≤ x ^ 2 / 2 := abs_cos_sub_one_le_sq x
      _ = |x| * (|x| / 2) := by rw [← sq_abs x]; ring
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg x)
      _ = |x| := mul_one _
  · have h2 : (2 : ℝ) ≤ |x| := le_of_not_ge hx
    calc |Real.cos x - 1| ≤ |Real.cos x| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one x) (by norm_num)
      _ ≤ |x| := by linarith

/-- Cubic Taylor remainder bound $|\sin x - x| \le |x|^3 / 6$ for all real $x$. -/
lemma abs_sin_sub_self_le_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rw [abs_sub_comm]
  exact Real.abs_sub_sin_le x

/-- Uniform bound $|\mathrm{sinc}(x) - 1| \le 2$ for all real $x$. -/
lemma abs_sinc_sub_one_le (x : ℝ) : |Real.sinc x - 1| ≤ 2 := by
  calc |Real.sinc x - 1| ≤ |Real.sinc x| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sinc_le_one x) (by norm_num)
    _ = 2 := by norm_num

end TrigBounds

/-! ### 2. Pointwise Bounds on Scalar Propagators and KSS Slopes -/

section PropagatorAndSlopeBounds

/-- Pointwise bound $|f_{11}(\Delta t, \lambda)| \le 1$ for $\lambda \ge 0$. -/
lemma abs_kssFun11_le_one {dt lam : ℝ} (hlam : 0 ≤ lam) : |kssFun11 dt lam| ≤ 1 := by
  rw [kssFun11_of_nonneg hlam]
  exact Real.abs_cos_le_one _

/-- Pointwise bound $|f_{22}(\Delta t, \lambda)| \le 1$ for $\lambda \ge 0$. -/
lemma abs_kssFun22_le_one {dt lam : ℝ} (hlam : 0 ≤ lam) : |kssFun22 dt lam| ≤ 1 := by
  rw [kssFun22_def]
  exact abs_kssFun11_le_one hlam

/-- Pointwise bound $|f_{12}(\Delta t, \lambda)| \le |\Delta t|$ for $\lambda \ge 0$. -/
lemma abs_kssFun12_le {dt lam : ℝ} (hlam : 0 ≤ lam) : |kssFun12 dt lam| ≤ |dt| := by
  rw [kssFun12_of_nonneg hlam, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg dt) (Real.abs_sinc_le_one _)

/-- Pointwise bound $|f_{21}(\Delta t, \lambda)| \le \lambda |\Delta t|$ for $\lambda \ge 0$. -/
lemma abs_kssFun21_le {dt lam : ℝ} (hlam : 0 ≤ lam) : |kssFun21 dt lam| ≤ lam * |dt| := by
  rw [kssFun21_def, abs_mul, abs_neg, abs_of_nonneg hlam]
  exact mul_le_mul_of_nonneg_left (abs_kssFun12_le hlam) hlam

/-- Pointwise bound $|f_{21}(\Delta t, \lambda)| \le \sqrt{\lambda}$ for $\lambda \ge 0$. -/
lemma abs_kssFun21_le_sqrt {dt lam : ℝ} (hlam : 0 ≤ lam) :
    |kssFun21 dt lam| ≤ Real.sqrt lam := by
  rw [kssFun21_of_nonneg hlam, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg lam)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg lam) (Real.abs_sin_le_one _)

private lemma kssFun22_eq_kssFun11 (dt : ℝ) : kssFun22 dt = kssFun11 dt :=
  funext fun lam ↦ kssFun22_def dt lam

/-- Quadratic-in-time slope bound $|M_{11}(l)| \le \Delta t^2 / 2$ for $l > 0$. -/
lemma abs_kssSlope_kssFun11_le_sq {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun11 dt) l| ≤ dt ^ 2 / 2 := by
  rw [kssSlope_def, kssFun11_of_nonneg hl.le, kssFun11_zero, abs_div, abs_of_pos hl]
  refine div_le_of_le_mul₀ hl.le (by positivity) ?_
  calc |Real.cos (Real.sqrt l * dt) - 1|
      ≤ (Real.sqrt l * dt) ^ 2 / 2 := abs_cos_sub_one_le_sq _
    _ = dt ^ 2 / 2 * l := by rw [mul_pow, Real.sq_sqrt hl.le]; ring

/-- Linear-in-time slope bound $|M_{11}(l)| \le |\Delta t| / \sqrt{l}$ for $l > 0$. -/
lemma abs_kssSlope_kssFun11_le_div_sqrt {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun11 dt) l| ≤ |dt| / Real.sqrt l := by
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  rw [kssSlope_def, kssFun11_of_nonneg hl.le, kssFun11_zero, abs_div, abs_of_pos hl]
  calc |Real.cos (Real.sqrt l * dt) - 1| / l
      ≤ |Real.sqrt l * dt| / l :=
        div_le_div_of_nonneg_right (abs_cos_sub_one_le_abs _) hl.le
    _ = (Real.sqrt l * |dt|) / (Real.sqrt l * Real.sqrt l) := by
        rw [abs_mul, abs_of_pos hs, Real.mul_self_sqrt hl.le]
    _ = |dt| / Real.sqrt l := mul_div_mul_left _ _ hs.ne'

/-- Uniform-in-time slope bound $|M_{11}(l)| \le 2 / l$ for $l > 0$. -/
lemma abs_kssSlope_kssFun11_le_two_div {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun11 dt) l| ≤ 2 / l := by
  rw [kssSlope_def, kssFun11_of_nonneg hl.le, kssFun11_zero, abs_div, abs_of_pos hl]
  refine div_le_div_of_nonneg_right ?_ hl.le
  calc |Real.cos (Real.sqrt l * dt) - 1|
      ≤ |Real.cos (Real.sqrt l * dt)| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (by norm_num)
    _ = 2 := by norm_num

/-- Quadratic-in-time slope bound $|M_{22}(l)| \le \Delta t^2 / 2$ for $l > 0$. -/
lemma abs_kssSlope_kssFun22_le_sq {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun22 dt) l| ≤ dt ^ 2 / 2 := by
  rw [kssFun22_eq_kssFun11 dt]
  exact abs_kssSlope_kssFun11_le_sq hl

/-- Linear-in-time slope bound $|M_{22}(l)| \le |\Delta t| / \sqrt{l}$ for $l > 0$. -/
lemma abs_kssSlope_kssFun22_le_div_sqrt {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun22 dt) l| ≤ |dt| / Real.sqrt l := by
  rw [kssFun22_eq_kssFun11 dt]
  exact abs_kssSlope_kssFun11_le_div_sqrt hl

/-- Uniform-in-time slope bound $|M_{22}(l)| \le 2 / l$ for $l > 0$. -/
lemma abs_kssSlope_kssFun22_le_two_div {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun22 dt) l| ≤ 2 / l := by
  rw [kssFun22_eq_kssFun11 dt]
  exact abs_kssSlope_kssFun11_le_two_div hl

/-- Linear-in-time slope bound $|M_{21}(l)| \le |\Delta t|$ for $l > 0$. -/
lemma abs_kssSlope_kssFun21_le {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun21 dt) l| ≤ |dt| := by
  rw [kssSlope_def, kssFun21_def, kssFun21_zero, sub_zero, neg_mul, neg_div, abs_neg,
    mul_div_cancel_left₀ _ hl.ne']
  exact abs_kssFun12_le hl.le

/-- Uniform-in-time slope bound $|M_{21}(l)| \le (\sqrt{l})^{-1}$ for $l > 0$. -/
lemma abs_kssSlope_kssFun21_le_inv_sqrt {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun21 dt) l| ≤ (Real.sqrt l)⁻¹ := by
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  rw [kssSlope_def, kssFun21_of_nonneg hl.le, kssFun21_zero, sub_zero, abs_div, abs_neg,
    abs_mul, abs_of_pos hl, abs_of_pos hs]
  calc Real.sqrt l * |Real.sin (Real.sqrt l * dt)| / l
      ≤ Real.sqrt l * 1 / l := by gcongr; exact Real.abs_sin_le_one _
    _ = Real.sqrt l / (Real.sqrt l * Real.sqrt l) := by rw [mul_one, Real.mul_self_sqrt hl.le]
    _ = (Real.sqrt l)⁻¹ := by rw [div_mul_cancel_left₀ hs.ne']

/-- Corrected uniform slope bound $|M_{12}(l)| \le 2|\Delta t| / l$ for $l > 0$. -/
lemma abs_kssSlope_kssFun12_le {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun12 dt) l| ≤ 2 * |dt| / l := by
  rw [kssSlope_def, kssFun12_of_nonneg hl.le, kssFun12_zero, ← mul_sub_one, abs_div, abs_mul,
    abs_of_pos hl]
  calc |dt| * |Real.sinc (Real.sqrt l * dt) - 1| / l
      ≤ |dt| * 2 / l := by gcongr; exact abs_sinc_sub_one_le _
    _ = 2 * |dt| / l := by ring

/-- Cubic-in-time slope bound $|M_{12}(l)| \le |\Delta t|^3 / 6$ for $l > 0$. -/
lemma abs_kssSlope_kssFun12_le_cubed {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun12 dt) l| ≤ |dt| ^ 3 / 6 := by
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hdiv : (Real.sin (Real.sqrt l * dt) / Real.sqrt l - dt) / l =
      (Real.sin (Real.sqrt l * dt) - Real.sqrt l * dt) / (l * Real.sqrt l) := by
    field_simp [hs.ne', hl.ne']
  rw [kssSlope_def, kssFun12_of_pos hl, kssFun12_zero, hdiv, abs_div,
    abs_of_pos (mul_pos hl hs)]
  refine div_le_of_le_mul₀ (mul_pos hl hs).le (by positivity) ?_
  calc |Real.sin (Real.sqrt l * dt) - Real.sqrt l * dt|
      ≤ |Real.sqrt l * dt| ^ 3 / 6 := abs_sin_sub_self_le_cube _
    _ = (Real.sqrt l * |dt|) ^ 3 / 6 := by rw [abs_mul, abs_of_pos hs]
    _ = |dt| ^ 3 / 6 * (l * Real.sqrt l) := by
        rw [mul_pow, pow_succ (Real.sqrt l) 2, Real.sq_sqrt hl.le]; ring

/-- Counterexample showing $|M_{12}(1)| > 5 / 1$ at $\Delta t = 5$. -/
lemma kssSlope_kssFun12_counterexample : |kssSlope (kssFun12 5) 1| > (5 : ℝ) / 1 := by
  rw [kssSlope_def, kssFun12_of_pos zero_lt_one, kssFun12_zero, Real.sqrt_one, one_mul,
    div_one, div_one]
  have hpi1 : (5 : ℝ) - 2 * π < 0 := by linarith [Real.pi_gt_d4]
  have hpi2 : -π < (5 : ℝ) - 2 * π := by linarith [Real.pi_gt_d4, Real.pi_le_four]
  have hsin : Real.sin 5 < 0 := by
    rw [← Real.sin_sub_two_pi 5]
    exact Real.sin_neg_of_neg_of_neg_pi_lt hpi1 hpi2
  have habs : |Real.sin 5 - 5| = -(Real.sin 5 - 5) := abs_of_neg (by linarith)
  linarith

end PropagatorAndSlopeBounds

/-! ### 3. Derivatives and Exact Integral Representations -/

section DerivativesAndIntegrals

private lemma kssFun11_zero_left {lam : ℝ} (hlam : 0 ≤ lam) : kssFun11 0 lam = 1 := by
  rw [kssFun11_of_nonneg hlam, mul_zero, Real.cos_zero]

private lemma kssFun12_zero_left {lam : ℝ} (hlam : 0 ≤ lam) : kssFun12 0 lam = 0 := by
  rw [kssFun12_of_nonneg hlam, zero_mul]

/-- Time derivative $\frac{\partial}{\partial t} f_{11}(t, \lambda) = f_{21}(t, \lambda)$ for
$\lambda \ge 0$. -/
lemma hasDerivAt_kssFun11 {lam : ℝ} (hlam : 0 ≤ lam) (dt : ℝ) :
    HasDerivAt (fun t ↦ kssFun11 t lam) (kssFun21 dt lam) dt := by
  have heq : (fun t ↦ kssFun11 t lam) = fun t ↦ Real.cos (Real.sqrt lam * t) :=
    funext fun t ↦ kssFun11_of_nonneg hlam
  rw [heq, kssFun21_of_nonneg hlam]
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt lam * t) (Real.sqrt lam) dt := by
    simpa using (hasDerivAt_id dt).const_mul (Real.sqrt lam)
  exact ((Real.hasDerivAt_cos (Real.sqrt lam * dt)).comp dt hlin).congr_deriv (by ring)

/-- Time derivative $\frac{\partial}{\partial t} f_{12}(t, \lambda) = f_{11}(t, \lambda)$ for
$\lambda \ge 0$. -/
lemma hasDerivAt_kssFun12 {lam : ℝ} (hlam : 0 ≤ lam) (dt : ℝ) :
    HasDerivAt (fun t ↦ kssFun12 t lam) (kssFun11 dt lam) dt := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · have heq : (fun t ↦ kssFun12 t 0) = id := funext fun t ↦ kssFun12_zero t
    rw [heq, kssFun11_zero]
    exact hasDerivAt_id dt
  · have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have heq : (fun t ↦ kssFun12 t lam) = fun t ↦ Real.sin (Real.sqrt lam * t) / Real.sqrt lam :=
      funext fun t ↦ kssFun12_of_pos hpos
    rw [heq, kssFun11_of_nonneg hlam]
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt lam * t) (Real.sqrt lam) dt := by
      simpa using (hasDerivAt_id dt).const_mul (Real.sqrt lam)
    have hsin := ((Real.hasDerivAt_sin (Real.sqrt lam * dt)).comp dt hlin).div_const
      (Real.sqrt lam)
    exact hsin.congr_deriv (by rw [mul_div_cancel_right₀ _ hs])

/-- Time derivative $\frac{\partial}{\partial t} f_{21}(t, \lambda) = -\lambda f_{11}(t, \lambda)$
for $\lambda \ge 0$. -/
lemma hasDerivAt_kssFun21 {lam : ℝ} (hlam : 0 ≤ lam) (dt : ℝ) :
    HasDerivAt (fun t ↦ kssFun21 t lam) (-lam * kssFun11 dt lam) dt := by
  have heq : (fun t ↦ kssFun21 t lam) = fun t ↦ -lam * kssFun12 t lam :=
    funext fun t ↦ kssFun21_def t lam
  rw [heq]
  exact (hasDerivAt_kssFun12 hlam dt).const_mul (-lam)

/-- Time derivative $\frac{\partial}{\partial t} f_{22}(t, \lambda) = f_{21}(t, \lambda)$ for
$\lambda \ge 0$. -/
lemma hasDerivAt_kssFun22 {lam : ℝ} (hlam : 0 ≤ lam) (dt : ℝ) :
    HasDerivAt (fun t ↦ kssFun22 t lam) (kssFun21 dt lam) dt := by
  rw [show (fun t ↦ kssFun22 t lam) = fun t ↦ kssFun11 t lam from
    funext fun t ↦ kssFun22_def t lam]
  exact hasDerivAt_kssFun11 hlam dt

/-- Continuity of $t \mapsto f_{11}(t, \lambda)$ for $\lambda \ge 0$. -/
lemma continuous_kssFun11 {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (fun t ↦ kssFun11 t lam) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kssFun11 hlam t).continuousAt

/-- Continuity of $t \mapsto f_{12}(t, \lambda)$ for $\lambda \ge 0$. -/
lemma continuous_kssFun12 {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (fun t ↦ kssFun12 t lam) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kssFun12 hlam t).continuousAt

/-- Continuity of $t \mapsto f_{21}(t, \lambda)$ for $\lambda \ge 0$. -/
lemma continuous_kssFun21 {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (fun t ↦ kssFun21 t lam) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kssFun21 hlam t).continuousAt

/-- Continuity of $t \mapsto f_{22}(t, \lambda)$ for $\lambda \ge 0$. -/
lemma continuous_kssFun22 {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (fun t ↦ kssFun22 t lam) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_kssFun22 hlam t).continuousAt

/-- Exact integral identity $\int_0^{\Delta t} f_{11}(s, \lambda)\,ds = f_{12}(\Delta t, \lambda)$
for $\lambda \ge 0$. -/
lemma integral_kssFun11_eq_kssFun12 {dt lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ s in (0 : ℝ)..dt, kssFun11 s lam = kssFun12 dt lam := by
  have hint : IntervalIntegrable (fun s ↦ kssFun11 s lam) volume 0 dt :=
    (continuous_kssFun11 hlam).intervalIntegrable 0 dt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_kssFun12 hlam s) hint,
    kssFun12_zero_left hlam, sub_zero]

/-- Exact integral identity $\int_0^{\Delta t} f_{21}(s, \lambda)\,ds = f_{11}(\Delta t, \lambda)
- 1$ for $\lambda \ge 0$. -/
lemma integral_kssFun21_eq_kssFun11_sub_one {dt lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ s in (0 : ℝ)..dt, kssFun21 s lam = kssFun11 dt lam - 1 := by
  have hint : IntervalIntegrable (fun s ↦ kssFun21 s lam) volume 0 dt :=
    (continuous_kssFun21 hlam).intervalIntegrable 0 dt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_kssFun11 hlam s) hint,
    kssFun11_zero_left hlam]

private lemma hasDerivAt_kssFun11_sub (dt : ℝ) {l : ℝ} (hl : 0 ≤ l) (s : ℝ) :
    HasDerivAt (fun u ↦ kssFun11 (dt - u) l) (l * kssFun12 (dt - s) l) s := by
  have hsub : HasDerivAt (fun u : ℝ ↦ dt - u) (-1) s :=
    ((hasDerivAt_const s dt).sub (hasDerivAt_id s)).congr_deriv (by ring)
  exact ((hasDerivAt_kssFun11 hl (dt - s)).comp s hsub).congr_deriv (by
    rw [kssFun21_def]; ring)

private lemma hasDerivAt_kssFun12_sub (dt : ℝ) {l : ℝ} (hl : 0 ≤ l) (s : ℝ) :
    HasDerivAt (fun u ↦ kssFun12 (dt - u) l) (-kssFun11 (dt - s) l) s := by
  have hsub : HasDerivAt (fun u : ℝ ↦ dt - u) (-1) s :=
    ((hasDerivAt_const s dt).sub (hasDerivAt_id s)).congr_deriv (by ring)
  exact ((hasDerivAt_kssFun12 hl (dt - s)).comp s hsub).congr_deriv (by ring)

/-- Exact Duhamel integral representation of $M_{11}(l)$ for $l > 0$. -/
lemma integral_sub_mul_kssFun12_eq {dt l : ℝ} (hl : 0 < l) :
    ∫ s in (0 : ℝ)..dt, -(kssFun12 (dt - s) l) = kssSlope (kssFun11 dt) l := by
  have hderiv : ∀ s ∈ Set.uIcc 0 dt,
      HasDerivAt (fun u ↦ -(kssFun11 (dt - u) l / l)) (-(kssFun12 (dt - s) l)) s := fun s _ ↦ by
    exact (((hasDerivAt_kssFun11_sub dt hl.le s).div_const l).neg).congr_deriv (by
      rw [mul_div_cancel_left₀ _ hl.ne'])
  have hcont : Continuous (fun s ↦ -(kssFun12 (dt - s) l)) :=
    ((continuous_kssFun12 hl.le).comp (continuous_const.sub continuous_id)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 dt),
    sub_self, sub_zero, kssFun11_zero_left hl.le, kssSlope_def, kssFun11_zero]
  ring

/-- Exact Duhamel integral representation of $M_{21}(l)$ for $l > 0$. -/
lemma integral_neg_kssFun11_eq {dt l : ℝ} (hl : 0 < l) :
    ∫ s in (0 : ℝ)..dt, -(kssFun11 (dt - s) l) = kssSlope (kssFun21 dt) l := by
  have hderiv : ∀ s ∈ Set.uIcc 0 dt,
      HasDerivAt (fun u ↦ kssFun12 (dt - u) l) (-(kssFun11 (dt - s) l)) s :=
    fun s _ ↦ hasDerivAt_kssFun12_sub dt hl.le s
  have hcont : Continuous (fun s ↦ -(kssFun11 (dt - s) l)) :=
    ((continuous_kssFun11 hl.le).comp (continuous_const.sub continuous_id)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 dt),
    sub_self, sub_zero, kssFun12_zero_left hl.le, zero_sub, kssSlope_def, kssFun21_def,
    kssFun21_zero, sub_zero, neg_mul, neg_div, mul_div_cancel_left₀ _ hl.ne']

/-- Exact Duhamel integral representation of $M_{12}(l)$ for $l > 0$. -/
lemma integral_neg_kssFun12_mul_eq {dt l : ℝ} (hl : 0 < l) :
    ∫ s in (0 : ℝ)..dt, -(kssFun12 (dt - s) l * s) = kssSlope (kssFun12 dt) l := by
  let F : ℝ → ℝ := fun u ↦ -(u * kssFun11 (dt - u) l / l + kssFun12 (dt - u) l / l)
  have hderiv : ∀ s ∈ Set.uIcc 0 dt, HasDerivAt F (-(kssFun12 (dt - s) l * s)) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id s).mul (hasDerivAt_kssFun11_sub dt hl.le s)).div_const l
    have h2 := (hasDerivAt_kssFun12_sub dt hl.le s).div_const l
    exact ((h1.add h2).neg).congr_deriv (by
      change -((1 * kssFun11 (dt - s) l + s * (l * kssFun12 (dt - s) l)) / l +
        -(kssFun11 (dt - s) l) / l) = -(kssFun12 (dt - s) l * s)
      field_simp [hl.ne']
      ring)
  have hcont : Continuous (fun s ↦ -(kssFun12 (dt - s) l * s)) :=
    (((continuous_kssFun12 hl.le).comp (continuous_const.sub continuous_id)).mul
      continuous_id).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 dt)]
  simp only [F, sub_self, sub_zero, kssFun11_zero_left hl.le, kssFun12_zero_left hl.le,
    mul_one, zero_mul, zero_div, add_zero, zero_add]
  rw [kssSlope_def, kssFun12_zero]
  ring

/-- Exact Duhamel integral representation of $M_{22}(l)$ for $l > 0$. -/
lemma integral_neg_kssFun11_mul_eq {dt l : ℝ} (hl : 0 < l) :
    ∫ s in (0 : ℝ)..dt, -(kssFun11 (dt - s) l * s) = kssSlope (kssFun22 dt) l := by
  let F : ℝ → ℝ := fun u ↦ u * kssFun12 (dt - u) l - kssFun11 (dt - u) l / l
  have hderiv : ∀ s ∈ Set.uIcc 0 dt, HasDerivAt F (-(kssFun11 (dt - s) l * s)) s := fun s _ ↦ by
    have h1 := (hasDerivAt_id s).mul (hasDerivAt_kssFun12_sub dt hl.le s)
    have h2 := (hasDerivAt_kssFun11_sub dt hl.le s).div_const l
    exact (h1.sub h2).congr_deriv (by
      change 1 * kssFun12 (dt - s) l + s * -(kssFun11 (dt - s) l) -
        l * kssFun12 (dt - s) l / l = -(kssFun11 (dt - s) l * s)
      field_simp [hl.ne']
      ring)
  have hcont : Continuous (fun s ↦ -(kssFun11 (dt - s) l * s)) :=
    (((continuous_kssFun11 hl.le).comp (continuous_const.sub continuous_id)).mul
      continuous_id).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 dt)]
  simp only [F, sub_self, sub_zero, kssFun11_zero_left hl.le, kssFun12_zero_left hl.le,
    mul_zero, zero_mul, zero_sub]
  rw [kssSlope_def, kssFun22_def, kssFun22_def, kssFun11_zero]
  ring

end DerivativesAndIntegrals

end Papers.arxiv_2301_08316
