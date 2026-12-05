module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967 (v1),
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.DoubleExponential
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2303_01967.UniversalQuadratureClustering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2303_01967.HpConvergenceAndQuadrature

/-!
# Explicit `tanh-sinh` Unit Rule and Uniform Error Across $x^\alpha$

This module formalizes the explicit $(2N + 1)$-node Takahasi--Mori `tanh-sinh` unit quadrature
rule on $[0, 1]$ and its complete uniform root-exponential error bound across $\{x^\alpha :
\alpha \in [0, 1]\}$ from Section 3 of Daan Huybrechs and Lloyd N. Trefethen, *Sigmoid functions
and multiscale resolution of singularities* (`arXiv:2303.01967v1`), under standard Lean axioms.

Gluing the left and right half-strip analytic continuations of the double-exponential pullback of
$x^\alpha$ across $\mathrm{Re}\, z = 0$ yields a globally holomorphic and uniformly
bi-exponentially decaying strip integrand on $\{|\mathrm{Im}\, z| \le \pi / 4\}$ with a single
constant independent of $\alpha \in [0, 1]$. Applying the Takahasi--Mori error bound with optimal
step $h = \frac{\pi}{2\sqrt{N}}$ gives uniform $O(\exp(-\pi \sqrt{N}))$ quadrature accuracy across
all $\alpha \in [0, 1]$, matching the necessary exponential node-clustering scale near $x = 0$.

## Main declarations

* `Papers.arxiv_2303_01967.tanhSinhUnitRule`,
  `Papers.arxiv_2303_01967.tanhSinhUnitRule_eval`,
  `Papers.arxiv_2303_01967.isPositive_tanhSinhUnitRule`,
  `Papers.arxiv_2303_01967.isInUnitInterval_tanhSinhUnitRule`,
  `Papers.arxiv_2303_01967.tanhSinhUnitRule_smallest_node_le`: explicit $(2N + 1)$-node
  `Quadrature.UnitRule` realization of `tanh-sinh` quadrature on $[0, 1]$ and its leftmost-node
  exponential decay bound.
* `Papers.arxiv_2303_01967.deLeftIntegrand`,
  `Papers.arxiv_2303_01967.deRightIntegrand`,
  `Papers.arxiv_2303_01967.dePowerStripIntegrand`,
  `Papers.arxiv_2303_01967.exists_hasBiExpStripDecay_dePowerStripIntegrand`: half-strip and
  glued strip analytic integrands for $x^\alpha$ with uniform bi-exponential strip decay across
  $\alpha \in [0, 1]$.
* `Papers.arxiv_2303_01967.abs_integral_sub_deQuadTrunc_rpow_uniform_Icc`,
  `Papers.arxiv_2303_01967.universalPowerQuadError_tanhSinhUnitRule_le`,
  `Papers.arxiv_2303_01967.isBigO_universalPowerQuadError_tanhSinhUnitRule`,
  `Papers.arxiv_2303_01967.tanhSinhUnitRule_clustering_witness`: complete uniform total error
  bound, asymptotic $O(\exp(-\pi \sqrt{N}))$ uniform convergence, and joint instantiation witness
  for node clustering near $0$.

## Source correspondence

From Section 3 (`p.tex:250-273`) of `arXiv:2303.01967v1`:
* Explicit `tanh-sinh` unit rule and complete total error (`p.tex:250-263`): `tanhSinhUnitRule`,
  `tanhSinhUnitRule_eval`, `isPositive_tanhSinhUnitRule`, `isInUnitInterval_tanhSinhUnitRule`,
  `tanhSinhUnitRule_smallest_node_le`, `deLeftIntegrand`, `deRightIntegrand`,
  `dePowerStripIntegrand`, `exists_hasBiExpStripDecay_dePowerStripIntegrand`,
  `abs_integral_sub_deQuadTrunc_rpow_uniform_Icc`,
  `universalPowerQuadError_tanhSinhUnitRule_le`,
  `isBigO_universalPowerQuadError_tanhSinhUnitRule`, `tanhSinhUnitRule_clustering_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Polynomial Topology Asymptotics Real

namespace Papers.arxiv_2303_01967

section TanhSinhUniformError

/-- Explicit $(2N + 1)$-node Takahasi--Mori `tanh-sinh` unit quadrature rule on $[0, 1]$ with
step size $h$. -/
noncomputable def tanhSinhUnitRule (h : ℝ) (N : ℕ) : Quadrature.UnitRule (2 * N + 1) where
  nodes j := Quadrature.deAbscissa 0 1 (((j.1 : ℤ) - (N : ℤ) : ℝ) * h)
  weights j := h * Quadrature.deWeight 0 1 (((j.1 : ℤ) - (N : ℤ) : ℝ) * h)

theorem tanhSinhUnitRule_def (h : ℝ) (N : ℕ) :
    tanhSinhUnitRule h N =
      ⟨fun j ↦ Quadrature.deAbscissa 0 1 (((j.1 : ℤ) - (N : ℤ) : ℝ) * h),
        fun j ↦ h * Quadrature.deWeight 0 1 (((j.1 : ℤ) - (N : ℤ) : ℝ) * h)⟩ := by rfl

@[simp, grind =]
theorem tanhSinhUnitRule_nodes (h : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) :
    (tanhSinhUnitRule h N).nodes j =
      Quadrature.deAbscissa 0 1 (((j.1 : ℤ) - (N : ℤ) : ℝ) * h) := by rfl

@[simp, grind =]
theorem tanhSinhUnitRule_weights (h : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) :
    (tanhSinhUnitRule h N).weights j =
      h * Quadrature.deWeight 0 1 (((j.1 : ℤ) - (N : ℤ) : ℝ) * h) := by rfl

/-- Evaluation of `tanhSinhUnitRule h N` coincides with `Quadrature.deQuadTrunc f 0 1 h N`. -/
theorem tanhSinhUnitRule_eval (f : ℝ → ℝ) (h : ℝ) (N : ℕ) :
    (tanhSinhUnitRule h N).eval f = Quadrature.deQuadTrunc f 0 1 h N := by
  rw [Quadrature.UnitRule.eval_apply, Quadrature.deQuadTrunc_def, Finset.mul_sum]
  refine Finset.sum_bij (fun (j : Fin (2 * N + 1)) _ ↦ (j.1 : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro j _; rw [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ heq; ext; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    refine ⟨⟨(k + (N : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro j _
    simp only [tanhSinhUnitRule_weights, tanhSinhUnitRule_nodes, smul_eq_mul, Int.cast_sub,
      Int.cast_natCast]
    ring

/-- For $h > 0$, all weights of `tanhSinhUnitRule h N` are strictly positive. -/
theorem isPositive_tanhSinhUnitRule {h : ℝ} (hh : 0 < h) (N : ℕ) :
    (tanhSinhUnitRule h N).IsPositive := fun j ↦ by
  rw [tanhSinhUnitRule_weights]
  exact mul_pos hh (Quadrature.deWeight_pos zero_lt_one _)

/-- All nodes of `tanhSinhUnitRule h N` lie strictly inside $(0, 1)$, hence in $[0, 1]$. -/
theorem isInUnitInterval_tanhSinhUnitRule (h : ℝ) (N : ℕ) :
    (tanhSinhUnitRule h N).IsInUnitInterval := fun j ↦ by
  rw [tanhSinhUnitRule_nodes]
  exact Ioo_subset_Icc_self (Quadrature.deAbscissa_mem_Ioo zero_lt_one _)

/-- Leftmost node of `tanhSinhUnitRule h N` ($h \ge 0$) satisfies
$x_0 \le \exp(-\pi \sinh(N h))$. -/
theorem tanhSinhUnitRule_smallest_node_le {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    (tanhSinhUnitRule h N).nodes ⟨0, Nat.succ_pos _⟩ ≤
      Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) := by
  rw [tanhSinhUnitRule_nodes]
  have heq : (((0 : ℕ) : ℤ) - (N : ℤ) : ℝ) * h = -((N : ℝ) * h) := by
    push_cast; ring
  rw [heq]
  exact deAbscissa_zero_one_neg_le_exp (mul_nonneg (Nat.cast_nonneg N) hh)

/-- Left half-strip analytic continuation of the `tanh-sinh` pullback of $x^\alpha$:
$\exp(\alpha (\pi \sinh z - \log(1 + e^{\pi \sinh z}))) w_{0, 1}(z)$. -/
noncomputable def deLeftIntegrand (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh z -
    Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)))) *
    Quadrature.deComplexWeight 0 1 z

/-- Right half-strip analytic continuation of the `tanh-sinh` pullback of $x^\alpha$:
$\exp(-\alpha \log(1 + e^{-\pi \sinh z})) w_{0, 1}(z)$. -/
noncomputable def deRightIntegrand (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(α : ℂ) * Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z))) *
    Quadrature.deComplexWeight 0 1 z

/-- Global strip analytic integrand for `tanh-sinh` quadrature on $x^\alpha$, glued across
$\mathrm{Re}\, z = 0$. -/
noncomputable def dePowerStripIntegrand (α : ℝ) (z : ℂ) : ℂ :=
  if z.re ≤ 0 then deLeftIntegrand α z else deRightIntegrand α z

theorem deLeftIntegrand_def (α : ℝ) (z : ℂ) :
    deLeftIntegrand α z =
      Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh z -
        Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)))) *
        Quadrature.deComplexWeight 0 1 z := by rfl

theorem deRightIntegrand_def (α : ℝ) (z : ℂ) :
    deRightIntegrand α z =
      Complex.exp (-(α : ℂ) * Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z))) *
        Quadrature.deComplexWeight 0 1 z := by rfl

theorem dePowerStripIntegrand_def (α : ℝ) (z : ℂ) :
    dePowerStripIntegrand α z =
      if z.re ≤ 0 then deLeftIntegrand α z else deRightIntegrand α z := by rfl

private lemma complex_sinh_re_im' (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
      (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have hz : Complex.sinh z = (Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ) +
      (Real.cosh z.re : ℂ) * (Real.sin z.im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← mul_assoc]
  simp_rw [hz]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  exact ⟨by ring, by ring⟩

private lemma cosh_quarter_mul_sin_pi_div_four_lt :
    Real.cosh (1 / 4) * Real.sin (Real.pi / 4) < 7 / 8 := by
  have hexp1 : Real.exp (1 / 4) ≤ 83 / 64 := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1) (n := 2) zero_lt_two
    have hval : (∑ m ∈ Finset.range 2, (1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) +
        (1 / 4 : ℝ) ^ 2 * ((2 : ℕ) + 1) / (((2 : ℕ).factorial : ℝ) * 2) = 83 / 64 := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hexp2 : Real.exp (-(1 / 4 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hcosh : Real.cosh (1 / 4) ≤ 147 / 128 := by
    rw [Real.cosh_eq]; linarith
  have hsin : Real.sin (Real.pi / 4) < 3 / 4 := by
    rw [Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]; positivity
  nlinarith

private lemma abs_pi_sinh_im_lt_pi {z : ℂ} (hz : z ∈ Quadrature.closedStrip (Real.pi / 4))
    (hre : |z.re| < 1 / 4) :
    |((Real.pi : ℂ) * Complex.sinh z).im| < (7 / 8) * Real.pi := by
  obtain ⟨_, him⟩ := complex_sinh_re_im' z
  have hpi_sinh_im : ((Real.pi : ℂ) * Complex.sinh z).im =
      Real.pi * (Real.cosh z.re * Real.sin z.im) := by
    simp [him]
  have hcosh_le : Real.cosh z.re ≤ Real.cosh (1 / 4) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; exact hre.le)
  have hsin_le : |Real.sin z.im| ≤ Real.sin (Real.pi / 4) := by
    have hz_im := abs_le.mp (Quadrature.mem_closedStrip_iff.mp hz)
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hz_im.1
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hz_im.2
  rw [hpi_sinh_im, abs_mul, abs_of_pos Real.pi_pos, abs_mul,
    abs_of_pos (Real.cosh_pos _)]
  have hprod : Real.cosh z.re * |Real.sin z.im| < 7 / 8 :=
    calc Real.cosh z.re * |Real.sin z.im|
        ≤ Real.cosh (1 / 4) * Real.sin (Real.pi / 4) :=
          mul_le_mul hcosh_le hsin_le (abs_nonneg _) (Real.cosh_pos _).le
      _ < 7 / 8 := cosh_quarter_mul_sin_pi_div_four_lt
  nlinarith [Real.pi_pos]

private lemma one_add_exp_mem_slitPlane_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) :
    1 + Complex.exp w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have him : Real.exp w.re * Real.sin w.im = 0 := by
    simpa [Complex.exp_im] using h.2
  have hsin : Real.sin w.im = 0 := (mul_eq_zero.mp him).resolve_left (Real.exp_pos _).ne'
  have hw_im0 : w.im = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hlt (neg_lt_of_abs_lt hw)
      linarith
    · have := Real.sin_pos_of_pos_of_lt_pi hgt (lt_of_abs_lt hw)
      linarith
  have hre_pos : 0 < (1 + Complex.exp w).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.exp_re, hw_im0, Real.cos_zero, mul_one]
    linarith [Real.exp_pos w.re]
  linarith [h.1]

private lemma log_one_add_exp_eq_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) :
    w - Complex.log (1 + Complex.exp w) = -Complex.log (1 + Complex.exp (-w)) := by
  let ζ : ℂ := 1 + Complex.exp (-w)
  have hexp_eq : Complex.exp (w + Complex.log ζ) = 1 + Complex.exp w := by
    have hζ_ne : ζ ≠ 0 :=
      Complex.slitPlane_ne_zero (one_add_exp_mem_slitPlane_of_abs_im_lt_pi (by simpa using hw))
    rw [Complex.exp_add, Complex.exp_log hζ_ne]
    dsimp [ζ]
    rw [mul_add, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, add_comm]
  have him_bounds : -Real.pi < (w + Complex.log ζ).im ∧ (w + Complex.log ζ).im ≤ Real.pi := by
    rw [Complex.add_im, Complex.log_im]
    have hwn : -Real.pi < w.im ∧ w.im < Real.pi := abs_lt.mp hw
    have hζ_im : ζ.im = -Real.exp (-w.re) * Real.sin w.im := by
      simp [ζ, Complex.exp_im, Real.sin_neg]
    rcases lt_trichotomy w.im 0 with hy_neg | hy_zero | hy_pos
    · have hζ_pos : 0 < ζ.im := by
        rw [hζ_im]
        exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.exp_pos _))
          (Real.sin_neg_of_neg_of_neg_pi_lt hy_neg hwn.1)
      have harg0 : 0 ≤ ζ.arg := Complex.arg_nonneg_iff.mpr hζ_pos.le
      have harg_pi : ζ.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hζ_pos.ne')
      exact ⟨by linarith, by linarith⟩
    · have hζ_eq : ζ = ((1 + Real.exp (-w.re) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [ζ, Complex.exp_re, hy_zero]
        · simp [ζ, Complex.exp_im, hy_zero]
      have harg0 : ζ.arg = 0 := by
        rw [hζ_eq]
        exact Complex.arg_ofReal_of_nonneg (by positivity)
      rw [hy_zero, harg0, add_zero]
      exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    · have hζ_neg : ζ.im < 0 := by
        rw [hζ_im]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _))
          (Real.sin_pos_of_pos_of_lt_pi hy_pos hwn.2)
      have harg_neg : ζ.arg < 0 := Complex.arg_neg_iff.mpr hζ_neg
      have harg_pi : -Real.pi < ζ.arg := Complex.neg_pi_lt_arg ζ
      exact ⟨by linarith, by linarith⟩
  have hlog : Complex.log (1 + Complex.exp w) = w + Complex.log ζ := by
    rw [← hexp_eq, Complex.log_exp him_bounds.1 him_bounds.2]
  rw [hlog]
  ring

private lemma deLeftIntegrand_eq_deRightIntegrand (α : ℝ) {z : ℂ}
    (hz : z ∈ Quadrature.closedStrip (Real.pi / 4)) (hre : |z.re| < 1 / 4) :
    deLeftIntegrand α z = deRightIntegrand α z := by
  have hw : |((Real.pi : ℂ) * Complex.sinh z).im| < Real.pi :=
    (abs_pi_sinh_im_lt_pi hz hre).trans (by nlinarith [Real.pi_pos])
  rw [deLeftIntegrand_def, deRightIntegrand_def, log_one_add_exp_eq_of_abs_im_lt_pi hw]
  ring_nf

private lemma one_add_exp_pi_sinh_mem_slitPlane {z : ℂ}
    (hz : z ∈ Quadrature.closedStrip (Real.pi / 4)) (hre : z.re < 1 / 4) :
    1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z) ∈ Complex.slitPlane := by
  by_cases hneg : z.re < 0
  · obtain ⟨hsinh_re, _⟩ := complex_sinh_re_im' z
    have hcos_pos : 0 < Real.cos z.im := Real.cos_abs z.im ▸
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg z.im],
        (Quadrature.mem_closedStrip_iff.mp hz).trans_lt (by linarith [Real.pi_pos])⟩
    have hu_re_neg : ((Real.pi : ℂ) * Complex.sinh z).re < 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsinh_re]
      exact mul_neg_of_pos_of_neg Real.pi_pos
        (mul_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr hneg) hcos_pos)
    have hnorm_lt : ‖Complex.exp ((Real.pi : ℂ) * Complex.sinh z)‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      exact hu_re_neg
    have hre_pos : 0 < (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)).re := by
      have h1 := Complex.re_le_norm (Complex.exp ((Real.pi : ℂ) * Complex.sinh z))
      have h2 := neg_le_of_abs_le
        (Complex.abs_re_le_norm (Complex.exp ((Real.pi : ℂ) * Complex.sinh z)))
      simp only [Complex.add_re, Complex.one_re]
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  · have habs : |z.re| < 1 / 4 := abs_lt.mpr ⟨by linarith, hre⟩
    exact one_add_exp_mem_slitPlane_of_abs_im_lt_pi
      ((abs_pi_sinh_im_lt_pi hz habs).trans (by nlinarith [Real.pi_pos]))

private lemma one_add_exp_neg_pi_sinh_mem_slitPlane {z : ℂ}
    (hz : z ∈ Quadrature.closedStrip (Real.pi / 4)) (hre : -(1 / 4) < z.re) :
    1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z) ∈ Complex.slitPlane := by
  have hz_neg : -z ∈ Quadrature.closedStrip (Real.pi / 4) := by
    simpa [Quadrature.mem_closedStrip_iff] using hz
  have hre_neg : (-z).re < 1 / 4 := by
    simp only [Complex.neg_re]; linarith
  have h := one_add_exp_pi_sinh_mem_slitPlane hz_neg hre_neg
  simpa [Complex.sinh_neg] using h

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : Monotone (fun t : ℝ ↦ Real.sinh t - t) := by
    refine monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]; linarith [Real.one_le_cosh t]
  have h := hmono hx
  simp only [Real.sinh_zero, sub_zero] at h
  linarith

private lemma norm_one_add_exp_neg_pi_sinh_ge {z : ℂ}
    (hz : z ∈ Quadrature.closedStrip (Real.pi / 4)) (hre : 0 ≤ z.re) :
    min (3 / 11 : ℝ) (1 - Real.cos (Real.pi / 8)) ≤
      ‖1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z)‖ := by
  let u : ℂ := (Real.pi : ℂ) * Complex.sinh z
  obtain ⟨hsinh_re, _⟩ := complex_sinh_re_im' z
  have hu_re_eq : u.re = Real.pi * (Real.sinh z.re * Real.cos z.im) := by
    simp [u, hsinh_re]
  have hcos_ge : 1 / 2 ≤ Real.cos z.im := by
    have hcos_pi4 : Real.cos z.im ≥ Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) (Quadrature.mem_closedStrip_iff.mp hz)
    have h2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.cos_pi_div_four] at hcos_pi4
    linarith
  rcases le_or_gt (1 / 4 : ℝ) z.re with hq | hq
  · have hsinh_ge : 1 / 4 ≤ Real.sinh z.re :=
      hq.trans (self_le_sinh_of_nonneg hre)
    have hu_re_ge : 3 / 8 ≤ u.re := by
      rw [hu_re_eq]
      have hsc : 1 / 8 ≤ Real.sinh z.re * Real.cos z.im := by nlinarith
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hexp_le : Real.exp (-u.re) ≤ 8 / 11 := by
      have h1 : 11 / 8 ≤ Real.exp (3 / 8) := by
        linarith [Real.add_one_le_exp (3 / 8 : ℝ)]
      calc Real.exp (-u.re) ≤ Real.exp (-(3 / 8)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (3 / 8))⁻¹ := Real.exp_neg _
        _ ≤ (11 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 8 / 11 := by norm_num
    have hnorm_exp : ‖Complex.exp (-u)‖ ≤ 8 / 11 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact hexp_le
    have htri : (1 : ℝ) ≤ ‖1 + Complex.exp (-u)‖ + ‖Complex.exp (-u)‖ := by
      simpa using norm_sub_le (1 + Complex.exp (-u)) (Complex.exp (-u))
    have hnorm_eq : ‖1 + Complex.exp (-u)‖ =
        ‖1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z)‖ := by
      dsimp [u]; rw [neg_mul]
    rw [hnorm_eq] at htri
    exact (min_le_left _ _).trans (by linarith)
  · have habs : |z.re| < 1 / 4 := abs_lt.mpr ⟨by linarith, hq⟩
    have hu_im : |u.im| < (7 / 8) * Real.pi := abs_pi_sinh_im_lt_pi hz habs
    have hu_re_nn : 0 ≤ u.re := by
      rw [hu_re_eq]
      exact mul_nonneg Real.pi_pos.le
        (mul_nonneg (Real.sinh_nonneg_iff.mpr hre) (by linarith))
    have hexp_le1 : Real.exp (-u.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hcos_im : -Real.cos (Real.pi / 8) ≤ Real.cos u.im := by
      have hle : Real.cos ((7 / 8) * Real.pi) ≤ Real.cos u.im := by
        conv_rhs => rw [← Real.cos_abs]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.pi_pos]) hu_im.le
      have h78 : Real.cos ((7 / 8) * Real.pi) = -Real.cos (Real.pi / 8) := by
        rw [show (7 / 8 : ℝ) * Real.pi = Real.pi - Real.pi / 8 by ring, Real.cos_pi_sub]
      linarith
    have hcos_pi8_nn : 0 ≤ Real.cos (Real.pi / 8) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmul : -Real.cos (Real.pi / 8) ≤ Real.exp (-u.re) * Real.cos u.im := by
      calc -Real.cos (Real.pi / 8) = -(1 * Real.cos (Real.pi / 8)) := by ring
        _ ≤ -(Real.exp (-u.re) * Real.cos (Real.pi / 8)) := by
            gcongr
        _ = Real.exp (-u.re) * (-Real.cos (Real.pi / 8)) := by ring
        _ ≤ Real.exp (-u.re) * Real.cos u.im := by
            gcongr
    have hre_ge : 1 - Real.cos (Real.pi / 8) ≤ (1 + Complex.exp (-u)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
        Real.cos_neg]
      linarith
    have hnorm_eq : ‖1 + Complex.exp (-u)‖ =
        ‖1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z)‖ := by
      dsimp [u]; rw [neg_mul]
    exact (min_le_right _ _).trans
      (hre_ge.trans ((Complex.re_le_norm (1 + Complex.exp (-u))).trans_eq hnorm_eq))

private lemma norm_one_add_exp_pi_sinh_ge {z : ℂ}
    (hz : z ∈ Quadrature.closedStrip (Real.pi / 4)) (hre : z.re ≤ 0) :
    min (3 / 11 : ℝ) (1 - Real.cos (Real.pi / 8)) ≤
      ‖1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)‖ := by
  have hz_neg : -z ∈ Quadrature.closedStrip (Real.pi / 4) := by
    simpa [Quadrature.mem_closedStrip_iff] using hz
  have hre_neg : 0 ≤ (-z).re := by simp only [Complex.neg_re]; linarith
  have h := norm_one_add_exp_neg_pi_sinh_ge hz_neg hre_neg
  simpa [Complex.sinh_neg] using h

/-- Uniform bi-exponential strip decay of `dePowerStripIntegrand α` on `closedStrip (π / 4)`
across all $\alpha \in [0, 1]$ with a single constant $C > 0$ independent of $\alpha$. -/
theorem exists_hasBiExpStripDecay_dePowerStripIntegrand :
    ∃ C > 0, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Quadrature.HasBiExpStripDecay (dePowerStripIntegrand α) (Real.pi / 4) 1 1 C := by
  have hd0 : 0 < Real.pi / 4 := by positivity
  have hd_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨Cw, hCw_nn, hw_decay⟩ :=
    Quadrature.exists_hasBiExpStripDecay_deComplexWeight zero_le_one hd0 hd_lt
  let m₀ : ℝ := min (3 / 11 : ℝ) (1 - Real.cos (Real.pi / 8))
  have hm₀_pos : 0 < m₀ := by
    refine lt_min (by norm_num) ?_
    have hcos_lt : Real.cos (Real.pi / 8) < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)
    linarith [Real.cos_zero]
  have hm₀_le1 : m₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let C : ℝ := max (m₀⁻¹ * Cw) 1
  have hC_pos : 0 < C := lt_max_of_lt_right one_pos
  refine ⟨C, hC_pos, fun α hα ↦ ?_⟩
  rw [Quadrature.hasBiExpStripDecay_iff]
  have hdiff_left : DifferentiableOn ℂ (deLeftIntegrand α)
      (Quadrature.openStrip (Real.pi / 4) ∩ {z : ℂ | z.re < 1 / 4}) := by
    intro z hz
    have hstrip : z ∈ Quadrature.closedStrip (Real.pi / 4) :=
      Quadrature.openStrip_subset_closedStrip _ hz.1
    have hz_re : z.re < 1 / 4 := hz.2
    have hslit := one_add_exp_pi_sinh_mem_slitPlane hstrip hz_re
    have hlog : DifferentiableAt ℂ
        (fun s : ℂ ↦ Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh s))) z :=
      ((differentiableAt_const 1).add
        (((differentiableAt_const (Real.pi : ℂ)).mul
          Complex.differentiableAt_sinh).cexp)).clog hslit
    have hexp : DifferentiableAt ℂ
        (fun s : ℂ ↦ Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh s -
          Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh s))))) z :=
      ((differentiableAt_const (α : ℂ)).mul
        (((differentiableAt_const (Real.pi : ℂ)).mul Complex.differentiableAt_sinh).sub hlog)).cexp
    have hw_diff : DifferentiableAt ℂ (Quadrature.deComplexWeight 0 1) z :=
      hw_decay.1 z hz.1 |>.differentiableAt
        ((Quadrature.isOpen_openStrip (Real.pi / 4)).mem_nhds hz.1)
    exact (hexp.mul hw_diff).differentiableWithinAt
  have hdiff_right : DifferentiableOn ℂ (deRightIntegrand α)
      (Quadrature.openStrip (Real.pi / 4) ∩ {z : ℂ | -(1 / 4) < z.re}) := by
    intro z hz
    have hstrip : z ∈ Quadrature.closedStrip (Real.pi / 4) :=
      Quadrature.openStrip_subset_closedStrip _ hz.1
    have hz_re : -(1 / 4) < z.re := hz.2
    have hslit := one_add_exp_neg_pi_sinh_mem_slitPlane hstrip hz_re
    have hlog : DifferentiableAt ℂ
        (fun s : ℂ ↦ Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh s))) z :=
      ((differentiableAt_const 1).add
        (((differentiableAt_const (-(Real.pi : ℂ))).mul
          Complex.differentiableAt_sinh).cexp)).clog hslit
    have hexp : DifferentiableAt ℂ
        (fun s : ℂ ↦ Complex.exp (-(α : ℂ) *
          Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh s)))) z :=
      ((differentiableAt_const (-(α : ℂ))).mul hlog).cexp
    have hw_diff : DifferentiableAt ℂ (Quadrature.deComplexWeight 0 1) z :=
      hw_decay.1 z hz.1 |>.differentiableAt
        ((Quadrature.isOpen_openStrip (Real.pi / 4)).mem_nhds hz.1)
    exact (hexp.mul hw_diff).differentiableWithinAt
  have hdiff_strip : DifferentiableOn ℂ (dePowerStripIntegrand α)
      (Quadrature.openStrip (Real.pi / 4)) := by
    intro z hz
    by_cases hre : z.re ≤ 0
    · have hz_mem : z ∈ Quadrature.openStrip (Real.pi / 4) ∩ {w : ℂ | w.re < 1 / 4} :=
        ⟨hz, (by linarith : z.re < 1 / 4)⟩
      have hopen : IsOpen (Quadrature.openStrip (Real.pi / 4) ∩ {w : ℂ | w.re < 1 / 4}) :=
        (Quadrature.isOpen_openStrip (Real.pi / 4)).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      have hev : dePowerStripIntegrand α =ᶠ[𝓝 z] deLeftIntegrand α := by
        filter_upwards [hopen.mem_nhds hz_mem] with w hw
        have hw_re : w.re < 1 / 4 := hw.2
        rw [dePowerStripIntegrand_def]
        split_ifs with hle
        · rfl
        · exact (deLeftIntegrand_eq_deRightIntegrand α
            (Quadrature.openStrip_subset_closedStrip _ hw.1)
            (abs_lt.mpr ⟨by linarith, hw_re⟩)).symm
      exact ((hdiff_left z hz_mem).differentiableAt (hopen.mem_nhds hz_mem)).congr_of_eventuallyEq
        hev |>.differentiableWithinAt
    · have hz_mem : z ∈ Quadrature.openStrip (Real.pi / 4) ∩ {w : ℂ | -(1 / 4) < w.re} :=
        ⟨hz, (by linarith : -(1 / 4) < z.re)⟩
      have hopen : IsOpen (Quadrature.openStrip (Real.pi / 4) ∩ {w : ℂ | -(1 / 4) < w.re}) :=
        (Quadrature.isOpen_openStrip (Real.pi / 4)).inter
          (isOpen_lt continuous_const Complex.continuous_re)
      have hev : dePowerStripIntegrand α =ᶠ[𝓝 z] deRightIntegrand α := by
        filter_upwards [hopen.mem_nhds hz_mem] with w hw
        have hw_re : -(1 / 4) < w.re := hw.2
        rw [dePowerStripIntegrand_def]
        split_ifs with hle
        · exact deLeftIntegrand_eq_deRightIntegrand α
            (Quadrature.openStrip_subset_closedStrip _ hw.1)
            (abs_lt.mpr ⟨hw_re, by linarith⟩)
        · rfl
      exact ((hdiff_right z hz_mem).differentiableAt (hopen.mem_nhds hz_mem)).congr_of_eventuallyEq
        hev |>.differentiableWithinAt
  have hcont_left : ContinuousOn (deLeftIntegrand α)
      (Quadrature.closedStrip (Real.pi / 4) ∩ {z : ℂ | z.re ≤ 0}) := by
    intro z hz
    have hz_re : z.re ≤ 0 := hz.2
    have hslit := one_add_exp_pi_sinh_mem_slitPlane hz.1 (by linarith : z.re < 1 / 4)
    have hlog : ContinuousAt
        (fun s : ℂ ↦ Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh s))) z :=
      (continuousAt_const.add
        ((continuousAt_const.mul Complex.continuous_sinh.continuousAt).cexp)).clog hslit
    have hexp : ContinuousAt
        (fun s : ℂ ↦ Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh s -
          Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh s))))) z :=
      (continuousAt_const.mul
        ((continuousAt_const.mul Complex.continuous_sinh.continuousAt).sub hlog)).cexp
    exact hexp.continuousWithinAt.mul ((hw_decay.2.1 z hz.1).mono Set.inter_subset_left)
  have hcont_right : ContinuousOn (deRightIntegrand α)
      (Quadrature.closedStrip (Real.pi / 4) ∩ {z : ℂ | 0 ≤ z.re}) := by
    intro z hz
    have hz_re : 0 ≤ z.re := hz.2
    have hslit := one_add_exp_neg_pi_sinh_mem_slitPlane hz.1 (by linarith : -(1 / 4) < z.re)
    have hlog : ContinuousAt
        (fun s : ℂ ↦ Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh s))) z :=
      (continuousAt_const.add
        ((continuousAt_const.mul Complex.continuous_sinh.continuousAt).cexp)).clog hslit
    have hexp : ContinuousAt
        (fun s : ℂ ↦ Complex.exp (-(α : ℂ) *
          Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh s)))) z :=
      (continuousAt_const.mul hlog).cexp
    exact hexp.continuousWithinAt.mul ((hw_decay.2.1 z hz.1).mono Set.inter_subset_left)
  have hcont_strip : ContinuousOn (dePowerStripIntegrand α)
      (Quadrature.closedStrip (Real.pi / 4)) := by
    have hunion : Quadrature.closedStrip (Real.pi / 4) =
        (Quadrature.closedStrip (Real.pi / 4) ∩ {z : ℂ | z.re ≤ 0}) ∪
          (Quadrature.closedStrip (Real.pi / 4) ∩ {z : ℂ | 0 ≤ z.re}) := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff]
      exact ⟨fun hz ↦ (le_total z.re 0).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
        by rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz⟩
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((Quadrature.isClosed_closedStrip (Real.pi / 4)).inter
        (isClosed_le Complex.continuous_re continuous_const))
      ((Quadrature.isClosed_closedStrip (Real.pi / 4)).inter
        (isClosed_le continuous_const Complex.continuous_re))
    · exact hcont_left.congr fun z hz ↦ by
        rw [dePowerStripIntegrand_def]
        exact ite_eq_left hz.2
    · refine hcont_right.congr fun z hz ↦ ?_
      rw [dePowerStripIntegrand_def]
      split_ifs with hle
      · have hz_re : 0 ≤ z.re := hz.2
        have hz0 : z.re = 0 := le_antisymm hle hz_re
        exact deLeftIntegrand_eq_deRightIntegrand α hz.1
          (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · rfl
  have hrpow_bound : ∀ {ζ : ℂ}, m₀ ≤ ‖ζ‖ →
      ‖Complex.exp (-(α : ℂ) * Complex.log ζ)‖ ≤ m₀⁻¹ := by
    intro ζ hζ
    have hζ_pos : 0 < ‖ζ‖ := hm₀_pos.trans_le hζ
    have hre_eq : (-(α : ℂ) * Complex.log ζ).re = -α * Real.log ‖ζ‖ := by
      simp [Complex.log_re]
    rw [Complex.norm_exp, hre_eq, mul_comm, ← Real.rpow_def_of_pos hζ_pos]
    calc ‖ζ‖ ^ (-α) ≤ m₀ ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hm₀_pos hζ (by linarith [hα.1])
      _ ≤ m₀ ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hm₀_pos hm₀_le1 (by linarith [hα.2])
      _ = m₀⁻¹ := Real.rpow_neg_one m₀
  have hleft_bound : ∀ z ∈ Quadrature.closedStrip (Real.pi / 4), z.re ≤ 0 →
      ‖dePowerStripIntegrand α z‖ ≤ C * Real.exp (1 * z.re) := by
    intro z hz hre
    rw [dePowerStripIntegrand_def, ite_eq_left hre, deLeftIntegrand_def]
    have hsplit : Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh z -
        Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)))) =
        Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh z)) *
          Complex.exp (-(α : ℂ) * Complex.log (1 +
            Complex.exp ((Real.pi : ℂ) * Complex.sinh z))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsplit, norm_mul, norm_mul]
    obtain ⟨hsinh_re, _⟩ := complex_sinh_re_im' z
    have hcos_pos : 0 < Real.cos z.im := Real.cos_abs z.im ▸
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg z.im],
        (Quadrature.mem_closedStrip_iff.mp hz).trans_lt (by linarith [Real.pi_pos])⟩
    have hu_re_nonpos : ((Real.pi : ℂ) * Complex.sinh z).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsinh_re]
      exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
        (mul_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hre) hcos_pos.le)
    have h1 : ‖Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh z))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hα.1 (by simpa using hu_re_nonpos)
    have h2 : ‖Complex.exp (-(α : ℂ) *
        Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)))‖ ≤ m₀⁻¹ :=
      hrpow_bound (norm_one_add_exp_pi_sinh_ge hz hre)
    have h3 : ‖Quadrature.deComplexWeight 0 1 z‖ ≤ Cw * Real.exp (1 * z.re) :=
      hw_decay.2.2.1 z hz hre
    calc ‖Complex.exp ((α : ℂ) * ((Real.pi : ℂ) * Complex.sinh z))‖ *
          ‖Complex.exp (-(α : ℂ) *
            Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)))‖ *
          ‖Quadrature.deComplexWeight 0 1 z‖
        ≤ 1 * m₀⁻¹ * (Cw * Real.exp (1 * z.re)) := by
          gcongr
      _ = (m₀⁻¹ * Cw) * Real.exp (1 * z.re) := by ring
      _ ≤ C * Real.exp (1 * z.re) := by
          gcongr; exact le_max_left _ _
  have hright_bound : ∀ z ∈ Quadrature.closedStrip (Real.pi / 4), 0 ≤ z.re →
      ‖dePowerStripIntegrand α z‖ ≤ C * Real.exp (-1 * z.re) := by
    intro z hz hre
    rw [dePowerStripIntegrand_def]
    have h_eq : (if z.re ≤ 0 then deLeftIntegrand α z else deRightIntegrand α z) =
        deRightIntegrand α z := by
      split_ifs with hle
      · have hz0 : z.re = 0 := le_antisymm hle hre
        exact deLeftIntegrand_eq_deRightIntegrand α hz (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · rfl
    rw [h_eq, deRightIntegrand_def, norm_mul]
    have h2 : ‖Complex.exp (-(α : ℂ) *
        Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z)))‖ ≤ m₀⁻¹ :=
      hrpow_bound (norm_one_add_exp_neg_pi_sinh_ge hz hre)
    have h3 : ‖Quadrature.deComplexWeight 0 1 z‖ ≤ Cw * Real.exp (-1 * z.re) :=
      hw_decay.2.2.2 z hz hre
    calc ‖Complex.exp (-(α : ℂ) *
          Complex.log (1 + Complex.exp (-(Real.pi : ℂ) * Complex.sinh z)))‖ *
          ‖Quadrature.deComplexWeight 0 1 z‖
        ≤ m₀⁻¹ * (Cw * Real.exp (-1 * z.re)) := by
          gcongr
      _ = (m₀⁻¹ * Cw) * Real.exp (-1 * z.re) := by ring
      _ ≤ C * Real.exp (-1 * z.re) := by
          gcongr; exact le_max_left _ _
  exact ⟨hdiff_strip, hcont_strip, hleft_bound, hright_bound⟩

private lemma dePowerStripIntegrand_re_ofReal (α t : ℝ) :
    (dePowerStripIntegrand α (t : ℂ)).re =
      (Quadrature.deAbscissa 0 1 t) ^ α * Quadrature.deWeight 0 1 t := by
  have hx_pos : 0 < Quadrature.deAbscissa 0 1 t := (Quadrature.deAbscissa_mem_Ioo zero_lt_one t).1
  rw [dePowerStripIntegrand_def]
  simp only [Complex.ofReal_re]
  split_ifs with ht
  · rw [deLeftIntegrand_def, Quadrature.deComplexWeight_ofReal]
    have h1 : (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh (t : ℂ)) =
        ((1 + Real.exp (Real.pi * Real.sinh t) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpos : 0 < 1 + Real.exp (Real.pi * Real.sinh t) := by positivity
    rw [h1, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_log hpos.le,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    congr 1
    have hsig : Quadrature.deAbscissa 0 1 t =
        Real.exp (Real.pi * Real.sinh t) / (1 + Real.exp (Real.pi * Real.sinh t)) := by
      rw [deAbscissa_zero_one_eq_sigmoid, Real.sigmoid_def]
      have hexp : Real.exp (-(Real.pi * Real.sinh t)) = (Real.exp (Real.pi * Real.sinh t))⁻¹ :=
        Real.exp_neg _
      rw [hexp]
      field_simp [(Real.exp_pos _).ne', hpos.ne']
      ring
    rw [hsig, Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hpos),
      Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    congr 1; ring
  · rw [deRightIntegrand_def, Quadrature.deComplexWeight_ofReal]
    have h1 : (1 : ℂ) + Complex.exp (-(Real.pi : ℂ) * Complex.sinh (t : ℂ)) =
        ((1 + Real.exp (-Real.pi * Real.sinh t) : ℝ) : ℂ) := by
      push_cast; ring_nf
    have hpos : 0 < 1 + Real.exp (-Real.pi * Real.sinh t) := by positivity
    rw [h1, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    have hsig : Quadrature.deAbscissa 0 1 t = (1 + Real.exp (-Real.pi * Real.sinh t))⁻¹ := by
      rw [deAbscissa_zero_one_eq_sigmoid, Real.sigmoid_def, neg_mul]
    rw [hsig, Real.rpow_def_of_pos (inv_pos.mpr hpos), Real.log_inv]
    congr 1; ring

/-- **Complete total quadrature error bound** for `tanh-sinh` quadrature across all
$x^\alpha$ ($\alpha \in [0, 1]$), combining complex-strip aliasing and double-exponential
truncation with a single constant $C > 0$ independent of $\alpha, h, N$. -/
theorem abs_integral_sub_deQuadTrunc_rpow_uniform_Icc :
    ∃ C > 0, ∀ {α h : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → 0 < h → ∀ N : ℕ,
      |(∫ x in (0 : ℝ)..1, x ^ α) - Quadrature.deQuadTrunc (fun x ↦ x ^ α) 0 1 h N| ≤
        C * (Real.exp (-Real.pi ^ 2 / (4 * h)) / (2 * Real.sinh (Real.pi ^ 2 / (4 * h)))) +
          2 * Real.exp h * Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) := by
  obtain ⟨C₀, hC₀_pos, hg_all⟩ := exists_hasBiExpStripDecay_dePowerStripIntegrand
  refine ⟨4 * C₀, by positivity, fun {α h} hα hh N ↦ ?_⟩
  have hg := hg_all α hα
  have htm := Quadrature.abs_intervalIntegral_sub_deQuadTrunc_le_takahasiMori
    (f := fun x : ℝ ↦ x ^ α) (g := dePowerStripIntegrand α)
    (a := 0) (b := 1) (d := Real.pi / 4) (α_neg := 1) (α_pos := 1) (C := C₀)
    (α := α + 1) (β := 1) (M := 1) (h := h)
    zero_lt_one hg (by positivity) zero_lt_one zero_lt_one hC₀_pos.le
    (by linarith [hα.1]) zero_lt_one zero_le_one hh
    (dePowerStripIntegrand_re_ofReal α)
    (fun x hx ↦ by
      rw [sub_zero, sub_self, Real.rpow_zero, mul_one, one_mul, add_sub_cancel_right,
        abs_of_nonneg (Real.rpow_nonneg hx.1.le α)])
    N
  have hmin : min (α + 1) 1 = 1 := min_eq_right (by linarith [hα.1])
  have hbdy : Quadrature.stripBoundaryL1 (dePowerStripIntegrand α) (Real.pi / 4) ≤ 4 * C₀ := by
    have h1 := hg.stripBoundaryL1_le (by positivity) zero_lt_one zero_lt_one
    linarith
  have hsinh_nn : 0 ≤ Real.exp (-Real.pi ^ 2 / (4 * h)) /
      (2 * Real.sinh (Real.pi ^ 2 / (4 * h))) := by
    have hpos : 0 < Real.pi ^ 2 / (4 * h) := by positivity
    have hs : 0 < Real.sinh (Real.pi ^ 2 / (4 * h)) := Real.sinh_pos_iff.mpr hpos
    positivity
  have hpi_eq : -Real.pi * (Real.pi / 4) / h = -Real.pi ^ 2 / (4 * h) := by ring
  have hpi_eq2 : Real.pi * (Real.pi / 4) / h = Real.pi ^ 2 / (4 * h) := by ring
  rw [hpi_eq, hpi_eq2, hmin] at htm
  simp only [mul_one, sub_zero, add_sub_cancel_right, div_one] at htm
  rw [Real.one_rpow, mul_one] at htm
  have hmul : (Real.exp (-Real.pi ^ 2 / (4 * h)) / (2 * Real.sinh (Real.pi ^ 2 / (4 * h)))) *
      Quadrature.stripBoundaryL1 (dePowerStripIntegrand α) (Real.pi / 4) ≤
      (4 * C₀) * (Real.exp (-Real.pi ^ 2 / (4 * h)) / (2 * Real.sinh (Real.pi ^ 2 / (4 * h)))) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hbdy hsinh_nn
  linarith

/-- **Uniform root-exponential total error bound** for `tanhSinhUnitRule` with optimal step
$h = \frac{\pi}{2\sqrt{N}}$ across all $x^\alpha$ ($\alpha \in [0, 1]$) for $N \ge 1$. -/
theorem universalPowerQuadError_tanhSinhUnitRule_le :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      universalPowerQuadError
          (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N) α ≤
        C * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hunif⟩ := abs_integral_sub_deQuadTrunc_rpow_uniform_Icc
  refine ⟨2 * C₁ + 2 * Real.exp (Real.pi / 2), by positivity, fun {N} hN α hα ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_ge1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  let h : ℝ := Real.pi / (2 * Real.sqrt (N : ℝ))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ Real.pi / 2 := by
    dsimp [h]
    rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
    linarith
  have harg_eq : Real.pi ^ 2 / (4 * h) = (Real.pi / 2) * Real.sqrt (N : ℝ) := by
    dsimp [h]
    field_simp [Real.pi_ne_zero, hsqrtN_pos.ne']
    ring
  have harg_ge1 : 1 ≤ (Real.pi / 2) * Real.sqrt (N : ℝ) := by
    have hpi2 : 1 ≤ Real.pi / 2 := Real.one_le_pi_div_two
    nlinarith
  have hterm1 : Real.exp (-Real.pi ^ 2 / (4 * h)) / (2 * Real.sinh (Real.pi ^ 2 / (4 * h))) ≤
      2 * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) := by
    let x : ℝ := (Real.pi / 2) * Real.sqrt (N : ℝ)
    have hx_eq : Real.pi ^ 2 / (4 * h) = x := harg_eq
    have hx_neg_eq : -Real.pi ^ 2 / (4 * h) = -x := by
      rw [neg_div, hx_eq]
    have hsinh_ge : Real.exp x / 2 ≤ 2 * Real.sinh x := by
      rw [Real.sinh_eq]
      have he1 : (2 : ℝ) ≤ Real.exp x :=
        (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
          (Real.exp_le_exp.mpr harg_ge1)
      linarith [Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
    rw [hx_neg_eq, hx_eq]
    calc Real.exp (-x) / (2 * Real.sinh x)
        ≤ Real.exp (-x) / (Real.exp x / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsinh_ge
      _ = 2 * Real.exp (-2 * x) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg]
          calc Real.exp (-x) * 2 * Real.exp (-x) = 2 * (Real.exp (-x) * Real.exp (-x)) := by ring
            _ = 2 * Real.exp (-2 * x) := by rw [← Real.exp_add]; ring
      _ = 2 * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) := by
          dsimp [x]; congr 2; ring
  have hterm2 : 2 * Real.exp h * Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) ≤
      2 * Real.exp (Real.pi / 2) * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) := by
    have hNh_eq : (N : ℝ) * h = (Real.pi / 2) * Real.sqrt (N : ℝ) := by
      dsimp [h]
      have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      field_simp [hsqrtN_pos.ne']
      nlinarith
    have hsinh_ge : Real.sqrt (N : ℝ) ≤ Real.sinh ((N : ℝ) * h) := by
      rw [hNh_eq]
      have h1 : Real.sqrt (N : ℝ) ≤ (Real.pi / 2) * Real.sqrt (N : ℝ) := by
        have hpi2 : 1 ≤ Real.pi / 2 := Real.one_le_pi_div_two
        nlinarith
      exact h1.trans (self_le_sinh_of_nonneg (by positivity))
    have hexp_h : Real.exp h ≤ Real.exp (Real.pi / 2) := Real.exp_le_exp.mpr hh_le
    have hexp_s : Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) ≤
        Real.exp (-Real.pi * Real.sqrt (N : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    gcongr
  have hint_eq : 1 / (α + 1) = ∫ x in (0 : ℝ)..1, x ^ α :=
    (intervalIntegral_rpow_zero_one (by linarith [hα.1] : -1 < α)).symm
  rw [universalPowerQuadError_apply, tanhSinhUnitRule_eval, hint_eq, abs_sub_comm]
  have hbound := hunif hα hh_pos N
  calc |(∫ x in (0 : ℝ)..1, x ^ α) - Quadrature.deQuadTrunc (fun x ↦ x ^ α) 0 1 h N|
      ≤ C₁ * (Real.exp (-Real.pi ^ 2 / (4 * h)) / (2 * Real.sinh (Real.pi ^ 2 / (4 * h)))) +
          2 * Real.exp h * Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) := hbound
    _ ≤ C₁ * (2 * Real.exp (-Real.pi * Real.sqrt (N : ℝ))) +
          2 * Real.exp (Real.pi / 2) * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 hC₁_pos.le) hterm2
    _ = (2 * C₁ + 2 * Real.exp (Real.pi / 2)) * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) := by ring

/-- **Asymptotic uniform root-exponential convergence** $O(\exp(-\pi \sqrt{N}))$ of
`tanhSinhUnitRule` across $\{x^\alpha : \alpha \in [0, 1]\}$ with step $h =
  \frac{\pi}{2\sqrt{N}}$. -/
theorem isBigO_universalPowerQuadError_tanhSinhUnitRule :
    (fun N : ℕ ↦ sSup ((fun α : ℝ ↦
        universalPowerQuadError (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N) α) ''
        Set.Icc (0 : ℝ) 1)) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.exp (-Real.pi * Real.sqrt (N : ℝ))) := by
  obtain ⟨C, hC_pos, hle⟩ := universalPowerQuadError_tanhSinhUnitRule_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hnonneg : 0 ≤ sSup ((fun α : ℝ ↦
      universalPowerQuadError (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N) α) ''
      Set.Icc (0 : ℝ) 1) :=
    Real.sSup_nonneg (fun _ hy ↦ by
      rcases hy with ⟨α, _, rfl⟩
      dsimp only
      rw [universalPowerQuadError_apply]
      exact abs_nonneg _)
  have hsup_le : sSup ((fun α : ℝ ↦
      universalPowerQuadError (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N) α) ''
      Set.Icc (0 : ℝ) 1) ≤ C * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) :=
    Real.sSup_le (fun _ hy ↦ by rcases hy with ⟨α, hα, rfl⟩; exact hle hN α hα) (by positivity)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hsup_le

/-- **Joint instantiation and node-clustering witness** for `tanhSinhUnitRule`: with optimal step
$h_N = \frac{\pi}{2\sqrt{N}}$, `tanhSinhUnitRule` satisfies all hypotheses of
`exists_pos_node_le_exp_sqrt_of_universal` with rate $c = \pi$ and therefore eventually places a
positive quadrature node $x_j \in (0, \exp(-(\pi / 48) \sqrt{N})]$ near $0$. -/
theorem tanhSinhUnitRule_clustering_witness :
    (∀ (N : ℕ) (j : Fin (2 * N + 1)),
      0 ≤ (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N).weights j) ∧
    (∀ N : ℕ,
      (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N).IsInUnitInterval) ∧
    (∃ C > 0, ∀ N : ℕ, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      universalPowerQuadError
          (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N) α ≤
        C * Real.exp (-Real.pi * Real.sqrt (N : ℝ))) ∧
    (∀ᶠ N : ℕ in Filter.atTop,
      ∃ j : Fin (2 * N + 1),
        0 < (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N).nodes j ∧
          (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N).nodes j ≤
            Real.exp (-(Real.pi / 48) * Real.sqrt (N : ℝ))) := by
  have hnonneg : ∀ (N : ℕ) (j : Fin (2 * N + 1)),
      0 ≤ (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N).weights j := by
    intro N j
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [tanhSinhUnitRule_weights]
    · have hh : 0 < Real.pi / (2 * Real.sqrt (N : ℝ)) := by
        have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        positivity
      exact (isPositive_tanhSinhUnitRule hh N j).le
  have hin : ∀ N : ℕ,
      (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N).IsInUnitInterval :=
    fun N ↦ isInUnitInterval_tanhSinhUnitRule _ N
  obtain ⟨C₀, hC₀_pos, hunif₀⟩ := universalPowerQuadError_tanhSinhUnitRule_le
  have hunif : ∀ N : ℕ, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      universalPowerQuadError
          (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N) α ≤
        max C₀ 1 * Real.exp (-Real.pi * Real.sqrt (N : ℝ)) := by
    intro N α hα
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have heval0 :
          (tanhSinhUnitRule (Real.pi / (2 * Real.sqrt ((0 : ℕ) : ℝ))) 0).eval
            (fun x ↦ x ^ α) = 0 := by
        simp [Quadrature.UnitRule.eval_apply, tanhSinhUnitRule_weights]
      rw [universalPowerQuadError_apply, heval0, zero_sub, abs_neg,
        abs_of_pos (div_pos one_pos (by linarith [hα.1]))]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one]
      exact (div_le_one (by linarith [hα.1])).mpr (by linarith [hα.1]) |>.trans (le_max_right _ _)
    · exact (hunif₀ hN α hα).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  exact ⟨hnonneg, hin, ⟨max C₀ 1, lt_max_of_lt_right one_pos, hunif⟩,
    exists_pos_node_le_exp_sqrt_of_universal
      (fun N ↦ tanhSinhUnitRule (Real.pi / (2 * Real.sqrt (N : ℝ))) N)
      hnonneg hin (lt_max_of_lt_right one_pos) Real.pi_pos hunif⟩

end TanhSinhUniformError

end Papers.arxiv_2303_01967
