module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Function.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Jacobi Theta Identity, Step Approximation, and First-Derivative Bounds

This module defines the odd-square Gaussian series `thetaOdd` and its negative derivative kernel
`thetaOddNegDeriv`, proves the Jacobi theta modular identity and tail/step approximations for
`thetaOdd`, and establishes the first-derivative relation `hasDerivAt_thetaOdd` and transformed
series `thetaOddNegDeriv_eq_jacobi_sum` used in `BridgeThetaRiemann` and `BridgeAsymptotics` to
derive equation `(3.1)` of Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan,
*The asymptotic behavior of rarely visited edges of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.thetaOdd`: the odd-square Gaussian series
  `x * ∑' j : ℕ, exp (-((2 * j + 1) * x) ^ 2 / 2)`.
- `Papers.arxiv_2310_16657.thetaOddNegDeriv`: the odd-square Gaussian derivative series
  `∑' j : ℕ, (((2 * j + 1) * x) ^ 2 - 1) * exp (-((2 * j + 1) * x) ^ 2 / 2)`.
- `Papers.arxiv_2310_16657.abs_thetaOdd_sub_le`, `Papers.arxiv_2310_16657.thetaOdd_nonneg`,
  `Papers.arxiv_2310_16657.thetaOdd_le_tail`: Jacobi theta approximation on `(0, 1]`,
  nonnegativity, and exponential tail bound for `thetaOdd`.
- `Papers.arxiv_2310_16657.abs_thetaOdd_step_sub_le`: first-order Taylor step bound for
  `thetaOdd` on `[1, ∞)`.
- `Papers.arxiv_2310_16657.hasDerivAt_thetaOdd`,
  `Papers.arxiv_2310_16657.thetaOddNegDeriv_eq_jacobi_sum`: first-derivative identity and
  modular-transformed series representation for `thetaOddNegDeriv`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, equation `(3.1)` (lines 387–392): Jacobi theta identity, step
  approximation, and first-derivative bounds supporting `BridgeThetaRiemann` and
  `tendsto_mul_prob_eventC1`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2310_16657

/-! ### Jacobi theta identity and derivative bounds for odd-square Gaussian sums -/

section JacobiThetaOddSquares

/-- Odd-square Gaussian series `x * ∑_{j ≥ 0} exp(-((2j + 1) x)^2 / 2)`. -/
noncomputable def thetaOdd (x : ℝ) : ℝ :=
  x * ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)

/-- Odd-square Jacobi theta derivative kernel
`∑_{j ≥ 0} (((2j + 1) x)^2 - 1) exp(-((2j + 1) x)^2 / 2)`, appearing in the local approximation
of the two-barrier strip probability. -/
@[expose] noncomputable def thetaOddNegDeriv (x : ℝ) : ℝ :=
  ∑' j : ℕ, (((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)

theorem thetaOddNegDeriv_def (x : ℝ) :
    thetaOddNegDeriv x =
      ∑' j : ℕ, (((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2) :=
  rfl

private lemma summable_exp_odd_sq {x : ℝ} (hx : 0 < x) :
    Summable fun j : ℕ ↦ Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2) := by
  have hgeom : Summable fun j : ℕ ↦ (Real.exp (-x ^ 2 / 2)) ^ (j + 1) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).comp_injective (add_left_injective 1)
  refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun j ↦ ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hj : ((j + 1 : ℕ) : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
  nlinarith [show -((2 * (j : ℝ) + 1) * x) ^ 2 / 2 = -(x ^ 2 / 2) * (2 * (j : ℝ) + 1) ^ 2 by ring,
    show ((j + 1 : ℕ) : ℝ) * (-x ^ 2 / 2) = -(x ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) by ring]

private lemma jacobiTheta_odd_sum_eq {x : ℝ} (hx : 0 < x) :
    thetaOdd x = (Real.sqrt (2 * Real.pi) / 4) *
      (1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
        Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2))) := by
  dsimp only [thetaOdd]
  have hre := congrArg Complex.re
    (TauCeti.jacobiTheta_one_add_I_mul (y := Real.pi / (2 * x ^ 2)))
  simp only [Complex.ofReal_re] at hre
  have htsum_int :
      (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / (Real.pi / (2 * x ^ 2)))) =
        2 * ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2) := by
    have hterm : ∀ n : ℤ,
        Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / (Real.pi / (2 * x ^ 2))) =
          Real.exp (-((2 * (n : ℝ) - 1) * x) ^ 2 / 2) := fun n ↦ by
      congr 1; field_simp [Real.pi_ne_zero, hx.ne']
    simp_rw [hterm]
    have hsumm := summable_exp_odd_sq hx
    let f : ℤ → ℝ := fun n ↦ Real.exp (-((2 * (n : ℝ) - 1) * x) ^ 2 / 2)
    let g : ℕ → ℝ := fun j ↦ Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)
    have hf_succ : ∀ j : ℕ, f ((j : ℤ) + 1) = g j := fun j ↦ by
      dsimp only [f, g]; push_cast; congr 1; ring
    have hf_neg : ∀ j : ℕ, f (-((j : ℤ) + 1)) = g (j + 1) := fun j ↦ by
      dsimp only [f, g]; push_cast; congr 1; ring
    have h1 : Summable fun n : ℕ ↦ f n := (summable_nat_add_iff 1).mp
      (by simpa only [Nat.cast_add, Nat.cast_one, hf_succ] using hsumm)
    have h2 : Summable fun n : ℕ ↦ f (-((n : ℤ) + 1)) := by
      simp_rw [hf_neg]; exact (summable_nat_add_iff 1).mpr hsumm
    change ∑' n : ℤ, f n = 2 * ∑' j : ℕ, g j
    rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add, Nat.cast_zero,
      show f 0 = g 0 by dsimp only [f, g]; simp]
    simp only [Nat.cast_add, Nat.cast_one, hf_succ, hf_neg]
    rw [add_comm (g 0), add_assoc, ← hsumm.tsum_eq_zero_add, two_mul]
  have hsqrt_y : Real.sqrt (Real.pi / (2 * x ^ 2)) = Real.sqrt Real.pi / (x * Real.sqrt 2) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx.le, mul_comm]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrhs :
      (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / (Real.pi / (2 * x ^ 2)))) /
          Real.sqrt (Real.pi / (2 * x ^ 2)) =
        (2 * Real.sqrt 2 / Real.sqrt Real.pi) *
          (x * ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)) := by
    rw [htsum_int, hsqrt_y]; field_simp [hpi_ne, hx.ne', h2_ne]; congr 1; ext j; congr 1; ring
  have him : 0 < (1 + Complex.I * Complex.ofReal (Real.pi / (2 * x ^ 2))).im := by
    rw [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hy : 0 < Real.pi / (2 * x ^ 2) := by positivity
    linarith
  have hlhs_re : (jacobiTheta (1 + Complex.I * Complex.ofReal (Real.pi / (2 * x ^ 2)))).re =
      1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
        Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2)) := by
    rw [jacobiTheta_eq_tsum_nat him]
    have hterm_c : ∀ n : ℕ,
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 *
          (1 + Complex.I * Complex.ofReal (Real.pi / (2 * x ^ 2)))) =
        Complex.ofReal ((-1 : ℝ) ^ (n + 1) *
          Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2))) := by
      intro n
      have harg : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 *
          (1 + Complex.I * Complex.ofReal (Real.pi / (2 * x ^ 2))) =
          Complex.ofReal (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2)) +
            ((n + 1) ^ 2 : ℕ) * ((Real.pi : ℂ) * Complex.I) := by
        push_cast
        linear_combination (Real.pi : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2 / (2 * (x : ℂ) ^ 2) *
          Complex.I_mul_I
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.ofReal_mul,
        Complex.ofReal_exp, mul_comm]
      congr 1
      rcases Nat.even_or_odd (n + 1) with he | ho
      · simp [he.neg_one_pow, (he.pow_of_ne_zero (show 2 ≠ 0 by decide)).neg_one_pow]
      · simp [ho.neg_one_pow, ho.pow.neg_one_pow]
    simp_rw [hterm_c, ← Complex.ofReal_tsum]; simp
  have hscale : (Real.sqrt (2 * Real.pi) / 4) * (2 * Real.sqrt 2 / Real.sqrt Real.pi) = 1 := by
    rw [Real.sqrt_mul (by norm_num)]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 2 * Real.sqrt Real.pi / 4) * (2 * Real.sqrt 2 / Real.sqrt Real.pi)
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt Real.pi / Real.sqrt Real.pi) / 2 := by ring
      _ = 1 := by rw [hsq2, div_self hpi_ne]; norm_num
  have hre' := hlhs_re.symm.trans (hre.trans hrhs)
  rw [hre', ← mul_assoc, hscale, one_mul]

/-- Jacobi theta approximation of `thetaOdd x` by `√(2 * π) / 4` on `(0, 1]`. -/
lemma abs_thetaOdd_sub_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |thetaOdd x - Real.sqrt (2 * Real.pi) / 4| ≤ 4 * Real.exp (-Real.pi ^ 2 / (2 * x ^ 2)) := by
  rw [jacobiTheta_odd_sum_eq hx]
  set r : ℝ := Real.exp (-Real.pi ^ 2 / (2 * x ^ 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le_half : r ≤ 1 / 2 := by
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have harg : -Real.pi ^ 2 / (2 * x ^ 2) ≤ -2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact (Real.exp_le_exp.mpr harg).trans
      ((Real.exp_neg 2).trans_le (by rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith))
  have hgeom : Summable fun n : ℕ ↦ r ^ (n + 1) :=
    (summable_geometric_of_lt_one hr_pos.le (by linarith)).comp_injective (add_left_injective 1)
  have hbound_term : ∀ n : ℕ,
      ‖(-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2))‖ ≤
        r ^ (n + 1) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc : 0 ≤ Real.pi ^ 2 / (2 * x ^ 2) := by positivity
    nlinarith [show -Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2) =
      -(Real.pi ^ 2 / (2 * x ^ 2)) * ((n : ℝ) + 1) ^ 2 by ring,
      show ((n + 1 : ℕ) : ℝ) * (-Real.pi ^ 2 / (2 * x ^ 2)) =
      -(Real.pi ^ 2 / (2 * x ^ 2)) * ((n + 1 : ℕ) : ℝ) by ring]
  have hsumm_norm := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_term
  have hinv : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have htsum_abs :
      |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2))| ≤
        2 * r := by
    calc |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2))|
        ≤ ∑' n : ℕ,
            ‖(-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2))‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n : ℕ, r ^ (n + 1) := hsumm_norm.tsum_le_tsum hbound_term hgeom
      _ = r * (1 - r)⁻¹ := by
          simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith)]
      _ ≤ 2 * r := by nlinarith
  have h2pi : Real.sqrt (2 * Real.pi) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_lt_four]⟩
  have heq :
      (Real.sqrt (2 * Real.pi) / 4) *
          (1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
            Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2))) -
        Real.sqrt (2 * Real.pi) / 4 =
      (Real.sqrt (2 * Real.pi) / 2) * ∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2)) := by ring
  rw [heq, abs_mul, abs_of_pos (by positivity)]
  nlinarith [abs_nonneg (∑' n : ℕ,
    (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2)))]

/-- Nonnegativity of `thetaOdd x` for `0 < x`. -/
lemma thetaOdd_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ thetaOdd x :=
  mul_nonneg hx.le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Exponential tail upper bound for `thetaOdd x` when `1 ≤ x`. -/
lemma thetaOdd_le_tail {x : ℝ} (hx1 : 1 ≤ x) :
    thetaOdd x ≤ 3 * x * Real.exp (-x ^ 2 / 2) := by
  have hx : 0 < x := by linarith
  dsimp only [thetaOdd]
  set q : ℝ := Real.exp (-x ^ 2 / 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ 2 / 3 := by
    have hge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    calc q ≤ Real.exp (-1 / 2 : ℝ) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      _ ≤ 2 / 3 := by rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hgeom : Summable fun j : ℕ ↦ q ^ (j + 1) :=
    (summable_geometric_of_lt_one hq_pos.le (by linarith)).comp_injective (add_left_injective 1)
  have hterm : ∀ j : ℕ, Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2) ≤ q ^ (j + 1) := fun j ↦ by
    dsimp only [q]; rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hj : ((j + 1 : ℕ) : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
    nlinarith [show -((2 * (j : ℝ) + 1) * x) ^ 2 / 2 = -(x ^ 2 / 2) * (2 * (j : ℝ) + 1) ^ 2 by ring,
      show ((j + 1 : ℕ) : ℝ) * (-x ^ 2 / 2) = -(x ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) by ring]
  have hinv : (1 - q)⁻¹ ≤ 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc x * ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)
      ≤ x * ∑' j : ℕ, q ^ (j + 1) :=
        mul_le_mul_of_nonneg_left ((summable_exp_odd_sq hx).tsum_le_tsum hterm hgeom) hx.le
    _ = x * (q * (1 - q)⁻¹) := by
        simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le (by linarith)]
    _ ≤ x * (q * 3) := by gcongr
    _ = 3 * x * Real.exp (-x ^ 2 / 2) := by dsimp only [q]; ring

private lemma summable_thetaOddNegDeriv {x : ℝ} (hx : 0 < x) :
    Summable fun j : ℕ ↦
      (((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2) := by
  have hgeom : Summable fun j : ℕ ↦ (Real.exp (-x ^ 2 / 4)) ^ (j + 1) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded (hgeom.mul_left 4) fun j ↦ ?_
  set u : ℝ := (2 * (j : ℝ) + 1) * x
  have hpoly : |u ^ 2 - 1| ≤ 4 * Real.exp (u ^ 2 / 4) := by
    rw [abs_le]; constructor <;> nlinarith [Real.add_one_le_exp (u ^ 2 / 4), sq_nonneg u]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |u ^ 2 - 1| * Real.exp (-u ^ 2 / 2)
      ≤ (4 * Real.exp (u ^ 2 / 4)) * Real.exp (-u ^ 2 / 2) := by gcongr
    _ = 4 * Real.exp (-u ^ 2 / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 4 * (Real.exp (-x ^ 2 / 4)) ^ (j + 1) := by
        gcongr; rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hj : ((j + 1 : ℕ) : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hx2 : 0 ≤ x ^ 2 / 4 := by positivity
        nlinarith [show -u ^ 2 / 4 = -(x ^ 2 / 4) * (2 * (j : ℝ) + 1) ^ 2 by dsimp only [u]; ring,
          show ((j + 1 : ℕ) : ℝ) * (-x ^ 2 / 4) = -(x ^ 2 / 4) * ((j + 1 : ℕ) : ℝ) by ring]

/-- First-order Taylor step bound for `thetaOdd` when `1 ≤ a ≤ b`. -/
lemma abs_thetaOdd_step_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |(thetaOdd b - thetaOdd a) + thetaOddNegDeriv a * (b - a)| ≤ 6144 * (b - a) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let φ : ℕ → ℝ → ℝ := fun j x ↦ x * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)
  let ψ : ℕ → ℝ → ℝ :=
    fun j x ↦ (((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)
  have hderiv_φ : ∀ (j : ℕ) (x : ℝ), HasDerivAt (φ j) (-ψ j x) x := fun j x ↦ by
    set c : ℝ := 2 * (j : ℝ) + 1
    have h1 : HasDerivAt (fun t : ℝ ↦ -(c * t) ^ 2 / 2) (-c ^ 2 * x) x := by
      convert (((hasDerivAt_id x).const_mul c).fun_pow 2).fun_neg.div_const 2 using 1
      · dsimp only [id]
      · dsimp only [id]; simp only [mul_one, neg_mul]; ring
    convert (hasDerivAt_id x).fun_mul h1.exp using 1
    · dsimp only [φ, c, id]
    · dsimp only [ψ, c, id]; simp only [one_mul, neg_mul, mul_neg]; ring
  have hlip_ψ : ∀ (j : ℕ) {x y : ℝ}, a ≤ x → x ≤ y →
      |ψ j y - ψ j x| ≤ 384 * (Real.exp (-1 / 8 : ℝ)) ^ (j + 1) * (y - x) := by
    intro j x y hax hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    set c : ℝ := 2 * (j : ℝ) + 1
    have hc_pos : 0 < c := by positivity
    let dψ : ℝ → ℝ :=
      fun t ↦ c * (3 * (c * t) - (c * t) ^ 3) * Real.exp (-(c * t) ^ 2 / 2)
    have hdψ : ∀ t : ℝ, HasDerivAt (ψ j) (dψ t) t := fun t ↦ by
      dsimp only [ψ, dψ]
      have hct := (hasDerivAt_id t).const_mul c
      have harg : HasDerivAt (fun s : ℝ ↦ -(c * s) ^ 2 / 2) (-c ^ 2 * t) t := by
        convert (hct.fun_pow 2).fun_neg.div_const 2 using 1
        · dsimp only [id]
        · dsimp only [id]; simp only [mul_one, neg_mul]; ring
      convert ((hct.fun_pow 2).sub_const 1).fun_mul harg.exp using 1
      · dsimp only [id]
      · dsimp only [id]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, neg_mul, mul_neg]
        ring
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (ψ j) dψ hlt
      (fun t _ ↦ (hdψ t).continuousAt.continuousWithinAt) (fun t _ ↦ hdψ t)
    set u : ℝ := c * ξ
    have hu1 : 1 ≤ u := by
      have h1 : 1 ≤ ξ := ha.trans hax |>.trans hξ_mem.1.le
      have hc1 : 1 ≤ c := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    have hu_exp : u ^ 3 ≤ 32 * Real.exp (u ^ 2 / 4) := by
      have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ u ^ 2 / 4 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum3
      have h4 : u ^ 4 / 32 ≤ Real.exp (u ^ 2 / 4) := by linarith [sq_nonneg u]
      nlinarith
    have hc_exp : c ≤ 4 * Real.exp (c ^ 2 / 8) := by
      nlinarith [Real.add_one_le_exp (c ^ 2 / 8), sq_nonneg (c - 2)]
    have hdψ_abs : |dψ ξ| ≤ 384 * (Real.exp (-1 / 8 : ℝ)) ^ (j + 1) := by
      dsimp only [dψ]; rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (Real.exp_pos _)]
      have hpoly3 : |3 * u - u ^ 3| ≤ 3 * u ^ 3 := by
        have : u ≤ u ^ 3 := by nlinarith [sq_nonneg u]
        rw [abs_le]; constructor <;> linarith [show 0 ≤ u ^ 3 by positivity]
      have hpow_le : Real.exp (c ^ 2 / 8 - u ^ 2 / 4) ≤ (Real.exp (-1 / 8 : ℝ)) ^ (j + 1) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hcu : c ^ 2 ≤ u ^ 2 := by
          have : c ≤ u := by dsimp only [u]; nlinarith [ha.trans hax |>.trans hξ_mem.1.le]
          nlinarith
        have hj : ((j + 1 : ℕ) : ℝ) ≤ c ^ 2 := by
          dsimp only [c]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        calc c ^ 2 / 8 - u ^ 2 / 4 ≤ -(1 / 8 : ℝ) * c ^ 2 := by linarith
          _ ≤ -(1 / 8 : ℝ) * ((j + 1 : ℕ) : ℝ) := by nlinarith
          _ = ((j + 1 : ℕ) : ℝ) * (-1 / 8 : ℝ) := by ring
      calc c * |3 * u - u ^ 3| * Real.exp (-u ^ 2 / 2)
          ≤ (4 * Real.exp (c ^ 2 / 8)) * (96 * Real.exp (u ^ 2 / 4)) * Real.exp (-u ^ 2 / 2) := by
            gcongr; linarith
        _ = 384 * Real.exp (c ^ 2 / 8 - u ^ 2 / 4) := by
            rw [show (4 * Real.exp (c ^ 2 / 8)) * (96 * Real.exp (u ^ 2 / 4)) *
                  Real.exp (-u ^ 2 / 2) =
                384 * (Real.exp (c ^ 2 / 8) * Real.exp (u ^ 2 / 4) * Real.exp (-u ^ 2 / 2)) by ring,
              ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ 384 * (Real.exp (-1 / 8 : ℝ)) ^ (j + 1) := by gcongr
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_eq
    rw [show ψ j y - ψ j x = dψ ξ * (y - x) by linarith, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hdψ_abs (sub_pos.mpr hlt).le
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hN_bound : ∀ N : ℕ,
      |((∑ j ∈ range N, φ j b) - (∑ j ∈ range N, φ j a)) +
          (∑ j ∈ range N, ψ j a) * (b - a)| ≤
        384 * (∑' j : ℕ, (Real.exp (-1 / 8 : ℝ)) ^ (j + 1)) * (b - a) ^ 2 := by
    intro N
    let ΦN : ℝ → ℝ := fun x ↦ ∑ j ∈ range N, φ j x
    let dΦN : ℝ → ℝ := fun x ↦ -∑ j ∈ range N, ψ j x
    have hdΦN : ∀ x : ℝ, HasDerivAt ΦN (dΦN x) x := fun x ↦ by
      dsimp only [ΦN, dΦN]; rw [← sum_neg_distrib]; exact HasDerivAt.fun_sum fun j _ ↦ hderiv_φ j x
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ΦN dΦN hlt
      (fun x _ ↦ (hdΦN x).continuousAt.continuousWithinAt) (fun x _ ↦ hdΦN x)
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_eq
    have hΦ_diff : ΦN b - ΦN a = -(∑ j ∈ range N, ψ j ξ) * (b - a) := by
      dsimp only [dΦN] at hξ_eq; linarith
    have hgeom : Summable fun j : ℕ ↦ (Real.exp (-1 / 8 : ℝ)) ^ (j + 1) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective (add_left_injective 1)
    have hsum_diff :
        |(∑ j ∈ range N, ψ j ξ) - (∑ j ∈ range N, ψ j a)| ≤
          384 * (∑' j : ℕ, (Real.exp (-1 / 8 : ℝ)) ^ (j + 1)) * (b - a) := by
      rw [← sum_sub_distrib]
      calc |∑ j ∈ range N, (ψ j ξ - ψ j a)|
          ≤ ∑ j ∈ range N, |ψ j ξ - ψ j a| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range N, 384 * (Real.exp (-1 / 8 : ℝ)) ^ (j + 1) * (b - a) :=
            sum_le_sum fun j _ ↦ (hlip_ψ j le_rfl hξ_mem.1.le).trans
              (by gcongr; exact hξ_mem.2.le)
        _ = 384 * (∑ j ∈ range N, (Real.exp (-1 / 8 : ℝ)) ^ (j + 1)) * (b - a) := by
            rw [← sum_mul, ← mul_sum]
        _ ≤ 384 * (∑' j : ℕ, (Real.exp (-1 / 8 : ℝ)) ^ (j + 1)) * (b - a) := by
            gcongr; exact hgeom.sum_le_tsum (range N) fun _ _ ↦ by positivity
    change |(ΦN b - ΦN a) + (∑ j ∈ range N, ψ j a) * (b - a)| ≤ _
    rw [show (ΦN b - ΦN a) + (∑ j ∈ range N, ψ j a) * (b - a) =
        -((∑ j ∈ range N, ψ j ξ) - (∑ j ∈ range N, ψ j a)) * (b - a) by rw [hΦ_diff]; ring,
      abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hlt)]
    calc |(∑ j ∈ range N, ψ j ξ) - (∑ j ∈ range N, ψ j a)| * (b - a)
        ≤ (384 * (∑' j : ℕ, (Real.exp (-1 / 8 : ℝ)) ^ (j + 1)) * (b - a)) * (b - a) := by gcongr
      _ = 384 * (∑' j : ℕ, (Real.exp (-1 / 8 : ℝ)) ^ (j + 1)) * (b - a) ^ 2 := by ring
  have hgeom_sum : ∑' j : ℕ, (Real.exp (-1 / 8 : ℝ)) ^ (j + 1) ≤ 16 := by
    set q : ℝ := Real.exp (-1 / 8 : ℝ)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_le : q ≤ 8 / 9 := by
      have hexp : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      calc q = (Real.exp (1 / 8 : ℝ))⁻¹ := by
              dsimp only [q]; rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.exp_neg]
        _ ≤ 8 / 9 := by rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    have hinv : (1 - q)⁻¹ ≤ 9 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hinv_nn : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
    calc ∑' j : ℕ, q ^ (j + 1) = q * (1 - q)⁻¹ := by
          simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le (by linarith)]
      _ ≤ 16 := by nlinarith
  have hlim_b : Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ range N, φ j b)
      Filter.atTop (nhds (thetaOdd b)) := by
    simpa [thetaOdd, φ, tsum_mul_left] using
      ((summable_exp_odd_sq hb0).mul_left b).hasSum.tendsto_sum_nat
  have hlim_a : Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ range N, φ j a)
      Filter.atTop (nhds (thetaOdd a)) := by
    simpa [thetaOdd, φ, tsum_mul_left] using
      ((summable_exp_odd_sq ha0).mul_left a).hasSum.tendsto_sum_nat
  have hle_const := le_of_tendsto' (((hlim_b.sub hlim_a).add
    ((summable_thetaOddNegDeriv ha0).hasSum.tendsto_sum_nat.mul_const (b - a))).abs) hN_bound
  change |(thetaOdd b - thetaOdd a) + thetaOddNegDeriv a * (b - a)| ≤ _ at hle_const
  have hsq_nn : 0 ≤ (b - a) ^ 2 := sq_nonneg _
  nlinarith

/-- Pointwise derivative `HasDerivAt thetaOdd (-thetaOddNegDeriv x) x` for `0 < x`. -/
lemma hasDerivAt_thetaOdd {x : ℝ} (hx : 0 < x) :
    HasDerivAt thetaOdd (-thetaOddNegDeriv x) x := by
  let φ : ℕ → ℝ → ℝ := fun j t ↦ t * Real.exp (-((2 * (j : ℝ) + 1) * t) ^ 2 / 2)
  let ψ : ℕ → ℝ → ℝ :=
    fun j t ↦ (((2 * (j : ℝ) + 1) * t) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * t) ^ 2 / 2)
  let u : ℕ → ℝ := fun j ↦ 4 * (Real.exp (-(x / 2) ^ 2 / 4)) ^ (j + 1)
  have hu : Summable u :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).comp_injective (add_left_injective 1)).mul_left 4
  have hderiv_φ : ∀ (j : ℕ) (t : ℝ), HasDerivAt (φ j) (-ψ j t) t := fun j t ↦ by
    set c : ℝ := 2 * (j : ℝ) + 1
    have h1 : HasDerivAt (fun s : ℝ ↦ -(c * s) ^ 2 / 2) (-c ^ 2 * t) t := by
      convert (((hasDerivAt_id t).const_mul c).fun_pow 2).fun_neg.div_const 2 using 1
      · dsimp only [id]
      · dsimp only [id]; simp only [mul_one, neg_mul]; ring
    convert (hasDerivAt_id t).fun_mul h1.exp using 1
    · dsimp only [φ, c, id]
    · dsimp only [ψ, c, id]; simp only [one_mul, neg_mul, mul_neg]; ring
  have hdom : ∀ (j : ℕ) (t : ℝ), t ∈ Set.Ioo (x / 2) (x + 1) → ‖-ψ j t‖ ≤ u j := by
    intro j t ht; rw [Real.norm_eq_abs, abs_neg]
    set w : ℝ := (2 * (j : ℝ) + 1) * t
    have hpoly : |w ^ 2 - 1| ≤ 4 * Real.exp (w ^ 2 / 4) := by
      rw [abs_le]; constructor <;> nlinarith [Real.add_one_le_exp (w ^ 2 / 4), sq_nonneg w]
    dsimp only [ψ, u]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |w ^ 2 - 1| * Real.exp (-w ^ 2 / 2)
        ≤ (4 * Real.exp (w ^ 2 / 4)) * Real.exp (-w ^ 2 / 2) := by gcongr
      _ = 4 * Real.exp (-w ^ 2 / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * (Real.exp (-(x / 2) ^ 2 / 4)) ^ (j + 1) := by
          gcongr; rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have hj : ((j + 1 : ℕ) : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have hw_ge : (2 * (j : ℝ) + 1) * (x / 2) ≤ w :=
            mul_le_mul_of_nonneg_left ht.1.le (by positivity)
          have hx_nn : 0 ≤ (x / 2) ^ 2 / 4 := by positivity
          have hw2 : ((2 * (j : ℝ) + 1) * (x / 2)) ^ 2 ≤ w ^ 2 := by
            nlinarith [show 0 ≤ (2 * (j : ℝ) + 1) * (x / 2) by positivity]
          nlinarith [show -((2 * (j : ℝ) + 1) * (x / 2)) ^ 2 / 4 =
            -((x / 2) ^ 2 / 4) * (2 * (j : ℝ) + 1) ^ 2 by ring,
            show ((j + 1 : ℕ) : ℝ) * (-(x / 2) ^ 2 / 4) =
            -((x / 2) ^ 2 / 4) * ((j + 1 : ℕ) : ℝ) by ring]
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (x / 2) (x + 1)).isPreconnected (fun j t _ ↦ hderiv_φ j t) hdom
    (⟨by linarith, by linarith⟩ : x ∈ Set.Ioo (x / 2) (x + 1))
    ((summable_exp_odd_sq hx).mul_left x)
    (⟨by linarith, by linarith⟩ : x ∈ Set.Ioo (x / 2) (x + 1))
  have hfn_eq : (fun z : ℝ ↦ ∑' j : ℕ, φ j z) = thetaOdd := by
    ext z; dsimp only [thetaOdd, φ]; rw [tsum_mul_left]
  rw [hfn_eq, tsum_neg] at htsum_deriv; exact htsum_deriv

/-- Modular-transformed alternating series representation of `thetaOddNegDeriv x`. -/
lemma thetaOddNegDeriv_eq_jacobi_sum {x : ℝ} (hx : 0 < x) :
    thetaOddNegDeriv x = -(Real.sqrt (2 * Real.pi) / 2) *
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / x ^ 3) *
        Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2)) := by
  let g : ℕ → ℝ → ℝ :=
    fun n t ↦ (-1 : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2))
  let g' : ℕ → ℝ → ℝ :=
    fun n t ↦ (-1 : ℝ) ^ (n + 1) * (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / t ^ 3) *
      Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2))
  set B : ℝ := 8 * (x + 1) ^ 3 / (x / 2) ^ 3
  set r₀ : ℝ := Real.exp (-Real.pi ^ 2 / (4 * (x + 1) ^ 2))
  let u : ℕ → ℝ := fun n ↦ B * r₀ ^ (n + 1)
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by positivity))
  have hu : Summable u :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr₀_lt).comp_injective
      (add_left_injective 1)).mul_left B
  have hderiv_g : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (x / 2) (x + 1) → HasDerivAt (g n) (g' n t) t := by
    intro n t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    set c : ℝ := Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / 2
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hinv := (hpow.fun_inv (pow_ne_zero 2 ht0)).const_mul (-c)
    have heq : (fun s : ℝ ↦ -Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * s ^ 2)) =
        fun s : ℝ ↦ -c * (s ^ 2)⁻¹ := by ext s; dsimp only [c]; ring
    have harg : HasDerivAt (fun s : ℝ ↦ -Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * s ^ 2))
        (-c * (-(2 * t) / (t ^ 2) ^ 2)) t := by rw [heq]; exact hinv
    convert harg.exp.const_mul ((-1 : ℝ) ^ (n + 1)) using 1; dsimp only [g', c]; field_simp [ht0]
  have hdom : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (x / 2) (x + 1) → ‖g' n t‖ ≤ u n := by
    intro n t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    set w : ℝ := Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2)
    have hw_nn : 0 ≤ w := by positivity
    have hw_exp : w ≤ 2 * Real.exp (w / 2) := by linarith [Real.add_one_le_exp (w / 2)]
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _),
      show Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / t ^ 3 = 2 * w / t by
        dsimp only [w]; field_simp [ht_pos.ne']]
    have h4t : 4 / t ≤ B := by
      have h1 : (x / 2) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht.1.le 3
      have hsq : t ^ 2 ≤ (x + 1) ^ 2 := by nlinarith [ht.2.le]
      have hpow_ge : (x / 2) ^ 3 ≤ t * (x + 1) ^ 3 := by
        nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg (x + 1),
          show 0 ≤ t * (x + 1) ^ 2 by positivity]
      dsimp only [B]; rw [div_le_div_iff₀ ht_pos (by positivity)]
      linarith [show 0 ≤ t * (x + 1) ^ 3 by positivity,
        show 8 * (x + 1) ^ 3 * t = 8 * (t * (x + 1) ^ 3) by ring]
    have hexp_r₀ : Real.exp (-w / 2) ≤ r₀ ^ (n + 1) := by
      dsimp only [r₀]; rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hn : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have ht2 : t ^ 2 ≤ (x + 1) ^ 2 := by nlinarith [ht.2.le]
      have hnum_nn : 0 ≤ Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
      have hdiv_ge : Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * (x + 1) ^ 2) ≤ w / 2 := by
        dsimp only [w]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hc_nn : 0 ≤ Real.pi ^ 2 / (4 * (x + 1) ^ 2) := by positivity
      nlinarith [show -(Real.pi ^ 2 / (4 * (x + 1) ^ 2)) * ((n : ℝ) + 1) ^ 2 =
        -(Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (4 * (x + 1) ^ 2)) by ring,
        show ((n + 1 : ℕ) : ℝ) * (-Real.pi ^ 2 / (4 * (x + 1) ^ 2)) =
        -(Real.pi ^ 2 / (4 * (x + 1) ^ 2)) * ((n + 1 : ℕ) : ℝ) by ring]
    calc (2 * w / t) * Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2))
        = (2 * w / t) * Real.exp (-w) := by dsimp only [w]; ring
      _ ≤ (2 * (2 * Real.exp (w / 2)) / t) * Real.exp (-w) := by gcongr
      _ = (4 / t) * Real.exp (-w / 2) := by
          rw [show (2 * (2 * Real.exp (w / 2)) / t) * Real.exp (-w) =
            (4 / t) * (Real.exp (w / 2) * Real.exp (-w)) by ring, ← Real.exp_add]; congr 2; ring
      _ ≤ B * r₀ ^ (n + 1) := mul_le_mul h4t hexp_r₀ (Real.exp_pos _).le (by positivity)
  have hg0 : Summable fun n : ℕ ↦ g n x := by
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-Real.pi ^ 2 / (2 * x ^ 2))) ^ (n + 1) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
          (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by positivity)))).comp_injective
        (add_left_injective 1)
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc : 0 ≤ Real.pi ^ 2 / (2 * x ^ 2) := by positivity
    nlinarith [show -Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * x ^ 2) =
      -(Real.pi ^ 2 / (2 * x ^ 2)) * ((n : ℝ) + 1) ^ 2 by ring,
      show ((n + 1 : ℕ) : ℝ) * (-Real.pi ^ 2 / (2 * x ^ 2)) =
      -(Real.pi ^ 2 / (2 * x ^ 2)) * ((n + 1 : ℕ) : ℝ) by ring]
  have htsum_d := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (x / 2) (x + 1)).isPreconnected hderiv_g hdom
    (⟨by linarith, by linarith⟩ : x ∈ Set.Ioo (x / 2) (x + 1)) hg0
    (⟨by linarith, by linarith⟩ : x ∈ Set.Ioo (x / 2) (x + 1))
  have hjac_d : HasDerivAt
      (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) / 4) * (1 + 2 * ∑' n : ℕ, g n t))
      ((Real.sqrt (2 * Real.pi) / 2) * ∑' n : ℕ, g' n x) x := by
    convert ((htsum_d.const_mul (2 : ℝ)).const_add (1 : ℝ)).const_mul
      (Real.sqrt (2 * Real.pi) / 4) using 1; ring
  have hev : thetaOdd =ᶠ[nhds x]
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi) / 4) * (1 + 2 * ∑' n : ℕ, g n t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
      x ∈ Set.Ioo (x / 2) (x + 1))] with t ht
    exact jacobiTheta_odd_sum_eq (by linarith [ht.1])
  have huniq := (hjac_d.congr_of_eventuallyEq hev).unique (hasDerivAt_thetaOdd hx)
  linarith

end JacobiThetaOddSquares

end Papers.arxiv_2310_16657
