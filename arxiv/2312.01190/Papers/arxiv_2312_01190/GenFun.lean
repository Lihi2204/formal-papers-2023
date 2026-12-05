module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Generating Function, Saddle-Point Parameters, and Stirling Bounds

This module develops the analytic building blocks for the twin-subtree asymptotic analysis of
Bóna–Costin–Pittel (`arXiv:2312.01190`) under standard Lean axioms.

## Main declarations

* `H`, `H_def`, `hasSum_H`, `H_sq_eq_besselI_zero`, `differentiable_H`, `norm_H_le`:
  the entire generating function $H(z) = \sum_{r \ge 0} z^r / (r!)^2$, its identification with
  $I_0(2z)$ at $z^2$, entire analyticity, and exponential growth bound.
* `HReal`, `HReal_def`, `ofReal_HReal`, `HReal_le_exp_two_sqrt`:
  the real restriction $H_{\mathbb{R}}(x)$ and the central-binomial bound
  $H_{\mathbb{R}}(x) \le \exp(2 \sqrt{x})$ for $x \ge 0$.
* `x1Opt`, `x2Opt`, `XTerm`, `sqrt_x1Opt_mul_exp_sqrt_x2Opt`, `x1Opt_pow_mul_x2Opt_pow_bounds`:
  the saddle-point radii $x_1(k)$, $x_2(k)$, term parameters $X_j(k)$, and sharp growth bounds.
* `stirling_factorial_lower`, `stirling_factorial_upper`, `stirling_factorial_upper_sharp`,
  `factorial_le_half_add_one_pow`, `summable_inv_cube_nat`, `summable_inv_sq_nat`,
  `log_log_asymptotic`:
  double-sided Stirling inequalities, $p$-series convergence, and iterated-logarithm asymptotics.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`:
  * Section 2, line 148: `H`, `HReal`, `hasSum_H`, `hasSum_HReal`.
  * Eq. `\eqref{3.21}`: `HReal_le_exp_two_sqrt`, `norm_H_le`.
  * Eq. `\eqref{2}` (`H(z^2) = I_0(2z)`): `H_sq_eq_besselI_zero`.
  * Section 2, lines 182–183 and `\eqref{3.02}`: `x1Opt`, `x2Opt`, `XTerm`,
    `x1Opt_pow_mul_x2Opt_pow_bounds`.
  * Section 2.1–2.2: `stirling_factorial_lower`, `stirling_factorial_upper`,
    `summable_inv_cube_nat`, `two_sub_sq_pos`, `one_sub_quarter_mul_sq_neg`,
    `log_log_asymptotic`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2312_01190

/-! ### Complex generating function `H` -/

/-- The generating function $H(z) = \sum_{r \ge 0} z^r / (r!)^2$ on $\mathbb{C}$. -/
noncomputable def H (z : ℂ) : ℂ :=
  ∑' r : ℕ, z ^ r / ((r ! : ℂ) ^ 2)

/-- Definitional expansion of `H`. -/
theorem H_def (z : ℂ) : H z = ∑' r : ℕ, z ^ r / ((r ! : ℂ) ^ 2) := by rfl

private theorem regularizedHGFunCoeff_zero_one_mul_pow (z : ℂ) (r : ℕ) :
    Complex.regularizedHGFunCoeff 0 {1} r * z ^ r = z ^ r / ((r ! : ℂ) ^ 2) := by
  rw [Complex.regularizedHGFunCoeff_zero_singleton,
    show (1 : ℂ) + (r : ℂ) = ((r : ℂ) + 1) by ring,
    Complex.Gamma_nat_eq_factorial, ← sq, mul_comm, ← div_eq_mul_inv]

/-- `H` coincides everywhere with the regularized hypergeometric function
${}_0\tilde{F}_1(; 1; z)$. -/
theorem H_eq_regularizedHGFun (z : ℂ) :
    H z = Complex.regularizedHGFun 0 {1} z := by
  have hsum :
      HasSum (fun r : ℕ ↦ z ^ r / ((r ! : ℂ) ^ 2)) (Complex.regularizedHGFun 0 {1} z) := by
    refine (Complex.hasSum_regularizedHGFun (a := 0) (b := {1}) (by simp) z).congr_fun ?_
    intro r
    exact (regularizedHGFunCoeff_zero_one_mul_pow z r).symm
  rw [H_def]
  exact hsum.tsum_eq

/-- Summability of the power series terms of `H z`. -/
theorem summable_H_term (z : ℂ) :
    Summable (fun r : ℕ ↦ z ^ r / ((r ! : ℂ) ^ 2)) := by
  refine (Complex.hasSum_regularizedHGFun (a := 0) (b := {1}) (by simp) z).summable.congr ?_
  intro r
  exact regularizedHGFunCoeff_zero_one_mul_pow z r

/-- Absolute summability of the power series terms of `H z`. -/
theorem summable_norm_H_term (z : ℂ) :
    Summable (fun r : ℕ ↦ ‖z ^ r / ((r ! : ℂ) ^ 2)‖) := by
  refine (Complex.summable_norm_regularizedHGFun (a := 0) (b := {1}) (by simp) z).congr ?_
  intro r
  rw [regularizedHGFunCoeff_zero_one_mul_pow z r]

/-- `HasSum` witness for the defining power series of `H z`. -/
theorem hasSum_H (z : ℂ) :
    HasSum (fun r : ℕ ↦ z ^ r / ((r ! : ℂ) ^ 2)) (H z) :=
  (summable_H_term z).hasSum

/-- Evaluation at the origin: `H 0 = 1`. -/
@[simp]
theorem H_zero : H 0 = 1 := by
  rw [H_eq_regularizedHGFun, Complex.regularizedHGFun_zero,
    Complex.regularizedHGFunCoeff_zero_singleton]
  simp

/-- Identification $H(z^2) = I_0(2z)$ with the zero-order modified Bessel function of the first
kind. -/
theorem H_sq_eq_besselI_zero (z : ℂ) :
    H (z ^ 2) = Complex.besselI 0 (2 * z) := by
  have hbes := Complex.hasSum_besselI_natCast 0 (2 * z)
  rw [Nat.cast_zero] at hbes
  have hsum : HasSum (fun j : ℕ ↦ (z ^ 2) ^ j / ((j ! : ℂ) ^ 2)) (Complex.besselI 0 (2 * z)) := by
    refine hbes.congr_fun fun j ↦ ?_
    have hnum : (2 * z / 2) ^ (2 * j + 0) = (z ^ 2) ^ j := by
      rw [add_zero, mul_div_cancel_left₀ z two_ne_zero, pow_mul]
    have hden : (j ! : ℂ) * ((j + 0)! : ℂ) = (j ! : ℂ) ^ 2 := by
      rw [add_zero, sq]
    rw [hnum, hden]
  exact (hasSum_H (z ^ 2)).unique hsum

/-- `H` is analytic at every point of `ℂ`. -/
@[fun_prop]
theorem analyticAt_H (z : ℂ) : AnalyticAt ℂ H z := by
  have heq : H = Complex.regularizedHGFun 0 {1} := funext H_eq_regularizedHGFun
  rw [heq]
  exact Complex.analyticAt_regularizedHGFun_zero z

/-- `H` is entire (`AnalyticOnNhd` on `Set.univ`). -/
@[fun_prop]
theorem analyticOnNhd_H : AnalyticOnNhd ℂ H Set.univ :=
  fun z _ ↦ analyticAt_H z

/-- `H` is complex-differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_H : Differentiable ℂ H :=
  fun z ↦ (analyticAt_H z).differentiableAt

/-- `H` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_H : Continuous H :=
  differentiable_H.continuous

/-! ### Real generating function `HReal` and growth bound -/

/-- The real generating function $H_{\mathbb{R}}(x) = \sum_{r \ge 0} x^r / (r!)^2$. -/
noncomputable def HReal (x : ℝ) : ℝ :=
  ∑' r : ℕ, x ^ r / ((r ! : ℝ) ^ 2)

/-- Definitional expansion of `HReal`. -/
theorem HReal_def (x : ℝ) : HReal x = ∑' r : ℕ, x ^ r / ((r ! : ℝ) ^ 2) := by rfl

/-- Summability of the defining series of `HReal x`. -/
theorem summable_HReal_term (x : ℝ) :
    Summable (fun r : ℕ ↦ x ^ r / ((r ! : ℝ) ^ 2)) := by
  have h := Complex.reCLM.summable (summable_H_term (x : ℂ))
  refine h.congr fun r ↦ ?_
  have hcast : ((x : ℂ) ^ r / ((r ! : ℂ) ^ 2)) = ((x ^ r / ((r ! : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  change ((x : ℂ) ^ r / ((r ! : ℂ) ^ 2)).re = x ^ r / ((r ! : ℝ) ^ 2)
  rw [hcast, Complex.ofReal_re]

/-- `HasSum` witness for `HReal x`. -/
theorem hasSum_HReal (x : ℝ) :
    HasSum (fun r : ℕ ↦ x ^ r / ((r ! : ℝ) ^ 2)) (HReal x) :=
  (summable_HReal_term x).hasSum

/-- Compatibility between `HReal` and `H` on real inputs. -/
theorem ofReal_HReal (x : ℝ) : (HReal x : ℂ) = H (x : ℂ) := by
  rw [HReal_def, H_def, Complex.ofReal_tsum]
  refine tsum_congr fun r ↦ ?_
  push_cast
  rfl

/-- Evaluation at zero: `HReal 0 = 1`. -/
@[simp]
theorem HReal_zero : HReal 0 = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_HReal, Complex.ofReal_zero, Complex.ofReal_one, H_zero]

/-- Identification $H_{\mathbb{R}}(x^2) = I_0(2x)$ for real $x$. -/
theorem HReal_sq_eq_besselI_zero (x : ℝ) :
    HReal (x ^ 2) = Real.besselI 0 (2 * x) := by
  have hc : (HReal (x ^ 2) : ℂ) = Complex.besselI ((0 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ) := by
    rw [ofReal_HReal]
    push_cast
    exact H_sq_eq_besselI_zero (x : ℂ)
  have hre := congrArg Complex.re hc
  rwa [Complex.ofReal_re, Complex.besselI_ofReal_re] at hre

/-- Nonnegativity of `HReal x` for `0 ≤ x`. -/
theorem HReal_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ HReal x := by
  rw [HReal_def]
  exact tsum_nonneg fun r ↦ by positivity

/-- Lower bound `1 ≤ HReal x` for `0 ≤ x` from the `r = 0` term. -/
theorem one_le_HReal {x : ℝ} (hx : 0 ≤ x) : 1 ≤ HReal x := by
  have h0 : x ^ 0 / ((0 ! : ℝ) ^ 2) = 1 := by norm_num
  have hle := (summable_HReal_term x).le_tsum 0 (fun r _ ↦ by positivity)
  rwa [h0, ← HReal_def] at hle

/-- Hyperbolic-cosine bound $H_{\mathbb{R}}(x) \le \cosh(2\sqrt{x})$ for $x \ge 0$. -/
theorem HReal_le_cosh_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    HReal x ≤ Real.cosh (2 * Real.sqrt x) := by
  rw [HReal_def, Real.cosh_eq_tsum]
  refine (summable_HReal_term x).tsum_le_tsum (fun r ↦ ?_) (Real.hasSum_cosh _).summable
  have hbin : (2 * r).choose r * r ! * r ! = (2 * r)! := by
    simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial r r
  have hbinR : ((2 * r).choose r : ℝ) * (r ! : ℝ) ^ 2 = ((2 * r)! : ℝ) := by
    exact_mod_cast (by simpa [sq, mul_assoc] using hbin)
  have hch : ((2 * r).choose r : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * r) r
  have hch_pos : (0 : ℝ) < ((2 * r).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ 2 * r)
  have hterm : x ^ r / (r ! : ℝ) ^ 2 =
      ((2 * r).choose r : ℝ) * x ^ r / ((2 * r)! : ℝ) := by
    rw [← hbinR, mul_div_mul_left _ _ hch_pos.ne']
  have hpow : (2 * Real.sqrt x) ^ (2 * r) = (2 : ℝ) ^ (2 * r) * x ^ r := by
    rw [mul_pow, pow_mul (Real.sqrt x) 2 r, Real.sq_sqrt hx]
  rw [hterm, hpow]
  gcongr

/-- Exponential bound `\eqref{3.21}`: $H_{\mathbb{R}}(x) \le \exp(2\sqrt{x})$ for $x \ge 0$. -/
theorem HReal_le_exp_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    HReal x ≤ Real.exp (2 * Real.sqrt x) := by
  refine (HReal_le_cosh_two_sqrt hx).trans ?_
  rw [Real.cosh_eq]
  have hneg : -(2 * Real.sqrt x) ≤ 2 * Real.sqrt x := by
    have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    linarith
  have hexp : Real.exp (-(2 * Real.sqrt x)) ≤ Real.exp (2 * Real.sqrt x) :=
    Real.exp_le_exp.mpr hneg
  linarith

/-- Majorant bound `‖H z‖ ≤ HReal ‖z‖` for all `z : ℂ`. -/
theorem norm_H_le_HReal (z : ℂ) : ‖H z‖ ≤ HReal ‖z‖ := by
  rw [H_def, HReal_def]
  have hnorm : ‖∑' r : ℕ, z ^ r / ((r ! : ℂ) ^ 2)‖ ≤
      ∑' r : ℕ, ‖z ^ r / ((r ! : ℂ) ^ 2)‖ :=
    norm_tsum_le_tsum_norm (summable_norm_H_term z)
  refine hnorm.trans_eq ?_
  refine tsum_congr fun r ↦ ?_
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]

/-- Exponential growth bound `‖H z‖ ≤ exp (2 * √‖z‖)` for all `z : ℂ`. -/
theorem norm_H_le (z : ℂ) : ‖H z‖ ≤ Real.exp (2 * Real.sqrt ‖z‖) :=
  (norm_H_le_HReal z).trans (HReal_le_exp_two_sqrt (norm_nonneg z))

/-! ### Saddle-point parameters `x1Opt`, `x2Opt`, and `XTerm` -/

/-- Approximate saddle-point radius $x_1(k) = k^2 \exp(-2(k - 1)/k)$. -/
noncomputable def x1Opt (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 * Real.exp (-2 * ((k : ℝ) - 1) / k)

/-- Definitional formula for `x1Opt`. -/
theorem x1Opt_def (k : ℕ) :
    x1Opt k = (k : ℝ) ^ 2 * Real.exp (-2 * ((k : ℝ) - 1) / k) := by rfl

@[simp]
theorem x1Opt_zero : x1Opt 0 = 0 := by
  simp [x1Opt_def]

@[simp]
theorem x1Opt_one : x1Opt 1 = 1 := by
  simp [x1Opt_def]

/-- Nonnegativity of `x1Opt k`. -/
theorem x1Opt_nonneg (k : ℕ) : 0 ≤ x1Opt k := by
  rw [x1Opt_def]
  positivity

/-- Positivity of `x1Opt k` for `1 ≤ k`. -/
theorem x1Opt_pos {k : ℕ} (hk : 1 ≤ k) : 0 < x1Opt k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [x1Opt_def]
  positivity

/-- Approximate saddle-point radius $x_2(k) = ((k - 1)/k)^2$. -/
noncomputable def x2Opt (k : ℕ) : ℝ :=
  (((k : ℝ) - 1) / k) ^ 2

/-- Definitional formula for `x2Opt`. -/
theorem x2Opt_def (k : ℕ) : x2Opt k = (((k : ℝ) - 1) / k) ^ 2 := by rfl

@[simp]
theorem x2Opt_zero : x2Opt 0 = 0 := by
  simp [x2Opt_def]

@[simp]
theorem x2Opt_one : x2Opt 1 = 0 := by
  simp [x2Opt_def]

/-- Nonnegativity of `x2Opt k`. -/
theorem x2Opt_nonneg (k : ℕ) : 0 ≤ x2Opt k := by
  rw [x2Opt_def]
  positivity

/-- Positivity of `x2Opt k` for `2 ≤ k`. -/
theorem x2Opt_pos {k : ℕ} (hk : 2 ≤ k) : 0 < x2Opt k := by
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnum : 0 < (k : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  rw [x2Opt_def]
  positivity

/-- Upper bound `x2Opt k ≤ 1` for all `k : ℕ`. -/
theorem x2Opt_le_one (k : ℕ) : x2Opt k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hq : ((k : ℝ) - 1) / k ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    have hq0 : 0 ≤ ((k : ℝ) - 1) / k := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact div_nonneg (by linarith) hk_pos.le
    rw [x2Opt_def]
    nlinarith

/-- Strict upper bound `x2Opt k < 1` for `1 ≤ k`. -/
theorem x2Opt_lt_one {k : ℕ} (hk : 1 ≤ k) : x2Opt k < 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : ((k : ℝ) - 1) / k < 1 := (div_lt_one hk_pos).mpr (by linarith)
  have hq0 : 0 ≤ ((k : ℝ) - 1) / k := div_nonneg (by linarith) hk_pos.le
  rw [x2Opt_def]
  nlinarith

/-- The `j`-th term magnitude $X_j(k) = x_1(k) x_2(k)^j / (j!)^2$ at the saddle point. -/
noncomputable def XTerm (k j : ℕ) : ℝ :=
  x1Opt k * x2Opt k ^ j / ((j ! : ℝ) ^ 2)

/-- Definitional formula for `XTerm`. -/
theorem XTerm_def (k j : ℕ) :
    XTerm k j = x1Opt k * x2Opt k ^ j / ((j ! : ℝ) ^ 2) := by rfl

@[simp]
theorem XTerm_zero (k : ℕ) : XTerm k 0 = x1Opt k := by
  simp [XTerm_def]

/-- Nonnegativity of `XTerm k j`. -/
theorem XTerm_nonneg (k j : ℕ) : 0 ≤ XTerm k j := by
  rw [XTerm_def]
  have hx1 := x1Opt_nonneg k
  have hx2 := x2Opt_nonneg k
  positivity

/-- Positivity of `XTerm k j` for `2 ≤ k` and all `j : ℕ`. -/
theorem XTerm_pos {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : 0 < XTerm k j := by
  rw [XTerm_def]
  have hx1 := x1Opt_pos (le_trans (by decide : 1 ≤ 2) hk)
  have hx2 := x2Opt_pos hk
  positivity

/-- Explicit square root of `x1Opt k` for `1 ≤ k`. -/
theorem sqrt_x1Opt {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (x1Opt k) = (k : ℝ) * Real.exp (-((k : ℝ) - 1) / k) := by
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hexp : Real.exp (-2 * ((k : ℝ) - 1) / k) = (Real.exp (-((k : ℝ) - 1) / k)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [x1Opt_def, hexp, ← mul_pow, Real.sqrt_sq (by positivity)]

/-- Explicit square root of `x2Opt k` for `1 ≤ k`. -/
theorem sqrt_x2Opt {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (x2Opt k) = ((k : ℝ) - 1) / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnn : 0 ≤ ((k : ℝ) - 1) / k := div_nonneg (by linarith) (by linarith)
  rw [x2Opt_def, Real.sqrt_sq hnn]

/-- First saddle-point equation: $\sqrt{x_1(k)} \exp(\sqrt{x_2(k)}) = k$ for $k \ge 1$. -/
theorem sqrt_x1Opt_mul_exp_sqrt_x2Opt {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (x1Opt k) * Real.exp (Real.sqrt (x2Opt k)) = k := by
  rw [sqrt_x1Opt hk, sqrt_x2Opt hk, mul_assoc, ← Real.exp_add]
  have hsum : -((k : ℝ) - 1) / k + ((k : ℝ) - 1) / k = 0 := by ring
  rw [hsum, Real.exp_zero, mul_one]

/-- Second saddle-point equation:
$\sqrt{x_1(k)} \sqrt{x_2(k)} \exp(\sqrt{x_2(k)}) = k - 1$ for $k \ge 1$. -/
theorem sqrt_x1Opt_mul_sqrt_x2Opt_mul_exp {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (x1Opt k) * Real.sqrt (x2Opt k) * Real.exp (Real.sqrt (x2Opt k)) = (k : ℝ) - 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    Real.sqrt (x1Opt k) * Real.sqrt (x2Opt k) * Real.exp (Real.sqrt (x2Opt k))
        = (Real.sqrt (x1Opt k) * Real.exp (Real.sqrt (x2Opt k))) * Real.sqrt (x2Opt k) := by ring
    _ = (k : ℝ) * (((k : ℝ) - 1) / k) := by
          rw [sqrt_x1Opt_mul_exp_sqrt_x2Opt hk, sqrt_x2Opt hk]
    _ = (k : ℝ) - 1 := by field_simp [hk_ne]

/-- Series identity $\sum_{j \ge 0} \sqrt{X_j(k)} = k$ for $k \ge 1$. -/
theorem hasSum_sqrt_XTerm {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun j : ℕ ↦ Real.sqrt (XTerm k j)) k := by
  have hexp : HasSum (fun j : ℕ ↦ Real.sqrt (x2Opt k) ^ j / (j ! : ℝ))
      (Real.exp (Real.sqrt (x2Opt k))) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (Real.sqrt (x2Opt k))
  have hmul := hexp.mul_left (Real.sqrt (x1Opt k))
  rw [sqrt_x1Opt_mul_exp_sqrt_x2Opt hk] at hmul
  refine hmul.congr_fun fun j ↦ ?_
  have hx1 : 0 ≤ x1Opt k := x1Opt_nonneg k
  have hx2 : 0 ≤ x2Opt k := x2Opt_nonneg k
  have hj_nonneg : (0 : ℝ) ≤ j ! := by positivity
  have hpow_sqrt : Real.sqrt (x2Opt k ^ j) = Real.sqrt (x2Opt k) ^ j := by
    have hsq : Real.sqrt (x2Opt k ^ j) ^ 2 = (Real.sqrt (x2Opt k) ^ j) ^ 2 := by
      rw [Real.sq_sqrt (pow_nonneg hx2 j), ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hx2]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) j)).mp hsq
  rw [XTerm_def, Real.sqrt_div (by positivity), Real.sqrt_mul hx1, Real.sqrt_sq hj_nonneg,
    hpow_sqrt, mul_div_assoc]

/-- Sum identity $\sum_{j \ge 0} \sqrt{X_j(k)} = k$ for $k \ge 1$. -/
theorem tsum_sqrt_XTerm {k : ℕ} (hk : 1 ≤ k) :
    ∑' j : ℕ, Real.sqrt (XTerm k j) = k :=
  (hasSum_sqrt_XTerm hk).tsum_eq

/-- Exact algebraic form of $x_1(k)^k x_2(k)^{k-1}$ for $k \ge 1$. -/
theorem x1Opt_pow_mul_x2Opt_pow {k : ℕ} (hk : 1 ≤ k) :
    x1Opt k ^ k * x2Opt k ^ (k - 1) =
      (k : ℝ) ^ (2 * k) * Real.exp (-2 * ((k : ℝ) - 1)) *
        (((k : ℝ) - 1) / k) ^ (2 * (k - 1)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx1_pow : x1Opt k ^ k = (k : ℝ) ^ (2 * k) * Real.exp (-2 * ((k : ℝ) - 1)) := by
    rw [x1Opt_def, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    congr 1
    congr 1
    field_simp [hk_ne]
  have hx2_pow : x2Opt k ^ (k - 1) = (((k : ℝ) - 1) / k) ^ (2 * (k - 1)) := by
    rw [x2Opt_def, ← pow_mul]
  rw [hx1_pow, hx2_pow]

/-- Lower bound $(k^{2k} e^{-2k}) \le x_1(k)^k x_2(k)^{k-1}$ for $k \ge 2$. -/
theorem le_x1Opt_pow_mul_x2Opt_pow {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) ≤ x1Opt k ^ k * x2Opt k ^ (k - 1) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have h1p : 1 + 1 / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / ((k : ℝ) - 1))
  have hpow_le : (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1) ≤ Real.exp 1 := by
    calc
      (1 + 1 / ((k : ℝ) - 1)) ^ (k - 1)
          ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ (k - 1) :=
            pow_le_pow_left₀ (by positivity) h1p (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
            rw [hkm1_cast, mul_one_div_cancel hkm1_pos.ne']
  have hratio_eq : (((k : ℝ) - 1) / k) = (1 + 1 / ((k : ℝ) - 1))⁻¹ := by
    field_simp [hkm1_pos.ne', (by linarith : (k : ℝ) ≠ 0)]
    ring
  have hinv_le : Real.exp (-1) ≤ (((k : ℝ) - 1) / k) ^ (k - 1) := by
    rw [hratio_eq, inv_pow, Real.exp_neg]
    exact inv_anti₀ (by positivity) hpow_le
  have hsq_le : Real.exp (-2) ≤ (((k : ℝ) - 1) / k) ^ (2 * (k - 1)) := by
    have h2 : (Real.exp (-1)) ^ 2 ≤ ((((k : ℝ) - 1) / k) ^ (k - 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_le 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-1 : ℝ) = -2 by norm_num, ← pow_mul,
      mul_comm (k - 1) 2] at h2
  rw [x1Opt_pow_mul_x2Opt_pow hk1]
  have hexp_split : Real.exp (-2 * ((k : ℝ) - 1)) = Real.exp (-2 * (k : ℝ)) * Real.exp 2 := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ))
        = (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) * (Real.exp 2 * Real.exp (-2)) := by
          rw [← Real.exp_add]
          simp
    _ ≤ (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) *
          (Real.exp 2 * (((k : ℝ) - 1) / k) ^ (2 * (k - 1))) := by
          gcongr
    _ = (k : ℝ) ^ (2 * k) * Real.exp (-2 * ((k : ℝ) - 1)) *
          (((k : ℝ) - 1) / k) ^ (2 * (k - 1)) := by
          rw [hexp_split]
          ring

/-- Upper bound $x_1(k)^k x_2(k)^{k-1} \le e \cdot k^{2k} e^{-2k}$ for $k \ge 2$. -/
theorem x1Opt_pow_mul_x2Opt_pow_le {k : ℕ} (hk : 2 ≤ k) :
    x1Opt k ^ k * x2Opt k ^ (k - 1) ≤
      Real.exp 1 * (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hkm1_nn : 0 ≤ ((k : ℝ) - 1) / k := div_nonneg (by linarith) hk_pos.le
  have h1m : ((k : ℝ) - 1) / k ≤ Real.exp (-1 / (k : ℝ)) := by
    have hle := Real.add_one_le_exp (-1 / (k : ℝ))
    have heq : -1 / (k : ℝ) + 1 = ((k : ℝ) - 1) / k := by
      field_simp [hk_pos.ne']
      ring
    rwa [heq] at hle
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have hpow : (((k : ℝ) - 1) / k) ^ (2 * (k - 1)) ≤ Real.exp (-2 * ((k : ℝ) - 1) / k) := by
    have hle := pow_le_pow_left₀ hkm1_nn h1m (2 * (k - 1))
    rw [← Real.exp_nat_mul] at hle
    have heq : ((2 * (k - 1) : ℕ) : ℝ) * (-1 / (k : ℝ)) = -2 * ((k : ℝ) - 1) / k := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hkm1_cast]
      ring
    rwa [heq] at hle
  have h2div : -2 * ((k : ℝ) - 1) / k + (-2 * ((k : ℝ) - 1)) ≤ -2 * (k : ℝ) + 1 := by
    have hsub : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge2
    have hid : -2 * ((k : ℝ) - 1) / k + (-2 * ((k : ℝ) - 1)) = -2 * (k : ℝ) + 2 / (k : ℝ) := by
      field_simp [hk_pos.ne']
      ring
    linarith
  rw [x1Opt_pow_mul_x2Opt_pow hk1]
  calc
    (k : ℝ) ^ (2 * k) * Real.exp (-2 * ((k : ℝ) - 1)) * (((k : ℝ) - 1) / k) ^ (2 * (k - 1))
        ≤ (k : ℝ) ^ (2 * k) * Real.exp (-2 * ((k : ℝ) - 1)) * Real.exp (-2 * ((k : ℝ) - 1) / k) :=
          by gcongr
    _ = (k : ℝ) ^ (2 * k) * Real.exp (-2 * ((k : ℝ) - 1) / k + (-2 * ((k : ℝ) - 1))) := by
          rw [mul_assoc, ← Real.exp_add, add_comm (-2 * ((k : ℝ) - 1))]
    _ ≤ (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ) + 1) := by
          gcongr
    _ = Real.exp 1 * (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) := by
          rw [Real.exp_add]
          ring

/-- Combined double-sided saddle-point bounds for $k \ge 2$. -/
theorem x1Opt_pow_mul_x2Opt_pow_bounds {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) ≤ x1Opt k ^ k * x2Opt k ^ (k - 1) ∧
      x1Opt k ^ k * x2Opt k ^ (k - 1) ≤
        Real.exp 1 * (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)) :=
  ⟨le_x1Opt_pow_mul_x2Opt_pow hk, x1Opt_pow_mul_x2Opt_pow_le hk⟩

/-! ### Stirling factorial bounds, `p`-series, and asymptotic helpers -/

/-- Stirling lower bound $\sqrt{2\pi m} (m / e)^m \le m!$ for all $m \in \mathbb{N}$. -/
theorem stirling_factorial_lower (m : ℕ) :
    Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m ≤ (m ! : ℝ) :=
  Stirling.le_factorial_stirling m

/-- Sharp Stirling upper bound $m! \le \exp(1/(12m)) \sqrt{2\pi m} (m / e)^m$ for $m \ge 1$. -/
theorem stirling_factorial_upper_sharp {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℝ) ≤
      Real.exp (1 / (12 * (m : ℝ))) * Real.sqrt (2 * Real.pi * m) *
        ((m : ℝ) / Real.exp 1) ^ m := by
  have h := (Real.factorial_lt_stirling_robbins hm).le
  have hcomm :
      Real.exp (1 / (12 * (m : ℝ))) * Real.sqrt (2 * Real.pi * m) *
          ((m : ℝ) / Real.exp 1) ^ m =
        Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m *
          Real.exp (1 / (12 * (m : ℝ))) := by ring
  nlinarith [Real.exp_pos (1 / (12 * (m : ℝ))), hcomm]

/-- Constant-factor Stirling upper bound $m! \le e^{1/12} \sqrt{2\pi m} (m / e)^m$
for $m \ge 1$. -/
theorem stirling_factorial_upper {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℝ) ≤ Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfrac : 1 / (12 * (m : ℝ)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp : Real.exp (1 / (12 * (m : ℝ))) ≤ Real.exp (1 / 12) := Real.exp_le_exp.mpr hfrac
  refine (stirling_factorial_upper_sharp hm).trans ?_
  gcongr

/-- Elementary AM-GM factorial bound $j! \le ((j + 1) / 2)^j$ for all $j \in \mathbb{N}$. -/
theorem factorial_le_half_add_one_pow (j : ℕ) :
    (j ! : ℝ) ≤ (((j : ℝ) + 1) / 2) ^ j := by
  have hprod_eq : (j ! : ℝ) = ∏ i ∈ Finset.range j, ((i + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_range_add_one_eq_factorial j).symm
  have hrev_eq : (j ! : ℝ) = ∏ i ∈ Finset.range j, ((j - i : ℕ) : ℝ) := by
    rw [hprod_eq, ← Finset.prod_range_reflect (fun i ↦ ((i + 1 : ℕ) : ℝ)) j]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_range.mp hi
    congr 1
    omega
  have hsq : (j ! : ℝ) ^ 2 ≤ ((((j : ℝ) + 1) / 2) ^ j) ^ 2 := by
    calc
      (j ! : ℝ) ^ 2 = (j ! : ℝ) * (j ! : ℝ) := sq _
      _ = (∏ i ∈ Finset.range j, ((i + 1 : ℕ) : ℝ)) *
            (∏ i ∈ Finset.range j, ((j - i : ℕ) : ℝ)) := by
          nth_rw 1 [hprod_eq]
          rw [hrev_eq]
      _ = ∏ i ∈ Finset.range j, ((i + 1 : ℕ) : ℝ) * ((j - i : ℕ) : ℝ) := by
          rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ _i ∈ Finset.range j, (((j : ℝ) + 1) / 2) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
          have hij : i < j := Finset.mem_range.mp hi
          have hsum : ((i + 1 : ℕ) : ℝ) + ((j - i : ℕ) : ℝ) = (j : ℝ) + 1 := by
            exact_mod_cast (by omega : (i + 1) + (j - i) = j + 1)
          have ham := four_mul_le_sq_add ((i + 1 : ℕ) : ℝ) ((j - i : ℕ) : ℝ)
          nlinarith [sq_nonneg (((j : ℝ) + 1) / 2)]
      _ = ((((j : ℝ) + 1) / 2) ^ j) ^ 2 := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm j 2]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq

/-- Summability of $k^{-3}$ over `ℕ`. -/
theorem summable_inv_cube_nat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-3 : ℝ)) :=
  Real.summable_nat_rpow.mpr (by norm_num)

/-- Summability of $k^{-2}$ over `ℕ`. -/
theorem summable_inv_sq_nat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
  Real.summable_nat_rpow.mpr (by norm_num)

/-- Positivity of the threshold exponent $2 - (2 - \delta)^2 / 2$ for $\delta \in (0, 2)$. -/
theorem two_sub_sq_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    0 < 2 - (2 - δ) ^ 2 / 2 := by
  have hid : 2 - (2 - δ) ^ 2 / 2 = δ * (4 - δ) / 2 := by ring
  rw [hid]
  have h4 : 0 < 4 - δ := by linarith
  positivity

/-- Existence of $\varepsilon \in (0, 1/2)$ making
$1 - \varepsilon(1 - \varepsilon)(2 + \delta)^2$ strictly negative for $\delta > 0$. -/
theorem one_sub_quarter_mul_sq_neg {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), 1 - ε * (1 - ε) * (2 + δ) ^ 2 < 0 := by
  let η : ℝ := δ / (2 + δ) ^ 2
  refine ⟨1 / 2 - η, ⟨?_, ?_⟩, ?_⟩
  · have h4 : 4 * δ < (2 + δ) ^ 2 := by nlinarith
    have hη_lt : η < 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · have hη_pos : 0 < η := div_pos hδ (by positivity)
    linarith
  · have hprod : (1 / 2 - η) * (1 - (1 / 2 - η)) = 1 / 4 - η ^ 2 := by ring
    have hsq_eq : η ^ 2 * (2 + δ) ^ 2 = δ ^ 2 / (2 + δ) ^ 2 := by
      dsimp [η]
      field_simp [(by positivity : (2 + δ) ^ 2 ≠ 0)]
    have hden : (4 : ℝ) < (2 + δ) ^ 2 := by nlinarith
    have hdiv_lt : δ ^ 2 / (2 + δ) ^ 2 < δ ^ 2 / 4 :=
      div_lt_div_of_pos_left (sq_pos_of_pos hδ) (by norm_num) hden
    rw [hprod]
    nlinarith

/-- Decay of $\log(x) / x \to 0$ as $x \to \infty$. -/
theorem tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
  have ho : Real.log =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop one_pos
  simpa [Real.rpow_one] using ho.tendsto_div_nhds_zero

private theorem tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

/-- Divergence of $\log n \cdot \log \log n \to \infty$ as $n \to \infty$. -/
theorem tendsto_log_mul_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n * Real.log (Real.log n)) atTop atTop :=
  tendsto_log_nat_atTop.atTop_mul_atTop₀ tendsto_log_log_nat_atTop

private theorem tendsto_sqrt_log_mul_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log n * Real.log (Real.log n))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_log_mul_log_log_atTop

/-- Asymptotic ratio $\log\lfloor \exp(c\sqrt{\log n \log\log n}) \rfloor /
(c\sqrt{\log n \log\log n}) \to 1$ for $c > 0$. -/
theorem tendsto_log_floor_exp_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        Real.log (⌊Real.exp (c * Real.sqrt (Real.log n * Real.log (Real.log n)))⌋₊ : ℝ) /
          (c * Real.sqrt (Real.log n * Real.log (Real.log n))))
      atTop (nhds 1) := by
  let u : ℕ → ℝ := fun n ↦ c * Real.sqrt (Real.log n * Real.log (Real.log n))
  have hu : Tendsto u atTop atTop :=
    (tendsto_sqrt_log_mul_log_log_atTop.const_mul_atTop hc)
  have hexp_u : Tendsto (fun n ↦ Real.exp (u n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hu
  have hinv_u : Tendsto (fun n ↦ (u n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hu
  have hinv_exp : Tendsto (fun n ↦ (Real.exp (u n))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hexp_u
  have hlo :
      Tendsto (fun n : ℕ ↦ 1 + Real.log (1 - (Real.exp (u n))⁻¹) / u n) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (Real.exp (u n))⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv_exp
    rw [sub_zero] at hsub
    have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (1 - (Real.exp (u n))⁻¹)) atTop (nhds 0) := by
      have hc0 : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
      simpa only [Function.comp_def, Real.log_one] using hc0.tendsto.comp hsub
    have hsum0 : Tendsto (fun n : ℕ ↦ 1 + Real.log (1 - (Real.exp (u n))⁻¹) * (u n)⁻¹)
        atTop (nhds (1 + 0 * 0)) :=
      tendsto_const_nhds.add (hlog1.mul hinv_u)
    simpa only [mul_zero, add_zero, ← div_eq_mul_inv] using hsum0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 1, hexp_u.eventually_gt_atTop 2] with n hun hexp2
    have hfl_ge : Real.exp (u n) - 1 < (⌊Real.exp (u n)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hpos_fl : (0 : ℝ) < (⌊Real.exp (u n)⌋₊ : ℝ) := by linarith
    have hfac : Real.exp (u n) * (1 - (Real.exp (u n))⁻¹) = Real.exp (u n) - 1 := by
      have he_ne : Real.exp (u n) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [he_ne]
    have h1m_pos : 0 < 1 - (Real.exp (u n))⁻¹ := by
      have : (Real.exp (u n))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hlog_ge : u n + Real.log (1 - (Real.exp (u n))⁻¹) ≤
        Real.log (⌊Real.exp (u n)⌋₊ : ℝ) := by
      have hprod_le : Real.exp (u n) * (1 - (Real.exp (u n))⁻¹) ≤ (⌊Real.exp (u n)⌋₊ : ℝ) := by
        linarith [hfl_ge, hfac]
      have hle := Real.log_le_log (mul_pos (Real.exp_pos (u n)) h1m_pos) hprod_le
      rwa [Real.log_mul (Real.exp_pos (u n)).ne' h1m_pos.ne', Real.log_exp] at hle
    have hdiv := div_le_div_of_nonneg_right hlog_ge (by linarith : 0 ≤ u n)
    have hsplit : (u n + Real.log (1 - (Real.exp (u n))⁻¹)) / u n =
        1 + Real.log (1 - (Real.exp (u n))⁻¹) / u n := by
      field_simp [(by linarith : u n ≠ 0)]
    rwa [hsplit] at hdiv
  · filter_upwards [hu.eventually_gt_atTop 1, hexp_u.eventually_gt_atTop 2] with n hun hexp2
    have hfl_ge : Real.exp (u n) - 1 < (⌊Real.exp (u n)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hfl_pos : (0 : ℝ) < (⌊Real.exp (u n)⌋₊ : ℝ) := by linarith
    have hfl_le : (⌊Real.exp (u n)⌋₊ : ℝ) ≤ Real.exp (u n) :=
      Nat.floor_le (Real.exp_nonneg _)
    have hlog_le : Real.log (⌊Real.exp (u n)⌋₊ : ℝ) ≤ u n := by
      simpa [Real.log_exp] using Real.log_le_log hfl_pos hfl_le
    exact (div_le_one (by linarith)).mpr hlog_le

/-- Asymptotic ratio $\log\log\lfloor \exp(c\sqrt{\log n \log\log n}) \rfloor /
\log\log n \to 1/2$ for $c > 0$. -/
theorem tendsto_log_log_floor_exp_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        Real.log
          (Real.log (⌊Real.exp (c * Real.sqrt (Real.log n * Real.log (Real.log n)))⌋₊ : ℝ)) /
          Real.log (Real.log n))
      atTop (nhds (1 / 2)) := by
  let u : ℕ → ℝ := fun n ↦ c * Real.sqrt (Real.log n * Real.log (Real.log n))
  let k : ℕ → ℕ := fun n ↦ ⌊Real.exp (u n)⌋₊
  have hratio : Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / u n) atTop (nhds 1) :=
    tendsto_log_floor_exp_div_atTop hc
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (Real.log (k n : ℝ) / u n)) atTop (nhds 0) := by
    have hc0 : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    simpa only [Function.comp_def, Real.log_one] using hc0.tendsto.comp hratio
  have hterm1 : Tendsto (fun n : ℕ ↦ Real.log c / Real.log (Real.log n)) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_log_log_nat_atTop).const_mul (Real.log c)
    simpa only [Function.comp_def, mul_zero, ← div_eq_mul_inv] using h
  have hterm2 : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp tendsto_log_log_nat_atTop
  have hterm3 : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (k n : ℝ) / u n) / Real.log (Real.log n))
      atTop (nhds 0) := by
    have h := hlog_ratio.mul (tendsto_inv_atTop_zero.comp tendsto_log_log_nat_atTop)
    simpa only [Function.comp_def, mul_zero, ← div_eq_mul_inv] using h
  have hsum : Tendsto
      (fun n : ℕ ↦ 1 / 2 + Real.log c / Real.log (Real.log n) +
        (1 / 2) * (Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
        Real.log (Real.log (k n : ℝ) / u n) / Real.log (Real.log n))
      atTop (nhds (1 / 2)) := by
    have hlim :=
      (((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hterm1).add
        (hterm2.const_mul (1 / 2))).add hterm3
    simpa only [mul_zero, add_zero] using hlim
  have hu : Tendsto u atTop atTop :=
    tendsto_sqrt_log_mul_log_log_atTop.const_mul_atTop hc
  have hexp_u : Tendsto (fun n : ℕ ↦ Real.exp (u n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hu
  refine hsum.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 1,
    tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
    hu.eventually_gt_atTop 0, hexp_u.eventually_gt_atTop 3] with n hn_log hn_ll hu_pos hexp3
  have hk_gt2 : (2 : ℝ) < (k n : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Real.exp (u n))
    change Real.exp (u n) - 1 < (k n : ℝ) at hfl
    linarith
  have hk_log_pos : 0 < Real.log (k n : ℝ) := Real.log_pos (by linarith)
  have hmul_eq : Real.log (k n : ℝ) = u n * (Real.log (k n : ℝ) / u n) := by
    field_simp [hu_pos.ne']
  have hratio_pos : 0 < Real.log (k n : ℝ) / u n := div_pos hk_log_pos hu_pos
  have hsqrt_log :
      Real.log (Real.sqrt (Real.log n * Real.log (Real.log n))) =
        (1 / 2) * (Real.log (Real.log n) + Real.log (Real.log (Real.log n))) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
      Real.log_mul (by linarith) (by linarith)]
  have hlog_u :
      Real.log (u n) =
        Real.log c + (1 / 2) * (Real.log (Real.log n) + Real.log (Real.log (Real.log n))) := by
    dsimp [u]
    rw [Real.log_mul hc.ne' (Real.sqrt_pos.mpr (by positivity)).ne', hsqrt_log]
  have hlog_k :
      Real.log (Real.log (k n : ℝ)) =
        Real.log (u n) + Real.log (Real.log (k n : ℝ) / u n) := by
    conv_lhs => rw [hmul_eq]
    exact Real.log_mul hu_pos.ne' hratio_pos.ne'
  rw [hlog_k, hlog_u]
  field_simp [(by linarith : Real.log (Real.log n) ≠ 0)]
  ring

/-- Iterated-logarithm threshold asymptotic: for $c > 0$ and
$k_n = \lfloor \exp(c\sqrt{\log n \cdot \log\log n}) \rfloor$,
$$
  \frac{(\log k_n)^2}{\log(\log k_n) \cdot \log n} \longrightarrow 2 c^2 \qquad (n \to \infty).
$$ -/
theorem log_log_asymptotic {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        (Real.log (⌊Real.exp (c * Real.sqrt (Real.log n * Real.log (Real.log n)))⌋₊ : ℝ)) ^ 2 /
          (Real.log
            (Real.log (⌊Real.exp (c * Real.sqrt (Real.log n * Real.log (Real.log n)))⌋₊ : ℝ)) *
            Real.log n))
      atTop (nhds (2 * c ^ 2)) := by
  let u : ℕ → ℝ := fun n ↦ c * Real.sqrt (Real.log n * Real.log (Real.log n))
  let k : ℕ → ℕ := fun n ↦ ⌊Real.exp (u n)⌋₊
  have hu : Tendsto u atTop atTop :=
    tendsto_sqrt_log_mul_log_log_atTop.const_mul_atTop hc
  have hexp_u : Tendsto (fun n : ℕ ↦ Real.exp (u n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hu
  have hratio := tendsto_log_floor_exp_div_atTop hc
  have hll := tendsto_log_log_floor_exp_div_atTop hc
  have hlim :
      Tendsto
        (fun n : ℕ ↦
          ((Real.log (k n : ℝ) / u n) ^ 2 * c ^ 2) /
            (Real.log (Real.log (k n : ℝ)) / Real.log (Real.log n)))
        atTop (nhds (((1 : ℝ) ^ 2 * c ^ 2) / (1 / 2))) :=
    ((hratio.pow 2).mul_const (c ^ 2)).div hll (by norm_num)
  have hlim_eq : ((1 : ℝ) ^ 2 * c ^ 2) / (1 / 2) = 2 * c ^ 2 := by ring
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 1,
    tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
    hexp_u.eventually_gt_atTop (Real.exp 1 + 1)] with n hn_log hn_ll hexp_e
  have hprod_pos : 0 < Real.log n * Real.log (Real.log n) := mul_pos (by linarith) (by linarith)
  have hsq : Real.sqrt (Real.log n * Real.log (Real.log n)) ^ 2 =
      Real.log n * Real.log (Real.log n) := Real.sq_sqrt hprod_pos.le
  have hu_sq : u n ^ 2 = c ^ 2 * (Real.log n * Real.log (Real.log n)) := by
    dsimp [u]
    rw [mul_pow, hsq]
  have hk_gt_e : Real.exp 1 < (k n : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Real.exp (u n))
    change Real.exp (u n) - 1 < (k n : ℝ) at hfl
    linarith
  have hk_log_gt1 : 1 < Real.log (k n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) hk_gt_e
    rwa [Real.log_exp] at this
  have hLL : Real.log (Real.log (k n : ℝ)) ≠ 0 := (Real.log_pos hk_log_gt1).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hlog_ne : Real.log n ≠ 0 := by linarith
  have hll_ne : Real.log (Real.log n) ≠ 0 := by linarith
  have hu_ne : u n ≠ 0 := by
    dsimp [u]
    exact mul_ne_zero hc_ne (Real.sqrt_pos.mpr hprod_pos).ne'
  calc
    (Real.log (k n : ℝ) / u n) ^ 2 * c ^ 2 /
        (Real.log (Real.log (k n : ℝ)) / Real.log (Real.log n))
        = (Real.log (k n : ℝ)) ^ 2 / u n ^ 2 * c ^ 2 * Real.log (Real.log n) /
            Real.log (Real.log (k n : ℝ)) := by
          rw [div_pow]
          field_simp [hu_ne, hll_ne, hLL]
    _ = (Real.log (k n : ℝ)) ^ 2 / (Real.log (Real.log (k n : ℝ)) * Real.log n) := by
          rw [hu_sq]
          field_simp [hc_ne, hlog_ne, hll_ne, hLL]

end Papers.arxiv_2312_01190
