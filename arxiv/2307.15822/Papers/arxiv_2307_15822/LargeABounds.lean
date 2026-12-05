module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.LargeAGaussianBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Large-Parameter Estimates for Four-Point and Six-Point Interpolants

Formalizes the second-derivative Gaussian-sum bounds for `f2Large`, the `A_2` potential
`potA2Large` and its partial derivatives, the large-parameter third-order partial derivative sign
and intermediate-`a` (`9.6 ≤ a ≤ 21`) 4-point inequality string, and the 6-point magic interpolant
`g6Large` coefficient bounds (`abounds`) and boundary derivative conditions (`necConds_large_a`)
from Appendix D.1, Appendix D.2, and Appendix D.5.1–D.5.2 of Hardin and Tenpas, *Universally
Optimal Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean
axioms. Re-exports the 1D value and first-derivative toolkit from `LargeAGaussianBounds`.

## Main declarations

* `potA2Large`, `a00Large`, `a01Large`, `a01Large_eq`, `a10Large`, `a02Large`, `b00Large`,
  `g6Large`, and linear bounds `a01Lower`, `a01Upper`, `a10Lower`, `a10Upper`, `a00Lower`,
  `a00Upper`, `a02Lower`, `a02Upper`, `b00Lower`, `b00Upper`.
* `iteratedDeriv_two_f2Large_eq_gaussian_tsum`, `iteratedDeriv_two_f2Large_bounds`.
* `third_order_partial_large_a`, `third_order_partial_potA2Large`, `inequality_string_interm_a`,
  `inequalitystring_mixed_partial_counterexample`.
* `f1Large_f2Large_diff_bounds`, `abounds`, `necConds_large_a`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`), lines 1248 and 2755 write
`\partial^2(\tilde{F} - \tilde{g}) / (\partial t_1 \partial t_2)(-1, 1/2)` where
`\partial^2 \tilde{F} / (\partial t_1 \partial t_2)(-1, 1/2)` is proved in lines 2247 and 2770 and
used in line 1275; `inequalitystring_mixed_partial_counterexample` refutes
`4 \partial_1 \tilde{F}(-1, 1/2) \le \partial_1 \partial_2 \tilde{F}(-1, 1/2)` at `a = 10`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Filter Real Set Topology
open scoped ContDiff

/-! ### 1. Two-Dimensional Potential, Six-Point Coefficients, and Partial Derivatives -/

/-- Large-`a` Gaussian potential on `A_2` in cosine coordinates. -/
noncomputable def potA2Large (a : ℝ) (t : ℝ × ℝ) : ℝ :=
  f1Large a t.1 * f2Large a t.2 + f1Large a (-t.1) * f2Large a (-t.2)

/-- Definitional unfolding of `potA2Large`. -/
theorem potA2Large_def (a : ℝ) (t : ℝ × ℝ) :
    potA2Large a t = f1Large a t.1 * f2Large a t.2 + f1Large a (-t.1) * f2Large a (-t.2) := rfl

/-- Constant term `a_{0,0}` of the 6-point magic interpolant in Gaussian-sum normalization. -/
noncomputable def a00Large (a : ℝ) : ℝ :=
  (f1Large a 1 * f2Large a (-1 / 2) + f1Large a (-1) * f2Large a (1 / 2)) / 2

/-- Definitional unfolding of `a00Large`. -/
theorem a00Large_def (a : ℝ) :
    a00Large a = (f1Large a 1 * f2Large a (-1 / 2) + f1Large a (-1) * f2Large a (1 / 2)) / 2 := rfl

/-- Coefficient `a_{0,1}` of `t₂` in the 6-point magic interpolant in Gaussian-sum normalization. -/
noncomputable def a01Large (a : ℝ) : ℝ :=
  f1Large a 1 * deriv (f2Large a) (-1 / 2)

/-- Definitional unfolding of `a01Large`. -/
theorem a01Large_def (a : ℝ) : a01Large a = f1Large a 1 * deriv (f2Large a) (-1 / 2) := rfl

/-- Coefficient `a_{1,0}` of `t₁` in the 6-point magic interpolant in Gaussian-sum normalization. -/
noncomputable def a10Large (a : ℝ) : ℝ :=
  (f1Large a 1 * f2Large a (-1 / 2) - f1Large a (-1) * f2Large a (1 / 2)) / 2 + a01Large a / 2

/-- Definitional unfolding of `a10Large`. -/
theorem a10Large_def (a : ℝ) : a10Large a =
    (f1Large a 1 * f2Large a (-1 / 2) - f1Large a (-1) * f2Large a (1 / 2)) / 2 +
      a01Large a / 2 := rfl

/-- Coefficient `a_{0,2}` of `t₁ t₂ + t₂² + 1/4` in the 6-point magic interpolant. -/
noncomputable def a02Large (a : ℝ) : ℝ :=
  (4 / 9 : ℝ) * f1Large a (-1) *
    (f2Large a (-1) - f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2))

/-- Definitional unfolding of `a02Large`. -/
theorem a02Large_def (a : ℝ) : a02Large a = (4 / 9 : ℝ) * f1Large a (-1) *
    (f2Large a (-1) - f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2)) := rfl

/-- Shifted constant term `b_{0,0} = a_{0,0} + a_{0,2} / 4` of the 6-point magic interpolant. -/
noncomputable def b00Large (a : ℝ) : ℝ := a00Large a + a02Large a / 4

/-- Definitional unfolding of `b00Large`. -/
theorem b00Large_def (a : ℝ) : b00Large a = a00Large a + a02Large a / 4 := rfl

/-- Six-point polynomial interpolant `g̃` in Gaussian-sum normalization. -/
noncomputable def g6Large (a : ℝ) (t : ℝ × ℝ) : ℝ :=
  a00Large a + a10Large a * t.1 + a01Large a * t.2 +
    a02Large a * (t.1 * t.2 + t.2 ^ 2 + 1 / 4)

/-- Definitional unfolding of `g6Large`. -/
theorem g6Large_def (a : ℝ) (t : ℝ × ℝ) : g6Large a t =
    a00Large a + a10Large a * t.1 + a01Large a * t.2 +
      a02Large a * (t.1 * t.2 + t.2 ^ 2 + 1 / 4) := rfl

/-- Explicit linear lower bound for `e^{a/3} a_{0,1}`. -/
noncomputable def a01Lower (a : ℝ) : ℝ := 2 * (1 - epsLarge) * a / (Real.sqrt 3 * Real.pi)

/-- Definitional unfolding of `a01Lower`. -/
theorem a01Lower_def (a : ℝ) : a01Lower a = 2 * (1 - epsLarge) * a / (Real.sqrt 3 * Real.pi) := rfl

/-- Explicit linear upper bound for `e^{a/3} a_{0,1}`. -/
noncomputable def a01Upper (a : ℝ) : ℝ := 2 * (1 + epsLarge) * a / (Real.sqrt 3 * Real.pi)

/-- Definitional unfolding of `a01Upper`. -/
theorem a01Upper_def (a : ℝ) : a01Upper a = 2 * (1 + epsLarge) * a / (Real.sqrt 3 * Real.pi) := rfl

/-- Explicit linear lower bound for `e^{a/3} a_{1,0}`. -/
noncomputable def a10Lower (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-1 - 6 * epsLarge) + (1 - epsLarge) * a / (Real.sqrt 3 * Real.pi)

/-- Definitional unfolding of `a10Lower`. -/
theorem a10Lower_def (a : ℝ) : a10Lower a =
    (1 / 2 : ℝ) * (-1 - 6 * epsLarge) + (1 - epsLarge) * a / (Real.sqrt 3 * Real.pi) := rfl

/-- Explicit linear upper bound for `e^{a/3} a_{1,0}`. -/
noncomputable def a10Upper (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-1 + 3 * epsLarge) + (1 + epsLarge) * a / (Real.sqrt 3 * Real.pi)

/-- Definitional unfolding of `a10Upper`. -/
theorem a10Upper_def (a : ℝ) : a10Upper a =
    (1 / 2 : ℝ) * (-1 + 3 * epsLarge) + (1 + epsLarge) * a / (Real.sqrt 3 * Real.pi) := rfl

/-- Explicit constant lower bound for `e^{a/3} a_{0,0}`. -/
noncomputable def a00Lower (_ : ℝ) : ℝ := 3 / 2

/-- Definitional unfolding of `a00Lower`. -/
theorem a00Lower_def (a : ℝ) : a00Lower a = 3 / 2 := rfl

/-- Explicit constant upper bound for `e^{a/3} a_{0,0}`. -/
noncomputable def a00Upper (_ : ℝ) : ℝ := (3 / 2 : ℝ) * (1 + 3 * epsLarge)

/-- Definitional unfolding of `a00Upper`. -/
theorem a00Upper_def (a : ℝ) : a00Upper a = (3 / 2 : ℝ) * (1 + 3 * epsLarge) := rfl

/-- Explicit linear lower bound for `e^{a/3} a_{0,2}`. -/
noncomputable def a02Lower (a : ℝ) : ℝ :=
  (8 / 9 : ℝ) * (-(1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi))

/-- Definitional unfolding of `a02Lower`. -/
theorem a02Lower_def (a : ℝ) : a02Lower a =
    (8 / 9 : ℝ) * (-(1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi)) := rfl

/-- Explicit linear upper bound for `e^{a/3} a_{0,2}`. -/
noncomputable def a02Upper (a : ℝ) : ℝ :=
  (8 / 9 : ℝ) *
    ((9 / 8 : ℝ) * eps2Large - (1 + epsLarge) + Real.sqrt 3 * a * (1 + epsLarge) / (2 * Real.pi))

/-- Definitional unfolding of `a02Upper`. -/
theorem a02Upper_def (a : ℝ) : a02Upper a = (8 / 9 : ℝ) *
    ((9 / 8 : ℝ) * eps2Large - (1 + epsLarge) +
      Real.sqrt 3 * a * (1 + epsLarge) / (2 * Real.pi)) := rfl

/-- Explicit linear lower bound for `e^{a/3} b_{0,0}`. -/
noncomputable def b00Lower (a : ℝ) : ℝ :=
  3 / 2 - (2 / 9 : ℝ) * (1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (9 * Real.pi)

/-- Definitional unfolding of `b00Lower`. -/
theorem b00Lower_def (a : ℝ) : b00Lower a =
    3 / 2 - (2 / 9 : ℝ) * (1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (9 * Real.pi) := rfl

/-- Explicit linear upper bound for `e^{a/3} b_{0,0}`. -/
noncomputable def b00Upper (a : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (1 + 3 * epsLarge) + (1 / 4 : ℝ) * eps2Large -
    (2 / 9 : ℝ) * (1 + epsLarge) + Real.sqrt 3 * a * (1 + epsLarge) / (9 * Real.pi)

/-- Definitional unfolding of `b00Upper`. -/
theorem b00Upper_def (a : ℝ) : b00Upper a =
    (3 / 2 : ℝ) * (1 + 3 * epsLarge) + (1 / 4 : ℝ) * eps2Large -
      (2 / 9 : ℝ) * (1 + epsLarge) + Real.sqrt 3 * a * (1 + epsLarge) / (9 * Real.pi) := rfl

/-- Normalization identity expressing `potA2Large a` in terms of `thetaTilde` for `0 < a`. -/
theorem potA2Large_eq_thetaTilde {a : ℝ} (ha : 0 < a) (t : ℝ × ℝ) :
    potA2Large a t =
      (Real.pi / (Real.sqrt 3 * a)) *
        (thetaTilde (Real.pi / a) t.1 * thetaTilde (Real.pi / (3 * a)) t.2 +
          thetaTilde (Real.pi / a) (-t.1) * thetaTilde (Real.pi / (3 * a)) (-t.2)) := by
  rw [potA2Large, f1Large_mul_f2Large_eq ha, f1Large_mul_f2Large_eq ha]; ring

/-- Baernstein symmetry identity `a01Large a = f1Large a (-1) * deriv (f2Large a) (1 / 2)`. -/
theorem a01Large_eq {a : ℝ} (ha : 0 < a) :
    a01Large a = f1Large a (-1) * deriv (f2Large a) (1 / 2) := by
  simp only [a01Large, f2Large_eq_f1Large_fun, f1Large_def, deriv_f1Large]
  have hb := congrArg (fun z ↦ Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a)) * z)
    (baernstein_deriv_eq ha)
  linarith

/-- First partial derivative of `potA2Large a` with respect to `t₁` for `0 < a`. -/
theorem deriv_potA2Large_fst {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ potA2Large a (s₁, t₂)) t₁ =
      deriv (f1Large a) t₁ * f2Large a t₂ - deriv (f1Large a) (-t₁) * f2Large a (-t₂) := by
  have hd1 := ((contDiff_f1Large ha).differentiable (by simp) t₁).hasDerivAt
  have hd2 := (((contDiff_f1Large ha).differentiable (by simp) (-t₁)).hasDerivAt.comp t₁
    (hasDerivAt_neg t₁))
  exact ((hd1.mul_const (f2Large a t₂)).add (hd2.mul_const (f2Large a (-t₂)))).congr_deriv
    (by ring) |>.deriv

/-- First partial derivative of `potA2Large a` with respect to `t₂` for `0 < a`. -/
theorem deriv_potA2Large_snd {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₂ ↦ potA2Large a (t₁, s₂)) t₂ =
      f1Large a t₁ * deriv (f2Large a) t₂ - f1Large a (-t₁) * deriv (f2Large a) (-t₂) := by
  have hd1 := ((contDiff_f2Large ha).differentiable (by simp) t₂).hasDerivAt
  have hd2 := (((contDiff_f2Large ha).differentiable (by simp) (-t₂)).hasDerivAt.comp t₂
    (hasDerivAt_neg t₂))
  exact ((hd1.const_mul (f1Large a t₁)).add (hd2.const_mul (f1Large a (-t₁)))).congr_deriv
    (by ring) |>.deriv

/-- Mixed second partial derivative `∂₂ ∂₁ potA2Large a` for `0 < a`. -/
theorem mixed_deriv_potA2Large {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large a (s₁, s₂)) t₁) t₂ =
      deriv (f1Large a) t₁ * deriv (f2Large a) t₂ +
        deriv (f1Large a) (-t₁) * deriv (f2Large a) (-t₂) := by
  rw [funext fun s₂ ↦ deriv_potA2Large_fst ha t₁ s₂]
  have hd1 := ((contDiff_f2Large ha).differentiable (by simp) t₂).hasDerivAt
  have hd2 := (((contDiff_f2Large ha).differentiable (by simp) (-t₂)).hasDerivAt.comp t₂
    (hasDerivAt_neg t₂))
  exact ((hd1.const_mul (deriv (f1Large a) t₁)).sub
    (hd2.const_mul (deriv (f1Large a) (-t₁)))).congr_deriv (by ring) |>.deriv

/-- Third-order partial derivative `∂²_{t₂} ∂_{t₁} potA2Large a` for `0 < a`. -/
theorem iteratedDeriv_two_snd_deriv_fst_potA2Large {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    iteratedDeriv 2 (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large a (s₁, s₂)) t₁) t₂ =
      deriv (f1Large a) t₁ * iteratedDeriv 2 (f2Large a) t₂ -
        deriv (f1Large a) (-t₁) * iteratedDeriv 2 (f2Large a) (-t₂) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ (f := f2Large a), iteratedDeriv_one,
    funext (mixed_deriv_potA2Large ha t₁)]
  have hd_f2 : Differentiable ℝ (deriv (f2Large a)) :=
    (((contDiff_f2Large ha).of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv 1).differentiable
      (by simp)
  have hd1 := (hd_f2 t₂).hasDerivAt
  have hd2 := (hd_f2 (-t₂)).hasDerivAt.comp t₂ (hasDerivAt_neg t₂)
  exact ((hd1.const_mul (deriv (f1Large a) t₁)).add
    (hd2.const_mul (deriv (f1Large a) (-t₁)))).congr_deriv (by ring) |>.deriv

/-! ### 2. Numerical Helpers and Second-Derivative Estimates on `f2Large` -/

private lemma mul_lt_mul_pos {a b c d : ℝ} (hab : a < b) (hcd : c < d) (ha : 0 < a)
    (hc : 0 < c) : a * c < b * d :=
  lt_trans (mul_lt_mul_of_pos_right hab hc) (mul_lt_mul_of_pos_left hcd (lt_trans ha hab))

private lemma mul_lt_mul_le_pos {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hb : 0 ≤ b)
    (hc : 0 < c) : a * c < b * d :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

private lemma exp_neg_quarter_mul_twelfth (a : ℝ) :
    Real.exp (-a / 4) * Real.exp (-a / 12) = Real.exp (-a / 3) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_third_mul_neg_third (a : ℝ) :
    Real.exp (a / 3) * Real.exp (-a / 3) = 1 := by
  rw [← Real.exp_add, show a / 3 + -a / 3 = 0 by ring, Real.exp_zero]

private lemma exp_third_cancel_left (a c : ℝ) :
    Real.exp (a / 3) * (Real.exp (-a / 3) * c) = c := by
  rw [← mul_assoc, exp_third_mul_neg_third, one_mul]

private lemma exp_third_cancel_right (a c : ℝ) :
    Real.exp (a / 3) * (c * Real.exp (-a / 3)) = c := by
  rw [show Real.exp (a / 3) * (c * Real.exp (-a / 3)) =
    (Real.exp (a / 3) * Real.exp (-a / 3)) * c by ring, exp_third_mul_neg_third, one_mul]

private lemma sqrt_three_bounds :
    (1732 / 1000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (17321 / 10000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17321 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma exp_rat_upper_five {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 * 6 / 600 < u) :
    Real.exp x < u := by
  have hb := Real.exp_bound' hx0 hx1 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; linarith

private lemma exp_neg_four_fifths_gt : (100 / 223 : ℝ) < Real.exp (-(4 / 5)) := by
  have h : Real.exp (4 / 5) < 223 / 100 :=
    exp_rat_upper_five (by norm_num) (by norm_num) (by norm_num)
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact lt_of_lt_of_eq h (by norm_num)

private lemma exp_neg_seven_fourths_gt : (25 / 144 : ℝ) < Real.exp (-(7 / 4)) := by
  have h78 : Real.exp (7 / 8) < 12 / 5 :=
    exp_rat_upper_five (by norm_num) (by norm_num) (by norm_num)
  have hsq : Real.exp (7 / 4) < 144 / 25 := by
    rw [show (7 / 4 : ℝ) = (2 : ℕ) * (7 / 8 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_lt_of_eq (pow_lt_pow_left₀ h78 (Real.exp_pos _).le two_ne_zero) (by norm_num)
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact lt_of_lt_of_eq hsq (by norm_num)

private lemma exp_neg_eleven_twelfths_gt : (100 / 251 : ℝ) < Real.exp (-(11 / 12)) := by
  have h : Real.exp (11 / 12) < 251 / 100 :=
    exp_rat_upper_five (by norm_num) (by norm_num) (by norm_num)
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact lt_of_lt_of_eq h (by norm_num)

private lemma exp_neg_eleven_halves_gt : (1 / 251 : ℝ) < Real.exp (-(11 / 2)) := by
  have h1112 : Real.exp (11 / 12) < 251 / 100 :=
    exp_rat_upper_five (by norm_num) (by norm_num) (by norm_num)
  have h6 : Real.exp (11 / 2) < 251 := by
    rw [show (11 / 2 : ℝ) = (6 : ℕ) * (11 / 12 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ h1112 (Real.exp_pos _).le (by norm_num)) (by norm_num)
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
  exact h6

private lemma exp_neg_24_div_5_lt : Real.exp (-(24 / 5 : ℝ)) < 1 / 112 := by
  have hpos : (112 : ℝ) < Real.exp (24 / 5) := by
    rw [show (24 / 5 : ℝ) = (4 : ℕ) * (1 : ℝ) + 4 / 5 by norm_num, Real.exp_add,
      Real.exp_nat_mul]
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h1 : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have h2 : (53 / 25 : ℝ) ≤ Real.exp (4 / 5) := by
      have h := Real.sum_le_exp_of_nonneg (x := 4 / 5) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      linarith
    calc (112 : ℝ) < (27 / 10 : ℝ) ^ 4 * (53 / 25) := by norm_num
      _ ≤ (27 / 10 : ℝ) ^ 4 * Real.exp (4 / 5) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ < Real.exp 1 ^ 4 * Real.exp (4 / 5) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact hpos

private lemma sixteen_mul_tsum_exp_neg_half_le_one {a : ℝ} (ha : 96 / 10 ≤ a) :
    16 * ∑' n : ℕ, Real.exp (-a * (n + 1 : ℝ) / 2) ≤ 1 := by
  have hlt : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcongr : (fun n : ℕ ↦ Real.exp (-a * (n + 1 : ℝ) / 2)) =
      fun n : ℕ ↦ Real.exp (-(a / 2)) * Real.exp (-(a / 2)) ^ n := funext fun n ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt, ← div_eq_mul_inv]
  have hexp : Real.exp (-(a / 2)) < 1 / 112 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_24_div_5_lt
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith

private lemma arccos_half_eq' : Real.arccos (1 / 2) = Real.pi / 3 := by
  rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three],
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma arccos_neg_half_eq' : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.arccos_neg, arccos_half_eq']; ring

/-- Gaussian-sum series representation of `iteratedDeriv 2 (f2Large a) t₂` on `(-1, 1)` for
`0 < a`. -/
theorem iteratedDeriv_two_f2Large_eq_gaussian_tsum {a : ℝ} (ha : 0 < a) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    let u := Real.arccos t₂ / (2 * Real.pi)
    iteratedDeriv 2 (f2Large a) t₂ =
      (3 * a / (Real.pi ^ 2 * Real.sin (2 * Real.pi * u) ^ 2)) *
        ∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * Real.cot (2 * Real.pi * u) * ((n : ℝ) + u) +
            3 * a * ((n : ℝ) + u) ^ 2) *
          Real.exp (-3 * a * ((n : ℝ) + u) ^ 2) := by
  dsimp only
  set u : ℝ := Real.arccos t₂ / (2 * Real.pi)
  have hc : 0 < Real.pi / (3 * a) := div_pos Real.pi_pos (by positivity)
  have h2piu : 2 * Real.pi * u = Real.arccos t₂ := by
    dsimp only [u]; field_simp [Real.pi_ne_zero]
  rw [f2Large_eq_f1Large_fun, iteratedDeriv_f1Large, iteratedDeriv_two_thetaTilde_eq_gaussian_sum
    hc ht₂, h2piu]
  have htsum :
      (∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * Real.cot (Real.arccos t₂) * ((n : ℝ) + u) +
            Real.pi * ((n : ℝ) + u) ^ 2 / (Real.pi / (3 * a))) *
          Real.exp (-Real.pi * ((n : ℝ) + u) ^ 2 / (Real.pi / (3 * a)))) =
        ∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * Real.cot (Real.arccos t₂) * ((n : ℝ) + u) +
            3 * a * ((n : ℝ) + u) ^ 2) *
          Real.exp (-3 * a * ((n : ℝ) + u) ^ 2) :=
    tsum_congr fun n ↦ by congr 1 <;> [congr 1; congr 1] <;> field_simp [Real.pi_ne_zero, ha.ne']
  rw [htsum]
  have hsqrt_ne : Real.sqrt (Real.pi / (3 * a)) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsin_ne : Real.sin (Real.arccos t₂) ≠ 0 := by
    rw [Real.sin_arccos]; exact (Real.sqrt_pos.mpr (by nlinarith [ht₂.1, ht₂.2])).ne'
  field_simp [Real.pi_ne_zero, ha.ne', hsqrt_ne, hsin_ne]

private lemma summable_second_deriv_gauss {b : ℝ} (hb : 0 < b) (u c₁ : ℝ) :
    Summable fun n : ℤ ↦
      (-(1 / 2 : ℝ) + c₁ * ((n : ℝ) + u) + b * ((n : ℝ) + u) ^ 2) *
        Real.exp (-b * ((n : ℝ) + u) ^ 2) := by
  have hs : Real.sqrt (1 / (2 * b)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hm : ∀ k : ℕ, Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
    fun k ↦ (Real.summable_pow_mul_exp_neg_sub_sq k (-u) hs).congr fun n ↦ by
      rw [sub_neg_eq_add, Real.sq_sqrt (by positivity)]; congr 2; field_simp [hb.ne']
  have hs0 : Summable fun n : ℤ ↦ Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
    (hm 0).congr fun n ↦ by rw [pow_zero, one_mul]
  have hs1 : Summable fun n : ℤ ↦ ((n : ℝ) + u) * Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
    ((hm 1).add (hs0.mul_left u)).congr fun n ↦ by rw [pow_one]; ring
  have hs2 : Summable fun n : ℤ ↦ ((n : ℝ) + u) ^ 2 * Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
    (((hm 2).add ((hm 1).mul_left (2 * u))).add (hs0.mul_left (u ^ 2))).congr fun n ↦ by
      rw [pow_one]; ring
  exact (((hs0.mul_left (-(1 / 2 : ℝ))).add (hs1.mul_left c₁)).add (hs2.mul_left b)).congr
    fun n ↦ by ring

private lemma iteratedDeriv_two_f2Large_half_ge {a : ℝ} (ha : 96 / 10 ≤ a) :
    (4 * a / Real.pi ^ 2) * Real.exp (-a / 12) *
        (-(1 / 2 : ℝ) + Real.pi / (6 * Real.sqrt 3) + a / 12) ≤
      iteratedDeriv 2 (f2Large a) (1 / 2) := by
  have ha0 : 0 < a := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_div_sqrt3_lt : Real.pi / Real.sqrt 3 < 2 := by
    rw [div_lt_iff₀ hsqrt3_pos]; linarith [Real.pi_lt_d2, sqrt_three_bounds.1]
  rw [iteratedDeriv_two_f2Large_eq_gaussian_tsum ha0 (t₂ := 1 / 2) ⟨by norm_num, by norm_num⟩]
  have hu : Real.arccos (1 / 2) / (2 * Real.pi) = 1 / 6 := by
    rw [arccos_half_eq']; field_simp [Real.pi_ne_zero]; ring
  have h2piu : 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 := by ring
  have hsin_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, hsq3]; norm_num
  have hcot : Real.cot (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp [hsqrt3_pos.ne']
  rw [hu, h2piu, hsin_sq, hcot,
    show 3 * a / (Real.pi ^ 2 * (3 / 4 : ℝ)) = 4 * a / Real.pi ^ 2 by
      field_simp [Real.pi_ne_zero]]
  let w : ℤ → ℝ := fun n ↦
    (-(1 / 2 : ℝ) + Real.pi * (1 / Real.sqrt 3) * ((n : ℝ) + 1 / 6) +
        3 * a * ((n : ℝ) + 1 / 6) ^ 2) *
      Real.exp (-3 * a * ((n : ℝ) + 1 / 6) ^ 2)
  have hw_sum : Summable w := (summable_second_deriv_gauss (by positivity : 0 < 3 * a) (1 / 6)
    (Real.pi * (1 / Real.sqrt 3))).congr fun n ↦ by dsimp only [w]; congr 1; congr 1; ring
  have hw_nn : ∀ n : ℤ, 0 ≤ w n := fun n ↦ by
    dsimp only [w]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    rw [show Real.pi * (1 / Real.sqrt 3) = Real.pi / Real.sqrt 3 by ring]
    rcases le_or_gt 0 n with hn | hn
    · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 0 ≤ (Real.pi / Real.sqrt 3) * ((n : ℝ) + 1 / 6) := by positivity
      have hsq : (1 / 36 : ℝ) ≤ ((n : ℝ) + 1 / 6) ^ 2 := by nlinarith
      nlinarith
    · have hn1 : n ≤ -1 := by omega
      set y : ℝ := -((n : ℝ) + 1 / 6)
      have hy : 5 / 6 ≤ y := by
        dsimp only [y]
        have hcast : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
        linarith
      rw [show (n : ℝ) + 1 / 6 = -y by dsimp only [y]; ring, neg_sq]
      have hpy : (Real.pi / Real.sqrt 3) * y ≤ 2 * y :=
        mul_le_mul_of_nonneg_right hpi_div_sqrt3_lt.le (by linarith)
      have hquad : 2 * y + 1 / 2 ≤ (144 / 5 : ℝ) * y ^ 2 := by nlinarith
      have hay : (144 / 5 : ℝ) * y ^ 2 ≤ 3 * a * y ^ 2 := by
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
        nlinarith
      linarith
  have h0_le : w 0 ≤ ∑' n : ℤ, w n := hw_sum.le_tsum 0 fun n _ ↦ hw_nn n
  have hw0 : w 0 = Real.exp (-a / 12) *
      (-(1 / 2 : ℝ) + Real.pi / (6 * Real.sqrt 3) + a / 12) := by
    dsimp only [w]; push_cast
    rw [show -3 * a * ((0 : ℝ) + 1 / 6) ^ 2 = -a / 12 by ring]; ring
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← hw0]; exact h0_le) (by positivity)

private lemma second_deriv_neg_half_pair_real {a m : ℝ} (ha : 96 / 10 ≤ a) (hm : 1 ≤ m)
    (hpi_lt : Real.pi / Real.sqrt 3 < 2) :
    (-(1 / 2 : ℝ) + Real.pi * -(1 / Real.sqrt 3) * (m + 1 / 3) + 3 * a * (m + 1 / 3) ^ 2) *
        Real.exp (-3 * a * (m + 1 / 3) ^ 2) +
      (-(1 / 2 : ℝ) + Real.pi * -(1 / Real.sqrt 3) * (-m + 1 / 3) + 3 * a * (-m + 1 / 3) ^ 2) *
        Real.exp (-3 * a * (-m + 1 / 3) ^ 2) ≤
      Real.exp (-a / 3) * (16 * Real.exp (-a * m / 2)) := by
  have ha0 : 0 < a := by linarith
  have hm_sq : m ≤ m ^ 2 := by nlinarith
  have hpos_term :
      (-(1 / 2 : ℝ) + Real.pi * -(1 / Real.sqrt 3) * (m + 1 / 3) + 3 * a * (m + 1 / 3) ^ 2) *
        Real.exp (-3 * a * (m + 1 / 3) ^ 2) ≤
      6 * Real.exp (-a / 3) * ((a * m ^ 2) * Real.exp (-(a * m ^ 2))) := by
    have hcoef : -(1 / 2 : ℝ) + Real.pi * -(1 / Real.sqrt 3) * (m + 1 / 3) +
        3 * a * (m + 1 / 3) ^ 2 ≤ 6 * a * m ^ 2 := by
      have hneg : Real.pi * -(1 / Real.sqrt 3) * (m + 1 / 3) ≤ 0 := by
        rw [show Real.pi * -(1 / Real.sqrt 3) * (m + 1 / 3) =
          -((Real.pi / Real.sqrt 3) * (m + 1 / 3)) by ring]
        exact neg_nonpos.mpr (by positivity)
      have hq : 3 * (m + 1 / 3) ^ 2 ≤ 6 * m ^ 2 := by nlinarith
      nlinarith
    have hexp_le : Real.exp (-3 * a * (m + 1 / 3) ^ 2) ≤
        Real.exp (-a / 3) * Real.exp (-(a * m ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hq : m ^ 2 + 1 / 3 ≤ 3 * (m + 1 / 3) ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ (6 * a * m ^ 2) * Real.exp (-3 * a * (m + 1 / 3) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ ≤ (6 * a * m ^ 2) * (Real.exp (-a / 3) * Real.exp (-(a * m ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = _ := by ring
  have hneg_term :
      (-(1 / 2 : ℝ) + Real.pi * -(1 / Real.sqrt 3) * (-m + 1 / 3) + 3 * a * (-m + 1 / 3) ^ 2) *
        Real.exp (-3 * a * (-m + 1 / 3) ^ 2) ≤
      4 * Real.exp (-a / 3) * ((a * m ^ 2) * Real.exp (-(a * m ^ 2))) := by
    have hcoef : -(1 / 2 : ℝ) + Real.pi * -(1 / Real.sqrt 3) * (-m + 1 / 3) +
        3 * a * (-m + 1 / 3) ^ 2 ≤ 4 * a * m ^ 2 := by
      rw [show Real.pi * -(1 / Real.sqrt 3) * (-m + 1 / 3) =
        (Real.pi / Real.sqrt 3) * (m - 1 / 3) by ring]
      have h2 : (Real.pi / Real.sqrt 3) * (m - 1 / 3) ≤ 2 * m :=
        le_trans (mul_le_mul_of_nonneg_right hpi_lt.le (by linarith)) (by linarith)
      have h3 : 3 * (-m + 1 / 3) ^ 2 ≤ 3 * m ^ 2 := by nlinarith
      have h4 : 2 * m ≤ a * m ^ 2 := by nlinarith
      nlinarith
    have hexp_le : Real.exp (-3 * a * (-m + 1 / 3) ^ 2) ≤
        Real.exp (-a / 3) * Real.exp (-(a * m ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hq : m ^ 2 + 1 / 3 ≤ 3 * (-m + 1 / 3) ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ (4 * a * m ^ 2) * Real.exp (-3 * a * (-m + 1 / 3) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ ≤ (4 * a * m ^ 2) * (Real.exp (-a / 3) * Real.exp (-(a * m ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = _ := by ring
  have hb : (a * m ^ 2) * Real.exp (-(a * m ^ 2)) ≤ Real.exp (-a * m / 2) :=
    le_trans (mul_exp_neg_le_exp_neg_half (by nlinarith))
      (Real.exp_le_exp.mpr (by nlinarith))
  calc _ ≤ 16 * Real.exp (-a / 3) * ((a * m ^ 2) * Real.exp (-(a * m ^ 2))) := by
        have hnn : 0 ≤ Real.exp (-a / 3) * (a * m ^ 2 * Real.exp (-(a * m ^ 2))) := by positivity
        linarith
    _ ≤ 16 * Real.exp (-a / 3) * Real.exp (-a * m / 2) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Real.exp (-a / 3) * (16 * Real.exp (-a * m / 2)) := by ring

private lemma iteratedDeriv_two_f2Large_neg_half_le {a : ℝ} (ha : 96 / 10 ≤ a) :
    iteratedDeriv 2 (f2Large a) (-1 / 2) ≤
      (4 * a / Real.pi ^ 2) * Real.exp (-a / 3) *
        (1 / 2 - Real.pi / (3 * Real.sqrt 3) + a / 3) := by
  have ha0 : 0 < a := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_div_sqrt3_lt : Real.pi / Real.sqrt 3 < 2 := by
    rw [div_lt_iff₀ hsqrt3_pos]; linarith [Real.pi_lt_d2, sqrt_three_bounds.1]
  rw [iteratedDeriv_two_f2Large_eq_gaussian_tsum ha0 (t₂ := -1 / 2) ⟨by norm_num, by norm_num⟩]
  have hu : Real.arccos (-1 / 2) / (2 * Real.pi) = 1 / 3 := by
    rw [arccos_neg_half_eq']; field_simp [Real.pi_ne_zero]
  have h2piu : 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  have hsin_sq : Real.sin (Real.pi - Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_sub, Real.sin_pi_div_three, div_pow, hsq3]; norm_num
  have hcot : Real.cot (Real.pi - Real.pi / 3) = -(1 / Real.sqrt 3) := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    field_simp [hsqrt3_pos.ne']
  rw [hu, h2piu, hsin_sq, hcot,
    show 3 * a / (Real.pi ^ 2 * (3 / 4 : ℝ)) = 4 * a / Real.pi ^ 2 by
      field_simp [Real.pi_ne_zero]]
  let z : ℤ → ℝ := fun n ↦
    (-(1 / 2 : ℝ) + Real.pi * -(1 / Real.sqrt 3) * ((n : ℝ) + 1 / 3) +
        3 * a * ((n : ℝ) + 1 / 3) ^ 2) *
      Real.exp (-3 * a * ((n : ℝ) + 1 / 3) ^ 2)
  have hz_sum : Summable z := (summable_second_deriv_gauss (by positivity : 0 < 3 * a) (1 / 3)
    (Real.pi * -(1 / Real.sqrt 3))).congr fun n ↦ by dsimp only [z]; congr 1; congr 1; ring
  have hpair := hz_sum.nat_add_neg
  have hsplit : (∑' n : ℤ, z n) =
      z 0 + ∑' k : ℕ, (z ((k + 1 : ℕ) : ℤ) + z (-((k + 1 : ℕ) : ℤ))) := by
    have heq := tsum_nat_add_neg hz_sum
    rw [hpair.tsum_eq_zero_add] at heq
    simp only [Nat.cast_zero, neg_zero] at heq
    linarith
  have hpair_le : ∀ k : ℕ,
      z ((k + 1 : ℕ) : ℤ) + z (-((k + 1 : ℕ) : ℤ)) ≤
        Real.exp (-a / 3) * (16 * Real.exp (-a * (k + 1 : ℝ) / 2)) := fun k ↦ by
    dsimp only [z]; push_cast
    simpa only [neg_add_rev, add_comm (-1 : ℝ) (-(k : ℝ)), ← sub_eq_add_neg] using
      second_deriv_neg_half_pair_real ha (m := (k : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) hpi_div_sqrt3_lt
  have hlt_exp : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs_geom : Summable fun k : ℕ ↦ Real.exp (-a * (k + 1 : ℝ) / 2) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt_exp).mul_left
      (Real.exp (-(a / 2)))).congr fun k ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have htail_le := ((summable_nat_add_iff 1).mpr hpair).tsum_le_tsum hpair_le
    ((hs_geom.mul_left 16).mul_left (Real.exp (-a / 3)))
  rw [tsum_mul_left, tsum_mul_left] at htail_le
  have htail_exp : (∑' k : ℕ, (z ((k + 1 : ℕ) : ℤ) + z (-((k + 1 : ℕ) : ℤ)))) ≤
      Real.exp (-a / 3) :=
    le_trans htail_le (mul_le_of_le_one_right (Real.exp_pos _).le
      (sixteen_mul_tsum_exp_neg_half_le_one ha))
  have hz0 : z 0 = Real.exp (-a / 3) *
      (-(1 / 2 : ℝ) - Real.pi / (3 * Real.sqrt 3) + a / 3) := by
    dsimp only [z]; push_cast
    rw [show -3 * a * ((0 : ℝ) + 1 / 3) ^ 2 = -a / 3 by ring]; ring
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (∑' n : ℤ, z n) ≤ _
  rw [hsplit, hz0]; linarith

/-- **Second-derivative bounds on `f2Large`** at `t₂ = ±1 / 2` for `a ≥ 9.6`:
`(4a / π²) e^{-a/12} (-1/2 + π/(6√3) + a/12) ≤ f̃₂''(1/2)` and
`f̃₂''(-1/2) ≤ (4a / π²) e^{-a/3} (1/2 - π/(3√3) + a/3)`. -/
theorem iteratedDeriv_two_f2Large_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    (4 * a / Real.pi ^ 2) * Real.exp (-a / 12) *
        (-(1 / 2 : ℝ) + Real.pi / (6 * Real.sqrt 3) + a / 12) ≤
      iteratedDeriv 2 (f2Large a) (1 / 2) ∧
    iteratedDeriv 2 (f2Large a) (-1 / 2) ≤
      (4 * a / Real.pi ^ 2) * Real.exp (-a / 3) *
        (1 / 2 - Real.pi / (3 * Real.sqrt 3) + a / 3) :=
  ⟨iteratedDeriv_two_f2Large_half_ge ha, iteratedDeriv_two_f2Large_neg_half_le ha⟩

/-! ### 3. Four-Point Large/Intermediate-`a` Estimates and Errata Counterexample -/

/-- **Strict positivity of the third-order partial derivative factor** at `(-1, 1/2)` for
`a ≥ 9.6`: `0 < f̃₁'(-1) f̃₂''(1/2) - f̃₁'(1) f̃₂''(-1/2)`. -/
theorem third_order_partial_large_a {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < deriv (f1Large a) (-1) * iteratedDeriv 2 (f2Large a) (1 / 2) -
      deriv (f1Large a) 1 * iteratedDeriv 2 (f2Large a) (-1 / 2) := by
  have ha0 : 0 < a := by linarith
  have hd_neg1 := (deriv_f1Large_neg_one_bounds ha).1
  have hd_one := (deriv_f1Large_one_bounds ha).2
  have hd2 := iteratedDeriv_two_f2Large_bounds ha
  have h1_pos : 0 < a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _)
  have hpi_s3_pos : 0 < Real.pi / (6 * Real.sqrt 3) := by positivity
  have h2_pos : 0 < (4 * a / Real.pi ^ 2) * Real.exp (-a / 12) *
      (-(1 / 2 : ℝ) + Real.pi / (6 * Real.sqrt 3) + a / 12) :=
    mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (by linarith)
  have hprod1 := mul_lt_mul_le_pos hd_neg1 hd2.1 (lt_trans h1_pos hd_neg1).le h2_pos
  have hprod2 := mul_lt_mul_le_pos hd_one hd2.2 (by positivity)
    (iteratedDeriv_f1Large_pos (by positivity) 2 ⟨by norm_num, by norm_num⟩)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1r : (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 3 := by field_simp [hsqrt3_ne]; rw [hsq3]
  have hident :
      (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) *
        ((4 * a / Real.pi ^ 2) * Real.exp (-a / 12) *
          (-(1 / 2 : ℝ) + Real.pi / (6 * Real.sqrt 3) + a / 12)) -
      (a / (2 * Real.pi ^ 2)) *
        ((4 * a / Real.pi ^ 2) * Real.exp (-a / 3) *
          (1 / 2 - Real.pi / (3 * Real.sqrt 3) + a / 3)) =
      (a ^ 2 * Real.exp (-a / 3) / (18 * Real.pi ^ 4)) *
        (18 + 3 * a ^ 2 + 2 * a * (-18 + Real.sqrt 3 * Real.pi)) := by
    rw [show (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) *
          ((4 * a / Real.pi ^ 2) * Real.exp (-a / 12) *
            (-(1 / 2 : ℝ) + Real.pi / (6 * Real.sqrt 3) + a / 12)) =
        (a / (2 * Real.pi ^ 2) * (a - 2)) * (4 * a / Real.pi ^ 2) *
          (Real.exp (-a / 4) * Real.exp (-a / 12)) *
          (-(1 / 2 : ℝ) + Real.pi / (6 * Real.sqrt 3) + a / 12) by ring,
      exp_neg_quarter_mul_twelfth,
      show Real.pi / (6 * Real.sqrt 3) = Real.pi * ((1 : ℝ) / Real.sqrt 3) / 6 by ring,
      show Real.pi / (3 * Real.sqrt 3) = Real.pi * ((1 : ℝ) / Real.sqrt 3) / 3 by ring, h1r]
    field_simp [Real.pi_ne_zero]; ring
  have hsp : (544 / 100 : ℝ) < Real.sqrt 3 * Real.pi := by
    nlinarith [sqrt_three_bounds.1, Real.pi_gt_d4]
  have hrhs_pos : 0 < (a ^ 2 * Real.exp (-a / 3) / (18 * Real.pi ^ 4)) *
      (18 + 3 * a ^ 2 + 2 * a * (-18 + Real.sqrt 3 * Real.pi)) :=
    mul_pos (by positivity) (by nlinarith)
  linarith

/-- Formulation of `third_order_partial_large_a` directly on `potA2Large a` at `(-1, 1/2)`. -/
theorem third_order_partial_potA2Large {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < iteratedDeriv 2 (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large a (s₁, s₂)) (-1)) (1 / 2) := by
  rw [iteratedDeriv_two_snd_deriv_fst_potA2Large (by linarith) (-1) (1 / 2), neg_neg,
    show -(1 / 2 : ℝ) = -1 / 2 by ring]
  exact third_order_partial_large_a ha

private lemma hasDerivAt_exp_neg_div_twelve (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 12)) (Real.exp (-x / 12) * (-1 / 12)) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / 12) (-1 / 12) x := by
    simpa using ((hasDerivAt_id x).neg).div_const (12 : ℝ)
  exact (Real.hasDerivAt_exp (-x / 12)).comp x hlin

private lemma mono_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {l x r : ℝ} (hlx : l ≤ x) (hxr : x ≤ r) (hnn : ∀ y ∈ Set.Icc l r, 0 ≤ f' y) :
    f l ≤ f x := by
  rcases eq_or_lt_of_le hlx with rfl | hlt
  · exact le_rfl
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun y _ ↦ (hf y).continuousAt.continuousWithinAt) (fun y _ ↦ hf y)
  have hc_nn : 0 ≤ f' c := hnn c ⟨hc.1.le, le_trans hc.2.le hxr⟩
  rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hc_nn; linarith

private lemma min_le_of_hasDerivAt2_nonpos {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    {l x r : ℝ} (hlx : l ≤ x) (hxr : x ≤ r) (hnp : ∀ y ∈ Set.Icc l r, f'' y ≤ 0) :
    min (f l) (f r) ≤ f x := by
  rcases eq_or_lt_of_le hlx with rfl | hlt1
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hxr with rfl | hlt2
  · exact min_le_right _ _
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hlt1
    (fun y _ ↦ (hf y).continuousAt.continuousWithinAt) (fun y _ ↦ hf y)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hlt2
    (fun y _ ↦ (hf y).continuousAt.continuousWithinAt) (fun y _ ↦ hf y)
  have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  obtain ⟨c₃, hc₃, hs₃⟩ := exists_hasDerivAt_eq_slope f' f'' hc12
    (fun y _ ↦ (hf' y).continuousAt.continuousWithinAt) (fun y _ ↦ hf' y)
  have hc₃_np : f'' c₃ ≤ 0 :=
    hnp c₃ ⟨le_trans hc₁.1.le hc₃.1.le, le_trans hc₃.2.le hc₂.2.le⟩
  have hsub_np : f' c₂ - f' c₁ ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg hc₃_np (sub_pos.mpr hc12).le
    rwa [hs₃, div_mul_cancel₀ _ (sub_pos.mpr hc12).ne'] at hmul
  have hslope_le : (f r - f x) * (x - l) ≤ (f x - f l) * (r - x) := by
    rw [← div_le_div_iff₀ (sub_pos.mpr hlt2) (sub_pos.mpr hlt1), ← hs₂, ← hs₁]; linarith
  nlinarith [min_le_left (f l) (f r), min_le_right (f l) (f r)]

private lemma f1Large_f2Large_prod_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    (2 * Real.exp (-a / 3) < f1Large a (-1) * f2Large a (1 / 2) ∧
      f1Large a (-1) * f2Large a (1 / 2) < 2 * (1 + epsLarge) ^ 2 * Real.exp (-a / 3)) ∧
    (Real.exp (-a / 3) < f1Large a 1 * f2Large a (-1 / 2) ∧
      f1Large a 1 * f2Large a (-1 / 2) < (1 + epsLarge) ^ 2 * Real.exp (-a / 3)) := by
  have ha0 : 0 < a := by linarith
  have hf1_neg1 := f1Large_neg_one_bounds ha
  have hf1_1 := f1Large_one_bounds ha
  have hf2_half := f2Large_half_bounds ha
  have hf2_nhalf := f2Large_neg_half_bounds ha
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc 2 * Real.exp (-a / 3) = (2 * Real.exp (-a / 4)) * Real.exp (-a / 12) := by
          rw [mul_assoc, exp_neg_quarter_mul_twelfth]
      _ < _ := mul_lt_mul_pos hf1_neg1.1 hf2_half.1 (by positivity) (Real.exp_pos _)
  · calc f1Large a (-1) * f2Large a (1 / 2)
        < (2 * (1 + epsLarge) * Real.exp (-a / 4)) * ((1 + epsLarge) * Real.exp (-a / 12)) :=
          mul_lt_mul_pos hf1_neg1.2 hf2_half.2 (f1Large_pos ha0 le_rfl)
            (f2Large_pos ha0 (by norm_num))
      _ = 2 * (1 + epsLarge) ^ 2 * (Real.exp (-a / 4) * Real.exp (-a / 12)) := by ring
      _ = _ := by rw [exp_neg_quarter_mul_twelfth]
  · calc Real.exp (-a / 3) = 1 * Real.exp (-a / 3) := (one_mul _).symm
      _ < _ := mul_lt_mul_pos hf1_1.1 hf2_nhalf.1 zero_lt_one (Real.exp_pos _)
  · calc f1Large a 1 * f2Large a (-1 / 2)
        < (1 + epsLarge) * ((1 + epsLarge) * Real.exp (-a / 3)) :=
          mul_lt_mul_pos hf1_1.2 hf2_nhalf.2 (f1Large_pos ha0 (by norm_num))
            (f2Large_pos ha0 (by norm_num))
      _ = _ := by ring

private lemma two_mul_deriv_potA2Large_fst_lower {a : ℝ} (ha : 96 / 10 ≤ a) :
    (a * Real.exp (-a / 3) / Real.pi ^ 2) * (a - 3 - epsLarge) <
      2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) := by
  have ha0 : 0 < a := by linarith
  rw [deriv_potA2Large_fst ha0 (-1) (1 / 2), neg_neg]
  have h1 := mul_lt_mul_pos (deriv_f1Large_neg_one_bounds ha).1 (f2Large_half_bounds ha).1
    (mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _)) (Real.exp_pos _)
  have h2 := mul_lt_mul_pos (deriv_f1Large_one_bounds ha).2 (f2Large_neg_half_bounds ha).2
    (deriv_f1Large_pos ha0 ⟨by norm_num, le_rfl⟩) (f2Large_pos ha0 (by norm_num))
  have hident :
      2 * ((a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) * Real.exp (-a / 12) -
        (a / (2 * Real.pi ^ 2)) * ((1 + epsLarge) * Real.exp (-a / 3))) =
      (a * Real.exp (-a / 3) / Real.pi ^ 2) * (a - 3 - epsLarge) := by
    rw [show (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) * Real.exp (-a / 12) =
      (a / (2 * Real.pi ^ 2) * (a - 2)) * (Real.exp (-a / 4) * Real.exp (-a / 12)) by ring,
      exp_neg_quarter_mul_twelfth]
    field_simp [Real.pi_ne_zero]; ring
  linarith

private lemma inequality_string_part1 {a : ℝ} (ha_lo : 96 / 10 ≤ a) (ha_hi : a ≤ 21) :
    deriv (fun s₂ ↦ potA2Large a (-1, s₂)) 1 <
      2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) := by
  have ha0 : 0 < a := by linarith
  have hlow_2d1 := two_mul_deriv_potA2Large_fst_lower ha_lo
  rw [deriv_potA2Large_snd ha0 (-1) 1, neg_neg]
  have h3a : 96 / 10 ≤ 3 * a := by linarith
  have hdf2_1 : deriv (f2Large a) 1 < 3 * a / (2 * Real.pi ^ 2) := by
    rw [f2Large_eq_f1Large_fun]; exact (deriv_f1Large_one_bounds h3a).2
  have hdf2_neg1 : 3 * a / (2 * Real.pi ^ 2) * (3 * a - 2) * Real.exp (-3 * a / 4) <
      deriv (f2Large a) (-1) := by
    rw [f2Large_eq_f1Large_fun, show -3 * a / 4 = -(3 * a) / 4 by ring]
    exact (deriv_f1Large_neg_one_bounds h3a).1
  have hprod1 := mul_lt_mul_pos (f1Large_neg_one_bounds ha_lo).2 hdf2_1
    (f1Large_pos ha0 le_rfl) (deriv_f1Large_pos (by positivity) ⟨by norm_num, le_rfl⟩)
  have hprod2 := mul_lt_mul_pos (f1Large_one_bounds ha_lo).1 hdf2_neg1 zero_lt_one
    (mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _))
  have hpsi_deriv : ∀ c : ℝ,
      (∀ x, HasDerivAt (fun s ↦ 2 * (s - 3 - epsLarge) * Real.exp (-s / 12) +
          3 * (3 * s - 2) * c)
        (Real.exp (-x / 12) * (2 - (x - 3 - epsLarge) / 6) + 9 * c) x) ∧
      ∀ x, HasDerivAt (fun s ↦ Real.exp (-s / 12) * (2 - (s - 3 - epsLarge) / 6) + 9 * c)
        (Real.exp (-x / 12) * ((x - 27 - epsLarge) / 72)) x := fun c ↦ by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have hp : HasDerivAt (fun s ↦ 2 * (s - 3 - epsLarge)) 2 x :=
        (((hasDerivAt_id x).sub_const 3).sub_const epsLarge).const_mul 2
          |>.congr_deriv (by ring)
      have hlin : HasDerivAt (fun s ↦ 3 * (3 * s - 2) * c) (9 * c) x :=
        ((((hasDerivAt_id x).const_mul 3).sub_const 2).const_mul 3).mul_const c
          |>.congr_deriv (by ring)
      exact ((hp.mul (hasDerivAt_exp_neg_div_twelve x)).add hlin).congr_deriv (by ring)
    · have hp : HasDerivAt (fun s ↦ 2 - (s - 3 - epsLarge) / 6) (-1 / 6) x :=
        (hasDerivAt_const x (2 : ℝ)).sub
          ((((hasDerivAt_id x).sub_const 3).sub_const epsLarge).div_const 6)
          |>.congr_deriv (by ring)
      exact (((hasDerivAt_exp_neg_div_twelve x).mul hp).add
        (hasDerivAt_const x (9 * c))).congr_deriv (by ring)
  have hv11_base : 3 * (2 + 2 * epsLarge) < 2 * (11 - 3 - epsLarge) * Real.exp (-11 / 12) := by
    rw [show (-11 / 12 : ℝ) = -(11 / 12 : ℝ) by norm_num, epsLarge_def]
    linarith [exp_neg_eleven_twelfths_gt]
  have hcore : 3 * (2 + 2 * epsLarge) <
      2 * (a - 3 - epsLarge) * Real.exp (-a / 12) + 3 * (3 * a - 2) * Real.exp (-a / 2) := by
    rcases le_total a 11 with ha11 | ha11
    · have hexp_a2 : (1 / 251 : ℝ) < Real.exp (-a / 2) :=
        lt_of_lt_of_le exp_neg_eleven_halves_gt (Real.exp_le_exp.mpr (by linarith))
      have hconc := min_le_of_hasDerivAt2_nonpos (hpsi_deriv (1 / 251)).1
        (hpsi_deriv (1 / 251)).2 ha_lo ha11 fun y hy ↦
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by rw [epsLarge_def]; linarith [hy.2])
      have hv_lo : 3 * (2 + 2 * epsLarge) <
          2 * (96 / 10 - 3 - epsLarge) * Real.exp (-(96 / 10) / 12) +
            3 * (3 * (96 / 10) - 2) * (1 / 251 : ℝ) := by
        rw [show -(96 / 10 : ℝ) / 12 = -(4 / 5 : ℝ) by norm_num, epsLarge_def]
        linarith [exp_neg_four_fifths_gt]
      have hmin_gt := lt_of_lt_of_le (lt_min hv_lo (by linarith [hv11_base])) hconc
      have h3a2 : 0 < 3 * (3 * a - 2) := by linarith
      nlinarith
    · have hconc := min_le_of_hasDerivAt2_nonpos (hpsi_deriv 0).1 (hpsi_deriv 0).2 ha11 ha_hi
        fun y hy ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by rw [epsLarge_def]; linarith [hy.2])
      have hv_hi : 3 * (2 + 2 * epsLarge) <
          2 * (21 - 3 - epsLarge) * Real.exp (-21 / 12) + 3 * (3 * 21 - 2) * (0 : ℝ) := by
        rw [show (-21 / 12 : ℝ) = -(7 / 4 : ℝ) by norm_num, epsLarge_def]
        linarith [exp_neg_seven_fourths_gt]
      have hmin_gt := lt_of_lt_of_le (lt_min (by linarith [hv11_base]) hv_hi) hconc
      have hpos_term : 0 < 3 * (3 * a - 2) * Real.exp (-a / 2) :=
        mul_pos (by linarith) (Real.exp_pos _)
      linarith
  have hexp34 : Real.exp (-a / 4) * Real.exp (-a / 2) = Real.exp (-3 * a / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul_core := mul_lt_mul_of_pos_left hcore
    (show 0 < a * Real.exp (-a / 4) / (2 * Real.pi ^ 2) by positivity)
  have hlhs_eq : (a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)) * (3 * (2 + 2 * epsLarge)) =
      (2 * (1 + epsLarge) * Real.exp (-a / 4)) * (3 * a / (2 * Real.pi ^ 2)) := by
    field_simp [Real.pi_ne_zero]
  have hrhs_eq : (a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)) *
      (2 * (a - 3 - epsLarge) * Real.exp (-a / 12) + 3 * (3 * a - 2) * Real.exp (-a / 2)) =
      (a * Real.exp (-a / 3) / Real.pi ^ 2) * (a - 3 - epsLarge) +
        3 * a / (2 * Real.pi ^ 2) * (3 * a - 2) * Real.exp (-3 * a / 4) := by
    rw [mul_add, ← exp_neg_quarter_mul_twelfth, ← hexp34]; field_simp [Real.pi_ne_zero]
  linarith

private lemma inequality_string_part2 {a : ℝ} (ha_lo : 96 / 10 ≤ a) (ha_hi : a ≤ 21) :
    4 * (potA2Large a (-1, 1) - potA2Large a (-1, 1 / 2)) <
      2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) := by
  have ha0 : 0 < a := by linarith
  have hlow_2d1 := two_mul_deriv_potA2Large_fst_lower ha_lo
  have hprods := f1Large_f2Large_prod_bounds ha_lo
  have hpot_1 : potA2Large a (-1, 1) <
      2 * (1 + epsLarge) ^ 2 * (1 + Real.exp (-a / 2)) * Real.exp (-a / 4) := by
    rw [potA2Large]; dsimp only; rw [neg_neg]
    have hp1 := mul_lt_mul_pos (f1Large_neg_one_bounds ha_lo).2 (f2Large_one_bounds ha_lo).2
      (f1Large_pos ha0 le_rfl) (f2Large_pos ha0 (by norm_num))
    have hp2 := mul_lt_mul_pos (f1Large_one_bounds ha_lo).2 (f2Large_neg_one_bounds ha_lo).2
      (f1Large_pos ha0 (by norm_num)) (f2Large_pos ha0 le_rfl)
    rw [show Real.exp (-3 * a / 4) = Real.exp (-a / 2) * Real.exp (-a / 4) by
      rw [← Real.exp_add]; congr 1; ring] at hp2
    linarith
  have hpot_half : 3 * Real.exp (-a / 3) < potA2Large a (-1, 1 / 2) := by
    rw [potA2Large]; dsimp only; rw [neg_neg]; linarith [hprods.1.1, hprods.2.1]
  have hexp_a2_lt : Real.exp (-a / 2) < 1 / 112 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_24_div_5_lt
  have hpi_sq_lt : Real.pi ^ 2 < 987 / 100 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  let P : ℝ → ℝ := fun s ↦ 12 + s * (s - 3 - epsLarge) / (987 / 100)
  let P' : ℝ → ℝ := fun s ↦ (2 * s - 3 - epsLarge) / (987 / 100)
  let phi : ℝ → ℝ := fun s ↦ Real.exp (-s / 12) * P s
  let phi' : ℝ → ℝ := fun s ↦ Real.exp (-s / 12) * (P' s - P s / 12)
  let phi'' : ℝ → ℝ := fun s ↦
    Real.exp (-s / 12) * (2 / (987 / 100) - P' s / 6 + P s / 144)
  have hP_deriv : ∀ x, HasDerivAt P (P' x) x := fun x ↦ by
    dsimp only [P, P']
    have hq := (hasDerivAt_id x).mul (((hasDerivAt_id x).sub_const 3).sub_const epsLarge)
    exact ((hasDerivAt_const x (12 : ℝ)).add (hq.div_const (987 / 100))).congr_deriv
      (by dsimp only [id]; ring)
  have hphi1 : ∀ x, HasDerivAt phi (phi' x) x := fun x ↦
    ((hasDerivAt_exp_neg_div_twelve x).mul (hP_deriv x)).congr_deriv (by dsimp only [phi']; ring)
  have hphi2 : ∀ x, HasDerivAt phi' (phi'' x) x := fun x ↦ by
    have hP' : HasDerivAt P' (2 / (987 / 100)) x := by
      dsimp only [P']
      exact (((((hasDerivAt_id x).const_mul 2).sub_const 3).sub_const epsLarge).div_const
        (987 / 100)).congr_deriv (by ring)
    exact ((hasDerivAt_exp_neg_div_twelve x).mul
      (hP'.sub ((hP_deriv x).div_const 12))).congr_deriv
      (by dsimp only [phi'', P, P', Pi.sub_apply]; ring)
  have hphi96 : 8 * (1 + epsLarge) ^ 2 * (1 + 1 / 112 : ℝ) < phi (96 / 10) := by
    dsimp only [phi, P]
    rw [show -(96 / 10 : ℝ) / 12 = -(4 / 5 : ℝ) by norm_num, epsLarge_def]
    linarith [exp_neg_four_fifths_gt]
  have hphi21 : 8 * (1 + epsLarge) ^ 2 * (1 + 1 / 112 : ℝ) < phi 21 := by
    dsimp only [phi, P]
    rw [show (-21 / 12 : ℝ) = -(7 / 4 : ℝ) by norm_num, epsLarge_def]
    linarith [exp_neg_seven_fourths_gt]
  have hphi_gt : 8 * (1 + epsLarge) ^ 2 * (1 + 1 / 112 : ℝ) < phi a := by
    have hmono15 : ∀ s ≤ 15, 96 / 10 ≤ s → phi (96 / 10) ≤ phi s := fun s hs15 hs96 ↦
      mono_of_hasDerivAt_nonneg hphi1 hs96 hs15 fun y hy ↦
        mul_nonneg (Real.exp_pos _).le
          (by dsimp only [P, P']; rw [epsLarge_def]; nlinarith [hy.1, hy.2])
    rcases le_total a 15 with ha15 | ha15
    · exact lt_of_lt_of_le hphi96 (hmono15 a ha15 ha_lo)
    · have hconc := min_le_of_hasDerivAt2_nonpos hphi1 hphi2 ha15 ha_hi fun y hy ↦
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by dsimp only [P, P']; rw [epsLarge_def]; nlinarith [hy.1, hy.2])
      exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le hphi96 (hmono15 15 le_rfl (by norm_num)))
        hphi21) hconc
  have hphi_le_actual : phi a ≤
      Real.exp (-a / 12) * (12 + a * (a - 3 - epsLarge) / Real.pi ^ 2) := by
    dsimp only [phi, P]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 12) (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left
      (mul_nonneg ha0.le (by rw [epsLarge_def]; linarith)) (by positivity) hpi_sq_lt.le
  have hexp_112 : 8 * (1 + epsLarge) ^ 2 * (1 + Real.exp (-a / 2)) <
      8 * (1 + epsLarge) ^ 2 * (1 + 1 / 112 : ℝ) :=
    mul_lt_mul_of_pos_left (by linarith) (by rw [epsLarge_def]; positivity)
  have hmul_e4 := mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (lt_trans hexp_112 hphi_gt) hphi_le_actual) (Real.exp_pos (-a / 4))
  have hrhs_eq : Real.exp (-a / 12) * (12 + a * (a - 3 - epsLarge) / Real.pi ^ 2) *
      Real.exp (-a / 4) =
      12 * Real.exp (-a / 3) + (a * Real.exp (-a / 3) / Real.pi ^ 2) * (a - 3 - epsLarge) := by
    calc Real.exp (-a / 12) * (12 + a * (a - 3 - epsLarge) / Real.pi ^ 2) * Real.exp (-a / 4)
        = (Real.exp (-a / 4) * Real.exp (-a / 12)) *
            (12 + a * (a - 3 - epsLarge) / Real.pi ^ 2) := by ring
      _ = _ := by rw [exp_neg_quarter_mul_twelfth]; ring
  linarith

private lemma inequality_string_part3 {a : ℝ} (ha_lo : 96 / 10 ≤ a) :
    2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) <
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large a (s₁, s₂)) (-1)) (1 / 2) := by
  have ha0 : 0 < a := by linarith
  have h2d1_upper : 2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) <
      (a * Real.exp (-a / 3) / Real.pi ^ 2) *
        ((a - 2 + epsLarge) * (1 + epsLarge) - (1 - eps2Large)) := by
    rw [deriv_potA2Large_fst ha0 (-1) (1 / 2), neg_neg]
    have hp1 := mul_lt_mul_pos (deriv_f1Large_neg_one_bounds ha_lo).2 (f2Large_half_bounds ha_lo).2
      (deriv_f1Large_pos ha0 ⟨le_rfl, by norm_num⟩) (f2Large_pos ha0 (by norm_num))
    have hp2 := mul_lt_mul_pos (deriv_f1Large_one_bounds ha_lo).1 (f2Large_neg_half_bounds ha_lo).1
      (by rw [eps2Large_def]; positivity) (Real.exp_pos _)
    have hid : 2 * ((a / (2 * Real.pi ^ 2) * (a - 2 + epsLarge) * Real.exp (-a / 4)) *
          ((1 + epsLarge) * Real.exp (-a / 12)) -
        ((1 - eps2Large) * a / (2 * Real.pi ^ 2)) * Real.exp (-a / 3)) =
        (a * Real.exp (-a / 3) / Real.pi ^ 2) *
          ((a - 2 + epsLarge) * (1 + epsLarge) - (1 - eps2Large)) := by
      rw [show (a / (2 * Real.pi ^ 2) * (a - 2 + epsLarge) * Real.exp (-a / 4)) *
          ((1 + epsLarge) * Real.exp (-a / 12)) =
        (a / (2 * Real.pi ^ 2) * (a - 2 + epsLarge) * (1 + epsLarge)) *
          (Real.exp (-a / 4) * Real.exp (-a / 12)) by ring, exp_neg_quarter_mul_twelfth]
      field_simp [Real.pi_ne_zero]
    linarith
  have hmix_lower : (a * Real.exp (-a / 3) / Real.pi ^ 2) *
      (a * (1 - epsLarge) * (a - 2 * eps2Large) / (2 * Real.sqrt 3 * Real.pi)) <
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large a (s₁, s₂)) (-1)) (1 / 2) := by
    rw [mixed_deriv_potA2Large ha0 (-1) (1 / 2), neg_neg]
    have hp1 := mul_lt_mul_pos (deriv_f1Large_neg_one_bounds ha_lo).1
      (deriv_f2Large_half_bounds ha_lo).1
      (mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _))
      (by rw [epsLarge_def]; positivity)
    have hp2 := mul_lt_mul_pos (deriv_f1Large_one_bounds ha_lo).1
      (deriv_f2Large_neg_half_bounds ha_lo).1
      (by rw [eps2Large_def]; positivity) (by rw [epsLarge_def]; positivity)
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hid : (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) *
          ((1 - epsLarge) * a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi)) +
        ((1 - eps2Large) * a / (2 * Real.pi ^ 2)) *
          (2 * (1 - epsLarge) * a * Real.exp (-a / 3) / (Real.sqrt 3 * Real.pi)) =
        (a * Real.exp (-a / 3) / Real.pi ^ 2) *
          (a * (1 - epsLarge) * (a - 2 * eps2Large) / (2 * Real.sqrt 3 * Real.pi)) := by
      rw [show (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) *
          ((1 - epsLarge) * a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi)) =
        (a / (2 * Real.pi ^ 2) * (a - 2)) * ((1 - epsLarge) * a / (Real.sqrt 3 * Real.pi)) *
          (Real.exp (-a / 4) * Real.exp (-a / 12)) by ring, exp_neg_quarter_mul_twelfth]
      field_simp [Real.pi_ne_zero, hsqrt3_ne]; ring
    linarith
  have hden_lt : 2 * Real.sqrt 3 * Real.pi < 1089 / 100 := by
    nlinarith [sqrt_three_bounds.2, Real.pi_lt_d4, Real.pi_pos]
  have hquad : (a - 2 + epsLarge) * (1 + epsLarge) - (1 - eps2Large) <
      a * (1 - epsLarge) * (a - 2 * eps2Large) / (2 * Real.sqrt 3 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 := mul_lt_mul_of_pos_left hden_lt
      (show 0 < (a - 2 + epsLarge) * (1 + epsLarge) - (1 - eps2Large) by
        rw [epsLarge_def, eps2Large_def]; linarith)
    have h2 : ((a - 2 + epsLarge) * (1 + epsLarge) - (1 - eps2Large)) * (1089 / 100) <
        a * (1 - epsLarge) * (a - 2 * eps2Large) := by
      rw [epsLarge_def, eps2Large_def]; nlinarith
    exact lt_trans h1 h2
  exact lt_trans h2d1_upper (lt_trans (mul_lt_mul_of_pos_left hquad (by positivity)) hmix_lower)

/-- **Intermediate-`a` four-point inequality string** (`9.6 ≤ a ≤ 21`):
`∂₂ F̃(-1, 1) < 2 ∂₁ F̃(-1, 1/2)`, `4 (F̃(-1, 1) - F̃(-1, 1/2)) < 2 ∂₁ F̃(-1, 1/2)`, and
`2 ∂₁ F̃(-1, 1/2) < ∂₂ ∂₁ F̃(-1, 1/2)`. -/
theorem inequality_string_interm_a {a : ℝ} (ha_lo : 96 / 10 ≤ a) (ha_hi : a ≤ 21) :
    deriv (fun s₂ ↦ potA2Large a (-1, s₂)) 1 <
        2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) ∧
      4 * (potA2Large a (-1, 1) - potA2Large a (-1, 1 / 2)) <
        2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) ∧
      2 * deriv (fun s₁ ↦ potA2Large a (s₁, 1 / 2)) (-1) <
        deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large a (s₁, s₂)) (-1)) (1 / 2) :=
  ⟨inequality_string_part1 ha_lo ha_hi, inequality_string_part2 ha_lo ha_hi,
    inequality_string_part3 ha_lo⟩

/-- **Errata counterexample on the mixed partial derivative at `a = 10`**: at `a = 10 ∈ [9.6, 21]`,
`∂₂ ∂₁ potA2Large 10 (-1, 1/2) < 4 * ∂₁ potA2Large 10 (-1, 1/2)`, showing that the right-hand side
of the 4-point inequality string cannot subtract `∂₂ ∂₁ g̃(-1, 1/2) = 2 ∂₁ F̃(-1, 1/2)`. -/
theorem inequalitystring_mixed_partial_counterexample :
    (96 / 10 : ℝ) ≤ 10 ∧ (10 : ℝ) ≤ 21 ∧
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ potA2Large 10 (s₁, s₂)) (-1)) (1 / 2) <
        4 * deriv (fun s₁ ↦ potA2Large 10 (s₁, 1 / 2)) (-1) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h10 : (96 / 10 : ℝ) ≤ 10 := by norm_num
  have hlow := two_mul_deriv_potA2Large_fst_lower h10
  rw [mixed_deriv_potA2Large (by norm_num) (-1) (1 / 2), neg_neg]
  have hp1 := mul_lt_mul_le_pos (deriv_f1Large_neg_one_bounds h10).2
    (deriv_f2Large_half_bounds h10).2 (by rw [epsLarge_def]; positivity)
    (deriv_f1Large_pos (by norm_num) ⟨by norm_num, by norm_num⟩)
  have hp2 := mul_lt_mul_le_pos (deriv_f1Large_one_bounds h10).2
    (deriv_f2Large_neg_half_bounds h10).2 (by positivity)
    (deriv_f1Large_pos (by norm_num) ⟨by norm_num, by norm_num⟩)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hid : (10 / (2 * Real.pi ^ 2) * (10 - 2 + epsLarge) * Real.exp (-10 / 4)) *
        (10 * Real.exp (-10 / 12) / (Real.sqrt 3 * Real.pi)) +
      (10 / (2 * Real.pi ^ 2)) * (2 * 10 * Real.exp (-10 / 3) / (Real.sqrt 3 * Real.pi)) =
      (10 * Real.exp (-10 / 3) / Real.pi ^ 2) *
        (10 * (10 + epsLarge) / (2 * Real.sqrt 3 * Real.pi)) := by
    rw [show (10 / (2 * Real.pi ^ 2) * (10 - 2 + epsLarge) * Real.exp (-10 / 4)) *
        (10 * Real.exp (-10 / 12) / (Real.sqrt 3 * Real.pi)) =
      (10 / (2 * Real.pi ^ 2) * (10 - 2 + epsLarge)) * (10 / (Real.sqrt 3 * Real.pi)) *
        (Real.exp (-(10 : ℝ) / 4) * Real.exp (-(10 : ℝ) / 12)) by ring,
      exp_neg_quarter_mul_twelfth]
    field_simp [Real.pi_ne_zero, hsqrt3_ne]; ring
  have hden_gt : (1088 / 100 : ℝ) < 2 * Real.sqrt 3 * Real.pi := by
    nlinarith [sqrt_three_bounds.1, Real.pi_gt_d4]
  have hnum_lt : 10 * (10 + epsLarge) / (2 * Real.sqrt 3 * Real.pi) <
      2 * (10 - 3 - epsLarge) := by
    rw [div_lt_iff₀ (by positivity), epsLarge_def]; nlinarith
  have hcmp := mul_lt_mul_of_pos_left hnum_lt
    (show 0 < (10 : ℝ) * Real.exp (-10 / 3) / Real.pi ^ 2 by positivity)
  linarith

/-! ### 4. Six-Point Coefficient Bounds (`abounds`) and Necessary Conditions (`necConds`) -/

/-- Difference bounds `e^{-a/3} (1 - 3ε) ≤ f̃₁(-1) f̃₂(1/2) - f̃₁(1) f̃₂(-1/2) ≤ e^{-a/3} (1 + 6ε)`
for `a ≥ 9.6`. -/
theorem f1Large_f2Large_diff_bounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    Real.exp (-a / 3) * (1 - 3 * epsLarge) ≤
        f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2) ∧
      f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2) ≤
        Real.exp (-a / 3) * (1 + 6 * epsLarge) := by
  obtain ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩ := f1Large_f2Large_prod_bounds ha
  have heps_sq : (1 + epsLarge) ^ 2 < 1 + 3 * epsLarge := by rw [epsLarge_def]; norm_num
  have hpos_e3 : 0 < Real.exp (-a / 3) := Real.exp_pos _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma abounds_a01 {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 ≤ a01Lower a ∧ a01Lower a ≤ Real.exp (a / 3) * a01Large a ∧
      Real.exp (a / 3) * a01Large a ≤ a01Upper a := by
  have ha0 : 0 < a := by linarith
  refine ⟨by rw [a01Lower, epsLarge_def]; positivity, ?_, ?_⟩
  · have hp : a01Lower a * Real.exp (-a / 3) < a01Large a := by
      rw [a01Large]
      refine lt_of_eq_of_lt (by rw [a01Lower]; ring)
        (mul_lt_mul_pos (f1Large_one_bounds ha).1 (deriv_f2Large_neg_half_bounds ha).1
          zero_lt_one (by rw [epsLarge_def]; positivity))
    exact (lt_of_eq_of_lt (exp_third_cancel_right a (a01Lower a)).symm
      (mul_lt_mul_of_pos_left hp (Real.exp_pos (a / 3)))).le
  · have hp : a01Large a < a01Upper a * Real.exp (-a / 3) := by
      rw [a01Large]
      refine lt_of_lt_of_eq (mul_lt_mul_le_pos (f1Large_one_bounds ha).2
        (deriv_f2Large_neg_half_bounds ha).2 (by rw [epsLarge_def]; positivity)
        (deriv_f1Large_pos (by positivity) ⟨by norm_num, by norm_num⟩))
        (by rw [a01Upper]; ring)
    exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_left hp (Real.exp_pos (a / 3)))
      (exp_third_cancel_right a (a01Upper a))).le

private lemma abounds_a10 {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 ≤ a10Lower a ∧ a10Lower a ≤ Real.exp (a / 3) * a10Large a ∧
      Real.exp (a / 3) * a10Large a ≤ a10Upper a := by
  have ha01 := abounds_a01 ha
  have hdiff := f1Large_f2Large_diff_bounds ha
  have hd_lo := mul_le_mul_of_nonneg_left hdiff.1 (Real.exp_pos (a / 3)).le
  have hd_hi := mul_le_mul_of_nonneg_left hdiff.2 (Real.exp_pos (a / 3)).le
  rw [exp_third_cancel_left] at hd_lo hd_hi
  have hexp_a10 : Real.exp (a / 3) * a10Large a =
      -(Real.exp (a / 3) *
        (f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2))) / 2 +
        (Real.exp (a / 3) * a01Large a) / 2 := by rw [a10Large]; ring
  have hrel_lo : a10Lower a = -(1 + 6 * epsLarge) / 2 + a01Lower a / 2 := by
    rw [a10Lower, a01Lower]; ring
  have hrel_hi : a10Upper a = -(1 - 3 * epsLarge) / 2 + a01Upper a / 2 := by
    rw [a10Upper, a01Upper]; ring
  refine ⟨?_, by rw [hexp_a10, hrel_lo]; linarith [ha01.2.1],
    by rw [hexp_a10, hrel_hi]; linarith [ha01.2.2]⟩
  rw [a10Lower]
  have hden_lt : Real.sqrt 3 * Real.pi < 545 / 100 := by
    nlinarith [sqrt_three_bounds.2, Real.pi_lt_d4, Real.pi_pos]
  have hdiv_gt : (1 / 2 : ℝ) * (1 + 6 * epsLarge) <
      (1 - epsLarge) * a / (Real.sqrt 3 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity), epsLarge_def]; nlinarith
  linarith

private lemma abounds_a00 {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 ≤ a00Lower a ∧ a00Lower a ≤ Real.exp (a / 3) * a00Large a ∧
      Real.exp (a / 3) * a00Large a ≤ a00Upper a := by
  obtain ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩ := f1Large_f2Large_prod_bounds ha
  have heps_sq : (1 + epsLarge) ^ 2 < 1 + 3 * epsLarge := by rw [epsLarge_def]; norm_num
  have ha00_lo : a00Lower a * Real.exp (-a / 3) < a00Large a := by
    rw [a00Large, a00Lower]; linarith
  have ha00_hi : a00Large a < a00Upper a * Real.exp (-a / 3) := by
    rw [a00Large, a00Upper]; nlinarith [Real.exp_pos (-a / 3)]
  refine ⟨by rw [a00Lower]; norm_num, ?_, ?_⟩
  · exact (lt_of_eq_of_lt (exp_third_cancel_right a (a00Lower a)).symm
      (mul_lt_mul_of_pos_left ha00_lo (Real.exp_pos (a / 3)))).le
  · exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_left ha00_hi (Real.exp_pos (a / 3)))
      (exp_third_cancel_right a (a00Upper a))).le

private lemma abounds_a02 {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 ≤ a02Lower a ∧ a02Lower a ≤ Real.exp (a / 3) * a02Large a ∧
      Real.exp (a / 3) * a02Large a ≤ a02Upper a := by
  have ha0 : 0 < a := by linarith
  have hf1_neg1 := f1Large_neg_one_bounds ha
  have hf2_half := f2Large_half_bounds ha
  have hdf2_half := deriv_f2Large_half_bounds ha
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h32_sqrt : (3 / 2 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 2 := by
    field_simp [hsqrt3_ne]; rw [hsq3]
  have hcore_pos : 0 < -(1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi) := by
    have hgt : 1 + epsLarge < Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity), epsLarge_def]
      nlinarith [sqrt_three_bounds.1, Real.pi_lt_d4]
    linarith
  have hD_lo : Real.exp (-a / 12) *
      (-(1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi)) <
      -f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2) := by
    have h1 : (3 / 2 : ℝ) * ((1 - epsLarge) * a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi)) =
        Real.exp (-a / 12) * (Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi)) := by
      calc (3 / 2 : ℝ) * ((1 - epsLarge) * a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi))
          = ((3 / 2 : ℝ) / Real.sqrt 3) *
              (a * (1 - epsLarge) * Real.exp (-a / 12) / Real.pi) := by ring
        _ = _ := by rw [h32_sqrt]; ring
    linarith [hf2_half.2, hdf2_half.1]
  have hD_hi : -f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2) <
      Real.exp (-a / 12) * (-1 + Real.sqrt 3 * a / (2 * Real.pi)) := by
    have h1 : (3 / 2 : ℝ) * (a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi)) =
        Real.exp (-a / 12) * (Real.sqrt 3 * a / (2 * Real.pi)) := by
      calc (3 / 2 : ℝ) * (a * Real.exp (-a / 12) / (Real.sqrt 3 * Real.pi))
          = ((3 / 2 : ℝ) / Real.sqrt 3) * (a * Real.exp (-a / 12) / Real.pi) := by ring
        _ = _ := by rw [h32_sqrt]; ring
    linarith [hf2_half.1, hdf2_half.2]
  have hD_pos : 0 < -f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2) :=
    lt_trans (mul_pos (Real.exp_pos _) hcore_pos) hD_lo
  have htail_pos : 0 < (4 / 9 : ℝ) * f1Large a (-1) * f2Large a (-1) :=
    mul_pos (mul_pos (by norm_num) (f1Large_pos ha0 le_rfl)) (f2Large_pos ha0 le_rfl)
  have htail_hi : Real.exp (a / 3) * ((4 / 9 : ℝ) * f1Large a (-1) * f2Large a (-1)) <
      eps2Large := by
    have hm1 := mul_lt_mul_pos hf1_neg1.2 (f2Large_neg_one_bounds ha).2
      (f1Large_pos ha0 le_rfl) (f2Large_pos ha0 le_rfl)
    have hp : (4 / 9 : ℝ) * f1Large a (-1) * f2Large a (-1) <
        (16 / 9 : ℝ) * (1 + epsLarge) ^ 2 * Real.exp (-a) := by
      calc (4 / 9 : ℝ) * f1Large a (-1) * f2Large a (-1)
          < (4 / 9 : ℝ) * ((2 * (1 + epsLarge) * Real.exp (-a / 4)) *
              (2 * (1 + epsLarge) * Real.exp (-3 * a / 4))) := by linarith
        _ = (16 / 9 : ℝ) * (1 + epsLarge) ^ 2 *
              (Real.exp (-a / 4) * Real.exp (-3 * a / 4)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hm := mul_lt_mul_of_pos_left hp (Real.exp_pos (a / 3))
    rw [show Real.exp (a / 3) * ((16 / 9 : ℝ) * (1 + epsLarge) ^ 2 * Real.exp (-a)) =
      (16 / 9 : ℝ) * (1 + epsLarge) ^ 2 * (Real.exp (a / 3) * Real.exp (-a)) by ring,
      ← Real.exp_add, show a / 3 + -a = -2 * a / 3 by ring] at hm
    have hlt1 : Real.exp (-(32 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hs : Summable fun n : ℕ ↦ Real.exp (-2 * (96 / 10 : ℝ) * (n + 1 : ℝ) / 3) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left
        (Real.exp (-(32 / 5 : ℝ)))).congr fun n ↦ by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h0_le : Real.exp (-2 * (96 / 10 : ℝ) / 3) ≤
        ∑' n : ℕ, Real.exp (-2 * (96 / 10 : ℝ) * (n + 1 : ℝ) / 3) := by
      simpa using hs.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le
    have hexp_mono : Real.exp (-2 * a / 3) ≤ Real.exp (-2 * (96 / 10 : ℝ) / 3) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpos_sq : 0 < (1 + epsLarge) ^ 2 := by rw [epsLarge_def]; positivity
    have h4 := four_mul_one_add_epsLarge_sq_mul_tsum_lt_eps2Large
    nlinarith [Real.exp_pos (-2 * a / 3)]
  have ha02_split : a02Large a =
      (4 / 9 : ℝ) * f1Large a (-1) * f2Large a (-1) +
        (4 / 9 : ℝ) * f1Large a (-1) *
          (-f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2)) := by
    rw [a02Large]; ring
  refine ⟨by rw [a02Lower]; positivity, ?_, ?_⟩
  · have hp := mul_lt_mul_pos (mul_lt_mul_of_pos_left hf1_neg1.1 (by norm_num : (0 : ℝ) < 4 / 9))
      hD_lo (by positivity) (mul_pos (Real.exp_pos _) hcore_pos)
    have hmain : Real.exp (-a / 3) * a02Lower a <
        (4 / 9 : ℝ) * f1Large a (-1) *
          (-f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2)) := by
      refine lt_of_eq_of_lt ?_ hp
      rw [a02Lower, show (4 / 9 : ℝ) * (2 * Real.exp (-a / 4)) *
          (Real.exp (-a / 12) *
            (-(1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi))) =
        (Real.exp (-a / 4) * Real.exp (-a / 12)) * ((8 / 9 : ℝ) *
          (-(1 + epsLarge) + Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi))) by ring,
        exp_neg_quarter_mul_twelfth]
    have hm := mul_lt_mul_of_pos_left (show Real.exp (-a / 3) * a02Lower a < a02Large a by
      rw [ha02_split]; linarith) (Real.exp_pos (a / 3))
    rw [exp_third_cancel_left] at hm
    exact hm.le
  · have hp := mul_lt_mul_pos (mul_lt_mul_of_pos_left hf1_neg1.2 (by norm_num : (0 : ℝ) < 4 / 9))
      hD_hi (mul_pos (by norm_num) (f1Large_pos ha0 le_rfl)) hD_pos
    have hmain : (4 / 9 : ℝ) * f1Large a (-1) *
        (-f2Large a (1 / 2) + (3 / 2 : ℝ) * deriv (f2Large a) (1 / 2)) <
        Real.exp (-a / 3) * ((8 / 9 : ℝ) *
          (-(1 + epsLarge) + Real.sqrt 3 * a * (1 + epsLarge) / (2 * Real.pi))) := by
      refine lt_of_lt_of_eq hp ?_
      calc (4 / 9 : ℝ) * (2 * (1 + epsLarge) * Real.exp (-a / 4)) *
            (Real.exp (-a / 12) * (-1 + Real.sqrt 3 * a / (2 * Real.pi)))
          = (Real.exp (-a / 4) * Real.exp (-a / 12)) * ((8 / 9 : ℝ) *
              ((1 + epsLarge) * (-1 + Real.sqrt 3 * a / (2 * Real.pi)))) := by ring
        _ = _ := by rw [exp_neg_quarter_mul_twelfth]; ring
    have hm := lt_of_lt_of_eq (mul_lt_mul_of_pos_left hmain (Real.exp_pos (a / 3)))
      (exp_third_cancel_left a _)
    rw [ha02_split, mul_add, a02Upper]
    linarith

private lemma abounds_b00 {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 ≤ b00Lower a ∧ b00Lower a ≤ Real.exp (a / 3) * b00Large a ∧
      Real.exp (a / 3) * b00Large a ≤ b00Upper a := by
  have ha00 := abounds_a00 ha
  have ha02 := abounds_a02 ha
  have hlow_eq : b00Lower a = a00Lower a + a02Lower a / 4 := by
    rw [b00Lower, a00Lower, a02Lower]; ring
  have hupp_eq : b00Upper a = a00Upper a + a02Upper a / 4 := by
    rw [b00Upper, a00Upper, a02Upper]; ring
  have hb_eq : Real.exp (a / 3) * b00Large a =
      Real.exp (a / 3) * a00Large a + (Real.exp (a / 3) * a02Large a) / 4 := by
    rw [b00Large]; ring
  exact ⟨by rw [hlow_eq]; linarith [ha00.1, ha02.1],
    by rw [hlow_eq, hb_eq]; linarith [ha00.2.1, ha02.2.1],
    by rw [hupp_eq, hb_eq]; linarith [ha00.2.2, ha02.2.2]⟩

/-- **Explicit linear bounds on the six-point magic interpolant coefficients** (`a ≥ 9.6`):
nonnegativity and two-sided linear bounds for `e^{a/3} a_{0,1}`, `e^{a/3} a_{1,0}`,
`e^{a/3} a_{0,0}`, `e^{a/3} a_{0,2}`, and `e^{a/3} b_{0,0}`. -/
theorem abounds {a : ℝ} (ha : 96 / 10 ≤ a) :
    (0 ≤ a01Lower a ∧ a01Lower a ≤ Real.exp (a / 3) * a01Large a ∧
        Real.exp (a / 3) * a01Large a ≤ a01Upper a) ∧
      (0 ≤ a10Lower a ∧ a10Lower a ≤ Real.exp (a / 3) * a10Large a ∧
        Real.exp (a / 3) * a10Large a ≤ a10Upper a) ∧
      (0 ≤ a00Lower a ∧ a00Lower a ≤ Real.exp (a / 3) * a00Large a ∧
        Real.exp (a / 3) * a00Large a ≤ a00Upper a) ∧
      (0 ≤ a02Lower a ∧ a02Lower a ≤ Real.exp (a / 3) * a02Large a ∧
        Real.exp (a / 3) * a02Large a ≤ a02Upper a) ∧
      (0 ≤ b00Lower a ∧ b00Lower a ≤ Real.exp (a / 3) * b00Large a ∧
        Real.exp (a / 3) * b00Large a ≤ b00Upper a) :=
  ⟨abounds_a01 ha, abounds_a10 ha, abounds_a00 ha, abounds_a02 ha, abounds_b00 ha⟩

private lemma deriv_g6Large_fst (a t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ g6Large a (s₁, t₂)) t₁ = a10Large a + a02Large a * t₂ := by
  have h1 : HasDerivAt (fun s₁ : ℝ ↦ a00Large a + a10Large a * s₁ + a01Large a * t₂)
      (a10Large a) t₁ :=
    (((hasDerivAt_const t₁ (a00Large a)).add
      ((hasDerivAt_id t₁).const_mul (a10Large a))).add
      (hasDerivAt_const t₁ (a01Large a * t₂))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s₁ : ℝ ↦ a02Large a * (s₁ * t₂ + t₂ ^ 2 + 1 / 4))
      (a02Large a * t₂) t₁ :=
    ((((hasDerivAt_id t₁).mul_const t₂).add
      (hasDerivAt_const t₁ (t₂ ^ 2))).add
      (hasDerivAt_const t₁ (1 / 4 : ℝ))).const_mul (a02Large a) |>.congr_deriv (by ring)
  exact (h1.add h2).deriv

private lemma deriv_f1_mul_f2_sub_g6Large_fst {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ f1Large a s₁ * f2Large a t₂ - g6Large a (s₁, t₂)) t₁ =
      deriv (f1Large a) t₁ * f2Large a t₂ - (a10Large a + a02Large a * t₂) := by
  have hd1 := (((contDiff_f1Large ha).differentiable (by simp) t₁).hasDerivAt).mul_const
    (f2Large a t₂)
  have hd2 : HasDerivAt (fun s₁ ↦ g6Large a (s₁, t₂)) (a10Large a + a02Large a * t₂) t₁ := by
    have hdiff : DifferentiableAt ℝ (fun s₁ ↦ g6Large a (s₁, t₂)) t₁ := by
      unfold g6Large; fun_prop
    simpa only [deriv_g6Large_fst] using hdiff.hasDerivAt
  exact (hd1.sub hd2).deriv

private lemma necConds_part1 {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < deriv (fun s₁ ↦ f1Large a s₁ * f2Large a (-1) - g6Large a (s₁, -1)) (-1) := by
  have ha0 : 0 < a := by linarith
  rw [deriv_f1_mul_f2_sub_g6Large_fst ha0 (-1) (-1)]
  have hdf_pos : 0 < deriv (f1Large a) (-1) * f2Large a (-1) :=
    mul_pos (deriv_f1Large_pos ha0 ⟨le_rfl, by norm_num⟩) (f2Large_pos ha0 le_rfl)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv_sqrt3 : (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 3 := by
    field_simp [hsqrt3_ne]; rw [hsq3]
  have hlin : 0 < a02Lower a - a10Upper a := by
    rw [a02Lower, a10Upper,
      show (1 + epsLarge) * a / (Real.sqrt 3 * Real.pi) =
        ((1 : ℝ) / Real.sqrt 3) * ((1 + epsLarge) * a / Real.pi) by ring, hinv_sqrt3]
    have hdiff : (8 / 9 : ℝ) * (-(1 + epsLarge) +
        Real.sqrt 3 * a * (1 - epsLarge) / (2 * Real.pi)) -
        ((1 / 2 : ℝ) * (-1 + 3 * epsLarge) +
          Real.sqrt 3 / 3 * ((1 + epsLarge) * a / Real.pi)) =
        Real.sqrt 3 * a * (4 * (1 - epsLarge) - 3 * (1 + epsLarge)) / (9 * Real.pi) -
          (8 / 9 : ℝ) * (1 + epsLarge) - (1 / 2 : ℝ) * (-1 + 3 * epsLarge) := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hdiff]
    have hgt : (8 / 9 : ℝ) * (1 + epsLarge) + (1 / 2 : ℝ) * (-1 + 3 * epsLarge) <
        Real.sqrt 3 * a * (4 * (1 - epsLarge) - 3 * (1 + epsLarge)) / (9 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity), epsLarge_def]
      nlinarith [sqrt_three_bounds.1, Real.pi_lt_d4]
    linarith
  have ha10_u := (abounds_a10 ha).2.2
  have ha02_l := (abounds_a02 ha).2.1
  have hm : Real.exp (a / 3) * (a10Large a + a02Large a * (-1)) < 0 := by linarith
  have hcoeff : a10Large a + a02Large a * (-1) < 0 := by nlinarith [Real.exp_pos (a / 3)]
  linarith

private lemma necConds_part2 {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < deriv (fun s₁ ↦ f1Large a s₁ * f2Large a (1 / 2) - g6Large a (s₁, 1 / 2)) (-1) := by
  have ha0 : 0 < a := by linarith
  rw [deriv_f1_mul_f2_sub_g6Large_fst ha0 (-1) (1 / 2)]
  have hp : a * (a - 2) / (2 * Real.pi ^ 2) * Real.exp (-a / 3) <
      deriv (f1Large a) (-1) * f2Large a (1 / 2) := by
    have h1 := mul_lt_mul_pos (deriv_f1Large_neg_one_bounds ha).1 (f2Large_half_bounds ha).1
      (mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _)) (Real.exp_pos _)
    refine lt_of_eq_of_lt ?_ h1
    rw [show (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) * Real.exp (-a / 12) =
      a * (a - 2) / (2 * Real.pi ^ 2) * (Real.exp (-a / 4) * Real.exp (-a / 12)) by ring,
      exp_neg_quarter_mul_twelfth]
  have hm := lt_of_eq_of_lt (exp_third_cancel_right a (a * (a - 2) / (2 * Real.pi ^ 2))).symm
    (mul_lt_mul_of_pos_left hp (Real.exp_pos (a / 3)))
  have hpi2 : Real.pi ^ 2 < 987 / 100 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hq1 : a * (a - 2) / (2 * (987 / 100 : ℝ)) < a * (a - 2) / (2 * Real.pi ^ 2) :=
    div_lt_div_of_pos_left (mul_pos ha0 (by linarith)) (by positivity) (by linarith)
  have h1 : a10Upper a < -498 / 1000 + (185 / 1000 : ℝ) * a := by
    rw [a10Upper]
    have hd : (1 + epsLarge) * a / (Real.sqrt 3 * Real.pi) < (185 / 1000 : ℝ) * a := by
      rw [div_lt_iff₀ (by positivity), epsLarge_def]
      have hsp : (544 / 100 : ℝ) < Real.sqrt 3 * Real.pi := by
        nlinarith [sqrt_three_bounds.1, Real.pi_gt_d4]
      nlinarith
    rw [epsLarge_def] at hd ⊢; linarith
  have h2 : a02Upper a / 2 < -439 / 1000 + (123 / 1000 : ℝ) * a := by
    rw [a02Upper]
    have hd : Real.sqrt 3 * a * (1 + epsLarge) / (2 * Real.pi) < (276 / 1000 : ℝ) * a := by
      rw [div_lt_iff₀ (by positivity), epsLarge_def]
      nlinarith [sqrt_three_bounds.2, Real.pi_gt_d4]
    rw [epsLarge_def] at hd; rw [epsLarge_def, eps2Large_def]; linarith
  have h3 : (-498 / 1000 + (185 / 1000 : ℝ) * a) + (-439 / 1000 + (123 / 1000 : ℝ) * a) <
      a * (a - 2) / (2 * (987 / 100 : ℝ)) := by
    rw [lt_div_iff₀ (by norm_num)]; nlinarith
  have ha10_u := (abounds_a10 ha).2.2
  have ha02_u := (abounds_a02 ha).2.2
  have hdiff_pos : 0 < Real.exp (a / 3) *
      (deriv (f1Large a) (-1) * f2Large a (1 / 2) - (a10Large a + a02Large a * (1 / 2))) := by
    linarith
  nlinarith [Real.exp_pos (a / 3)]

private lemma necConds_part3 {a : ℝ} (ha : 96 / 10 ≤ a) :
    deriv (fun s₁ ↦ f1Large a s₁ * f2Large a (-1 / 2) - g6Large a (s₁, -1 / 2)) 1 < 0 := by
  have ha0 : 0 < a := by linarith
  rw [deriv_f1_mul_f2_sub_g6Large_fst ha0 1 (-1 / 2)]
  have hp : deriv (f1Large a) 1 * f2Large a (-1 / 2) <
      ((1 + epsLarge) * a / (2 * Real.pi ^ 2)) * Real.exp (-a / 3) :=
    lt_of_lt_of_eq (mul_lt_mul_pos (deriv_f1Large_one_bounds ha).2 (f2Large_neg_half_bounds ha).2
      (deriv_f1Large_pos ha0 ⟨by norm_num, le_rfl⟩) (f2Large_pos ha0 (by norm_num))) (by ring)
  have hm := lt_of_lt_of_eq (mul_lt_mul_of_pos_left hp (Real.exp_pos (a / 3)))
    (exp_third_cancel_right a ((1 + epsLarge) * a / (2 * Real.pi ^ 2)))
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv_sqrt3 : (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 3 := by
    field_simp [hsqrt3_ne]; rw [hsq3]
  have hpi2_gt : (9869 / 1000 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hterm1 : (1 + epsLarge) * a / (2 * Real.pi ^ 2) <
      ((1 + epsLarge) / (2 * (9869 / 1000 : ℝ))) * a := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left (by rw [epsLarge_def]; positivity) (by norm_num) (by linarith)) ha0
  have hslope : a10Lower a - a02Upper a / 2 =
      (1 / 2 : ℝ) * (-1 - 6 * epsLarge) -
        (4 / 9 : ℝ) * ((9 / 8 : ℝ) * eps2Large - (1 + epsLarge)) +
        ((3 * (1 - epsLarge) - 2 * (1 + epsLarge)) / (3 * Real.sqrt 3 * Real.pi)) * a := by
    rw [a10Lower, a02Upper,
      show Real.sqrt 3 * a * (1 + epsLarge) / (2 * Real.pi) =
        3 * ((1 : ℝ) / Real.sqrt 3) * (a * (1 + epsLarge) / (2 * Real.pi)) by
          rw [hinv_sqrt3]; ring]
    field_simp [Real.pi_ne_zero, hsqrt3_ne]; ring
  have hden_lt : 3 * Real.sqrt 3 * Real.pi < 16325 / 1000 := by
    nlinarith [sqrt_three_bounds.2, Real.pi_lt_d4, Real.pi_pos]
  have hterm2 : ((3 * (1 - epsLarge) - 2 * (1 + epsLarge)) / (16325 / 1000 : ℝ)) * a <
      ((3 * (1 - epsLarge) - 2 * (1 + epsLarge)) / (3 * Real.sqrt 3 * Real.pi)) * a :=
    mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left (by rw [epsLarge_def]; norm_num) (by positivity) hden_lt) ha0
  have hlin : (1 + epsLarge) * a / (2 * Real.pi ^ 2) < a10Lower a - a02Upper a / 2 := by
    rw [hslope]; rw [epsLarge_def] at hterm1 hterm2; rw [epsLarge_def, eps2Large_def]; linarith
  have ha10_l := (abounds_a10 ha).2.1
  have ha02_u := (abounds_a02 ha).2.2
  have hdiff_neg : Real.exp (a / 3) *
      (deriv (f1Large a) 1 * f2Large a (-1 / 2) - (a10Large a + a02Large a * (-1 / 2))) < 0 := by
    linarith
  nlinarith [Real.exp_pos (a / 3)]

/-- **Boundary first-derivative sign conditions for the 6-point interpolant** (`a ≥ 9.6`):
`∂₁(f̃₁ f̃₂ - g̃)(-1, -1) > 0`, `∂₁(f̃₁ f̃₂ - g̃)(-1, 1/2) > 0`, and
`∂₁(f̃₁ f̃₂ - g̃)(1, -1/2) < 0`. -/
theorem necConds_large_a {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < deriv (fun s₁ ↦ f1Large a s₁ * f2Large a (-1) - g6Large a (s₁, -1)) (-1) ∧
      0 < deriv (fun s₁ ↦ f1Large a s₁ * f2Large a (1 / 2) - g6Large a (s₁, 1 / 2)) (-1) ∧
      deriv (fun s₁ ↦ f1Large a s₁ * f2Large a (-1 / 2) - g6Large a (s₁, -1 / 2)) 1 < 0 :=
  ⟨necConds_part1 ha, necConds_part2 ha, necConds_part3 ha⟩

end Papers.arxiv_2307_15822
