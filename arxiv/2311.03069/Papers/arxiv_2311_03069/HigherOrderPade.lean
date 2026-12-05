module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import Papers.arxiv_2311_03069.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Higher-order Padé bounds for Lotka-Volterra integrals

This module formalizes the higher-order Padé rational approximants to $\ln z$ and the resulting
tighter two-sided analytical bounds $\tilde{z}_1 < z < \tilde{z}_i$ ($i = 2, 3$) from Section 2 of
Niklas L. P. Lundström and Gunnar J. Söderbacka, "Analytical approximations of Lotka-Volterra
integrals" (arXiv:2311.03069, CC0 1.0).

## Main declarations

* `Papers.arxiv_2311_03069.highPadeA₁`, `Papers.arxiv_2311_03069.highPadeA₂`,
  `Papers.arxiv_2311_03069.highPadeA₃`, `Papers.arxiv_2311_03069.highPadeC₁`,
  `Papers.arxiv_2311_03069.highPadeC₂`, `Papers.arxiv_2311_03069.highPadeC₃`,
  `Papers.arxiv_2311_03069.highPadeD₁`, `Papers.arxiv_2311_03069.highPadeD₂`,
  `Papers.arxiv_2311_03069.highPadeD₃`: higher-order Padé coefficients.
* `Papers.arxiv_2311_03069.highPadeApprox₁`, `Papers.arxiv_2311_03069.highPadeApprox₂`,
  `Papers.arxiv_2311_03069.highPadeApprox₃`,
  `Papers.arxiv_2311_03069.highPadeApprox_ineq_Ioo`,
  `Papers.arxiv_2311_03069.highPadeApprox_ineq_Ioo_zero_one`: higher-order Padé rational
  approximants and two-sided logarithmic inequalities on $(1, e)$ and $(0, 1)$.
* `Papers.arxiv_2311_03069.highPadeLowerBound`,
  `Papers.arxiv_2311_03069.highPadeUpperBound₂`,
  `Papers.arxiv_2311_03069.highPadeUpperBound₃`,
  `Papers.arxiv_2311_03069.highPadeLowerBoundReg`,
  `Papers.arxiv_2311_03069.highPadeUpperBound₂Reg`,
  `Papers.arxiv_2311_03069.highPadeUpperBound₃Reg`,
  `Papers.arxiv_2311_03069.invIntegralFactor_high_bounds_reg`,
  `Papers.arxiv_2311_03069.invIntegralFactor_high_bounds`: explicit higher-order Padé bounds
  $1 < \tilde{z}_1 < z < \tilde{z}_i < e$ ($i = 2, 3$).

## Source correspondence

* `LV_2024_05.tex` lines 472–553:
  `Papers.arxiv_2311_03069.highPadeA₁`, `Papers.arxiv_2311_03069.highPadeA₁_def`,
  `Papers.arxiv_2311_03069.highPadeA₂`, `Papers.arxiv_2311_03069.highPadeA₂_def`,
  `Papers.arxiv_2311_03069.highPadeA₃`, `Papers.arxiv_2311_03069.highPadeA₃_def`,
  `Papers.arxiv_2311_03069.highPadeC₁`, `Papers.arxiv_2311_03069.highPadeC₁_def`,
  `Papers.arxiv_2311_03069.highPadeC₂`, `Papers.arxiv_2311_03069.highPadeC₂_def`,
  `Papers.arxiv_2311_03069.highPadeC₃`, `Papers.arxiv_2311_03069.highPadeC₃_def`,
  `Papers.arxiv_2311_03069.highPadeD₁`, `Papers.arxiv_2311_03069.highPadeD₁_def`,
  `Papers.arxiv_2311_03069.highPadeD₂`, `Papers.arxiv_2311_03069.highPadeD₂_def`,
  `Papers.arxiv_2311_03069.highPadeD₃`, `Papers.arxiv_2311_03069.highPadeD₃_def`,
  `Papers.arxiv_2311_03069.highPadeApprox₁`, `Papers.arxiv_2311_03069.highPadeApprox₁_def`,
  `Papers.arxiv_2311_03069.highPadeApprox₂`, `Papers.arxiv_2311_03069.highPadeApprox₂_def`,
  `Papers.arxiv_2311_03069.highPadeApprox₃`, `Papers.arxiv_2311_03069.highPadeApprox₃_def`,
  `Papers.arxiv_2311_03069.highPadeApprox_ineq_Ioo`,
  `Papers.arxiv_2311_03069.invIntegralFactor_high_bounds_reg`,
  `Papers.arxiv_2311_03069.invIntegralFactor_high_bounds`.

## Formalization Notes

* In `LV_2024_05.tex` (arXiv:2311.03069), line 515 (inside the proof of Theorem
  `\ref{le:julelemma_high}`), the intermediate chain is printed as $f_1(z) < \ln z < f_j(z)$
  ($j = 2, 3$) on $1 < z < e$, reversing the inequality on $f_1$ relative to the proof's own
  derivation on lines 540–552 ($g_1 = \ln z - f_1 < 0$ and $g_2, g_3 > 0$, i.e.,
  $f_j(z) < \ln z < f_1(z)$ for $j = 2, 3$); `highPadeApprox_ineq_Ioo` formalizes the true
  ordering. In addition, the literal formula $\tilde{z}_i(Y)$ on line 478 has a removable $0/0$
  singularity at $c_i Y = a_i$ ($i = 1, 2, 3$); `highPadeLowerBoundReg`,
  `highPadeUpperBound₂Reg`, and `highPadeUpperBound₃Reg` provide the rationalized form valid for
  all $y > 1$.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter Set Topology

/-! ### Higher-order Padé coefficients and algebraic identities -/

/-- Higher-order Padé numerator quadratic coefficient $a_1 = 1 - \frac{e}{(e - 1)^2}$. -/
noncomputable def highPadeA₁ : ℝ := 1 - Real.exp 1 / (Real.exp 1 - 1) ^ 2

/-- Higher-order Padé numerator quadratic coefficient $a_2 = \frac{3 - e}{2 (e - 1)(e - 2)}$. -/
noncomputable def highPadeA₂ : ℝ := (3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))

/-- Higher-order Padé denominator linear coefficient $c_3 = \frac{2e - (e - 1)^2}{2 + (e - 1)^2}$.
-/
noncomputable def highPadeC₃ : ℝ :=
  (2 * Real.exp 1 - (Real.exp 1 - 1) ^ 2) / (2 + (Real.exp 1 - 1) ^ 2)

/-- Higher-order Padé numerator quadratic coefficient $a_3 = \frac{c_3 e - 1}{e^2 - 1}$. -/
noncomputable def highPadeA₃ : ℝ := (highPadeC₃ * Real.exp 1 - 1) / (Real.exp 1 ^ 2 - 1)

/-- Higher-order Padé denominator linear coefficient $c_1 = e - 1 - \frac{2}{e - 1}$. -/
noncomputable def highPadeC₁ : ℝ := Real.exp 1 - 1 - 2 / (Real.exp 1 - 1)

/-- Higher-order Padé denominator linear coefficient
$c_2 = \frac{e^2 - 4e + 5}{2 (e - 1)(e - 2)}$. -/
noncomputable def highPadeC₂ : ℝ :=
  (Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))

/-- Higher-order Padé denominator constant coefficient $d_1 = e - 1 - c_1 e + a_1 (e - 1)^2$. -/
noncomputable def highPadeD₁ : ℝ :=
  Real.exp 1 - 1 - highPadeC₁ * Real.exp 1 + highPadeA₁ * (Real.exp 1 - 1) ^ 2

/-- Higher-order Padé denominator constant coefficient $d_2 = e - 1 - c_2 e + a_2 (e - 1)^2$. -/
noncomputable def highPadeD₂ : ℝ :=
  Real.exp 1 - 1 - highPadeC₂ * Real.exp 1 + highPadeA₂ * (Real.exp 1 - 1) ^ 2

/-- Higher-order Padé denominator constant coefficient $d_3 = e - 1 - c_3 e + a_3 (e - 1)^2$. -/
noncomputable def highPadeD₃ : ℝ :=
  Real.exp 1 - 1 - highPadeC₃ * Real.exp 1 + highPadeA₃ * (Real.exp 1 - 1) ^ 2

/-- Definitional unfolding of `highPadeA₁`. -/
theorem highPadeA₁_def : highPadeA₁ = 1 - Real.exp 1 / (Real.exp 1 - 1) ^ 2 := by rfl
/-- Definitional unfolding of `highPadeA₂`. -/
theorem highPadeA₂_def :
    highPadeA₂ = (3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) := by rfl
/-- Definitional unfolding of `highPadeC₃`. -/
theorem highPadeC₃_def :
    highPadeC₃ = (2 * Real.exp 1 - (Real.exp 1 - 1) ^ 2) / (2 + (Real.exp 1 - 1) ^ 2) := by rfl
/-- Definitional unfolding of `highPadeA₃`. -/
theorem highPadeA₃_def : highPadeA₃ = (highPadeC₃ * Real.exp 1 - 1) / (Real.exp 1 ^ 2 - 1) := by rfl
/-- Definitional unfolding of `highPadeC₁`. -/
theorem highPadeC₁_def : highPadeC₁ = Real.exp 1 - 1 - 2 / (Real.exp 1 - 1) := by rfl
/-- Definitional unfolding of `highPadeC₂`. -/
theorem highPadeC₂_def :
    highPadeC₂ =
      (Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) := by rfl
/-- Definitional unfolding of `highPadeD₁`. -/
theorem highPadeD₁_def :
    highPadeD₁ = Real.exp 1 - 1 - highPadeC₁ * Real.exp 1 + highPadeA₁ * (Real.exp 1 - 1) ^ 2 := by
  rfl
/-- Definitional unfolding of `highPadeD₂`. -/
theorem highPadeD₂_def :
    highPadeD₂ = Real.exp 1 - 1 - highPadeC₂ * Real.exp 1 + highPadeA₂ * (Real.exp 1 - 1) ^ 2 := by
  rfl
/-- Definitional unfolding of `highPadeD₃`. -/
theorem highPadeD₃_def :
    highPadeD₃ = Real.exp 1 - 1 - highPadeC₃ * Real.exp 1 + highPadeA₃ * (Real.exp 1 - 1) ^ 2 := by
  rfl

private lemma exp_sub_one_pos' : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
private lemma exp_sub_two_pos' : 0 < Real.exp 1 - 2 := sub_pos.mpr Real.exp_one_gt_two
private lemma three_sub_exp_pos : 0 < 3 - Real.exp 1 := sub_pos.mpr Real.exp_one_lt_three
private lemma exp_sq_sub_one_pos : 0 < Real.exp 1 ^ 2 - 1 := by
  nlinarith [Real.exp_one_gt_two]
private lemma exp_sq_sub_three_exp_add_one_pos' : 0 < Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1 := by
  nlinarith [Real.exp_one_gt_d9]
private lemma exp_sq_sub_two_exp_sub_one_pos : 0 < Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1 := by
  nlinarith [Real.exp_one_gt_d9]
private lemma exp_sq_sub_four_exp_add_five_pos : 0 < Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5 := by
  nlinarith [sq_nonneg (Real.exp 1 - 2)]
private lemma neg_exp_sq_add_four_exp_sub_one_pos : 0 < -Real.exp 1 ^ 2 + 4 * Real.exp 1 - 1 := by
  nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]
private lemma exp_sq_sub_two_exp_add_three_pos : 0 < Real.exp 1 ^ 2 - 2 * Real.exp 1 + 3 := by
  nlinarith [sq_nonneg (Real.exp 1 - 1)]

private lemma exp_one_poly_bounds :
    (271828 : ℝ) / 100000 < Real.exp 1 ∧ Real.exp 1 < 271829 / 100000 ∧
    (738904 : ℝ) / 100000 < Real.exp 1 ^ 2 ∧ Real.exp 1 ^ 2 < 738911 / 100000 ∧
    (200854 : ℝ) / 10000 < Real.exp 1 ^ 3 ∧ Real.exp 1 ^ 3 < 200858 / 10000 ∧
    (545979 : ℝ) / 10000 < Real.exp 1 ^ 4 ∧ Real.exp 1 ^ 4 < 545990 / 10000 := by
  have h1lo : (271828 : ℝ) / 100000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1hi : Real.exp 1 < 271829 / 100000 := by linarith [Real.exp_one_lt_d9]
  have h2lo : (738904 : ℝ) / 100000 < Real.exp 1 ^ 2 := by nlinarith
  have h2hi : Real.exp 1 ^ 2 < 738911 / 100000 := by nlinarith
  have h3lo : (200854 : ℝ) / 10000 < Real.exp 1 ^ 3 := by nlinarith
  have h3hi : Real.exp 1 ^ 3 < 200858 / 10000 := by nlinarith
  have h4lo : (545979 : ℝ) / 10000 < Real.exp 1 ^ 4 := by nlinarith
  have h4hi : Real.exp 1 ^ 4 < 545990 / 10000 := by nlinarith
  exact ⟨h1lo, h1hi, h2lo, h2hi, h3lo, h3hi, h4lo, h4hi⟩

private lemma highPadeA₁_eq :
    highPadeA₁ = (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2 := by
  rw [highPadeA₁_def]; field_simp [exp_sub_one_pos'.ne']; ring

private lemma highPadeC₁_eq :
    highPadeC₁ = (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 - 1) := by
  rw [highPadeC₁_def]; field_simp [exp_sub_one_pos'.ne']; ring

private lemma highPadeD₁_eq :
    highPadeD₁ = Real.exp 1 * (3 - Real.exp 1) / (Real.exp 1 - 1) := by
  rw [highPadeD₁_def, highPadeC₁_eq, highPadeA₁_eq]; field_simp [exp_sub_one_pos'.ne']; ring

private lemma highPadeD₂_eq :
    highPadeD₂ =
      (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) := by
  rw [highPadeD₂_def, highPadeC₂_def, highPadeA₂_def]
  field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']; ring

private lemma highPadeC₃_eq :
    highPadeC₃ =
      (-Real.exp 1 ^ 2 + 4 * Real.exp 1 - 1) / (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 3) := by
  rw [highPadeC₃_def]; congr 1 <;> ring

private lemma highPadeA₃_eq :
    highPadeA₃ = (3 - Real.exp 1) / (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 3) := by
  rw [highPadeA₃_def, highPadeC₃_eq,
    div_eq_div_iff exp_sq_sub_one_pos.ne' exp_sq_sub_two_exp_add_three_pos.ne',
    sub_mul, mul_assoc, mul_comm (Real.exp 1) (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 3),
    ← mul_assoc, div_mul_cancel₀ _ exp_sq_sub_two_exp_add_three_pos.ne', one_mul]
  ring

private lemma highPadeD₃_eq :
    highPadeD₃ = Real.exp 1 * (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) /
      (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 3) := by
  rw [highPadeD₃_def, highPadeC₃_eq, highPadeA₃_eq,
    eq_div_iff exp_sq_sub_two_exp_add_three_pos.ne']
  have hden := exp_sq_sub_two_exp_add_three_pos.ne'
  rw [add_mul, sub_mul, mul_right_comm _ _ (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 3),
    div_mul_cancel₀ _ hden, mul_right_comm _ _ (Real.exp 1 ^ 2 - 2 * Real.exp 1 + 3),
    div_mul_cancel₀ _ hden]
  ring

/-- Positivity of $a_1$. -/
theorem highPadeA₁_pos : 0 < highPadeA₁ :=
  highPadeA₁_eq ▸ div_pos exp_sq_sub_three_exp_add_one_pos' (sq_pos_of_pos exp_sub_one_pos')
/-- Positivity of $a_2$. -/
theorem highPadeA₂_pos : 0 < highPadeA₂ :=
  highPadeA₂_def ▸ div_pos three_sub_exp_pos
    (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos')
/-- Positivity of $a_3$. -/
theorem highPadeA₃_pos : 0 < highPadeA₃ :=
  highPadeA₃_eq ▸ div_pos three_sub_exp_pos exp_sq_sub_two_exp_add_three_pos

/-- Upper bound $a_1 < 1$. -/
theorem highPadeA₁_lt_one : highPadeA₁ < 1 := by
  rw [highPadeA₁_def]
  have hpos : 0 < Real.exp 1 / (Real.exp 1 - 1) ^ 2 :=
    div_pos (Real.exp_pos 1) (sq_pos_of_pos exp_sub_one_pos')
  linarith
/-- Upper bound $a_2 < 1$. -/
theorem highPadeA₂_lt_one : highPadeA₂ < 1 := by
  rw [highPadeA₂_def, div_lt_one (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos')]
  nlinarith [Real.exp_one_gt_d9]
/-- Upper bound $a_3 < 1$. -/
theorem highPadeA₃_lt_one : highPadeA₃ < 1 := by
  rw [highPadeA₃_eq, div_lt_one exp_sq_sub_two_exp_add_three_pos]
  nlinarith [Real.exp_one_gt_d9]

/-- Positivity of $c_1$. -/
theorem highPadeC₁_pos : 0 < highPadeC₁ :=
  highPadeC₁_eq ▸ div_pos exp_sq_sub_two_exp_sub_one_pos exp_sub_one_pos'
/-- Positivity of $c_2$. -/
theorem highPadeC₂_pos : 0 < highPadeC₂ :=
  highPadeC₂_def ▸ div_pos exp_sq_sub_four_exp_add_five_pos
    (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos')
/-- Positivity of $c_3$. -/
theorem highPadeC₃_pos : 0 < highPadeC₃ :=
  highPadeC₃_eq ▸ div_pos neg_exp_sq_add_four_exp_sub_one_pos exp_sq_sub_two_exp_add_three_pos

/-- Positivity of $d_1$. -/
theorem highPadeD₁_pos : 0 < highPadeD₁ :=
  highPadeD₁_eq ▸ div_pos (mul_pos (Real.exp_pos 1) three_sub_exp_pos) exp_sub_one_pos'
/-- Positivity of $d_2$. -/
theorem highPadeD₂_pos : 0 < highPadeD₂ :=
  highPadeD₂_eq ▸ div_pos exp_sq_sub_two_exp_sub_one_pos
    (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos')
/-- Positivity of $d_3$. -/
theorem highPadeD₃_pos : 0 < highPadeD₃ :=
  highPadeD₃_eq ▸ div_pos (mul_pos (Real.exp_pos 1) exp_sq_sub_two_exp_sub_one_pos)
    exp_sq_sub_two_exp_add_three_pos

/-! ### Higher-order Padé rational approximants and logarithmic inequalities -/

/-- Higher-order Padé lower-bound approximant $f_1(z) = \frac{z - 1 + a_1 (z - 1)^2}{c_1 z + d_1}$.
-/
noncomputable def highPadeApprox₁ (z : ℝ) : ℝ :=
  (z - 1 + highPadeA₁ * (z - 1) ^ 2) / (highPadeC₁ * z + highPadeD₁)

/-- Higher-order Padé upper-bound approximant $f_2(z) = \frac{z - 1 + a_2 (z - 1)^2}{c_2 z + d_2}$.
-/
noncomputable def highPadeApprox₂ (z : ℝ) : ℝ :=
  (z - 1 + highPadeA₂ * (z - 1) ^ 2) / (highPadeC₂ * z + highPadeD₂)

/-- Higher-order Padé upper-bound approximant $f_3(z) = \frac{z - 1 + a_3 (z - 1)^2}{c_3 z + d_3}$.
-/
noncomputable def highPadeApprox₃ (z : ℝ) : ℝ :=
  (z - 1 + highPadeA₃ * (z - 1) ^ 2) / (highPadeC₃ * z + highPadeD₃)

/-- Definitional unfolding of `highPadeApprox₁`. -/
theorem highPadeApprox₁_def :
    highPadeApprox₁ = fun z ↦ (z - 1 + highPadeA₁ * (z - 1) ^ 2) / (highPadeC₁ * z + highPadeD₁) :=
  by rfl
@[simp, grind =] theorem highPadeApprox₁_apply (z : ℝ) :
    highPadeApprox₁ z = (z - 1 + highPadeA₁ * (z - 1) ^ 2) / (highPadeC₁ * z + highPadeD₁) := by
  rfl
/-- Definitional unfolding of `highPadeApprox₂`. -/
theorem highPadeApprox₂_def :
    highPadeApprox₂ = fun z ↦ (z - 1 + highPadeA₂ * (z - 1) ^ 2) / (highPadeC₂ * z + highPadeD₂) :=
  by rfl
@[simp, grind =] theorem highPadeApprox₂_apply (z : ℝ) :
    highPadeApprox₂ z = (z - 1 + highPadeA₂ * (z - 1) ^ 2) / (highPadeC₂ * z + highPadeD₂) := by
  rfl
/-- Definitional unfolding of `highPadeApprox₃`. -/
theorem highPadeApprox₃_def :
    highPadeApprox₃ = fun z ↦ (z - 1 + highPadeA₃ * (z - 1) ^ 2) / (highPadeC₃ * z + highPadeD₃) :=
  by rfl
@[simp, grind =] theorem highPadeApprox₃_apply (z : ℝ) :
    highPadeApprox₃ z = (z - 1 + highPadeA₃ * (z - 1) ^ 2) / (highPadeC₃ * z + highPadeD₃) := by
  rfl

private lemma hasDerivAt_log_sub_highRat {a c d z : ℝ} (hz : 0 < z) (hc : 0 < c) (hd : 0 < d) :
    HasDerivAt (fun t ↦ Real.log t - (t - 1 + a * (t - 1) ^ 2) / (c * t + d))
      ((-a * c * z ^ 3 + (c ^ 2 - 2 * a * d) * z ^ 2 +
        (a * c + 2 * a * d - d - c + 2 * d * c) * z + d ^ 2) / (z * (c * z + d) ^ 2)) z := by
  have hcd : c * z + d ≠ 0 := (add_pos (mul_pos hc hz) hd).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ t - 1 + a * (t - 1) ^ 2) (1 + 2 * a * (z - 1)) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (z - 1)) z := by
      simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
    exact (h1.add (h2.const_mul a)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ c * t + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).add_const d
  refine ((Real.hasDerivAt_log hz.ne').sub (hnum.div hden hcd)).congr_deriv ?_
  field_simp [hz.ne', hcd]; ring

private lemma continuousOn_log_sub_highRat {a c d lo hi : ℝ}
    (hlo : 0 < lo) (hc : 0 < c) (hd : 0 < d) :
    ContinuousOn (fun t ↦ Real.log t - (t - 1 + a * (t - 1) ^ 2) / (c * t + d))
      (Set.Icc lo hi) := by
  refine (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc lo hi) ↦
    (hlo.trans_le ht.1).ne').sub ?_
  exact ((continuousOn_id.sub continuousOn_const).add
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))).div
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    fun t (ht : t ∈ Set.Icc lo hi) ↦ (add_pos (mul_pos hc (hlo.trans_le ht.1)) hd).ne'

private noncomputable def highPadeRoot₁ : ℝ :=
  highPadeD₁ ^ 2 / (highPadeA₁ * highPadeC₁ * Real.exp 1)
private noncomputable def highPadeRoot₂ : ℝ :=
  highPadeD₂ ^ 2 / (highPadeA₂ * highPadeC₂)
private noncomputable def highPadeRoot₃ : ℝ :=
  highPadeD₃ ^ 2 / (highPadeA₃ * highPadeC₃ * Real.exp 1 ^ 2)

private lemma highPadeRoot₁_gt_one : 1 < highPadeRoot₁ := by
  have hden : 0 < highPadeA₁ * highPadeC₁ * Real.exp 1 :=
    mul_pos (mul_pos highPadeA₁_pos highPadeC₁_pos) (Real.exp_pos 1)
  rw [highPadeRoot₁, one_lt_div hden, highPadeD₁_eq, highPadeA₁_eq, highPadeC₁_eq]
  have hid : (Real.exp 1 * (3 - Real.exp 1) / (Real.exp 1 - 1)) ^ 2 -
      (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2 *
        ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.exp 1 =
      Real.exp 1 * ((Real.exp 1 * (Real.exp 1 - 1) * (3 - Real.exp 1) ^ 2) -
        (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) * (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1)) /
        (Real.exp 1 - 1) ^ 3 := by
    field_simp [exp_sub_one_pos'.ne']
  rw [← sub_pos, hid]
  rcases exp_one_poly_bounds with ⟨_, _, _, _, _, _, _⟩
  refine div_pos (mul_pos (Real.exp_pos 1) ?_) (pow_pos exp_sub_one_pos' 3)
  ring_nf; linarith [exp_one_poly_bounds]

private lemma highPadeRoot₁_lt_exp : highPadeRoot₁ < Real.exp 1 := by
  have hden : 0 < highPadeA₁ * highPadeC₁ * Real.exp 1 :=
    mul_pos (mul_pos highPadeA₁_pos highPadeC₁_pos) (Real.exp_pos 1)
  rw [highPadeRoot₁, div_lt_iff₀ hden, highPadeD₁_eq, highPadeA₁_eq, highPadeC₁_eq]
  have hid : Real.exp 1 * ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2 *
      ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.exp 1) -
      (Real.exp 1 * (3 - Real.exp 1) / (Real.exp 1 - 1)) ^ 2 =
      Real.exp 1 ^ 2 * ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) *
        (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) -
        (Real.exp 1 - 1) * (3 - Real.exp 1) ^ 2) / (Real.exp 1 - 1) ^ 3 := by
    field_simp [exp_sub_one_pos'.ne']
  rw [← sub_pos, hid]
  refine div_pos (mul_pos (sq_pos_of_pos (Real.exp_pos 1)) ?_) (pow_pos exp_sub_one_pos' 3)
  ring_nf; linarith [exp_one_poly_bounds]

private lemma highPadeRoot₂_gt_one : 1 < highPadeRoot₂ := by
  have hden : 0 < highPadeA₂ * highPadeC₂ := mul_pos highPadeA₂_pos highPadeC₂_pos
  rw [highPadeRoot₂, one_lt_div hden, highPadeD₂_eq, highPadeA₂_def, highPadeC₂_def]
  have hid : ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) /
      (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) ^ 2 -
      (3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) *
        ((Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) =
      ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) ^ 2 -
        (3 - Real.exp 1) * (Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5)) /
        (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) ^ 2 := by
    field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']
  rw [← sub_pos, hid]
  refine div_pos ?_ (sq_pos_of_pos (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos'))
  ring_nf; linarith [exp_one_poly_bounds]

private lemma highPadeRoot₂_lt_exp : highPadeRoot₂ < Real.exp 1 := by
  have hden : 0 < highPadeA₂ * highPadeC₂ := mul_pos highPadeA₂_pos highPadeC₂_pos
  rw [highPadeRoot₂, div_lt_iff₀ hden, highPadeD₂_eq, highPadeA₂_def, highPadeC₂_def]
  have hid : Real.exp 1 * ((3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) *
      ((Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)))) -
      ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) /
        (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) ^ 2 =
      (Real.exp 1 * (3 - Real.exp 1) * (Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) -
        (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) ^ 2) /
        (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) ^ 2 := by
    field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']
  rw [← sub_pos, hid]
  refine div_pos ?_ (sq_pos_of_pos (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos'))
  ring_nf; linarith [exp_one_poly_bounds]

private lemma highPadeRoot₃_gt_one : 1 < highPadeRoot₃ := by
  have hden : 0 < highPadeA₃ * highPadeC₃ * Real.exp 1 ^ 2 :=
    mul_pos (mul_pos highPadeA₃_pos highPadeC₃_pos) (sq_pos_of_pos (Real.exp_pos 1))
  rw [highPadeRoot₃, one_lt_div hden, highPadeD₃_eq, highPadeA₃_eq, highPadeC₃_eq]
  have hid : ∀ e q : ℝ, q ≠ 0 →
      (e * (e ^ 2 - 2 * e - 1) / q) ^ 2 -
        (3 - e) / q * ((-e ^ 2 + 4 * e - 1) / q) * e ^ 2 =
      e ^ 2 * ((e ^ 2 - 2 * e - 1) ^ 2 - (3 - e) * (-e ^ 2 + 4 * e - 1)) / q ^ 2 := by
    intro e q hq; field_simp [hq]
  rw [← sub_pos, hid _ _ exp_sq_sub_two_exp_add_three_pos.ne']
  refine div_pos (mul_pos (sq_pos_of_pos (Real.exp_pos 1)) ?_)
    (sq_pos_of_pos exp_sq_sub_two_exp_add_three_pos)
  ring_nf; linarith [exp_one_poly_bounds]

private lemma highPadeRoot₃_lt_exp : highPadeRoot₃ < Real.exp 1 := by
  have hden : 0 < highPadeA₃ * highPadeC₃ * Real.exp 1 ^ 2 :=
    mul_pos (mul_pos highPadeA₃_pos highPadeC₃_pos) (sq_pos_of_pos (Real.exp_pos 1))
  rw [highPadeRoot₃, div_lt_iff₀ hden, highPadeD₃_eq, highPadeA₃_eq, highPadeC₃_eq]
  have hid : ∀ e q : ℝ, q ≠ 0 →
      e * ((3 - e) / q * ((-e ^ 2 + 4 * e - 1) / q) * e ^ 2) -
        (e * (e ^ 2 - 2 * e - 1) / q) ^ 2 =
      e ^ 2 * (e * (3 - e) * (-e ^ 2 + 4 * e - 1) - (e ^ 2 - 2 * e - 1) ^ 2) / q ^ 2 := by
    intro e q hq; field_simp [hq]
  rw [← sub_pos, hid _ _ exp_sq_sub_two_exp_add_three_pos.ne']
  refine div_pos (mul_pos (sq_pos_of_pos (Real.exp_pos 1)) ?_)
    (sq_pos_of_pos exp_sq_sub_two_exp_add_three_pos)
  ring_nf; linarith [exp_one_poly_bounds]

private lemma highPadePoly₁ (t : ℝ) :
    -highPadeA₁ * highPadeC₁ * t ^ 3 + (highPadeC₁ ^ 2 - 2 * highPadeA₁ * highPadeD₁) * t ^ 2 +
      (highPadeA₁ * highPadeC₁ + 2 * highPadeA₁ * highPadeD₁ - highPadeD₁ - highPadeC₁ +
        2 * highPadeD₁ * highPadeC₁) * t + highPadeD₁ ^ 2 =
      -highPadeA₁ * highPadeC₁ * (t - 1) * (t - highPadeRoot₁) * (t - Real.exp 1) := by
  have hden : 0 < highPadeA₁ * highPadeC₁ * Real.exp 1 :=
    mul_pos (mul_pos highPadeA₁_pos highPadeC₁_pos) (Real.exp_pos 1)
  have hr : highPadeA₁ * highPadeC₁ * Real.exp 1 * highPadeRoot₁ = highPadeD₁ ^ 2 :=
    mul_div_cancel₀ _ hden.ne'
  have hc1 : Real.exp 1 * (highPadeC₁ ^ 2 - 2 * highPadeA₁ * highPadeD₁) =
      Real.exp 1 * (highPadeA₁ * highPadeC₁ * (1 + Real.exp 1)) + highPadeD₁ ^ 2 := by
    rw [highPadeA₁_eq, highPadeC₁_eq, highPadeD₁_eq]
    field_simp [exp_sub_one_pos'.ne']; ring
  have hc2 : Real.exp 1 * (highPadeA₁ * highPadeC₁ + 2 * highPadeA₁ * highPadeD₁ -
        highPadeD₁ - highPadeC₁ + 2 * highPadeD₁ * highPadeC₁) =
      -(Real.exp 1 ^ 2 * highPadeA₁ * highPadeC₁ + (1 + Real.exp 1) * highPadeD₁ ^ 2) := by
    rw [highPadeA₁_eq, highPadeC₁_eq, highPadeD₁_eq]
    field_simp [exp_sub_one_pos'.ne']; ring
  apply mul_left_cancel₀ (Real.exp_pos 1).ne'
  linear_combination t ^ 2 * hc1 + t * hc2 +
    (t ^ 2 - (1 + Real.exp 1) * t + Real.exp 1) * hr.symm

private lemma highPadePoly₂ (t : ℝ) :
    -highPadeA₂ * highPadeC₂ * t ^ 3 + (highPadeC₂ ^ 2 - 2 * highPadeA₂ * highPadeD₂) * t ^ 2 +
      (highPadeA₂ * highPadeC₂ + 2 * highPadeA₂ * highPadeD₂ - highPadeD₂ - highPadeC₂ +
        2 * highPadeD₂ * highPadeC₂) * t + highPadeD₂ ^ 2 =
      -highPadeA₂ * highPadeC₂ * (t - 1) ^ 2 * (t - highPadeRoot₂) := by
  have hden : 0 < highPadeA₂ * highPadeC₂ := mul_pos highPadeA₂_pos highPadeC₂_pos
  have hr : highPadeA₂ * highPadeC₂ * highPadeRoot₂ = highPadeD₂ ^ 2 := mul_div_cancel₀ _ hden.ne'
  have hc1 : highPadeC₂ ^ 2 - 2 * highPadeA₂ * highPadeD₂ =
      2 * highPadeA₂ * highPadeC₂ + highPadeD₂ ^ 2 := by
    rw [highPadeA₂_def, highPadeC₂_def, highPadeD₂_eq]
    field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']; ring
  have hc2 : highPadeA₂ * highPadeC₂ + 2 * highPadeA₂ * highPadeD₂ - highPadeD₂ -
      highPadeC₂ + 2 * highPadeD₂ * highPadeC₂ =
      -(highPadeA₂ * highPadeC₂ + 2 * highPadeD₂ ^ 2) := by
    rw [highPadeA₂_def, highPadeC₂_def, highPadeD₂_eq]
    field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']; ring
  linear_combination t ^ 2 * hc1 + t * hc2 + (t - 1) ^ 2 * hr.symm

private lemma highPadePoly₃ (t : ℝ) :
    -highPadeA₃ * highPadeC₃ * t ^ 3 + (highPadeC₃ ^ 2 - 2 * highPadeA₃ * highPadeD₃) * t ^ 2 +
      (highPadeA₃ * highPadeC₃ + 2 * highPadeA₃ * highPadeD₃ - highPadeD₃ - highPadeC₃ +
        2 * highPadeD₃ * highPadeC₃) * t + highPadeD₃ ^ 2 =
      -highPadeA₃ * highPadeC₃ * (t - highPadeRoot₃) * (t - Real.exp 1) ^ 2 := by
  have hden : 0 < highPadeA₃ * highPadeC₃ * Real.exp 1 ^ 2 :=
    mul_pos (mul_pos highPadeA₃_pos highPadeC₃_pos) (sq_pos_of_pos (Real.exp_pos 1))
  have hr : highPadeA₃ * highPadeC₃ * Real.exp 1 ^ 2 * highPadeRoot₃ = highPadeD₃ ^ 2 :=
    mul_div_cancel₀ _ hden.ne'
  have hq := exp_sq_sub_two_exp_add_three_pos.ne'
  have hc1_gen : ∀ e q : ℝ, q = e ^ 2 - 2 * e + 3 → q ≠ 0 →
      e ^ 2 * (((-e ^ 2 + 4 * e - 1) / q) ^ 2 - 2 * ((3 - e) / q) * (e * (e ^ 2 - 2 * e - 1) / q)) =
        e ^ 2 * (2 * ((3 - e) / q) * ((-e ^ 2 + 4 * e - 1) / q) * e) +
          (e * (e ^ 2 - 2 * e - 1) / q) ^ 2 := by
    intro e q hq hq0; field_simp [hq0]; subst hq; ring
  have hc2_gen : ∀ e q : ℝ, q = e ^ 2 - 2 * e + 3 → q ≠ 0 →
      e ^ 2 * ((3 - e) / q * ((-e ^ 2 + 4 * e - 1) / q) +
        2 * ((3 - e) / q) * (e * (e ^ 2 - 2 * e - 1) / q) -
        e * (e ^ 2 - 2 * e - 1) / q - (-e ^ 2 + 4 * e - 1) / q +
        2 * (e * (e ^ 2 - 2 * e - 1) / q) * ((-e ^ 2 + 4 * e - 1) / q)) =
        -(e ^ 2 * ((3 - e) / q * ((-e ^ 2 + 4 * e - 1) / q) * e ^ 2) +
          2 * e * (e * (e ^ 2 - 2 * e - 1) / q) ^ 2) := by
    intro e q hq hq0; field_simp [hq0]; subst hq; ring
  have hc1 := highPadeA₃_eq ▸ highPadeC₃_eq ▸ highPadeD₃_eq ▸ hc1_gen (Real.exp 1) _ rfl hq
  have hc2 := highPadeA₃_eq ▸ highPadeC₃_eq ▸ highPadeD₃_eq ▸ hc2_gen (Real.exp 1) _ rfl hq
  apply mul_left_cancel₀ (sq_pos_of_pos (Real.exp_pos 1)).ne'
  linear_combination t ^ 2 * hc1 + t * hc2 + (t - Real.exp 1) ^ 2 * hr.symm

private lemma highPadeApprox₁_gt_log_Ioo {z : ℝ} (hz1 : 1 < z) (hze : z < Real.exp 1) :
    Real.log z < highPadeApprox₁ z := by
  let g : ℝ → ℝ := fun t ↦ Real.log t - highPadeApprox₁ t
  have hg_cont : ContinuousOn g (Set.Icc 1 (Real.exp 1)) := by
    simpa only [g, highPadeApprox₁_def] using
      continuousOn_log_sub_highRat zero_lt_one highPadeC₁_pos highPadeD₁_pos
  have hg_deriv : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt g
      ((-highPadeA₁ * highPadeC₁ * (t - 1) * (t - highPadeRoot₁) * (t - Real.exp 1)) /
        (t * (highPadeC₁ * t + highPadeD₁) ^ 2)) t := fun t ht ↦ by
    have hd := hasDerivAt_log_sub_highRat (a := highPadeA₁) (zero_lt_one.trans ht.1)
      highPadeC₁_pos highPadeD₁_pos
    simpa only [g, highPadeApprox₁_def, highPadePoly₁ t] using hd
  have hg1 : g 1 = 0 := by simp [g, highPadeApprox₁_apply]
  have hge : g (Real.exp 1) = 0 := by
    simp only [g, highPadeApprox₁_apply, Real.log_exp, highPadeD₁_def]
    have hden : highPadeC₁ * Real.exp 1 +
        (Real.exp 1 - 1 - highPadeC₁ * Real.exp 1 + highPadeA₁ * (Real.exp 1 - 1) ^ 2) =
        Real.exp 1 - 1 + highPadeA₁ * (Real.exp 1 - 1) ^ 2 := by ring
    have hpos_den : 0 < Real.exp 1 - 1 + highPadeA₁ * (Real.exp 1 - 1) ^ 2 :=
      add_pos exp_sub_one_pos' (mul_pos highPadeA₁_pos (sq_pos_of_pos exp_sub_one_pos'))
    rw [hden, div_self hpos_den.ne', sub_self]
  have hanti : StrictAntiOn g (Set.Icc 1 highPadeRoot₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 highPadeRoot₁)
      (hg_cont.mono (Set.Icc_subset_Icc_right highPadeRoot₁_lt_exp.le)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t ⟨ht.1, ht.2.trans highPadeRoot₁_lt_exp⟩).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₁_pos) highPadeC₁_pos)
            (sub_pos.mpr ht.1))
          (sub_neg.mpr ht.2))
        (sub_neg.mpr (ht.2.trans highPadeRoot₁_lt_exp)))
      (mul_pos (zero_lt_one.trans ht.1)
        (sq_pos_of_pos (add_pos (mul_pos highPadeC₁_pos (zero_lt_one.trans ht.1)) highPadeD₁_pos)))
  have hmono : StrictMonoOn g (Set.Icc highPadeRoot₁ (Real.exp 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc highPadeRoot₁ (Real.exp 1))
      (hg_cont.mono (Set.Icc_subset_Icc_left highPadeRoot₁_gt_one.le)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t ⟨highPadeRoot₁_gt_one.trans ht.1, ht.2⟩).deriv]
    exact div_pos
      (mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₁_pos) highPadeC₁_pos)
            (sub_pos.mpr (highPadeRoot₁_gt_one.trans ht.1)))
          (sub_pos.mpr ht.1))
        (sub_neg.mpr ht.2))
      (mul_pos (zero_lt_one.trans (highPadeRoot₁_gt_one.trans ht.1))
        (sq_pos_of_pos (add_pos (mul_pos highPadeC₁_pos
          (zero_lt_one.trans (highPadeRoot₁_gt_one.trans ht.1))) highPadeD₁_pos)))
  have hgz : g z < 0 := by
    rcases le_or_gt z highPadeRoot₁ with hzr | hzr
    · exact (hanti ⟨le_rfl, highPadeRoot₁_gt_one.le⟩ ⟨hz1.le, hzr⟩ hz1).trans_eq hg1
    · exact (hmono ⟨hzr.le, hze.le⟩ ⟨highPadeRoot₁_lt_exp.le, le_rfl⟩ hze).trans_eq hge
  exact sub_neg.mp hgz

private lemma highPadeApprox₂_lt_log_Ioo {z : ℝ} (hz1 : 1 < z) (hze : z < Real.exp 1) :
    highPadeApprox₂ z < Real.log z := by
  let g : ℝ → ℝ := fun t ↦ Real.log t - highPadeApprox₂ t
  have hg_cont : ContinuousOn g (Set.Icc 1 (Real.exp 1)) := by
    simpa only [g, highPadeApprox₂_def] using
      continuousOn_log_sub_highRat zero_lt_one highPadeC₂_pos highPadeD₂_pos
  have hg_deriv : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt g
      ((-highPadeA₂ * highPadeC₂ * (t - 1) ^ 2 * (t - highPadeRoot₂)) /
        (t * (highPadeC₂ * t + highPadeD₂) ^ 2)) t := fun t ht ↦ by
    have hd := hasDerivAt_log_sub_highRat (a := highPadeA₂) (zero_lt_one.trans ht.1)
      highPadeC₂_pos highPadeD₂_pos
    simpa only [g, highPadeApprox₂_def, highPadePoly₂ t] using hd
  have hg1 : g 1 = 0 := by simp [g, highPadeApprox₂_apply]
  have hge : g (Real.exp 1) = 0 := by
    simp only [g, highPadeApprox₂_apply, Real.log_exp, highPadeD₂_def]
    have hden : highPadeC₂ * Real.exp 1 +
        (Real.exp 1 - 1 - highPadeC₂ * Real.exp 1 + highPadeA₂ * (Real.exp 1 - 1) ^ 2) =
        Real.exp 1 - 1 + highPadeA₂ * (Real.exp 1 - 1) ^ 2 := by ring
    have hpos_den : 0 < Real.exp 1 - 1 + highPadeA₂ * (Real.exp 1 - 1) ^ 2 :=
      add_pos exp_sub_one_pos' (mul_pos highPadeA₂_pos (sq_pos_of_pos exp_sub_one_pos'))
    rw [hden, div_self hpos_den.ne', sub_self]
  have hmono : StrictMonoOn g (Set.Icc 1 highPadeRoot₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 highPadeRoot₂)
      (hg_cont.mono (Set.Icc_subset_Icc_right highPadeRoot₂_lt_exp.le)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t ⟨ht.1, ht.2.trans highPadeRoot₂_lt_exp⟩).deriv]
    exact div_pos
      (mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₂_pos)
          highPadeC₂_pos) (sq_pos_of_pos (sub_pos.mpr ht.1)))
        (sub_neg.mpr ht.2))
      (mul_pos (zero_lt_one.trans ht.1)
        (sq_pos_of_pos (add_pos (mul_pos highPadeC₂_pos (zero_lt_one.trans ht.1)) highPadeD₂_pos)))
  have hanti : StrictAntiOn g (Set.Icc highPadeRoot₂ (Real.exp 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc highPadeRoot₂ (Real.exp 1))
      (hg_cont.mono (Set.Icc_subset_Icc_left highPadeRoot₂_gt_one.le)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t ⟨highPadeRoot₂_gt_one.trans ht.1, ht.2⟩).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₂_pos)
          highPadeC₂_pos) (sq_pos_of_pos (sub_pos.mpr (highPadeRoot₂_gt_one.trans ht.1))))
        (sub_pos.mpr ht.1))
      (mul_pos (zero_lt_one.trans (highPadeRoot₂_gt_one.trans ht.1))
        (sq_pos_of_pos (add_pos (mul_pos highPadeC₂_pos
          (zero_lt_one.trans (highPadeRoot₂_gt_one.trans ht.1))) highPadeD₂_pos)))
  have hgz : 0 < g z := by
    rcases le_or_gt z highPadeRoot₂ with hzr | hzr
    · exact hg1 ▸ hmono ⟨le_rfl, highPadeRoot₂_gt_one.le⟩ ⟨hz1.le, hzr⟩ hz1
    · exact hge ▸ hanti ⟨hzr.le, hze.le⟩ ⟨highPadeRoot₂_lt_exp.le, le_rfl⟩ hze
  exact sub_pos.mp hgz

private lemma highPadeApprox₃_lt_log_Ioo {z : ℝ} (hz1 : 1 < z) (hze : z < Real.exp 1) :
    highPadeApprox₃ z < Real.log z := by
  let g : ℝ → ℝ := fun t ↦ Real.log t - highPadeApprox₃ t
  have hg_cont : ContinuousOn g (Set.Icc 1 (Real.exp 1)) := by
    simpa only [g, highPadeApprox₃_def] using
      continuousOn_log_sub_highRat zero_lt_one highPadeC₃_pos highPadeD₃_pos
  have hg_deriv : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt g
      ((-highPadeA₃ * highPadeC₃ * (t - highPadeRoot₃) * (t - Real.exp 1) ^ 2) /
        (t * (highPadeC₃ * t + highPadeD₃) ^ 2)) t := fun t ht ↦ by
    have hd := hasDerivAt_log_sub_highRat (a := highPadeA₃) (zero_lt_one.trans ht.1)
      highPadeC₃_pos highPadeD₃_pos
    simpa only [g, highPadeApprox₃_def, highPadePoly₃ t] using hd
  have hg1 : g 1 = 0 := by simp [g, highPadeApprox₃_apply]
  have hge : g (Real.exp 1) = 0 := by
    simp only [g, highPadeApprox₃_apply, Real.log_exp, highPadeD₃_def]
    have hden : highPadeC₃ * Real.exp 1 +
        (Real.exp 1 - 1 - highPadeC₃ * Real.exp 1 + highPadeA₃ * (Real.exp 1 - 1) ^ 2) =
        Real.exp 1 - 1 + highPadeA₃ * (Real.exp 1 - 1) ^ 2 := by ring
    have hpos_den : 0 < Real.exp 1 - 1 + highPadeA₃ * (Real.exp 1 - 1) ^ 2 :=
      add_pos exp_sub_one_pos' (mul_pos highPadeA₃_pos (sq_pos_of_pos exp_sub_one_pos'))
    rw [hden, div_self hpos_den.ne', sub_self]
  have hmono : StrictMonoOn g (Set.Icc 1 highPadeRoot₃) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 highPadeRoot₃)
      (hg_cont.mono (Set.Icc_subset_Icc_right highPadeRoot₃_lt_exp.le)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t ⟨ht.1, ht.2.trans highPadeRoot₃_lt_exp⟩).deriv]
    exact div_pos
      (mul_pos
        (mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₃_pos) highPadeC₃_pos)
          (sub_neg.mpr ht.2))
        (sq_pos_of_neg (sub_neg.mpr (ht.2.trans highPadeRoot₃_lt_exp))))
      (mul_pos (zero_lt_one.trans ht.1)
        (sq_pos_of_pos (add_pos (mul_pos highPadeC₃_pos (zero_lt_one.trans ht.1)) highPadeD₃_pos)))
  have hanti : StrictAntiOn g (Set.Icc highPadeRoot₃ (Real.exp 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc highPadeRoot₃ (Real.exp 1))
      (hg_cont.mono (Set.Icc_subset_Icc_left highPadeRoot₃_gt_one.le)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t ⟨highPadeRoot₃_gt_one.trans ht.1, ht.2⟩).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₃_pos) highPadeC₃_pos)
          (sub_pos.mpr ht.1))
        (sq_pos_of_neg (sub_neg.mpr ht.2)))
      (mul_pos (zero_lt_one.trans (highPadeRoot₃_gt_one.trans ht.1))
        (sq_pos_of_pos (add_pos (mul_pos highPadeC₃_pos
          (zero_lt_one.trans (highPadeRoot₃_gt_one.trans ht.1))) highPadeD₃_pos)))
  have hgz : 0 < g z := by
    rcases le_or_gt z highPadeRoot₃ with hzr | hzr
    · exact hg1 ▸ hmono ⟨le_rfl, highPadeRoot₃_gt_one.le⟩ ⟨hz1.le, hzr⟩ hz1
    · exact hge ▸ hanti ⟨hzr.le, hze.le⟩ ⟨highPadeRoot₃_lt_exp.le, le_rfl⟩ hze
  exact sub_pos.mp hgz

/-- Fundamental higher-order Padé inequalities on $(1, e)$:
$f_j(z) < \ln z < f_1(z)$ for $j = 2, 3$. -/
theorem highPadeApprox_ineq_Ioo {z : ℝ} (hz1 : 1 < z) (hze : z < Real.exp 1) :
    Real.log z < highPadeApprox₁ z ∧
    highPadeApprox₂ z < Real.log z ∧
    highPadeApprox₃ z < Real.log z :=
  ⟨highPadeApprox₁_gt_log_Ioo hz1 hze, highPadeApprox₂_lt_log_Ioo hz1 hze,
    highPadeApprox₃_lt_log_Ioo hz1 hze⟩

/-- Higher-order Padé upper bounds on $(0, 1)$: $\ln z < f_i(z)$ for $i = 1, 2, 3$. -/
theorem highPadeApprox_ineq_Ioo_zero_one {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Real.log z < highPadeApprox₁ z ∧
    Real.log z < highPadeApprox₂ z ∧
    Real.log z < highPadeApprox₃ z := by
  have h1 : Real.log z < highPadeApprox₁ z := by
    have hmono : StrictMonoOn (fun t ↦ Real.log t - highPadeApprox₁ t) (Set.Icc (z / 2) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (z / 2) 1)
        (by simpa only [highPadeApprox₁_def] using
          continuousOn_log_sub_highRat (half_pos hz0) highPadeC₁_pos highPadeD₁_pos) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := (half_pos hz0).trans ht.1
      have hd := hasDerivAt_log_sub_highRat (a := highPadeA₁) ht_pos highPadeC₁_pos highPadeD₁_pos
      simpa only [highPadeApprox₁_def, hd.deriv, highPadePoly₁ t] using
        div_pos
          (mul_pos_of_neg_of_neg
            (mul_neg_of_pos_of_neg
              (mul_pos_of_neg_of_neg
                (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₁_pos) highPadeC₁_pos)
                (sub_neg.mpr ht.2))
              (sub_neg.mpr (ht.2.trans highPadeRoot₁_gt_one)))
            (sub_neg.mpr (ht.2.trans (one_lt_two.trans Real.exp_one_gt_two))))
          (mul_pos ht_pos (sq_pos_of_pos (add_pos (mul_pos highPadeC₁_pos ht_pos) highPadeD₁_pos)))
    have hlt := hmono ⟨half_lt_self hz0 |>.le, hz1.le⟩ ⟨by linarith, le_rfl⟩ hz1
    have hg1 : Real.log 1 - highPadeApprox₁ 1 = 0 := by simp [highPadeApprox₁_apply]
    linarith
  have h2 : Real.log z < highPadeApprox₂ z := by
    have hmono : StrictMonoOn (fun t ↦ Real.log t - highPadeApprox₂ t) (Set.Icc (z / 2) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (z / 2) 1)
        (by simpa only [highPadeApprox₂_def] using
          continuousOn_log_sub_highRat (half_pos hz0) highPadeC₂_pos highPadeD₂_pos) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := (half_pos hz0).trans ht.1
      have hd := hasDerivAt_log_sub_highRat (a := highPadeA₂) ht_pos highPadeC₂_pos highPadeD₂_pos
      simpa only [highPadeApprox₂_def, hd.deriv, highPadePoly₂ t] using
        div_pos
          (mul_pos_of_neg_of_neg
            (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₂_pos)
              highPadeC₂_pos) (sq_pos_of_neg (sub_neg.mpr ht.2)))
            (sub_neg.mpr (ht.2.trans highPadeRoot₂_gt_one)))
          (mul_pos ht_pos (sq_pos_of_pos (add_pos (mul_pos highPadeC₂_pos ht_pos) highPadeD₂_pos)))
    have hlt := hmono ⟨half_lt_self hz0 |>.le, hz1.le⟩ ⟨by linarith, le_rfl⟩ hz1
    have hg1 : Real.log 1 - highPadeApprox₂ 1 = 0 := by simp [highPadeApprox₂_apply]
    linarith
  have h3 : Real.log z < highPadeApprox₃ z := by
    have hmono : StrictMonoOn (fun t ↦ Real.log t - highPadeApprox₃ t) (Set.Icc (z / 2) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (z / 2) 1)
        (by simpa only [highPadeApprox₃_def] using
          continuousOn_log_sub_highRat (half_pos hz0) highPadeC₃_pos highPadeD₃_pos) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := (half_pos hz0).trans ht.1
      have hd := hasDerivAt_log_sub_highRat (a := highPadeA₃) ht_pos highPadeC₃_pos highPadeD₃_pos
      simpa only [highPadeApprox₃_def, hd.deriv, highPadePoly₃ t] using
        div_pos
          (mul_pos
            (mul_pos_of_neg_of_neg
              (mul_neg_of_neg_of_pos (neg_lt_zero.mpr highPadeA₃_pos) highPadeC₃_pos)
              (sub_neg.mpr (ht.2.trans highPadeRoot₃_gt_one)))
            (sq_pos_of_neg (sub_neg.mpr (ht.2.trans (one_lt_two.trans Real.exp_one_gt_two)))))
          (mul_pos ht_pos (sq_pos_of_pos (add_pos (mul_pos highPadeC₃_pos ht_pos) highPadeD₃_pos)))
    have hlt := hmono ⟨half_lt_self hz0 |>.le, hz1.le⟩ ⟨by linarith, le_rfl⟩ hz1
    have hg1 : Real.log 1 - highPadeApprox₃ 1 = 0 := by simp [highPadeApprox₃_apply]
    linarith
  exact ⟨h1, h2, h3⟩

private lemma hasDerivAt_highRat_div_id {a c d z : ℝ} (hz : 0 < z) (hc : 0 < c) (hd : 0 < d) :
    HasDerivAt (fun t ↦ ((t - 1 + a * (t - 1) ^ 2) / (c * t + d)) / t)
      (((a * d - (1 - 2 * a) * c) * z ^ 2 + 2 * (1 - a) * c * z + (1 - a) * d) /
        (z * (c * z + d)) ^ 2) z := by
  have hcd : c * z + d ≠ 0 := (add_pos (mul_pos hc hz) hd).ne'
  have hden : z * (c * z + d) ≠ 0 := mul_ne_zero hz.ne' hcd
  have hnum : HasDerivAt (fun t : ℝ ↦ t - 1 + a * (t - 1) ^ 2) (1 + 2 * a * (z - 1)) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (z - 1)) z := by
      simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
    exact (h1.add (h2.const_mul a)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun t : ℝ ↦ t * (c * t + d)) (2 * c * z + d) z :=
    ((hasDerivAt_id z).mul (((hasDerivAt_id z).const_mul c).add_const d)).congr_deriv
      (by simp only [id_eq]; ring)
  have hdiv : HasDerivAt (fun t ↦ (t - 1 + a * (t - 1) ^ 2) / (t * (c * t + d)))
      (((a * d - (1 - 2 * a) * c) * z ^ 2 + 2 * (1 - a) * c * z + (1 - a) * d) /
        (z * (c * z + d)) ^ 2) z := by
    refine (hnum.div hden_d hden).congr_deriv ?_; ring
  exact hdiv.congr_of_eventuallyEq (.of_forall fun t ↦ by dsimp only; rw [div_div, mul_comm t])

private lemma highRat_div_z_strictMonoOn {a c d : ℝ} (ha : a < 1) (hc : 0 < c) (hd : 0 < d)
    (hA : a * d - (1 - 2 * a) * c < 0)
    (hQe : 0 ≤ (a * d - (1 - 2 * a) * c) * Real.exp 1 ^ 2 + 2 * (1 - a) * c * Real.exp 1 +
      (1 - a) * d) :
    StrictMonoOn (fun z ↦ ((z - 1 + a * (z - 1) ^ 2) / (c * z + d)) / z)
      (Set.Ioc 0 (Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.exp 1))
    ((((continuousOn_id.sub continuousOn_const).add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))).div
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun t (ht : t ∈ Set.Ioc 0 (Real.exp 1)) ↦ (add_pos (mul_pos hc ht.1) hd).ne').div
      continuousOn_id fun _ (ht : _ ∈ Set.Ioc 0 (Real.exp 1)) ↦ ht.1.ne') fun z hz ↦ ?_
  rw [interior_Ioc] at hz
  rw [(hasDerivAt_highRat_div_id hz.1 hc hd).deriv]
  set A := a * d - (1 - 2 * a) * c
  set B := 2 * (1 - a) * c
  set C := (1 - a) * d
  have hid : A * z ^ 2 + B * z + C =
      (z / Real.exp 1) * (A * Real.exp 1 ^ 2 + B * Real.exp 1 + C) +
      (1 - z / Real.exp 1) * C + (-A) * z * (Real.exp 1 - z) := by
    field_simp [(Real.exp_pos 1).ne']; ring
  have hC : 0 < C := mul_pos (sub_pos.mpr ha) hd
  have h1 : 0 ≤ (z / Real.exp 1) * (A * Real.exp 1 ^ 2 + B * Real.exp 1 + C) :=
    mul_nonneg (div_nonneg hz.1.le (Real.exp_pos 1).le) hQe
  have h2 : 0 < (1 - z / Real.exp 1) * C :=
    mul_pos (sub_pos.mpr ((div_lt_one (Real.exp_pos 1)).mpr hz.2)) hC
  have h3 : 0 ≤ (-A) * z * (Real.exp 1 - z) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hA.le) hz.1.le) (sub_nonneg.mpr hz.2.le)
  exact div_pos (by linarith) (sq_pos_of_pos (mul_pos hz.1 (add_pos (mul_pos hc hz.1) hd)))

/-- $z \mapsto f_1(z) / z$ is strictly increasing on $(0, e]$. -/
theorem highPadeApprox₁_div_z_strictMonoOn :
    StrictMonoOn (fun z ↦ highPadeApprox₁ z / z) (Set.Ioc 0 (Real.exp 1)) := by
  simp_rw [highPadeApprox₁_def]
  refine highRat_div_z_strictMonoOn highPadeA₁_lt_one highPadeC₁_pos highPadeD₁_pos ?_ ?_
  · rw [highPadeA₁_eq, highPadeC₁_eq, highPadeD₁_eq]
    have hid : (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2 *
        (Real.exp 1 * (3 - Real.exp 1) / (Real.exp 1 - 1)) -
        (1 - 2 * ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2)) *
          ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) =
        ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) * (Real.exp 1 * (3 - Real.exp 1)) -
          ((Real.exp 1 - 1) ^ 2 - 2 * (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1)) *
            (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1)) / (Real.exp 1 - 1) ^ 3 := by
      field_simp [exp_sub_one_pos'.ne']
    rw [hid]
    refine div_neg_of_neg_of_pos ?_ (pow_pos exp_sub_one_pos' 3)
    ring_nf; linarith [exp_one_poly_bounds]
  · rw [highPadeA₁_eq, highPadeC₁_eq, highPadeD₁_eq]
    have hid : ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2 *
        (Real.exp 1 * (3 - Real.exp 1) / (Real.exp 1 - 1)) -
        (1 - 2 * ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2)) *
          ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 - 1))) * Real.exp 1 ^ 2 +
        2 * (1 - (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2) *
          ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.exp 1 +
        (1 - (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2) *
          (Real.exp 1 * (3 - Real.exp 1) / (Real.exp 1 - 1)) = 0 := by
      field_simp [exp_sub_one_pos'.ne']; ring
    linarith

/-- $z \mapsto f_2(z) / z$ is strictly increasing on $(0, e]$. -/
theorem highPadeApprox₂_div_z_strictMonoOn :
    StrictMonoOn (fun z ↦ highPadeApprox₂ z / z) (Set.Ioc 0 (Real.exp 1)) := by
  simp_rw [highPadeApprox₂_def]
  refine highRat_div_z_strictMonoOn highPadeA₂_lt_one highPadeC₂_pos highPadeD₂_pos ?_ ?_
  · rw [highPadeA₂_def, highPadeC₂_def, highPadeD₂_eq]
    have hid : (3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) *
        ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) -
        (1 - 2 * ((3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)))) *
          ((Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) =
        ((3 - Real.exp 1) * (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) -
          (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2) - 2 * (3 - Real.exp 1)) *
            (Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5)) /
          (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) ^ 2 := by
      field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']
    rw [hid]
    refine div_neg_of_neg_of_pos ?_
      (sq_pos_of_pos (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos'))
    ring_nf; linarith [exp_one_poly_bounds]
  · rw [highPadeA₂_def, highPadeC₂_def, highPadeD₂_eq]
    have hid : ((3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) *
        ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) -
        (1 - 2 * ((3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)))) *
          ((Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)))) *
        Real.exp 1 ^ 2 +
        2 * (1 - (3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) *
          ((Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) *
          Real.exp 1 +
        (1 - (3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) *
          ((Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2))) =
        (Real.exp 1 - 1) * (-2 * Real.exp 1 ^ 3 + 9 * Real.exp 1 ^ 2 - 10 * Real.exp 1 + 1) /
          (4 * (Real.exp 1 - 2) ^ 2) := by
      field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']; ring
    rw [hid]
    refine div_nonneg (mul_nonneg exp_sub_one_pos'.le ?_)
      (mul_nonneg (by norm_num) (sq_nonneg _))
    linarith [exp_one_poly_bounds]

/-- $z \mapsto f_3(z) / z$ is strictly increasing on $(0, e]$. -/
theorem highPadeApprox₃_div_z_strictMonoOn :
    StrictMonoOn (fun z ↦ highPadeApprox₃ z / z) (Set.Ioc 0 (Real.exp 1)) := by
  simp_rw [highPadeApprox₃_def]
  refine highRat_div_z_strictMonoOn highPadeA₃_lt_one highPadeC₃_pos highPadeD₃_pos ?_ ?_
  · rw [highPadeA₃_eq, highPadeC₃_eq, highPadeD₃_eq]
    have hid : ∀ e q : ℝ, q ≠ 0 →
        (3 - e) / q * (e * (e ^ 2 - 2 * e - 1) / q) -
          (1 - 2 * ((3 - e) / q)) * ((-e ^ 2 + 4 * e - 1) / q) =
        ((3 - e) * e * (e ^ 2 - 2 * e - 1) -
          (q - 2 * (3 - e)) * (-e ^ 2 + 4 * e - 1)) / q ^ 2 := by
      intro e q hq0; field_simp [hq0]
    rw [hid _ _ exp_sq_sub_two_exp_add_three_pos.ne']
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos exp_sq_sub_two_exp_add_three_pos)
    ring_nf; linarith [exp_one_poly_bounds]
  · rw [highPadeA₃_eq, highPadeC₃_eq, highPadeD₃_eq]
    have hid : ∀ e q : ℝ, q = e ^ 2 - 2 * e + 3 → q ≠ 0 →
        ((3 - e) / q * (e * (e ^ 2 - 2 * e - 1) / q) -
          (1 - 2 * ((3 - e) / q)) * ((-e ^ 2 + 4 * e - 1) / q)) * e ^ 2 +
          2 * (1 - (3 - e) / q) * ((-e ^ 2 + 4 * e - 1) / q) * e +
          (1 - (3 - e) / q) * (e * (e ^ 2 - 2 * e - 1) / q) = 0 := by
      intro e q hq hq0; field_simp [hq0]; subst hq; ring
    linarith [hid (Real.exp 1) _ rfl exp_sq_sub_two_exp_add_three_pos.ne']

/-! ### Explicit higher-order Padé bounds $\tilde{z}_1, \tilde{z}_2, \tilde{z}_3$ -/

/-- Discriminant $(1 - d Y)^2 - 4 Y (c - a(d + c))$ in the higher-order Padé bounds. -/
noncomputable def highPadeDisc (a c d Y : ℝ) : ℝ :=
  (1 - d * Y) ^ 2 - 4 * Y * (c - a * (d + c))

/-- Definitional unfolding of `highPadeDisc`. -/
theorem highPadeDisc_def :
    highPadeDisc = fun a c d Y ↦ (1 - d * Y) ^ 2 - 4 * Y * (c - a * (d + c)) := by rfl
@[simp, grind =] theorem highPadeDisc_apply (a c d Y : ℝ) :
    highPadeDisc a c d Y = (1 - d * Y) ^ 2 - 4 * Y * (c - a * (d + c)) := by rfl

/-- Explicit higher-order Padé lower bound $\tilde{z}_1(Y)$ as printed in the source. -/
noncomputable def highPadeLowerBound (Y : ℝ) : ℝ :=
  (1 - 2 * highPadeA₁ - highPadeD₁ * Y -
    Real.sqrt (highPadeDisc highPadeA₁ highPadeC₁ highPadeD₁ Y)) /
    (2 * (highPadeC₁ * Y - highPadeA₁))

/-- Explicit higher-order Padé upper bound $\tilde{z}_2(Y)$ as printed in the source. -/
noncomputable def highPadeUpperBound₂ (Y : ℝ) : ℝ :=
  (1 - 2 * highPadeA₂ - highPadeD₂ * Y -
    Real.sqrt (highPadeDisc highPadeA₂ highPadeC₂ highPadeD₂ Y)) /
    (2 * (highPadeC₂ * Y - highPadeA₂))

/-- Explicit higher-order Padé upper bound $\tilde{z}_3(Y)$ as printed in the source. -/
noncomputable def highPadeUpperBound₃ (Y : ℝ) : ℝ :=
  (1 - 2 * highPadeA₃ - highPadeD₃ * Y -
    Real.sqrt (highPadeDisc highPadeA₃ highPadeC₃ highPadeD₃ Y)) /
    (2 * (highPadeC₃ * Y - highPadeA₃))

/-- Rationalized higher-order Padé lower bound $\tilde{z}_1^{\mathrm{reg}}(Y)$ without removable
singularity at $c_1 Y = a_1$. -/
noncomputable def highPadeLowerBoundReg (Y : ℝ) : ℝ :=
  2 * (1 - highPadeA₁) /
    (1 - 2 * highPadeA₁ - highPadeD₁ * Y +
      Real.sqrt (highPadeDisc highPadeA₁ highPadeC₁ highPadeD₁ Y))

/-- Rationalized higher-order Padé upper bound $\tilde{z}_2^{\mathrm{reg}}(Y)$ without removable
singularity at $c_2 Y = a_2$. -/
noncomputable def highPadeUpperBound₂Reg (Y : ℝ) : ℝ :=
  2 * (1 - highPadeA₂) /
    (1 - 2 * highPadeA₂ - highPadeD₂ * Y +
      Real.sqrt (highPadeDisc highPadeA₂ highPadeC₂ highPadeD₂ Y))

/-- Rationalized higher-order Padé upper bound $\tilde{z}_3^{\mathrm{reg}}(Y)$ without removable
singularity at $c_3 Y = a_3$. -/
noncomputable def highPadeUpperBound₃Reg (Y : ℝ) : ℝ :=
  2 * (1 - highPadeA₃) /
    (1 - 2 * highPadeA₃ - highPadeD₃ * Y +
      Real.sqrt (highPadeDisc highPadeA₃ highPadeC₃ highPadeD₃ Y))

@[simp, grind =] theorem highPadeLowerBound_apply (Y : ℝ) :
    highPadeLowerBound Y = (1 - 2 * highPadeA₁ - highPadeD₁ * Y -
      Real.sqrt (highPadeDisc highPadeA₁ highPadeC₁ highPadeD₁ Y)) /
      (2 * (highPadeC₁ * Y - highPadeA₁)) := by rfl
@[simp, grind =] theorem highPadeUpperBound₂_apply (Y : ℝ) :
    highPadeUpperBound₂ Y = (1 - 2 * highPadeA₂ - highPadeD₂ * Y -
      Real.sqrt (highPadeDisc highPadeA₂ highPadeC₂ highPadeD₂ Y)) /
      (2 * (highPadeC₂ * Y - highPadeA₂)) := by rfl
@[simp, grind =] theorem highPadeUpperBound₃_apply (Y : ℝ) :
    highPadeUpperBound₃ Y = (1 - 2 * highPadeA₃ - highPadeD₃ * Y -
      Real.sqrt (highPadeDisc highPadeA₃ highPadeC₃ highPadeD₃ Y)) /
      (2 * (highPadeC₃ * Y - highPadeA₃)) := by rfl
@[simp, grind =] theorem highPadeLowerBoundReg_apply (Y : ℝ) :
    highPadeLowerBoundReg Y = 2 * (1 - highPadeA₁) /
      (1 - 2 * highPadeA₁ - highPadeD₁ * Y +
        Real.sqrt (highPadeDisc highPadeA₁ highPadeC₁ highPadeD₁ Y)) := by rfl
@[simp, grind =] theorem highPadeUpperBound₂Reg_apply (Y : ℝ) :
    highPadeUpperBound₂Reg Y = 2 * (1 - highPadeA₂) /
      (1 - 2 * highPadeA₂ - highPadeD₂ * Y +
        Real.sqrt (highPadeDisc highPadeA₂ highPadeC₂ highPadeD₂ Y)) := by rfl
@[simp, grind =] theorem highPadeUpperBound₃Reg_apply (Y : ℝ) :
    highPadeUpperBound₃Reg Y = 2 * (1 - highPadeA₃) /
      (1 - 2 * highPadeA₃ - highPadeD₃ * Y +
        Real.sqrt (highPadeDisc highPadeA₃ highPadeC₃ highPadeD₃ Y)) := by rfl

private lemma highPadeDisc_sub_exp_sq {a c d Y : ℝ}
    (hd : d = Real.exp 1 - 1 - c * Real.exp 1 + a * (Real.exp 1 - 1) ^ 2) :
    highPadeDisc a c d Y - (2 * (1 - a) / Real.exp 1 - (1 - 2 * a - d * Y)) ^ 2 =
      4 * (1 - a) * (Real.exp 1 - 1) * (1 + a * (Real.exp 1 - 1)) / Real.exp 1 *
        (Real.exp (-1) - Y) := by
  rw [highPadeDisc_apply, hd, Real.exp_neg]
  field_simp [(Real.exp_pos 1).ne']; ring

private lemma highPadeDisc_pos_of_lt_exp_neg_one {a c d Y : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hd : d = Real.exp 1 - 1 - c * Real.exp 1 + a * (Real.exp 1 - 1) ^ 2)
    (hYe : Y < Real.exp (-1)) :
    0 < highPadeDisc a c d Y := by
  have h1 : 0 < 1 + a * (Real.exp 1 - 1) := by positivity [exp_sub_one_pos']
  have h2 : 0 < 4 * (1 - a) * (Real.exp 1 - 1) * (1 + a * (Real.exp 1 - 1)) / Real.exp 1 *
      (Real.exp (-1) - Y) :=
    mul_pos (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha1))
      exp_sub_one_pos') h1) (Real.exp_pos 1)) (sub_pos.mpr hYe)
  linarith [highPadeDisc_sub_exp_sq (a := a) (c := c) (Y := Y) hd,
    sq_nonneg (2 * (1 - a) / Real.exp 1 - (1 - 2 * a - d * Y))]

private lemma highPade_lin_pos_of_le_exp_neg_one {a c d Y : ℝ}
    (hd_pos : 0 < d)
    (hd : d = Real.exp 1 - 1 - c * Real.exp 1 + a * (Real.exp 1 - 1) ^ 2)
    (h1a : a * (Real.exp 1 ^ 2 + 1) < 1 + c * Real.exp 1)
    (hYe : Y ≤ Real.exp (-1)) :
    0 < 1 - 2 * a - d * Y := by
  have hdY : d * Y ≤ d * Real.exp (-1) := mul_le_mul_of_nonneg_left hYe hd_pos.le
  have hat_e : 0 < 1 - 2 * a - d * Real.exp (-1) := by
    rw [hd, Real.exp_neg]
    have hid : 1 - 2 * a - (Real.exp 1 - 1 - c * Real.exp 1 + a * (Real.exp 1 - 1) ^ 2) *
        (Real.exp 1)⁻¹ = (1 + c * Real.exp 1 - a * (Real.exp 1 ^ 2 + 1)) / Real.exp 1 := by
      field_simp [(Real.exp_pos 1).ne']; ring
    rw [hid]; exact div_pos (sub_pos.mpr h1a) (Real.exp_pos 1)
  linarith

private lemma highPadeReg_bounds_and_eq {a c d Y : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c) (hd_pos : 0 < d)
    (hd : d = Real.exp 1 - 1 - c * Real.exp 1 + a * (Real.exp 1 - 1) ^ 2)
    (h1a : a * (Real.exp 1 ^ 2 + 1) < 1 + c * Real.exp 1)
    (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    let z := 2 * (1 - a) / (1 - 2 * a - d * Y + Real.sqrt (highPadeDisc a c d Y))
    1 < z ∧ z < Real.exp 1 ∧ ((z - 1 + a * (z - 1) ^ 2) / (c * z + d)) / z = Y := by
  intro z
  have hΔ_pos := highPadeDisc_pos_of_lt_exp_neg_one ha0 ha1 hd hYe
  have hlin_pos := highPade_lin_pos_of_le_exp_neg_one hd_pos hd h1a hYe.le
  have hden_pos : 0 < 1 - 2 * a - d * Y + Real.sqrt (highPadeDisc a c d Y) :=
    add_pos hlin_pos (Real.sqrt_pos.mpr hΔ_pos)
  have hz_gt1 : 1 < z := by
    dsimp only [z]; rw [one_lt_div hden_pos]
    have hsqrt_lt : Real.sqrt (highPadeDisc a c d Y) < 1 + d * Y := by
      rw [Real.sqrt_lt' (by positivity)]
      have hdiff : (1 + d * Y) ^ 2 - highPadeDisc a c d Y = 4 * Y * (1 - a) * (c + d) := by
        rw [highPadeDisc_apply]; ring
      linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hY0) (sub_pos.mpr ha1))
        (add_pos hc hd_pos)]
    linarith
  have hz_lte : z < Real.exp 1 := by
    dsimp only [z]; rw [div_lt_iff₀ hden_pos]
    have h1 : 0 < 1 + a * (Real.exp 1 - 1) := by positivity [exp_sub_one_pos']
    have h2 : 0 < 4 * (1 - a) * (Real.exp 1 - 1) * (1 + a * (Real.exp 1 - 1)) / Real.exp 1 *
        (Real.exp (-1) - Y) :=
      mul_pos (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha1))
        exp_sub_one_pos') h1) (Real.exp_pos 1)) (sub_pos.mpr hYe)
    have hsq_lt : (2 * (1 - a) / Real.exp 1 - (1 - 2 * a - d * Y)) ^ 2 < highPadeDisc a c d Y := by
      linarith [highPadeDisc_sub_exp_sq (a := a) (c := c) (Y := Y) hd]
    have hlt_sqrt : 2 * (1 - a) / Real.exp 1 - (1 - 2 * a - d * Y) <
        Real.sqrt (highPadeDisc a c d Y) := Real.lt_sqrt_of_sq_lt hsq_lt
    have hmul := mul_lt_mul_of_pos_left (by linarith :
      2 * (1 - a) / Real.exp 1 < 1 - 2 * a - d * Y + Real.sqrt (highPadeDisc a c d Y))
      (Real.exp_pos 1)
    rwa [mul_div_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
  have heq : ((z - 1 + a * (z - 1) ^ 2) / (c * z + d)) / z = Y := by
    have hz_pos : 0 < z := zero_lt_one.trans hz_gt1
    have hczd : c * z + d ≠ 0 := (add_pos (mul_pos hc hz_pos) hd_pos).ne'
    have hquad_gen : ∀ S : ℝ, S ^ 2 = (1 - d * Y) ^ 2 - 4 * Y * (c - a * (d + c)) →
        1 - 2 * a - d * Y + S ≠ 0 →
        (c * Y - a) * (2 * (1 - a) / (1 - 2 * a - d * Y + S)) ^ 2 -
          (1 - 2 * a - d * Y) * (2 * (1 - a) / (1 - 2 * a - d * Y + S)) + (1 - a) = 0 := by
      intro S hS hdenS
      set D : ℝ := 1 - 2 * a - d * Y + S
      have hD : D ≠ 0 := hdenS
      apply mul_right_cancel₀ (pow_ne_zero 2 hD)
      have hclear : ((c * Y - a) * (2 * (1 - a) / D) ^ 2 -
          (1 - 2 * a - d * Y) * (2 * (1 - a) / D) + (1 - a)) * D ^ 2 =
          (c * Y - a) * (2 * (1 - a)) ^ 2 -
          (1 - 2 * a - d * Y) * (2 * (1 - a)) * D +
          (1 - a) * D ^ 2 := by
        field_simp [hD]
      rw [hclear, zero_mul]
      dsimp only [D]
      linear_combination (1 - a) * hS
    have hquad := hquad_gen _ (Real.sq_sqrt hΔ_pos.le) hden_pos.ne'
    have hid : z - 1 + a * (z - 1) ^ 2 = Y * (z * (c * z + d)) := by
      change (c * Y - a) * z ^ 2 - (1 - 2 * a - d * Y) * z + (1 - a) = 0 at hquad
      linarith
    rw [hid]; field_simp [hz_pos.ne', hczd]
  exact ⟨hz_gt1, hz_lte, heq⟩

private lemma highPade_eq_reg_of_ne {a c d Y : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hd_pos : 0 < d)
    (hd : d = Real.exp 1 - 1 - c * Real.exp 1 + a * (Real.exp 1 - 1) ^ 2)
    (h1a : a * (Real.exp 1 ^ 2 + 1) < 1 + c * Real.exp 1)
    (hYe : Y ≤ Real.exp (-1)) (hne : c * Y ≠ a) :
    (1 - 2 * a - d * Y - Real.sqrt (highPadeDisc a c d Y)) / (2 * (c * Y - a)) =
      2 * (1 - a) / (1 - 2 * a - d * Y + Real.sqrt (highPadeDisc a c d Y)) := by
  have hΔ_nn : 0 ≤ highPadeDisc a c d Y := by
    have h1 : 0 < 1 + a * (Real.exp 1 - 1) := by positivity [exp_sub_one_pos']
    have h2 : 0 ≤ 4 * (1 - a) * (Real.exp 1 - 1) * (1 + a * (Real.exp 1 - 1)) / Real.exp 1 *
        (Real.exp (-1) - Y) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (sub_nonneg.mpr ha1.le))
        exp_sub_one_pos'.le) h1.le) (Real.exp_pos 1).le) (sub_nonneg.mpr hYe)
    linarith [highPadeDisc_sub_exp_sq (a := a) (c := c) (Y := Y) hd,
      sq_nonneg (2 * (1 - a) / Real.exp 1 - (1 - 2 * a - d * Y))]
  have hlin_pos := highPade_lin_pos_of_le_exp_neg_one hd_pos hd h1a hYe
  have hden_pos : 0 < 1 - 2 * a - d * Y + Real.sqrt (highPadeDisc a c d Y) :=
    add_pos_of_pos_of_nonneg hlin_pos (Real.sqrt_nonneg _)
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)) hden_pos.ne']
  have hsq : Real.sqrt (highPadeDisc a c d Y) ^ 2 =
      (1 - d * Y) ^ 2 - 4 * Y * (c - a * (d + c)) := Real.sq_sqrt hΔ_nn
  linear_combination -hsq

private lemma highPade_cond1 :
    highPadeA₁ * (Real.exp 1 ^ 2 + 1) < 1 + highPadeC₁ * Real.exp 1 := by
  rw [highPadeA₁_eq, highPadeC₁_eq, ← sub_pos]
  have hid : 1 + (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / (Real.exp 1 - 1) * Real.exp 1 -
      (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 - 1) ^ 2 * (Real.exp 1 ^ 2 + 1) =
      2 * Real.exp 1 / (Real.exp 1 - 1) ^ 2 := by
    field_simp [exp_sub_one_pos'.ne']; ring
  rw [hid]; exact div_pos (mul_pos two_pos (Real.exp_pos 1)) (sq_pos_of_pos exp_sub_one_pos')

private lemma highPade_cond2 :
    highPadeA₂ * (Real.exp 1 ^ 2 + 1) < 1 + highPadeC₂ * Real.exp 1 := by
  rw [highPadeA₂_def, highPadeC₂_def, ← sub_pos]
  have hid : 1 + (Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5) /
      (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) * Real.exp 1 -
      (3 - Real.exp 1) / (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) * (Real.exp 1 ^ 2 + 1) =
      (2 * Real.exp 1 ^ 3 - 5 * Real.exp 1 ^ 2 + 1) /
        (2 * (Real.exp 1 - 1) * (Real.exp 1 - 2)) := by
    field_simp [exp_sub_one_pos'.ne', exp_sub_two_pos'.ne']; ring
  rw [hid]; refine div_pos ?_ (mul_pos (mul_pos two_pos exp_sub_one_pos') exp_sub_two_pos')
  linarith [exp_one_poly_bounds]

private lemma highPade_cond3 :
    highPadeA₃ * (Real.exp 1 ^ 2 + 1) < 1 + highPadeC₃ * Real.exp 1 := by
  rw [highPadeA₃_eq, highPadeC₃_eq, ← sub_pos]
  have hid : ∀ e q : ℝ, q = e ^ 2 - 2 * e + 3 → q ≠ 0 →
      1 + (-e ^ 2 + 4 * e - 1) / q * e - (3 - e) / q * (e ^ 2 + 1) = 2 * e * (e - 1) / q := by
    intro e q hq hq0; field_simp [hq0]; subst hq; ring
  rw [hid (Real.exp 1) _ rfl exp_sq_sub_two_exp_add_three_pos.ne']
  exact div_pos (mul_pos (mul_pos two_pos (Real.exp_pos 1)) exp_sub_one_pos')
    exp_sq_sub_two_exp_add_three_pos

/-- Equivalence of `highPadeLowerBound` and `highPadeLowerBoundReg` away from $c_1 Y = a_1$. -/
theorem highPadeLowerBound_eq_reg {Y : ℝ} (hYe : Y ≤ Real.exp (-1))
    (hne : highPadeC₁ * Y ≠ highPadeA₁) :
    highPadeLowerBound Y = highPadeLowerBoundReg Y :=
  highPade_eq_reg_of_ne highPadeA₁_pos highPadeA₁_lt_one highPadeD₁_pos highPadeD₁_def
    highPade_cond1 hYe hne

/-- Equivalence of `highPadeUpperBound₂` and `highPadeUpperBound₂Reg` away from $c_2 Y = a_2$. -/
theorem highPadeUpperBound₂_eq_reg {Y : ℝ} (hYe : Y ≤ Real.exp (-1))
    (hne : highPadeC₂ * Y ≠ highPadeA₂) :
    highPadeUpperBound₂ Y = highPadeUpperBound₂Reg Y :=
  highPade_eq_reg_of_ne highPadeA₂_pos highPadeA₂_lt_one highPadeD₂_pos highPadeD₂_def
    highPade_cond2 hYe hne

/-- Equivalence of `highPadeUpperBound₃` and `highPadeUpperBound₃Reg` away from $c_3 Y = a_3$. -/
theorem highPadeUpperBound₃_eq_reg {Y : ℝ} (hYe : Y ≤ Real.exp (-1))
    (hne : highPadeC₃ * Y ≠ highPadeA₃) :
    highPadeUpperBound₃ Y = highPadeUpperBound₃Reg Y :=
  highPade_eq_reg_of_ne highPadeA₃_pos highPadeA₃_lt_one highPadeD₃_pos highPadeD₃_def
    highPade_cond3 hYe hne

/-- Main higher-order Padé bounds (regularized form, valid for all $y > 1$):
for $y > 1$ and $Y = y e^{-y}$,
$1 < \tilde{z}_1^{\mathrm{reg}}(Y) < z(y) < \tilde{z}_i^{\mathrm{reg}}(Y) < e$ ($i = 2, 3$). -/
theorem invIntegralFactor_high_bounds_reg {y : ℝ} (hy : 1 < y) :
    let Y := y * Real.exp (-y)
    1 < highPadeLowerBoundReg Y ∧ highPadeLowerBoundReg Y < invIntegralFactor y ∧
    invIntegralFactor y < highPadeUpperBound₂Reg Y ∧ highPadeUpperBound₂Reg Y < Real.exp 1 ∧
    invIntegralFactor y < highPadeUpperBound₃Reg Y ∧ highPadeUpperBound₃Reg Y < Real.exp 1 := by
  intro Y
  have hY0 := mul_exp_neg_pos hy
  have hYe := mul_exp_neg_lt_exp_neg_one hy
  rcases highPadeReg_bounds_and_eq highPadeA₁_pos highPadeA₁_lt_one highPadeC₁_pos highPadeD₁_pos
    highPadeD₁_def highPade_cond1 hY0 hYe with ⟨hz1_gt1, hz1_lte, hz1_eq⟩
  rcases highPadeReg_bounds_and_eq highPadeA₂_pos highPadeA₂_lt_one highPadeC₂_pos highPadeD₂_pos
    highPadeD₂_def highPade_cond2 hY0 hYe with ⟨hz2_gt1, hz2_lte, hz2_eq⟩
  rcases highPadeReg_bounds_and_eq highPadeA₃_pos highPadeA₃_lt_one highPadeC₃_pos highPadeD₃_pos
    highPadeD₃_def highPade_cond3 hY0 hYe with ⟨hz3_gt1, hz3_lte, hz3_eq⟩
  have hlt1 : highPadeLowerBoundReg Y < invIntegralFactor y := by
    have hZ : logSubFn (highPadeLowerBoundReg Y) < logSubFn (invIntegralFactor y) := by
      rw [logSubFn_invIntegralFactor hy, logSubFn_apply]
      have h := div_lt_div_of_pos_right (highPadeApprox_ineq_Ioo hz1_gt1 hz1_lte).1
        (zero_lt_one.trans hz1_gt1)
      simpa only [highPadeLowerBoundReg_apply, highPadeApprox₁_apply, hz1_eq] using h
    exact (strictMonoOn_logSubFn.lt_iff_lt ⟨hz1_gt1.le, hz1_lte.le⟩
      ⟨(one_lt_invIntegralFactor hy).le, (invIntegralFactor_lt_exp hy).le⟩).mp hZ
  have hlt2 : invIntegralFactor y < highPadeUpperBound₂Reg Y := by
    have hZ : logSubFn (invIntegralFactor y) < logSubFn (highPadeUpperBound₂Reg Y) := by
      rw [logSubFn_invIntegralFactor hy, logSubFn_apply]
      have h := div_lt_div_of_pos_right (highPadeApprox_ineq_Ioo hz2_gt1 hz2_lte).2.1
        (zero_lt_one.trans hz2_gt1)
      simpa only [highPadeUpperBound₂Reg_apply, highPadeApprox₂_apply, hz2_eq] using h
    exact (strictMonoOn_logSubFn.lt_iff_lt
      ⟨(one_lt_invIntegralFactor hy).le, (invIntegralFactor_lt_exp hy).le⟩
      ⟨hz2_gt1.le, hz2_lte.le⟩).mp hZ
  have hlt3 : invIntegralFactor y < highPadeUpperBound₃Reg Y := by
    have hZ : logSubFn (invIntegralFactor y) < logSubFn (highPadeUpperBound₃Reg Y) := by
      rw [logSubFn_invIntegralFactor hy, logSubFn_apply]
      have h := div_lt_div_of_pos_right (highPadeApprox_ineq_Ioo hz3_gt1 hz3_lte).2.2
        (zero_lt_one.trans hz3_gt1)
      simpa only [highPadeUpperBound₃Reg_apply, highPadeApprox₃_apply, hz3_eq] using h
    exact (strictMonoOn_logSubFn.lt_iff_lt
      ⟨(one_lt_invIntegralFactor hy).le, (invIntegralFactor_lt_exp hy).le⟩
      ⟨hz3_gt1.le, hz3_lte.le⟩).mp hZ
  exact ⟨hz1_gt1, hlt1, hlt2, hz2_lte, hlt3, hz3_lte⟩

/-- Main higher-order Padé bounds (literal source formula):
for $y > 1$ and $Y = y e^{-y}$ away from the removable $0/0$ points $c_i Y = a_i$ ($i = 1, 2, 3$),
$1 < \tilde{z}_1(Y) < z(y) < \tilde{z}_i(Y) < e$ ($i = 2, 3$). -/
theorem invIntegralFactor_high_bounds {y : ℝ} (hy : 1 < y)
    (hne₁ : highPadeC₁ * (y * Real.exp (-y)) ≠ highPadeA₁)
    (hne₂ : highPadeC₂ * (y * Real.exp (-y)) ≠ highPadeA₂)
    (hne₃ : highPadeC₃ * (y * Real.exp (-y)) ≠ highPadeA₃) :
    let Y := y * Real.exp (-y)
    1 < highPadeLowerBound Y ∧ highPadeLowerBound Y < invIntegralFactor y ∧
    invIntegralFactor y < highPadeUpperBound₂ Y ∧ highPadeUpperBound₂ Y < Real.exp 1 ∧
    invIntegralFactor y < highPadeUpperBound₃ Y ∧ highPadeUpperBound₃ Y < Real.exp 1 := by
  intro Y
  have hYe := (mul_exp_neg_lt_exp_neg_one hy).le
  rw [highPadeLowerBound_eq_reg hYe hne₁, highPadeUpperBound₂_eq_reg hYe hne₂,
    highPadeUpperBound₃_eq_reg hYe hne₃]
  exact invIntegralFactor_high_bounds_reg hy

end Papers.arxiv_2311_03069

end
