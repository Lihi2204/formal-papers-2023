module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Karapetyants, "A fast continuous
   time approach for non-smooth convex optimization using Tikhonov regularization technique",
   arXiv:2303.09980 (v1), https://arxiv.org/abs/2303.09980. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09980.Conditions
public import Papers.arxiv_2303_09980.MainResult

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Borderline Inverse-Square Tikhonov Rates (`d = 2`) for `arXiv:2303.09980v1`

This module formalizes the borderline inverse-square Tikhonov regularization analysis (`d = 2`)
for the second-order Hessian-driven damped inertial system studied in Mikhail Karapetyants,
*"A fast continuous time approach for non-smooth convex optimization using Tikhonov regularization
technique"* (`arXiv:2303.09980v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09980.dampingRate_d_eq_two`,
  `Papers.arxiv_2303_09980.integratingFactor_d_eq_two`,
  `Papers.arxiv_2303_09980.forcingTerm_d_eq_two`,
  `Papers.arxiv_2303_09980.integratingFactor_mul_forcingTerm_d_eq_two`: closed-form identities
  for `μ(t)`, `Γ(t)`, `g(t)`, and `Γ(t) g(t)` under `λ(t) = t^l` and `ε(t) = 1 / t^2`.
* `Papers.arxiv_2303_09980.section7_rates_of_sub_ne_one`: two-term Lyapunov energy, Moreau
  envelope, proximal objective, proximal displacement, and Tikhonov-minimizer distance bounds
  whenever `α - γ ≠ 1`.
* `Papers.arxiv_2303_09980.section7_rates_of_alpha_lt_two`,
  `Papers.arxiv_2303_09980.section7_rates_of_two_lt_alpha`,
  `Papers.arxiv_2303_09980.section7_log_rates_at_alpha_eq_two`: specialized convergence rates at
  `γ = α / 2` in the subcritical regime `0 < α < 2` (`O(1 / t^{α/2 + 1})`), supercritical regime
  `2 < α` (`O(1 / t^2)`), and transition value `α = 2, γ = 1` (`O((log t) / t^2)`).
* `Papers.arxiv_2303_09980.not_O_inv_sq_section7_integral_at_alpha_eq_two`: proof that at
  `α = 2, γ = 1`, the integrating-factor integral bound is not `O(1 / t^2)` as `t → +∞`.
* `Papers.arxiv_2303_09980.rescaled_d_eq_two_fast_value_rates`: genuine dynamical system fast
  value convergence `O(1 / t^2)` for all `α > 0` under the constant-rescaled inverse-square
  schedule `ε(t) = κ / t^2` (`κ ≥ κ₀ > 0`).

## Source correspondence

Read against `arXiv:2303.09980v1`:

* Section 7 (`L1096–1109`): `dampingRate_d_eq_two`, `integratingFactor_d_eq_two`,
  `forcingTerm_d_eq_two`, `integratingFactor_mul_forcingTerm_d_eq_two`.
* Section 7 (`L1110–1150`): `section7_rates_of_sub_ne_one`.
* Section 7 Case 1 (`L1151–1175`): `section7_rates_of_alpha_lt_two`.
* Section 7 Case 2 (`L1177–1188`): `section7_rates_of_two_lt_alpha`,
  `section7_log_rates_at_alpha_eq_two`, `not_O_inv_sq_section7_integral_at_alpha_eq_two`,
  `rescaled_d_eq_two_fast_value_rates`.

## Formalization Notes

Section 7 (`L1092–1195`) invokes Theorem 5 for the unscaled schedule `ε(t) = 1 / t^2`,
`λ(t) = t^l` and integrates `Γ(s) g(s)` via power-rule antiderivatives dividing by `α - γ - 1`
(`L1113`), summarizing Case 2 as `O(1 / t^2)` for `α ≥ 2` (`L1177–1188`). Two statement
discrepancies arise (Erratum 4; see `README.md#formalization-notes`):

1. As shown by `not_eventually_polynomial_lyapunov_at_d_eq_two` in
   `Papers.arxiv_2303_09980.Conditions`, the unscaled schedule `ε(t) = 1 / t^2` cannot satisfy
   the asymptotic Lyapunov conditions `(8)–(9)` simultaneously. Rescaling to `ε(t) = κ / t^2` with
   sufficiently large `κ ≥ κ₀ > 0` makes `(d/dt)(1 / √ε(t)) = 1 / √κ` small enough to satisfy all
   standing Lyapunov conditions and shifts the integrating-factor exponent to
   `(α - γ) √κ + 1 > 2`, yielding genuine `O(1 / t^2)` Moreau-envelope and proximal-value rates
   for strong global solutions across every `α > 0` (`rescaled_d_eq_two_fast_value_rates`).
2. Within the Section 7 integral bound for `ε(t) = 1 / t^2` and `γ = α / 2`, the `O(1 / t^2)`
   bound holds for strict `α > 2` (`section7_rates_of_two_lt_alpha`), whereas at the transition
   value `α = 2, γ = 1` (`α - γ = 1`) the dominant integrand term `(2 + C₁) s⁻¹` produces a
   logarithmic factor `O((log t) / t^2)` (`section7_log_rates_at_alpha_eq_two`) that strictly
   dominates `C₆ / t^2` for every constant `C₆`
   (`not_O_inv_sq_section7_integral_at_alpha_eq_two`). Note that for `α - γ ≠ 1`, no additional
   exclusions at `α - γ + l = 3` or `α - γ = 2` are required because `s^{l - 2} ≤ t₁^{l - 2}` and
   `-γ β s^{-4} ≤ 0` on `[t₁, +∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09980

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal

/-! ### 1. Section 7 (`L1096–1109`): Closed-Form Auxiliary Functions for `d = 2` -/

section ClosedFormDEqTwo

private lemma integral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, s⁻¹ = Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hprim : ∀ s ∈ uIcc a b, HasDerivAt Real.log s⁻¹ s := by
    rw [uIcc_of_le hab]
    exact fun s hs ↦ Real.hasDerivAt_log (ha.trans_le hs.1).ne'
  have hint : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun s hs ↦ (ha.trans_le hs.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint,
    Real.log_div hb.ne' ha.ne']

private lemma integral_rpow_eq_sub_div {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : q ≠ -1) :
    ∫ s in a..b, s ^ q = (b ^ (q + 1) - a ^ (q + 1)) / (q + 1) := by
  have hq1 : q + 1 ≠ 0 := by intro h; apply hq; linarith
  have hprim : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r : ℝ ↦ r ^ (q + 1) / (q + 1)) (s ^ q) s := by
    rw [uIcc_of_le hab]
    intro s hs
    have hs_pos : 0 < s := ha.trans_le hs.1
    have hd := (Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hs_pos.ne')).div_const (q + 1)
    convert hd using 1
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hq1]
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ q) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (ha.trans_le hs.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint, sub_div]

private lemma rpow_mul_div_rpow {t l p M : ℝ} (ht : 0 < t) :
    t ^ l * (M / t ^ p) = M / t ^ (p - l) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_left_comm, ← Real.rpow_add ht,
    show l + -p = -(p - l) by ring, Real.rpow_neg ht.le, ← div_eq_mul_inv]

/-- For the inverse-square Tikhonov schedule `s ↦ 1 / s ^ 2` at any `t > 0`, the instantaneous
damping rate `dampingRate α γ (fun s ↦ 1 / s ^ 2) t` simplifies to `(α - γ + 1) / t`. -/
theorem dampingRate_d_eq_two (α γ : ℝ) {t : ℝ} (ht : 0 < t) :
    dampingRate α γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t = (α - γ + 1) / t := by
  rw [dampingRate_apply, (hasDerivAt_inv_rpow_eps two_pos ht).2.1,
    show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_two]
  have hsq : Real.sqrt (1 / t ^ 2) = 1 / t := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq ht.le, one_div]
  rw [hsq]
  field_simp
  ring

/-- For the inverse-square Tikhonov schedule `s ↦ 1 / s ^ 2` and `0 < t₁ ≤ t`, the integrating
factor `integratingFactor α γ (fun s ↦ 1 / s ^ 2) t₁ t` equals `(t / t₁) ^ (α - γ + 1)`. -/
theorem integratingFactor_d_eq_two (α γ : ℝ) {t₁ t : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t) :
    integratingFactor α γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t =
      (t / t₁) ^ (α - γ + 1) := by
  rw [integratingFactor_apply]
  have hcongr : ∫ s in t₁..t, dampingRate α γ (fun r : ℝ ↦ 1 / r ^ (2 : ℝ)) s =
      ∫ s in t₁..t, (α - γ + 1) * s⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [dampingRate_d_eq_two α γ (ht₁.trans_le hs.1), div_eq_mul_inv]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_eq_log_div ht₁ ht,
    Real.rpow_def_of_pos (div_pos (ht₁.trans_le ht) ht₁), mul_comm]

/-- For `λ(s) = s ^ l` (`0 ≤ l`) and `ε(s) = 1 / s ^ 2` at `t > 0`, the Lyapunov forcing function
`forcingTerm β γ a c eps lam t` equals
`l / t ^ (5 - l) + (2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) / t ^ 3 - γ * β / t ^ 4`. -/
theorem forcingTerm_d_eq_two (β γ a c : ℝ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 < t) :
    forcingTerm β γ a c (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t =
      l / t ^ (5 - l) + (2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) / t ^ 3 -
        γ * β / t ^ 4 := by
  rw [forcingTerm_apply, (hasDerivAt_rpow_lam hl ht).2.1,
    (hasDerivAt_inv_rpow_eps two_pos ht).2.1,
    show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_two]
  have hsq : Real.sqrt (1 / t ^ 2) = 1 / t := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq ht.le, one_div]
  have hlam_div : 2 * (l * t ^ (l - 1)) / t ^ l = 2 * l / t := by
    have htl : t ^ l = t ^ (l - 1) * t := by
      simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (l - 1)
    have hne : t ^ (l - 1) ≠ 0 := (Real.rpow_pos_of_pos ht (l - 1)).ne'
    rw [htl]
    field_simp
  have hpow5 : l * t ^ (l - 1) * (1 / t ^ 2) ^ 2 = l / t ^ (5 - l) := by
    have ht4 : (1 / t ^ 2) ^ 2 = t ^ (-4 : ℝ) := by
      rw [one_div, inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num,
        Real.rpow_neg ht.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    rw [ht4, mul_assoc, ← Real.rpow_add ht, show l - 1 + -4 = -(5 - l) by ring,
      Real.rpow_neg ht.le, ← div_eq_mul_inv]
  rw [hsq, hlam_div, hpow5]
  have hrat : -( -2 / t ^ 3) + γ * β * (-2 / t ^ 3) * (1 / t) / 2 +
      γ * (2 * a + c * γ) * (1 / t) * (2 * l / t - (-2 / t ^ 3) / (1 / t ^ 2)) ^ 2 =
      (2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) / t ^ 3 - γ * β / t ^ 4 := by
    field_simp
    ring
  linarith

/-- Product expansion of `integratingFactor * forcingTerm` for `λ(s) = s ^ l` (`0 ≤ l`) and
`ε(s) = 1 / s ^ 2` on `0 < t₁ ≤ t`. -/
theorem integratingFactor_mul_forcingTerm_d_eq_two (α β γ a c : ℝ) {l t₁ t : ℝ}
    (hl : 0 ≤ l) (ht₁ : 0 < t₁) (ht : t₁ ≤ t) :
    integratingFactor α γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t *
        forcingTerm β γ a c (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t =
      (1 / t₁ ^ (α - γ + 1)) *
        (l * t ^ (α - γ + l - 4) +
          (2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) * t ^ (α - γ - 2) -
          γ * β * t ^ (α - γ - 3)) := by
  have ht_pos : 0 < t := ht₁.trans_le ht
  rw [integratingFactor_d_eq_two α γ ht₁ ht, forcingTerm_d_eq_two β γ a c hl ht_pos,
    Real.div_rpow ht_pos.le ht₁.le]
  set p := α - γ + 1
  set C₁ := 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2
  have h1 : t ^ p * (l / t ^ (5 - l)) = l * t ^ (α - γ + l - 4) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, mul_left_comm, ← Real.rpow_add ht_pos]
    congr 2
    simp only [p]
    ring
  have h2 : t ^ p * ((2 + C₁) / t ^ 3) = (2 + C₁) * t ^ (α - γ - 2) := by
    rw [show t ^ 3 = t ^ (3 : ℝ) by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast],
      div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, mul_left_comm, ← Real.rpow_add ht_pos]
    congr 2
    simp only [p]
    ring
  have h3 : t ^ p * (γ * β / t ^ 4) = γ * β * t ^ (α - γ - 3) := by
    rw [show t ^ 4 = t ^ (4 : ℝ) by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast],
      div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, mul_left_comm, ← Real.rpow_add ht_pos]
    congr 2
    simp only [p]
    ring
  calc (t ^ p / t₁ ^ p) * (l / t ^ (5 - l) + (2 + C₁) / t ^ 3 - γ * β / t ^ 4)
      = (1 / t₁ ^ p) *
          (t ^ p * (l / t ^ (5 - l)) + t ^ p * ((2 + C₁) / t ^ 3) -
            t ^ p * (γ * β / t ^ 4)) := by ring
    _ = (1 / t₁ ^ p) *
          (l * t ^ (α - γ + l - 4) + (2 + C₁) * t ^ (α - γ - 2) -
            γ * β * t ^ (α - γ - 3)) := by rw [h1, h2, h3]

end ClosedFormDEqTwo

/-! ### 2. Section 7 (`L1110–1189`): Integral Rate Regimes for `d = 2` -/

section Section7IntegralRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma intervalIntegrable_section7_integrand (α β γ a c : ℝ) {l t₁ t : ℝ}
    (hl : 0 ≤ l) (ht₁ : 0 < t₁) (ht : t₁ ≤ t) :
    IntervalIntegrable
      (fun s : ℝ ↦
        integratingFactor α γ (fun r : ℝ ↦ 1 / r ^ (2 : ℝ)) t₁ s *
          forcingTerm β γ a c (fun r : ℝ ↦ 1 / r ^ (2 : ℝ)) (fun r : ℝ ↦ r ^ l) s)
      volume t₁ t := by
  set C₁ := 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2
  set rhs : ℝ → ℝ := fun s ↦
    (1 / t₁ ^ (α - γ + 1)) *
      (l * s ^ (α - γ + l - 4) + (2 + C₁) * s ^ (α - γ - 2) - γ * β * s ^ (α - γ - 3))
  have hcont : ContinuousOn rhs (uIcc t₁ t) := by
    rw [uIcc_of_le ht]
    have hne : ∀ s ∈ Icc t₁ t, s ≠ 0 := fun s hs ↦ (ht₁.trans_le hs.1).ne'
    have hp1 : ContinuousOn (fun s : ℝ ↦ s ^ (α - γ + l - 4)) (Icc t₁ t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hne s hs)
    have hp2 : ContinuousOn (fun s : ℝ ↦ s ^ (α - γ - 2)) (Icc t₁ t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hne s hs)
    have hp3 : ContinuousOn (fun s : ℝ ↦ s ^ (α - γ - 3)) (Icc t₁ t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hne s hs)
    exact continuousOn_const.mul
      (((continuousOn_const.mul hp1).add (continuousOn_const.mul hp2)).sub
        (continuousOn_const.mul hp3))
  refine (hcont.congr fun s hs ↦ ?_).intervalIntegrable
  rw [uIcc_of_le ht] at hs
  exact integratingFactor_mul_forcingTerm_d_eq_two α β γ a c hl ht₁ hs.1

private lemma section7_integrand_le (a c : ℝ) {α β γ l t₁ s : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hl₀ : 0 ≤ l) (hl₂ : l < 2) (ht₁ : 0 < t₁) (hs : t₁ ≤ s) :
    integratingFactor α γ (fun r : ℝ ↦ 1 / r ^ (2 : ℝ)) t₁ s *
        forcingTerm β γ a c (fun r : ℝ ↦ 1 / r ^ (2 : ℝ)) (fun r : ℝ ↦ r ^ l) s ≤
      ((l * t₁ ^ (l - 2) + 2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) /
        t₁ ^ (α - γ + 1)) * s ^ (α - γ - 2) := by
  have hs_pos : 0 < s := ht₁.trans_le hs
  rw [integratingFactor_mul_forcingTerm_d_eq_two α β γ a c hl₀ ht₁ hs]
  have hsl_le : s ^ (l - 2) ≤ t₁ ^ (l - 2) :=
    Real.rpow_le_rpow_of_nonpos ht₁ hs (by linarith)
  have hpow_split : s ^ (α - γ + l - 4) = s ^ (l - 2) * s ^ (α - γ - 2) := by
    rw [← Real.rpow_add hs_pos]
    congr 1
    ring
  have hl_term : l * s ^ (α - γ + l - 4) ≤ l * t₁ ^ (l - 2) * s ^ (α - γ - 2) := by
    rw [hpow_split, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsl_le (Real.rpow_nonneg hs_pos.le _)) hl₀
  have hβ_term : 0 ≤ γ * β * s ^ (α - γ - 3) :=
    mul_nonneg (mul_nonneg hγ hβ) (Real.rpow_nonneg hs_pos.le _)
  have ht₁_pos_pow : 0 ≤ 1 / t₁ ^ (α - γ + 1) :=
    one_div_nonneg.2 (Real.rpow_nonneg ht₁.le _)
  have hinner :
      l * s ^ (α - γ + l - 4) +
          (2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) * s ^ (α - γ - 2) -
          γ * β * s ^ (α - γ - 3) ≤
        (l * t₁ ^ (l - 2) + 2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) * s ^ (α - γ - 2) := by
    linarith
  calc (1 / t₁ ^ (α - γ + 1)) *
        (l * s ^ (α - γ + l - 4) +
          (2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) * s ^ (α - γ - 2) -
          γ * β * s ^ (α - γ - 3))
      ≤ (1 / t₁ ^ (α - γ + 1)) *
          ((l * t₁ ^ (l - 2) + 2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) *
            s ^ (α - γ - 2)) :=
        mul_le_mul_of_nonneg_left hinner ht₁_pos_pow
    _ = ((l * t₁ ^ (l - 2) + 2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2) /
          t₁ ^ (α - γ + 1)) * s ^ (α - γ - 2) := by ring

private lemma prox_bounds_of_moreauEnvelope_sub_le {Φ : H → EReal} (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {l t M : ℝ} (ht : 0 < t) {y : H}
    (hM : moreauEnvelope Φ (t ^ l).toNNReal y - optValue Φ ≤ M) :
    (Φ (proximalMap Φ (t ^ l).toNNReal y)).toReal - optValue Φ ≤ M ∧
      ‖proximalMap Φ (t ^ l).toNNReal y - y‖ ^ 2 ≤ 2 * t ^ l * M := by
  have htl : 0 < t ^ l := Real.rpow_pos_of_pos ht l
  obtain ⟨hdecomp, hprox_nn⟩ :=
    moreauEnvelope_sub_optValue_eq hΦ hconv hlsc hmin (Real.toNNReal_pos.2 htl) y
  rw [Real.coe_toNNReal (t ^ l) htl.le] at hdecomp
  have hdisp_nn : 0 ≤ ‖proximalMap Φ (t ^ l).toNNReal y - y‖ ^ 2 / (2 * t ^ l) := by positivity
  refine ⟨by linarith, ?_⟩
  have hdiv : ‖proximalMap Φ (t ^ l).toNNReal y - y‖ ^ 2 / (2 * t ^ l) ≤ M := by linarith
  have hm := (div_le_iff₀ (by positivity : 0 < 2 * t ^ l)).1 hdiv
  linarith

/-- Two-term decay bounds on the Lyapunov energy, Moreau envelope suboptimality, proximal
objective suboptimality, squared proximal displacement, and squared distance to the Tikhonov
minimizer on `[t₁, +∞)` for `λ(t) = t ^ l` (`0 ≤ l < 2`) and `ε(t) = 1 / t ^ 2` whenever
`α - γ ≠ 1`. -/
theorem section7_rates_of_sub_ne_one {Φ : H → EReal} (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {α β γ a c l t₀ t₁ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ_lo : α / 2 ≤ γ) (hsub : α - γ ≠ 1)
    (ha : 0 < a) (hc : 0 < c) (hl₀ : 0 ≤ l) (hl₂ : l < 2) (ht₁ : 0 < t₁) {x : ℝ → H}
    (hE : ∀ t ≥ t₁,
      lyapunovEnergy Φ β γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x t ≤
        (‖minNormMinimizer Φ‖ ^ 2 /
            (2 * integratingFactor α γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t)) *
          (∫ s in t₁..t,
            integratingFactor α γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ s *
              forcingTerm β γ a c (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) s) +
          (integratingFactor α γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t₁ *
              lyapunovEnergy Φ β γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x t₁) /
            integratingFactor α γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t) :
    ∃ C₃ C₄ C₅ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      C₅ = (2 * C₄ + ‖minNormMinimizer Φ‖ ^ 2) / 2 ∧
      ∀ t ≥ t₁,
        lyapunovEnergy Φ β γ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x t ≤
          C₄ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) ∧
        moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤
          C₅ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) ∧
        (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤
          C₅ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) ∧
        ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤
          2 * C₅ / t ^ (2 - l) + 2 * C₃ / t ^ (α - γ - l + 1) ∧
        ‖x t - tikhonovMinimizer Φ (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t‖ ^ 2 ≤
          2 * C₄ + 2 * C₃ / t ^ (α - γ - 1) := by
  set eps : ℝ → ℝ := fun s ↦ 1 / s ^ (2 : ℝ)
  set lam : ℝ → ℝ := fun s ↦ s ^ l
  have hγ_pos : 0 < γ := (half_pos hα).trans_le hγ_lo
  have hC₁_nn : 0 ≤ 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le)
      (add_nonneg (mul_nonneg zero_le_two ha.le) (mul_nonneg hc.le hγ_pos.le))) (sq_nonneg _)
  set K := l * t₁ ^ (l - 2) + 2 + 4 * γ * (2 * a + c * γ) * (l + 1) ^ 2
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ l * t₁ ^ (l - 2) := mul_nonneg hl₀ (Real.rpow_nonneg ht₁.le _)
    linarith
  have hEt₁_nn : 0 ≤ lyapunovEnergy Φ β γ eps lam t₀ x t₁ :=
    lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x (Real.rpow_pos_of_pos ht₁ l)
      (one_div_pos.2 (Real.rpow_pos_of_pos ht₁ 2))
  have hq_ne : α - γ - 2 ≠ -1 := fun h ↦ hsub (by linarith)
  have hsub1_pos : 0 < |α - γ - 1| := abs_pos.2 (sub_ne_zero.2 hsub)
  set C₄ := ‖minNormMinimizer Φ‖ ^ 2 * K / (2 * |α - γ - 1|) + 1
  set C₃ := ‖minNormMinimizer Φ‖ ^ 2 * K * t₁ ^ (α - γ - 1) / (2 * |α - γ - 1|) +
      t₁ ^ (α - γ + 1) * lyapunovEnergy Φ β γ eps lam t₀ x t₁ + 1
  set C₅ := (2 * C₄ + ‖minNormMinimizer Φ‖ ^ 2) / 2
  have hC₄_pos : 0 < C₄ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hC₃_pos : 0 < C₃ := by
    have : 0 ≤ ‖minNormMinimizer Φ‖ ^ 2 * K * t₁ ^ (α - γ - 1) / (2 * |α - γ - 1|) := by
      positivity
    have : 0 ≤ t₁ ^ (α - γ + 1) * lyapunovEnergy Φ β γ eps lam t₀ x t₁ :=
      mul_nonneg (Real.rpow_nonneg ht₁.le _) hEt₁_nn
    linarith
  have hC₅_pos : 0 < C₅ := by simp only [C₅]; positivity
  refine ⟨C₃, C₄, C₅, hC₃_pos, hC₄_pos, hC₅_pos, rfl, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht
  have hint_lhs := intervalIntegrable_section7_integrand α β γ a c hl₀ ht₁ ht
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ (K / t₁ ^ (α - γ + 1)) * s ^ (α - γ - 2)) volume t₁ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₁.trans_le hs.1).ne')
  have hint_le : ∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s ≤
      (K / t₁ ^ (α - γ + 1)) * ((t ^ (α - γ - 1) - t₁ ^ (α - γ - 1)) / (α - γ - 1)) := by
    calc ∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s
        ≤ ∫ s in t₁..t, (K / t₁ ^ (α - γ + 1)) * s ^ (α - γ - 2) :=
          intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s hs ↦
            section7_integrand_le a c hβ hγ_pos.le hl₀ hl₂ ht₁ hs.1
      _ = (K / t₁ ^ (α - γ + 1)) * ∫ s in t₁..t, s ^ (α - γ - 2) :=
          intervalIntegral.integral_const_mul _ _
      _ = (K / t₁ ^ (α - γ + 1)) * ((t ^ (α - γ - 1) - t₁ ^ (α - γ - 1)) / (α - γ - 1)) := by
          rw [integral_rpow_eq_sub_div ht₁ ht hq_ne, show α - γ - 2 + 1 = α - γ - 1 by ring]
  have hquot_le : (t ^ (α - γ - 1) - t₁ ^ (α - γ - 1)) / (α - γ - 1) ≤
      (t ^ (α - γ - 1) + t₁ ^ (α - γ - 1)) / |α - γ - 1| := by
    rcases lt_or_gt_of_ne hsub with hlt | hgt
    · have hneg : α - γ - 1 < 0 := by linarith
      have hneg_ne : α - γ - 1 ≠ 0 := hneg.ne
      rw [abs_of_neg hneg]
      have h1 : (t ^ (α - γ - 1) - t₁ ^ (α - γ - 1)) / (α - γ - 1) =
          (t₁ ^ (α - γ - 1) - t ^ (α - γ - 1)) / -(α - γ - 1) := by
        field_simp
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg ht_pos.le (α - γ - 1)]) (neg_pos.2 hneg).le
    · have hpos : 0 < α - γ - 1 := by linarith
      rw [abs_of_pos hpos]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg ht₁.le (α - γ - 1)]) hpos.le
  have hE_bound : lyapunovEnergy Φ β γ eps lam t₀ x t ≤
      C₄ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) := by
    have hbase := hE t ht
    rw [integratingFactor_d_eq_two α γ ht₁ ht, integratingFactor_self, one_mul,
      Real.div_rpow ht_pos.le ht₁.le] at hbase
    have ht₁_pow_pos : 0 < t₁ ^ (α - γ + 1) := Real.rpow_pos_of_pos ht₁ _
    have ht_pow_pos : 0 < t ^ (α - γ + 1) := Real.rpow_pos_of_pos ht_pos _
    have hcoeff_nn : 0 ≤ ‖minNormMinimizer Φ‖ ^ 2 / (2 * (t ^ (α - γ + 1) / t₁ ^ (α - γ + 1))) :=
      by positivity
    have hint_le2 : ∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s ≤
        (K / t₁ ^ (α - γ + 1)) * ((t ^ (α - γ - 1) + t₁ ^ (α - γ - 1)) / |α - γ - 1|) :=
      hint_le.trans (mul_le_mul_of_nonneg_left hquot_le (by positivity))
    have hstep1 := add_le_add (mul_le_mul_of_nonneg_left hint_le2 hcoeff_nn)
      (le_refl (lyapunovEnergy Φ β γ eps lam t₀ x t₁ / (t ^ (α - γ + 1) / t₁ ^ (α - γ + 1))))
    have ht_ratio : t ^ (α - γ - 1) / t ^ (α - γ + 1) = 1 / t ^ (2 : ℝ) := by
      rw [← Real.rpow_sub ht_pos, show (α - γ - 1) - (α - γ + 1) = -2 by ring,
        Real.rpow_neg ht_pos.le, one_div]
    have halg : (‖minNormMinimizer Φ‖ ^ 2 / (2 * (t ^ (α - γ + 1) / t₁ ^ (α - γ + 1)))) *
          ((K / t₁ ^ (α - γ + 1)) * ((t ^ (α - γ - 1) + t₁ ^ (α - γ - 1)) / |α - γ - 1|)) +
          lyapunovEnergy Φ β γ eps lam t₀ x t₁ / (t ^ (α - γ + 1) / t₁ ^ (α - γ + 1)) =
        (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * |α - γ - 1|)) *
            (t ^ (α - γ - 1) / t ^ (α - γ + 1)) +
          (‖minNormMinimizer Φ‖ ^ 2 * K * t₁ ^ (α - γ - 1) / (2 * |α - γ - 1|) +
            t₁ ^ (α - γ + 1) * lyapunovEnergy Φ β γ eps lam t₀ x t₁) / t ^ (α - γ + 1) := by
      have ht₁_ne : t₁ ^ (α - γ + 1) ≠ 0 := ht₁_pow_pos.ne'
      have ht_ne : t ^ (α - γ + 1) ≠ 0 := ht_pow_pos.ne'
      field_simp
      ring
    rw [halg, ht_ratio] at hstep1
    have h1_pos : 0 ≤ 1 / t ^ (2 : ℝ) := one_div_nonneg.2 (Real.rpow_nonneg ht_pos.le _)
    have h2_pos : 0 ≤ 1 / t ^ (α - γ + 1) := one_div_nonneg.2 ht_pow_pos.le
    calc lyapunovEnergy Φ β γ eps lam t₀ x t
        ≤ (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * |α - γ - 1|)) * (1 / t ^ (2 : ℝ)) +
            (‖minNormMinimizer Φ‖ ^ 2 * K * t₁ ^ (α - γ - 1) / (2 * |α - γ - 1|) +
              t₁ ^ (α - γ + 1) * lyapunovEnergy Φ β γ eps lam t₀ x t₁) / t ^ (α - γ + 1) :=
          hbase.trans hstep1
      _ ≤ C₄ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) := by
          rw [← div_eq_mul_one_div]
          simp only [C₄, C₃, add_div]
          linarith
  have hlam_pos : 0 < lam t := Real.rpow_pos_of_pos ht_pos l
  have heps_pos : 0 < eps t := one_div_pos.2 (Real.rpow_pos_of_pos ht_pos 2)
  obtain ⟨hb_env, _, _, hb_tik⟩ :=
    moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin β γ t₀ x
      hlam_pos heps_pos
  have henv_bound : moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤
      C₅ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) := by
    have hcomb : C₄ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) +
        ((1 / t ^ (2 : ℝ)) / 2) * ‖minNormMinimizer Φ‖ ^ 2 =
        C₅ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1) := by
      simp only [C₅]
      ring
    exact hb_env.trans (by linarith)
  obtain ⟨hprox_val, hprox_disp_raw⟩ :=
    prox_bounds_of_moreauEnvelope_sub_le hΦ hconv hlsc hmin ht_pos henv_bound
  have hprox_disp : ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤
      2 * C₅ / t ^ (2 - l) + 2 * C₃ / t ^ (α - γ - l + 1) := by
    refine hprox_disp_raw.trans_eq ?_
    calc 2 * t ^ l * (C₅ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1))
        = 2 * (t ^ l * (C₅ / t ^ (2 : ℝ))) + 2 * (t ^ l * (C₃ / t ^ (α - γ + 1))) := by ring
      _ = 2 * C₅ / t ^ (2 - l) + 2 * C₃ / t ^ (α - γ - l + 1) := by
          rw [rpow_mul_div_rpow ht_pos, rpow_mul_div_rpow ht_pos,
            show α - γ + 1 - l = α - γ - l + 1 by ring]
          ring
  have htik_bound : ‖x t - tikhonovMinimizer Φ eps lam t‖ ^ 2 ≤
      2 * C₄ + 2 * C₃ / t ^ (α - γ - 1) := by
    have hdiv_le : 2 * lyapunovEnergy Φ β γ eps lam t₀ x t / eps t ≤
        2 * (C₄ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1)) / (1 / t ^ (2 : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) heps_pos.le
    refine (hb_tik.trans hdiv_le).trans_eq ?_
    have ht2_ne : t ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos 2).ne'
    calc 2 * (C₄ / t ^ (2 : ℝ) + C₃ / t ^ (α - γ + 1)) / (1 / t ^ (2 : ℝ))
        = 2 * C₄ * (t ^ (2 : ℝ) / t ^ (2 : ℝ)) +
            2 * (t ^ (2 : ℝ) * (C₃ / t ^ (α - γ + 1))) := by field_simp
      _ = 2 * C₄ + 2 * C₃ / t ^ (α - γ - 1) := by
          rw [div_self ht2_ne, rpow_mul_div_rpow ht_pos,
            show α - γ + 1 - 2 = α - γ - 1 by ring]
          ring
  exact ⟨hE_bound, henv_bound, hprox_val, hprox_disp, htik_bound⟩

/-- Subcritical borderline rates (`0 < α < 2`, `γ = α / 2`) for `λ(t) = t ^ l` (`0 ≤ l < 2`) and
`ε(t) = 1 / t ^ 2`: the Moreau envelope suboptimality and proximal objective suboptimality decay
as `O(1 / t ^ (α / 2 + 1))`, and the squared proximal displacement decays as
`O(1 / t ^ (α / 2 - l + 1))`. -/
theorem section7_rates_of_alpha_lt_two {Φ : H → EReal} (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {α β a c l t₀ t₁ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ : 0 ≤ β) (ha : 0 < a) (hc : 0 < c)
    (hl₀ : 0 ≤ l) (hl₂ : l < 2) (ht₁ : 0 < t₁) {x : ℝ → H}
    (hE : ∀ t ≥ t₁,
      lyapunovEnergy Φ β (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x t ≤
        (‖minNormMinimizer Φ‖ ^ 2 /
            (2 * integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t)) *
          (∫ s in t₁..t,
            integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ s *
              forcingTerm β (α / 2) a c (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) s) +
          (integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t₁ *
              lyapunovEnergy Φ β (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x
                t₁) /
            integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t) :
    ∃ C₆ > 0, ∀ t ≥ t₁,
      moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤ C₆ / t ^ (α / 2 + 1) ∧
      (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤ C₆ / t ^ (α / 2 + 1) ∧
      ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤ 2 * C₆ / t ^ (α / 2 - l + 1) := by
  obtain ⟨C₃, C₄, C₅, hC₃, _, hC₅, _, hbounds⟩ :=
    section7_rates_of_sub_ne_one hΦ hconv hlsc hmin hα₀ hβ le_rfl (by linarith) ha hc hl₀ hl₂
      ht₁ hE
  set C₆ := C₅ * t₁ ^ (α / 2 - 1) + C₃
  have hC₆_pos : 0 < C₆ :=
    add_pos (mul_pos hC₅ (Real.rpow_pos_of_pos ht₁ _)) hC₃
  refine ⟨C₆, hC₆_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht
  have henv_raw := (hbounds t ht).2.1
  rw [show α - α / 2 + 1 = α / 2 + 1 by ring, div_eq_mul_one_div C₅] at henv_raw
  have ht_pow_le : t ^ (α / 2 - 1) ≤ t₁ ^ (α / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos ht₁ ht (by linarith)
  have hinv_sq_le : 1 / t ^ (2 : ℝ) ≤ t₁ ^ (α / 2 - 1) / t ^ (α / 2 + 1) := by
    have heq : 1 / t ^ (2 : ℝ) = t ^ (α / 2 - 1) / t ^ (α / 2 + 1) := by
      rw [← Real.rpow_sub ht_pos, show (α / 2 - 1) - (α / 2 + 1) = -2 by ring,
        Real.rpow_neg ht_pos.le, one_div]
    rw [heq]
    exact div_le_div_of_nonneg_right ht_pow_le (Real.rpow_nonneg ht_pos.le _)
  have henv : moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤ C₆ / t ^ (α / 2 + 1) := by
    calc moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ
        ≤ C₅ * (1 / t ^ (2 : ℝ)) + C₃ / t ^ (α / 2 + 1) := henv_raw
      _ ≤ C₅ * (t₁ ^ (α / 2 - 1) / t ^ (α / 2 + 1)) + C₃ / t ^ (α / 2 + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hinv_sq_le hC₅.le) le_rfl
      _ = C₆ / t ^ (α / 2 + 1) := by simp only [C₆]; ring
  obtain ⟨hprox_val, hprox_disp_raw⟩ :=
    prox_bounds_of_moreauEnvelope_sub_le hΦ hconv hlsc hmin ht_pos henv
  refine ⟨henv, hprox_val, hprox_disp_raw.trans_eq ?_⟩
  rw [mul_assoc, rpow_mul_div_rpow ht_pos, show α / 2 + 1 - l = α / 2 - l + 1 by ring]
  ring

/-- Supercritical borderline rates (`2 < α`, `γ = α / 2`) for `λ(t) = t ^ l` (`0 ≤ l < 2`) and
`ε(t) = 1 / t ^ 2`: the Moreau envelope suboptimality and proximal objective suboptimality decay
as `O(1 / t ^ 2)`, and the squared proximal displacement decays as `O(1 / t ^ (2 - l))`. -/
theorem section7_rates_of_two_lt_alpha {Φ : H → EReal} (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {α β a c l t₀ t₁ : ℝ}
    (hα : 2 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hc : 0 < c)
    (hl₀ : 0 ≤ l) (hl₂ : l < 2) (ht₁ : 0 < t₁) {x : ℝ → H}
    (hE : ∀ t ≥ t₁,
      lyapunovEnergy Φ β (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x t ≤
        (‖minNormMinimizer Φ‖ ^ 2 /
            (2 * integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t)) *
          (∫ s in t₁..t,
            integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ s *
              forcingTerm β (α / 2) a c (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) s) +
          (integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t₁ *
              lyapunovEnergy Φ β (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x
                t₁) /
            integratingFactor α (α / 2) (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t) :
    ∃ C₆ > 0, ∀ t ≥ t₁,
      moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤ C₆ / t ^ (2 : ℝ) ∧
      (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤ C₆ / t ^ (2 : ℝ) ∧
      ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤ 2 * C₆ / t ^ (2 - l) := by
  obtain ⟨C₃, C₄, C₅, hC₃, _, hC₅, _, hbounds⟩ :=
    section7_rates_of_sub_ne_one hΦ hconv hlsc hmin (zero_lt_two.trans hα) hβ le_rfl
      (by linarith) ha hc hl₀ hl₂ ht₁ hE
  set C₆ := C₅ + C₃ * t₁ ^ (1 - α / 2)
  have hC₆_pos : 0 < C₆ :=
    add_pos hC₅ (mul_pos hC₃ (Real.rpow_pos_of_pos ht₁ _))
  refine ⟨C₆, hC₆_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht
  have henv_raw := (hbounds t ht).2.1
  rw [show α - α / 2 + 1 = α / 2 + 1 by ring, div_eq_mul_one_div C₃] at henv_raw
  have ht_pow_le : t ^ (1 - α / 2) ≤ t₁ ^ (1 - α / 2) :=
    Real.rpow_le_rpow_of_nonpos ht₁ ht (by linarith)
  have hsub_pow_le : 1 / t ^ (α / 2 + 1) ≤ t₁ ^ (1 - α / 2) / t ^ (2 : ℝ) := by
    have heq : 1 / t ^ (α / 2 + 1) = t ^ (1 - α / 2) / t ^ (2 : ℝ) := by
      rw [← Real.rpow_sub ht_pos, show (1 - α / 2) - 2 = -(α / 2 + 1) by ring,
        Real.rpow_neg ht_pos.le, one_div]
    rw [heq]
    exact div_le_div_of_nonneg_right ht_pow_le (Real.rpow_nonneg ht_pos.le _)
  have henv : moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤ C₆ / t ^ (2 : ℝ) := by
    calc moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ
        ≤ C₅ / t ^ (2 : ℝ) + C₃ * (1 / t ^ (α / 2 + 1)) := henv_raw
      _ ≤ C₅ / t ^ (2 : ℝ) + C₃ * (t₁ ^ (1 - α / 2) / t ^ (2 : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_pow_le hC₃.le)
      _ = C₆ / t ^ (2 : ℝ) := by simp only [C₆]; ring
  obtain ⟨hprox_val, hprox_disp_raw⟩ :=
    prox_bounds_of_moreauEnvelope_sub_le hΦ hconv hlsc hmin ht_pos henv
  refine ⟨henv, hprox_val, hprox_disp_raw.trans_eq ?_⟩
  rw [mul_assoc, rpow_mul_div_rpow ht_pos]
  ring

/-- Logarithmic borderline rates at the transition value `α = 2, γ = 1` for `λ(t) = t ^ l`
(`0 ≤ l < 2`) and `ε(t) = 1 / t ^ 2`: on `[max t₁ 2, +∞)`, the Moreau envelope suboptimality and
proximal objective suboptimality decay as `O((log t) / t ^ 2)`, and the squared proximal
displacement decays as `O((log t) / t ^ (2 - l))`. -/
theorem section7_log_rates_at_alpha_eq_two {Φ : H → EReal} (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {β a c l t₀ t₁ : ℝ}
    (hβ : 0 ≤ β) (ha : 0 < a) (hc : 0 < c) (hl₀ : 0 ≤ l) (hl₂ : l < 2) (ht₁ : 0 < t₁)
    {x : ℝ → H}
    (hE : ∀ t ≥ t₁,
      lyapunovEnergy Φ β 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x t ≤
        (‖minNormMinimizer Φ‖ ^ 2 /
            (2 * integratingFactor 2 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t)) *
          (∫ s in t₁..t,
            integratingFactor 2 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ s *
              forcingTerm β 1 a c (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) s) +
          (integratingFactor 2 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t₁ *
              lyapunovEnergy Φ β 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) t₀ x t₁) /
            integratingFactor 2 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t) :
    ∃ C₆ > 0, ∀ t ≥ max t₁ 2,
      moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤
        C₆ * (Real.log t / t ^ (2 : ℝ)) ∧
      (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤
        C₆ * (Real.log t / t ^ (2 : ℝ)) ∧
      ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤
        2 * C₆ * (Real.log t / t ^ (2 - l)) := by
  set eps : ℝ → ℝ := fun s ↦ 1 / s ^ (2 : ℝ)
  set lam : ℝ → ℝ := fun s ↦ s ^ l
  have hC₁_nn : 0 ≤ 4 * (1 : ℝ) * (2 * a + c * 1) * (l + 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  set K := l * t₁ ^ (l - 2) + 2 + 4 * (1 : ℝ) * (2 * a + c * 1) * (l + 1) ^ 2
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ l * t₁ ^ (l - 2) := mul_nonneg hl₀ (Real.rpow_nonneg ht₁.le _)
    linarith
  have hEt₁_nn : 0 ≤ lyapunovEnergy Φ β 1 eps lam t₀ x t₁ :=
    lyapunovEnergy_nonneg hΦ hconv hlsc β 1 t₀ x (Real.rpow_pos_of_pos ht₁ l)
      (one_div_pos.2 (Real.rpow_pos_of_pos ht₁ 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A := ‖minNormMinimizer Φ‖ ^ 2 * K / 2
  set B := A * |Real.log t₁| + t₁ ^ (2 : ℝ) * lyapunovEnergy Φ β 1 eps lam t₀ x t₁ +
      ‖minNormMinimizer Φ‖ ^ 2 / 2
  set C₆ := A + B / Real.log 2 + 1
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ t₁ ^ (2 : ℝ) * lyapunovEnergy Φ β 1 eps lam t₀ x t₁ :=
      mul_nonneg (Real.rpow_nonneg ht₁.le _) hEt₁_nn
    positivity
  have hC₆_pos : 0 < C₆ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨C₆, hC₆_pos, fun t ht_max ↦ ?_⟩
  have ht : t₁ ≤ t := (le_max_left t₁ 2).trans ht_max
  have ht_ge2 : (2 : ℝ) ≤ t := (le_max_right t₁ 2).trans ht_max
  have ht_pos : 0 < t := ht₁.trans_le ht
  have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two ht_ge2
  have hlogt_pos : 0 < Real.log t := hlog2_pos.trans_le hlogt_ge
  have hint_lhs := intervalIntegrable_section7_integrand 2 β 1 a c hl₀ ht₁ ht
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (K / t₁ ^ (2 : ℝ)) * s⁻¹) volume t₁ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun s hs ↦ (ht₁.trans_le hs.1).ne')
  have hint_le : ∫ s in t₁..t, integratingFactor 2 1 eps t₁ s * forcingTerm β 1 a c eps lam s ≤
      (K / t₁ ^ (2 : ℝ)) * (Real.log t + |Real.log t₁|) := by
    calc ∫ s in t₁..t, integratingFactor 2 1 eps t₁ s * forcingTerm β 1 a c eps lam s
        ≤ ∫ s in t₁..t, (K / t₁ ^ (2 : ℝ)) * s⁻¹ := by
          refine intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_
          have hle := section7_integrand_le a c (α := 2) (γ := 1) hβ zero_le_one hl₀ hl₂ ht₁ hs.1
          simpa only [show (2 : ℝ) - 1 + 1 = 2 by ring,
            show (2 : ℝ) - 1 - 2 = -1 by ring, Real.rpow_neg_one] using hle
      _ = (K / t₁ ^ (2 : ℝ)) * Real.log (t / t₁) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_eq_log_div ht₁ ht]
      _ ≤ (K / t₁ ^ (2 : ℝ)) * (Real.log t + |Real.log t₁|) := by
          rw [Real.log_div ht_pos.ne' ht₁.ne']
          exact mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (Real.log t₁)])
            (by positivity)
  have henv : moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤
      C₆ * (Real.log t / t ^ (2 : ℝ)) := by
    have hbase := hE t ht
    rw [integratingFactor_d_eq_two 2 1 ht₁ ht, integratingFactor_self, one_mul,
      show (2 : ℝ) - 1 + 1 = 2 by ring, Real.div_rpow ht_pos.le ht₁.le] at hbase
    have ht₁2_ne : t₁ ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht₁ 2).ne'
    have ht2_pos : 0 < t ^ (2 : ℝ) := Real.rpow_pos_of_pos ht_pos 2
    have hcoeff_nn : 0 ≤ ‖minNormMinimizer Φ‖ ^ 2 / (2 * (t ^ (2 : ℝ) / t₁ ^ (2 : ℝ))) := by
      positivity
    have hE_le : lyapunovEnergy Φ β 1 eps lam t₀ x t ≤
        (A * Real.log t + A * |Real.log t₁| +
          t₁ ^ (2 : ℝ) * lyapunovEnergy Φ β 1 eps lam t₀ x t₁) / t ^ (2 : ℝ) := by
      have hmul := add_le_add (mul_le_mul_of_nonneg_left hint_le hcoeff_nn)
        (le_refl (lyapunovEnergy Φ β 1 eps lam t₀ x t₁ / (t ^ (2 : ℝ) / t₁ ^ (2 : ℝ))))
      refine (hbase.trans hmul).trans_eq ?_
      simp only [A]
      field_simp
    have hlam_pos : 0 < lam t := Real.rpow_pos_of_pos ht_pos l
    have heps_pos : 0 < eps t := one_div_pos.2 ht2_pos
    have hb_env := (moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin
      β 1 t₀ x hlam_pos heps_pos).1
    have hsum_le : moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤
        A * (Real.log t / t ^ (2 : ℝ)) + B * (1 / t ^ (2 : ℝ)) := by
      have halg : (A * Real.log t + A * |Real.log t₁| +
            t₁ ^ (2 : ℝ) * lyapunovEnergy Φ β 1 eps lam t₀ x t₁) / t ^ (2 : ℝ) +
          (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 =
          A * (Real.log t / t ^ (2 : ℝ)) + B * (1 / t ^ (2 : ℝ)) := by
        simp only [B, eps]
        ring
      exact hb_env.trans (by linarith)
    have h1_le_log : 1 ≤ Real.log t / Real.log 2 := (one_le_div hlog2_pos).2 hlogt_ge
    have hB_le : B * (1 / t ^ (2 : ℝ)) ≤ (B / Real.log 2) * (Real.log t / t ^ (2 : ℝ)) := by
      calc B * (1 / t ^ (2 : ℝ))
          = B * (1 / t ^ (2 : ℝ)) * 1 := (mul_one _).symm
        _ ≤ B * (1 / t ^ (2 : ℝ)) * (Real.log t / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1_le_log (mul_nonneg hB_nn (one_div_nonneg.2 ht2_pos.le))
        _ = (B / Real.log 2) * (Real.log t / t ^ (2 : ℝ)) := by ring
    have hlog_div_nn : 0 ≤ Real.log t / t ^ (2 : ℝ) := div_nonneg hlogt_pos.le ht2_pos.le
    calc moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ
        ≤ A * (Real.log t / t ^ (2 : ℝ)) + (B / Real.log 2) * (Real.log t / t ^ (2 : ℝ)) :=
          hsum_le.trans (add_le_add le_rfl hB_le)
      _ ≤ C₆ * (Real.log t / t ^ (2 : ℝ)) := by simp only [C₆]; linarith
  obtain ⟨hprox_val, hprox_disp_raw⟩ :=
    prox_bounds_of_moreauEnvelope_sub_le hΦ hconv hlsc hmin ht_pos henv
  refine ⟨henv, hprox_val, hprox_disp_raw.trans_eq ?_⟩
  calc 2 * t ^ l * (C₆ * (Real.log t / t ^ (2 : ℝ)))
      = 2 * C₆ * (t ^ l * (Real.log t / t ^ (2 : ℝ))) := by ring
    _ = 2 * C₆ * (Real.log t / t ^ (2 - l)) := by rw [rpow_mul_div_rpow ht_pos]

end Section7IntegralRates

/-! ### 3. Erratum 4 Disproof: Failure of `O(1 / t ^ 2)` at `α = 2, γ = 1` -/

section Section7LogDisproof

/-- At the transition parameters `α = 2` and `γ = 1` for `λ(s) = s ^ l` (`0 ≤ l`) and
`ε(s) = 1 / s ^ 2`, for every `β : ℝ`, `a > 0`, `c > 0`, `t₁ > 0`, `xStarSq > 0`, and every
candidate constant `C₆ : ℝ`, there exists `t ≥ t₁` at which the integrating-factor Lyapunov
integral bound strictly exceeds `C₆ / t ^ 2`. -/
theorem not_O_inv_sq_section7_integral_at_alpha_eq_two (β : ℝ) {l a c t₁ xStarSq : ℝ}
    (hl : 0 ≤ l) (ha : 0 < a) (hc : 0 < c) (ht₁ : 0 < t₁)
    (hxStar : 0 < xStarSq) (C₆ : ℝ) :
    ∃ t ≥ t₁,
      C₆ / t ^ (2 : ℝ) <
        (xStarSq / (2 * integratingFactor 2 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ t)) *
          (∫ s in t₁..t,
            integratingFactor 2 1 (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) t₁ s *
              forcingTerm β 1 a c (fun s : ℝ ↦ 1 / s ^ (2 : ℝ)) (fun s : ℝ ↦ s ^ l) s) := by
  set eps : ℝ → ℝ := fun s ↦ 1 / s ^ (2 : ℝ)
  set lam : ℝ → ℝ := fun s ↦ s ^ l
  set f : ℝ → ℝ := fun s ↦ integratingFactor 2 1 eps t₁ s * forcingTerm β 1 a c eps lam s
  set T₀ := max t₁ (β + 1)
  have ht₁_le_T₀ : t₁ ≤ T₀ := le_max_left _ _
  have hT₀_ge_β1 : β + 1 ≤ T₀ := le_max_right _ _
  have hT₀_pos : 0 < T₀ := ht₁.trans_le ht₁_le_T₀
  set I₀ := ∫ s in t₁..T₀, f s
  set M := max 0 (2 * C₆ / xStarSq - t₁ ^ (2 : ℝ) * I₀) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
  set t := T₀ * Real.exp M
  have ht_gt_T₀ : T₀ < t := lt_mul_of_one_lt_right hT₀_pos (Real.one_lt_exp_iff.2 hM_pos)
  have ht_ge_t₁ : t₁ ≤ t := ht₁_le_T₀.trans ht_gt_T₀.le
  have ht_pos : 0 < t := hT₀_pos.trans ht_gt_T₀
  refine ⟨t, ht_ge_t₁, ?_⟩
  have hint_t₁_T₀ : IntervalIntegrable f volume t₁ T₀ :=
    intervalIntegrable_section7_integrand 2 β 1 a c hl ht₁ ht₁_le_T₀
  have hint_t₁_t : IntervalIntegrable f volume t₁ t :=
    intervalIntegrable_section7_integrand 2 β 1 a c hl ht₁ ht_ge_t₁
  have hint_T₀_t : IntervalIntegrable f volume T₀ t := by
    refine hint_t₁_t.mono_set ?_
    rw [uIcc_of_le ht_gt_T₀.le, uIcc_of_le ht_ge_t₁]
    exact Icc_subset_Icc_left ht₁_le_T₀
  have hsplit : (∫ s in t₁..t, f s) = I₀ + ∫ s in T₀..t, f s :=
    (intervalIntegral.integral_add_adjacent_intervals hint_t₁_T₀ hint_T₀_t).symm
  have hC₁_nn : 0 ≤ 4 * (1 : ℝ) * (2 * a + c * 1) * (l + 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hf_lb : ∀ s ∈ Icc T₀ t, (1 / t₁ ^ (2 : ℝ)) * s⁻¹ ≤ f s := by
    intro s hs
    have hs_ge_t₁ : t₁ ≤ s := ht₁_le_T₀.trans hs.1
    have hs_ge_β1 : β + 1 ≤ s := hT₀_ge_β1.trans hs.1
    have hs_pos : 0 < s := hT₀_pos.trans_le hs.1
    change (1 / t₁ ^ (2 : ℝ)) * s⁻¹ ≤
      integratingFactor 2 1 eps t₁ s * forcingTerm β 1 a c eps lam s
    rw [integratingFactor_mul_forcingTerm_d_eq_two 2 β 1 a c hl ht₁ hs_ge_t₁,
      show (2 : ℝ) - 1 + 1 = 2 by ring, show (2 : ℝ) - 1 + l - 4 = l - 3 by ring,
      show (2 : ℝ) - 1 - 2 = -1 by ring, show (2 : ℝ) - 1 - 3 = -2 by ring,
      Real.rpow_neg_one]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 (Real.rpow_nonneg ht₁.le 2))
    have hl_nn : 0 ≤ l * s ^ (l - 3) := mul_nonneg hl (Real.rpow_nonneg hs_pos.le _)
    have hs_neg2 : (1 : ℝ) * β * s ^ (-2 : ℝ) = (β / s) * s⁻¹ := by
      rw [one_mul, show (-2 : ℝ) = -1 + -1 by ring, Real.rpow_add hs_pos, Real.rpow_neg_one]
      ring
    have hβ_le : β / s ≤ 1 := (div_le_one hs_pos).2 (by linarith)
    have hβ_term : (1 : ℝ) * β * s ^ (-2 : ℝ) ≤ 1 * s⁻¹ := by
      rw [hs_neg2]
      exact mul_le_mul_of_nonneg_right hβ_le (inv_nonneg.2 hs_pos.le)
    have h2_term : 2 * s⁻¹ ≤ (2 + 4 * (1 : ℝ) * (2 * a + c * 1) * (l + 1) ^ 2) * s⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hs_pos.le)
    linarith
  have hint_inv_T₀_t : IntervalIntegrable (fun s : ℝ ↦ (1 / t₁ ^ (2 : ℝ)) * s⁻¹) volume T₀ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht_gt_T₀.le]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun s hs ↦ (hT₀_pos.trans_le hs.1).ne')
  have hlog_eq : Real.log (t / T₀) = M := by
    rw [show t / T₀ = Real.exp M from mul_div_cancel_left₀ _ hT₀_pos.ne', Real.log_exp]
  have hint_ge : I₀ + (1 / t₁ ^ (2 : ℝ)) * M ≤ ∫ s in t₁..t, f s := by
    rw [hsplit]
    have hmono := intervalIntegral.integral_mono_on ht_gt_T₀.le hint_inv_T₀_t hint_T₀_t hf_lb
    rw [intervalIntegral.integral_const_mul, integral_inv_eq_log_div hT₀_pos ht_gt_T₀.le,
      hlog_eq] at hmono
    linarith
  rw [integratingFactor_d_eq_two 2 1 ht₁ ht_ge_t₁, show (2 : ℝ) - 1 + 1 = 2 by ring,
    Real.div_rpow ht_pos.le ht₁.le]
  have ht₁2_pos : 0 < t₁ ^ (2 : ℝ) := Real.rpow_pos_of_pos ht₁ 2
  have ht2_pos : 0 < t ^ (2 : ℝ) := Real.rpow_pos_of_pos ht_pos 2
  have hcoeff_pos : 0 < xStarSq / (2 * (t ^ (2 : ℝ) / t₁ ^ (2 : ℝ))) := by positivity
  have hM_gt : 2 * C₆ / xStarSq < t₁ ^ (2 : ℝ) * I₀ + M := by
    have : 2 * C₆ / xStarSq - t₁ ^ (2 : ℝ) * I₀ ≤ max 0 (2 * C₆ / xStarSq - t₁ ^ (2 : ℝ) * I₀) :=
      le_max_right _ _
    simp only [M]
    linarith
  have hstrict : C₆ / t ^ (2 : ℝ) <
      (xStarSq / (2 * (t ^ (2 : ℝ) / t₁ ^ (2 : ℝ)))) * (I₀ + (1 / t₁ ^ (2 : ℝ)) * M) := by
    have halg1 : C₆ / t ^ (2 : ℝ) = (xStarSq / (2 * t ^ (2 : ℝ))) * (2 * C₆ / xStarSq) := by
      have : xStarSq ≠ 0 := hxStar.ne'
      field_simp
    have halg2 : (xStarSq / (2 * (t ^ (2 : ℝ) / t₁ ^ (2 : ℝ)))) *
          (I₀ + (1 / t₁ ^ (2 : ℝ)) * M) =
        (xStarSq / (2 * t ^ (2 : ℝ))) * (t₁ ^ (2 : ℝ) * I₀ + M) := by
      have : t₁ ^ (2 : ℝ) ≠ 0 := ht₁2_pos.ne'
      field_simp
    rw [halg1, halg2]
    exact mul_lt_mul_of_pos_left hM_gt (by positivity)
  exact hstrict.trans_le (mul_le_mul_of_nonneg_left hint_ge hcoeff_pos.le)

end Section7LogDisproof

/-! ### 4. Rescaled `ε(t) = κ / t ^ 2` Genuine Dynamical System `O(1 / t ^ 2)` Convergence -/

section RescaledDEqTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_rescaled_inv_sq (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) (-2 * κ / t ^ 3) t ∧
      deriv (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t = -2 * κ / t ^ 3 := by
  have heq : (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) = fun s : ℝ ↦ κ * (1 / s ^ (2 : ℝ)) := by
    ext s; ring
  have hd : HasDerivAt (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) (-2 * κ / t ^ 3) t := by
    rw [heq]
    convert ((hasDerivAt_inv_rpow_eps two_pos ht).1.const_mul κ) using 1
    rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  exact ⟨hd, hd.deriv⟩

private lemma deriv_inv_sqrt_rescaled_inv_sq {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    deriv (fun s : ℝ ↦ 1 / Real.sqrt (κ / s ^ (2 : ℝ))) t = 1 / Real.sqrt κ := by
  have heq : (fun s : ℝ ↦ 1 / Real.sqrt (κ / s ^ (2 : ℝ))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (1 / Real.sqrt κ) * s := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [Real.rpow_two, Real.sqrt_div hκ.le, Real.sqrt_sq hs.le]
    have : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    field_simp
  have hd : HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (κ / s ^ (2 : ℝ))) (1 / Real.sqrt κ) t := by
    simpa only [mul_one] using
      ((hasDerivAt_id t).const_mul (1 / Real.sqrt κ)).congr_of_eventuallyEq heq
  exact hd.deriv

private lemma dampingRate_rescaled_d_eq_two (α γ : ℝ) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    dampingRate α γ (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t =
      ((α - γ) * Real.sqrt κ + 1) / t := by
  rw [dampingRate_apply, (hasDerivAt_rescaled_inv_sq κ ht).2, Real.rpow_two,
    Real.sqrt_div hκ.le, Real.sqrt_sq ht.le]
  have hκ_ne : κ ≠ 0 := hκ.ne'
  field_simp
  ring

private lemma integratingFactor_rescaled_d_eq_two (α γ : ℝ) {κ t₁ t : ℝ}
    (hκ : 0 < κ) (ht₁ : 0 < t₁) (ht : t₁ ≤ t) :
    integratingFactor α γ (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t₁ t =
      (t / t₁) ^ ((α - γ) * Real.sqrt κ + 1) := by
  rw [integratingFactor_apply]
  set p := (α - γ) * Real.sqrt κ + 1
  have hcongr : ∫ s in t₁..t, dampingRate α γ (fun r : ℝ ↦ κ / r ^ (2 : ℝ)) s =
      ∫ s in t₁..t, p * s⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [dampingRate_rescaled_d_eq_two α γ hκ (ht₁.trans_le hs.1), div_eq_mul_inv]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_eq_log_div ht₁ ht,
    Real.rpow_def_of_pos (div_pos (ht₁.trans_le ht) ht₁), mul_comm]

private lemma forcingTerm_rescaled_d_eq_two_le (a c : ℝ) {β γ κ l t₁ s : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hκ : 0 < κ) (hl₀ : 0 ≤ l) (hl₂ : l < 2)
    (ht₁ : 0 < t₁) (hs : t₁ ≤ s) :
    forcingTerm β γ a c (fun r : ℝ ↦ κ / r ^ (2 : ℝ)) (fun r : ℝ ↦ r ^ l) s ≤
      (l * κ ^ 2 * t₁ ^ (l - 2) + 2 * κ +
        4 * γ * (2 * a + c * γ) * Real.sqrt κ * (l + 1) ^ 2) * s ^ (-3 : ℝ) := by
  have hs_pos : 0 < s := ht₁.trans_le hs
  have hdeps : deriv (fun r : ℝ ↦ κ / r ^ (2 : ℝ)) s ≤ 0 := by
    rw [(hasDerivAt_rescaled_inv_sq κ hs_pos).2]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hs_pos.le 3)
  refine (forcingTerm_le_upperForcingTerm hβ hγ a c hdeps).trans ?_
  rw [upperForcingTerm_apply, (hasDerivAt_rpow_lam hl₀ hs_pos).2.1,
    (hasDerivAt_rescaled_inv_sq κ hs_pos).2, Real.rpow_two,
    Real.sqrt_div hκ.le, Real.sqrt_sq hs_pos.le]
  have hlam_div : 2 * (l * s ^ (l - 1)) / s ^ l = 2 * l / s := by
    have hsl : s ^ l = s ^ (l - 1) * s := by
      simpa only [sub_add_cancel] using Real.rpow_add_one hs_pos.ne' (l - 1)
    have hne : s ^ (l - 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos (l - 1)).ne'
    rw [hsl]
    field_simp
  have hsl_le : s ^ (l - 2) ≤ t₁ ^ (l - 2) :=
    Real.rpow_le_rpow_of_nonpos ht₁ hs (by linarith)
  have hpow_first : l * s ^ (l - 1) * (κ / s ^ 2) ^ 2 ≤
      l * κ ^ 2 * t₁ ^ (l - 2) * s ^ (-3 : ℝ) := by
    have hs4 : (κ / s ^ 2) ^ 2 = κ ^ 2 * s ^ (-4 : ℝ) := by
      rw [div_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, div_eq_mul_inv,
        Real.rpow_neg hs_pos.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have heq : l * s ^ (l - 1) * (κ / s ^ 2) ^ 2 =
        l * κ ^ 2 * s ^ (l - 2) * s ^ (-3 : ℝ) := by
      rw [hs4, show l * s ^ (l - 1) * (κ ^ 2 * s ^ (-4 : ℝ)) =
        l * κ ^ 2 * (s ^ (l - 1) * s ^ (-4 : ℝ)) by ring, ← Real.rpow_add hs_pos,
        show l - 1 + -4 = (l - 2) + -3 by ring, Real.rpow_add hs_pos]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsl_le (by positivity))
      (Real.rpow_nonneg hs_pos.le _)
  have hs3_eq : ∀ u : ℝ, u / s ^ 3 = u * s ^ (-3 : ℝ) := fun u ↦ by
    rw [div_eq_mul_inv, Real.rpow_neg hs_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hrat : -(-2 * κ / s ^ 3) +
      γ * (2 * a + c * γ) * (Real.sqrt κ / s) * (2 * l / s - (-2 * κ / s ^ 3) / (κ / s ^ 2)) ^ 2 =
      (2 * κ + 4 * γ * (2 * a + c * γ) * Real.sqrt κ * (l + 1) ^ 2) * s ^ (-3 : ℝ) := by
    rw [← hs3_eq]
    have hκ_ne : κ ≠ 0 := hκ.ne'
    field_simp
    ring
  rw [hlam_div]
  calc l * s ^ (l - 1) * (κ / s ^ 2) ^ 2 - -2 * κ / s ^ 3 +
        γ * (2 * a + c * γ) * (Real.sqrt κ / s) *
          (2 * l / s - -2 * κ / s ^ 3 / (κ / s ^ 2)) ^ 2
      = l * s ^ (l - 1) * (κ / s ^ 2) ^ 2 +
          (-(-2 * κ / s ^ 3) +
            γ * (2 * a + c * γ) * (Real.sqrt κ / s) *
              (2 * l / s - (-2 * κ / s ^ 3) / (κ / s ^ 2)) ^ 2) := by ring
    _ = l * s ^ (l - 1) * (κ / s ^ 2) ^ 2 +
          (2 * κ + 4 * γ * (2 * a + c * γ) * Real.sqrt κ * (l + 1) ^ 2) * s ^ (-3 : ℝ) := by
          rw [hrat]
    _ ≤ (l * κ ^ 2 * t₁ ^ (l - 2) + 2 * κ +
          4 * γ * (2 * a + c * γ) * Real.sqrt κ * (l + 1) ^ 2) * s ^ (-3 : ℝ) := by linarith

private lemma rescaled_d_eq_two_lyapunov_assumptions {α β γ a c κ : ℝ}
    (hβ : 0 < β) (hγ_gt : α / 2 < γ) (hγ_lt : γ < α) (hγ_quad : 2 * γ * (α - γ) < 1)
    (ha_def : a = 2 * γ / (α - γ)) (hc_def : c = 2 * γ / (1 - 2 * γ * (α - γ)))
    (hκ : (2 / min (2 * γ - α) ((α - γ) / 2)) ^ 2 ≤ κ) :
    0 < κ ∧ 2 < (α - γ) * Real.sqrt κ + 1 ∧
      (∀ᶠ t : ℝ in atTop,
        deriv (fun s : ℝ ↦ 1 / Real.sqrt (κ / s ^ (2 : ℝ))) t ≤
          min (2 * γ - α -
            γ * β * deriv (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t / (2 * (κ / t ^ (2 : ℝ))))
            (α - γ * ((a + 1) / a))) ∧
      (∀ᶠ t : ℝ in atTop,
        (2 * γ * (α - γ) + γ / c - 1) * (κ / t ^ (2 : ℝ)) -
          β * deriv (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t ≤ 0) ∧
      (∀ᶠ t : ℝ in atTop,
        2 * β * (κ / t ^ (2 : ℝ)) ^ 2 +
          (2 - γ * β * Real.sqrt (κ / t ^ (2 : ℝ))) *
            deriv (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t ≤ 0) := by
  have hγ_pos : 0 < γ := by linarith
  have hα_sub_pos : 0 < α - γ := sub_pos.2 hγ_lt
  set δ := min (2 * γ - α) ((α - γ) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hα_sub_pos)
  have hκ₀_pos : 0 < (2 / δ) ^ 2 := sq_pos_of_pos (div_pos two_pos hδ_pos)
  have hκ_pos : 0 < κ := hκ₀_pos.trans_le hκ
  have hsqrt_ge : 2 / δ ≤ Real.sqrt κ := by
    calc 2 / δ = Real.sqrt ((2 / δ) ^ 2) := (Real.sqrt_sq (div_pos two_pos hδ_pos).le).symm
      _ ≤ Real.sqrt κ := Real.sqrt_le_sqrt hκ
  have hinv_sqrt_le : 1 / Real.sqrt κ ≤ δ / 2 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hκ_pos) two_pos, one_mul]
    exact ((div_le_iff₀ hδ_pos).1 hsqrt_ge).trans_eq (mul_comm _ _)
  have hp_gt2 : 2 < (α - γ) * Real.sqrt κ + 1 := by
    have hδ_le : δ ≤ (α - γ) / 2 := min_le_right _ _
    have hmul : 2 / ((α - γ) / 2) ≤ Real.sqrt κ :=
      (div_le_div_of_nonneg_left zero_le_two hδ_pos hδ_le).trans hsqrt_ge
    have h4 : 4 ≤ (α - γ) * Real.sqrt κ := by
      have := ((div_le_iff₀ (half_pos hα_sub_pos)).1 hmul).trans_eq (mul_comm _ _)
      linarith
    linarith
  have ha_simp : α - γ * ((a + 1) / a) = (α - γ) / 2 := by
    have : α - γ ≠ 0 := hα_sub_pos.ne'
    have : γ ≠ 0 := hγ_pos.ne'
    rw [ha_def]
    field_simp
    ring
  have hassump0 : ∀ᶠ t : ℝ in atTop,
      deriv (fun s : ℝ ↦ 1 / Real.sqrt (κ / s ^ (2 : ℝ))) t ≤
        min (2 * γ - α -
          γ * β * deriv (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t / (2 * (κ / t ^ (2 : ℝ))))
          (α - γ * ((a + 1) / a)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [deriv_inv_sqrt_rescaled_inv_sq hκ_pos ht, (hasDerivAt_rescaled_inv_sq κ ht).2,
      Real.rpow_two, ha_simp]
    have hbr1 : 2 * γ - α ≤
        2 * γ - α - γ * β * (-2 * κ / t ^ 3) / (2 * (κ / t ^ 2)) := by
      have hκ_ne : κ ≠ 0 := hκ_pos.ne'
      have hsimp : γ * β * (-2 * κ / t ^ 3) / (2 * (κ / t ^ 2)) = -(γ * β / t) := by
        field_simp
      rw [hsimp, sub_neg_eq_add]
      linarith [div_pos (mul_pos hγ_pos hβ) ht]
    have hδ_le_min : δ ≤ min (2 * γ - α - γ * β * (-2 * κ / t ^ 3) / (2 * (κ / t ^ 2)))
        ((α - γ) / 2) := min_le_min hbr1 le_rfl
    linarith [hinv_sqrt_le]
  have hgap_pos : 0 < 1 - 2 * γ * (α - γ) := sub_pos.2 hγ_quad
  set q := (1 - 2 * γ * (α - γ)) / 2
  have hq_pos : 0 < q := half_pos hgap_pos
  have hc_simp : 2 * γ * (α - γ) + γ / c - 1 = -q := by
    have : 1 - 2 * γ * (α - γ) ≠ 0 := hgap_pos.ne'
    have : γ ≠ 0 := hγ_pos.ne'
    simp only [hc_def, q]
    field_simp
    ring
  have hassump1 : ∀ᶠ t : ℝ in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * (κ / t ^ (2 : ℝ)) -
        β * deriv (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t ≤ 0 := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * β / q))] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have ht_ge : 2 * β / q ≤ t := (le_max_right _ _).trans ht
    rw [hc_simp, (hasDerivAt_rescaled_inv_sq κ ht_pos).2, Real.rpow_two]
    have hident : -q * (κ / t ^ 2) - β * (-2 * κ / t ^ 3) =
        (κ / t ^ 2) * (-q + 2 * β / t) := by field_simp; ring
    rw [hident]
    have h2β_le : 2 * β / t ≤ q := (div_le_iff₀ ht_pos).2
      (((div_le_iff₀ hq_pos).1 ht_ge).trans_eq (mul_comm t q))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hassump2 : ∀ᶠ t : ℝ in atTop,
      2 * β * (κ / t ^ (2 : ℝ)) ^ 2 +
        (2 - γ * β * Real.sqrt (κ / t ^ (2 : ℝ))) *
          deriv (fun s : ℝ ↦ κ / s ^ (2 : ℝ)) t ≤ 0 := by
    set R := (2 * β * κ + 2 * γ * β * Real.sqrt κ) / 4
    filter_upwards [eventually_ge_atTop (max 1 R)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have ht_ge : R ≤ t := (le_max_right _ _).trans ht
    rw [(hasDerivAt_rescaled_inv_sq κ ht_pos).2, Real.rpow_two,
      Real.sqrt_div hκ_pos.le, Real.sqrt_sq ht_pos.le]
    have hident : 2 * β * (κ / t ^ 2) ^ 2 +
        (2 - γ * β * (Real.sqrt κ / t)) * (-2 * κ / t ^ 3) =
        (κ / t ^ 3) * (-4 + 4 * R / t) := by
      simp only [R]
      field_simp
      ring
    rw [hident]
    have hR_le : 4 * R / t ≤ 4 := (div_le_iff₀ ht_pos).2 (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  exact ⟨hκ_pos, hp_gt2, hassump0, hassump1, hassump2⟩

/-- For every `0 < t₀`, `0 < α`, `0 < β`, and `0 ≤ l < 2`, there exists a positive scaling
threshold `κ₀ > 0` such that for all `κ ≥ κ₀`, the rescaled inverse-square Tikhonov schedule
`ε(t) = κ / t ^ 2` with `λ(t) = t ^ l` satisfies all standing asymptotic Lyapunov inequalities,
admits a unique strong global solution on `[t₀, +∞)` for every initial state `(x₀, x₁) : H × H`,
and achieves `O(1 / t ^ 2)` Moreau-envelope and proximal-objective convergence together with
`O(1 / t ^ (2 - l))` squared proximal displacement. -/
theorem rescaled_d_eq_two_fast_value_rates {Φ : H → EReal} (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty) {α β l t₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hl₀ : 0 ≤ l) (hl₂ : l < 2) (ht₀ : 0 < t₀) :
    ∃ κ₀ > 0, ∀ κ ≥ κ₀,
      let eps : ℝ → ℝ := fun t ↦ κ / t ^ (2 : ℝ)
      let lam : ℝ → ℝ := fun t ↦ t ^ l
      (∃ γ a c : ℝ, α / 2 ≤ γ ∧ γ < α ∧ 0 < a ∧ 0 < c ∧
        (∀ᶠ t in atTop,
          deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
            min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a))) ∧
        (∀ᶠ t in atTop,
          (2 * γ * (α - γ) + γ / c - 1) * eps t - β * deriv eps t ≤ 0) ∧
        (∀ᶠ t in atTop,
          2 * β * eps t ^ 2 + (2 - γ * β * Real.sqrt (eps t)) * deriv eps t ≤ 0)) ∧
      (∀ x₀ x₁ : H,
        ∃ x : ℝ → H, IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x ∧
          ∀ y : ℝ → H, IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ y →
            ∀ t ≥ t₀, y t = x t) ∧
      (∀ (x₀ x₁ : H) (x : ℝ → H),
        IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x →
        ∃ C₆ > 0, ∃ t₁ ≥ t₀, ∀ t ≥ t₁,
          moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤ C₆ / t ^ (2 : ℝ) ∧
          (Φ (proximalMap Φ (t ^ l).toNNReal (x t))).toReal - optValue Φ ≤ C₆ / t ^ (2 : ℝ) ∧
          ‖proximalMap Φ (t ^ l).toNNReal (x t) - x t‖ ^ 2 ≤ 2 * C₆ / t ^ (2 - l)) := by
  obtain ⟨γ, hγ_gt, hγ_lt, hγ_quad⟩ := exists_gamma_mem_Ioo_and_two_mul_sub_lt_one hα
  have hγ_pos : 0 < γ := (half_pos hα).trans hγ_gt
  set a := 2 * γ / (α - γ)
  set c := 2 * γ / (1 - 2 * γ * (α - γ))
  have ha_pos : 0 < a := div_pos (by positivity) (sub_pos.2 hγ_lt)
  have hc_pos : 0 < c := div_pos (by positivity) (sub_pos.2 hγ_quad)
  set δ := min (2 * γ - α) ((α - γ) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos (sub_pos.2 hγ_lt))
  set κ₀ := (2 / δ) ^ 2
  have hκ₀_pos : 0 < κ₀ := sq_pos_of_pos (div_pos two_pos hδ_pos)
  refine ⟨κ₀, hκ₀_pos, fun κ hκ ↦ ?_⟩
  intro eps lam
  obtain ⟨hκ_pos, hp_gt2, hassump0, hassump1, hassump2⟩ :=
    rescaled_d_eq_two_lyapunov_assumptions hβ hγ_gt hγ_lt hγ_quad rfl rfl hκ
  obtain ⟨hlam_c1, hlam_lb⟩ := contDiffOn_rpow_Ici hl₀ ht₀
  obtain ⟨hinv_c1, hinv_lim⟩ := contDiffOn_inv_rpow_Ici two_pos ht₀
  have heps_eq : eps = fun s : ℝ ↦ κ * (1 / s ^ (2 : ℝ)) := by ext s; simp only [eps]; ring
  have heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀) := by
    rw [heps_eq]; exact contDiffOn_const.mul hinv_c1
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    rw [heps_eq]; simpa only [mul_zero] using tendsto_const_nhds.mul hinv_lim
  have hlam₀_pos : 0 < t₀ ^ l := Real.rpow_pos_of_pos ht₀ l
  have hlam_pos : ∀ t ≥ t₀, 0 < lam t := fun t ht ↦ hlam₀_pos.trans_le (hlam_lb t ht)
  have heps_pos : ∀ t ≥ t₀, 0 < eps t := fun t ht ↦
    div_pos hκ_pos (Real.rpow_pos_of_pos (ht₀.trans_le ht) 2)
  have hdlam : ∀ t > t₀, 0 ≤ deriv lam t := fun t ht ↦
    (hasDerivAt_rpow_lam hl₀ (ht₀.trans ht)).2.2
  have hdeps : ∀ t > t₀, deriv eps t ≤ 0 := fun t ht ↦ by
    have ht_pos : 0 < t := ht₀.trans ht
    rw [(hasDerivAt_rescaled_inv_sq κ ht_pos).2]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg ht_pos.le 3)
  refine ⟨⟨γ, a, c, hγ_gt.le, hγ_lt, ha_pos, hc_pos, hassump0, hassump1, hassump2⟩,
    fun x₀ x₁ ↦ existsUnique_isStrongGlobalSolution hΦ hconv hlsc hβ.le hlam₀_pos hlam_lb
      heps_pos hlam_c1 heps_c1 x₀ x₁,
    fun x₀ x₁ x hx ↦ ?_⟩
  obtain ⟨t₁, ht₁_gt, hlyap⟩ :=
    lyapunov_energy_and_gradient_estimates hΦ hconv hlsc hmin hα hβ hγ_gt.le hγ_lt ha_pos hc_pos
      hlam_pos heps_pos hlam_c1 heps_c1 hdlam hdeps heps_lim hx hassump0 hassump1 hassump2
  have ht₁_pos : 0 < t₁ := ht₀.trans ht₁_gt
  set p := (α - γ) * Real.sqrt κ + 1
  have hp_sub2_pos : 0 < p - 2 := sub_pos.2 hp_gt2
  set K := l * κ ^ 2 * t₁ ^ (l - 2) + 2 * κ +
      4 * γ * (2 * a + c * γ) * Real.sqrt κ * (l + 1) ^ 2
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ l * κ ^ 2 * t₁ ^ (l - 2) :=
      mul_nonneg (mul_nonneg hl₀ (sq_nonneg _)) (Real.rpow_nonneg ht₁_pos.le _)
    have : 0 ≤ 4 * γ * (2 * a + c * γ) * Real.sqrt κ * (l + 1) ^ 2 := by positivity
    linarith
  have hEt₁_nn : 0 ≤ lyapunovEnergy Φ β γ eps lam t₀ x t₁ :=
    lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x (hlam_pos t₁ ht₁_gt.le) (heps_pos t₁ ht₁_gt.le)
  set C₆ := ‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2)) +
      lyapunovEnergy Φ β γ eps lam t₀ x t₁ * t₁ ^ (2 : ℝ) +
      κ * ‖minNormMinimizer Φ‖ ^ 2 / 2 + 1
  have hC₆_pos : 0 < C₆ := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨C₆, hC₆_pos, t₁, ht₁_gt.le, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₁_pos.trans_le ht
  obtain ⟨_, _, _, hint_Γg, _, hE_ineq⟩ := hlyap t ht
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (K / t₁ ^ p) * s ^ (p - 3)) volume t₁ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht₁_pos.trans_le hs.1).ne')
  have hint_le : ∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s ≤
      (K / t₁ ^ p) * (t ^ (p - 2) / (p - 2)) := by
    calc ∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s
        ≤ ∫ s in t₁..t, (K / t₁ ^ p) * s ^ (p - 3) := by
          refine intervalIntegral.integral_mono_on ht hint_Γg hint_rhs fun s hs ↦ ?_
          have hs_pos : 0 < s := ht₁_pos.trans_le hs.1
          have hg_le := forcingTerm_rescaled_d_eq_two_le a c hβ.le hγ_pos.le hκ_pos hl₀ hl₂
            ht₁_pos hs.1
          have hΓ_eq := integratingFactor_rescaled_d_eq_two α γ hκ_pos ht₁_pos hs.1
          calc integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s
              ≤ (s / t₁) ^ p * (K * s ^ (-3 : ℝ)) := by
                rw [hΓ_eq]
                exact mul_le_mul_of_nonneg_left hg_le
                  (Real.rpow_nonneg (div_nonneg hs_pos.le ht₁_pos.le) p)
            _ = (K / t₁ ^ p) * (s ^ p * s ^ (-3 : ℝ)) := by
                rw [Real.div_rpow hs_pos.le ht₁_pos.le]; ring
            _ = (K / t₁ ^ p) * s ^ (p - 3) := by
                rw [← Real.rpow_add hs_pos, show p + -3 = p - 3 by ring]
      _ = (K / t₁ ^ p) * ((t ^ (p - 2) - t₁ ^ (p - 2)) / (p - 2)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow_eq_sub_div ht₁_pos ht (by linarith : p - 3 ≠ -1),
            show p - 3 + 1 = p - 2 by ring]
      _ ≤ (K / t₁ ^ p) * (t ^ (p - 2) / (p - 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right
            (by linarith [Real.rpow_nonneg ht₁_pos.le (p - 2)]) hp_sub2_pos.le
  have hE_le : lyapunovEnergy Φ β γ eps lam t₀ x t ≤
      (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2)) +
        lyapunovEnergy Φ β γ eps lam t₀ x t₁ * t₁ ^ (2 : ℝ)) / t ^ (2 : ℝ) := by
    rw [integratingFactor_rescaled_d_eq_two α γ hκ_pos ht₁_pos ht,
      integratingFactor_self, one_mul, Real.div_rpow ht_pos.le ht₁_pos.le] at hE_ineq
    have hcoeff_nn : 0 ≤ ‖minNormMinimizer Φ‖ ^ 2 / (2 * (t ^ p / t₁ ^ p)) := by positivity
    have h1 : (‖minNormMinimizer Φ‖ ^ 2 / (2 * (t ^ p / t₁ ^ p))) *
          ((K / t₁ ^ p) * (t ^ (p - 2) / (p - 2))) =
        (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2))) / t ^ (2 : ℝ) := by
      have ht₁p_ne : t₁ ^ p ≠ 0 := (Real.rpow_pos_of_pos ht₁_pos p).ne'
      have hp2_ne : p - 2 ≠ 0 := hp_sub2_pos.ne'
      have hsub_eq : t ^ (p - 2) / t ^ p = 1 / t ^ (2 : ℝ) := by
        rw [← Real.rpow_sub ht_pos, show p - 2 - p = -2 by ring, Real.rpow_neg ht_pos.le, one_div]
      calc (‖minNormMinimizer Φ‖ ^ 2 / (2 * (t ^ p / t₁ ^ p))) *
            ((K / t₁ ^ p) * (t ^ (p - 2) / (p - 2)))
          = (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2))) * (t ^ (p - 2) / t ^ p) := by
              field_simp
        _ = (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2))) / t ^ (2 : ℝ) := by
              rw [hsub_eq]; ring
    have h2 : lyapunovEnergy Φ β γ eps lam t₀ x t₁ / (t ^ p / t₁ ^ p) ≤
        (lyapunovEnergy Φ β γ eps lam t₀ x t₁ * t₁ ^ (2 : ℝ)) / t ^ (2 : ℝ) := by
      have hpow_le : t₁ ^ (p - 2) ≤ t ^ (p - 2) :=
        Real.rpow_le_rpow ht₁_pos.le ht hp_sub2_pos.le
      have hratio_le : t₁ ^ p / t ^ p ≤ t₁ ^ (2 : ℝ) / t ^ (2 : ℝ) := by
        have ht₁_split : t₁ ^ p = t₁ ^ (p - 2) * t₁ ^ (2 : ℝ) := by
          rw [← Real.rpow_add ht₁_pos, sub_add_cancel]
        have ht_split : t ^ p = t ^ (p - 2) * t ^ (2 : ℝ) := by
          rw [← Real.rpow_add ht_pos, sub_add_cancel]
        rw [ht₁_split, ht_split, mul_div_mul_comm]
        have hle1 : t₁ ^ (p - 2) / t ^ (p - 2) ≤ 1 :=
          (div_le_one (Real.rpow_pos_of_pos ht_pos _)).2 hpow_le
        calc (t₁ ^ (p - 2) / t ^ (p - 2)) * (t₁ ^ (2 : ℝ) / t ^ (2 : ℝ))
            ≤ 1 * (t₁ ^ (2 : ℝ) / t ^ (2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = t₁ ^ (2 : ℝ) / t ^ (2 : ℝ) := one_mul _
      calc lyapunovEnergy Φ β γ eps lam t₀ x t₁ / (t ^ p / t₁ ^ p)
          = lyapunovEnergy Φ β γ eps lam t₀ x t₁ * (t₁ ^ p / t ^ p) := by
              rw [div_div_eq_mul_div, mul_div_assoc]
        _ ≤ lyapunovEnergy Φ β γ eps lam t₀ x t₁ * (t₁ ^ (2 : ℝ) / t ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio_le hEt₁_nn
        _ = (lyapunovEnergy Φ β γ eps lam t₀ x t₁ * t₁ ^ (2 : ℝ)) / t ^ (2 : ℝ) := by ring
    calc lyapunovEnergy Φ β γ eps lam t₀ x t
        ≤ (‖minNormMinimizer Φ‖ ^ 2 / (2 * (t ^ p / t₁ ^ p))) *
            ((K / t₁ ^ p) * (t ^ (p - 2) / (p - 2))) +
            lyapunovEnergy Φ β γ eps lam t₀ x t₁ / (t ^ p / t₁ ^ p) :=
          hE_ineq.trans (add_le_add (mul_le_mul_of_nonneg_left hint_le hcoeff_nn) le_rfl)
      _ ≤ (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2)) +
            lyapunovEnergy Φ β γ eps lam t₀ x t₁ * t₁ ^ (2 : ℝ)) / t ^ (2 : ℝ) := by
          rw [h1, add_div]
          exact add_le_add le_rfl h2
  have hb_env := (moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin
    β γ t₀ x (hlam_pos t (ht₁_gt.le.trans ht)) (heps_pos t (ht₁_gt.le.trans ht))).1
  have henv : moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ ≤ C₆ / t ^ (2 : ℝ) := by
    have ht2_pos : 0 ≤ 1 / t ^ (2 : ℝ) := one_div_nonneg.2 (Real.rpow_nonneg ht_pos.le 2)
    have hcomb : (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2)) +
          lyapunovEnergy Φ β γ eps lam t₀ x t₁ * t₁ ^ (2 : ℝ)) / t ^ (2 : ℝ) +
        (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 =
        (C₆ - 1) / t ^ (2 : ℝ) := by
      simp only [C₆, eps]
      ring
    calc moreauEnvelope Φ (t ^ l).toNNReal (x t) - optValue Φ
        ≤ lyapunovEnergy Φ β γ eps lam t₀ x t + (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 := hb_env
      _ ≤ (‖minNormMinimizer Φ‖ ^ 2 * K / (2 * (p - 2)) +
            lyapunovEnergy Φ β γ eps lam t₀ x t₁ * t₁ ^ (2 : ℝ)) / t ^ (2 : ℝ) +
          (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 := add_le_add hE_le le_rfl
      _ = (C₆ - 1) / t ^ (2 : ℝ) := hcomb
      _ ≤ C₆ / t ^ (2 : ℝ) := by rw [sub_div]; linarith
  obtain ⟨hprox_val, hprox_disp_raw⟩ :=
    prox_bounds_of_moreauEnvelope_sub_le hΦ hconv hlsc hmin ht_pos henv
  refine ⟨henv, hprox_val, hprox_disp_raw.trans_eq ?_⟩
  rw [mul_assoc, rpow_mul_div_rpow ht_pos]
  ring

end RescaledDEqTwo

end Papers.arxiv_2303_09980

end

end
