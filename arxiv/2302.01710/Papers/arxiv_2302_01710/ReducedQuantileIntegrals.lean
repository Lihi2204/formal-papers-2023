module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Mondal, Akshay Kumar Ojha, Sabyasachi
   Pani, "Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty
   Distributions", arXiv:2302.01710, https://arxiv.org/abs/2302.01710. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01710.TwoFoldReductions
public import Papers.arxiv_2302_01710.UncertainGeometricProgramming

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Closed-Form Expected-Value and Quantile Integrals for Reduced Two-Fold Distributions

This module formalizes under standard Lean axioms the exact closed-form tail integrals, expected
values, and quantile integrals $\int_0^1 \Phi^{-1}(\gamma)\,d\gamma$ across all six reduced
single-fold uncertainty distribution families (`reducedTriOptUD`, `reducedTriPesUD`,
`reducedTriExpUD`, `reducedTraOptUD`, `reducedTraPesUD`, `reducedTraExpUD`), together with explicit
pessimistic quantile inverses (`reducedTriPesInv`, `reducedTraPesInv`) and positivity and
integrability lemmas for nonnegatively supported reduced distributions ($0 \le a$).

## Main declarations

* `Papers.arxiv_2302_01710.reducedTriPesInv`, `Papers.arxiv_2302_01710.invUD_reducedTriPesUD`,
  `Papers.arxiv_2302_01710.reducedTraPesInv`, `Papers.arxiv_2302_01710.invUD_reducedTraPesUD`:
  Explicit quantile inverses for pessimistically reduced triangular and trapezoidal distributions.
* `Papers.arxiv_2302_01710.integral_one_sub_reducedTriOptUD`,
  `Papers.arxiv_2302_01710.expectedVal_of_reducedTriOptUD`,
  `Papers.arxiv_2302_01710.integral_invUD_reducedTriOptUD`,
  `Papers.arxiv_2302_01710.integral_reducedTriOptInv` (and `Pes` / `Exp` counterparts):
  Closed-form expected-value and quantile integrals for reduced triangular two-fold distributions.
* `Papers.arxiv_2302_01710.integral_one_sub_reducedTraOptUD`,
  `Papers.arxiv_2302_01710.expectedVal_of_reducedTraOptUD`,
  `Papers.arxiv_2302_01710.integral_invUD_reducedTraOptUD`,
  `Papers.arxiv_2302_01710.integral_reducedTraOptInv` (and `Pes` / `Exp` counterparts):
  Closed-form expected-value and quantile integrals for reduced trapezoidal two-fold distributions.
* `Papers.arxiv_2302_01710.integrableOn_invUD_reducedTriOptUD`,
  `Papers.arxiv_2302_01710.invUD_reducedTriOptUD_pos`,
  `Papers.arxiv_2302_01710.integral_invUD_reducedTriOptUD_pos` (and `Pes`, `Exp`, and trapezoidal
  counterparts): Integrability and strict positivity of quantiles and mean quantiles when $0 \le a$.

## Source correspondence

* `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v2`):
  - Reduced single-fold distributions and quantile inverses: `\label{thm.6}`–`\label{thm.11}`.
  - Expected coefficient integrals $\int_0^1 \Phi^{-1}(\gamma)\,d\gamma$ in the deterministic
    equivalent geometric programs: `\label{eq.5}` and `\label{sec.5}` (lines 1126 and 1291).
-/

@[expose] public section

namespace Papers.arxiv_2302_01710

/-! ### 1. Piecewise Band Integration Helpers -/

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma mid_left_bounds {a b : ℝ} (hab : a < b) :
    a < a + (b - a) / Real.sqrt 2 ∧ a + (b - a) / Real.sqrt 2 < b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hdiv : (b - a) / Real.sqrt 2 < b - a :=
    (div_lt_iff₀ sqrt_two_pos).mpr (by nlinarith [one_lt_sqrt_two])
  exact ⟨lt_add_of_pos_right a (div_pos hpos sqrt_two_pos), by linarith⟩

private lemma mid_right_bounds {z w : ℝ} (hzw : z < w) :
    z < w - (w - z) / Real.sqrt 2 ∧ w - (w - z) / Real.sqrt 2 < w := by
  have hpos : 0 < w - z := sub_pos.mpr hzw
  have hdiv : (w - z) / Real.sqrt 2 < w - z :=
    (div_lt_iff₀ sqrt_two_pos).mpr (by nlinarith [one_lt_sqrt_two])
  exact ⟨by linarith, sub_lt_self w (div_pos hpos sqrt_two_pos)⟩

private lemma integral_sub_sq (u v a : ℝ) :
    ∫ r in u..v, (r - a) ^ 2 = ((v - a) ^ 3 - (u - a) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) a, integral_pow]; norm_num

private lemma integral_const_sub_sq (u v w : ℝ) :
    ∫ r in u..v, (w - r) ^ 2 = ((w - u) ^ 3 - (w - v) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) w, integral_pow]; norm_num

private lemma integral_left_quad_band {a b D : ℝ} (hab : a < b) (hD : D ≠ 0) :
    (∫ r in a..(a + (b - a) / Real.sqrt 2), (r - a) ^ 2 / (D * (b - a))) +
      (∫ r in (a + (b - a) / Real.sqrt 2)..b,
        ((b - a) / D - (r - a) ^ 2 / (D * (b - a)))) =
      (2 - Real.sqrt 2) * (b - a) ^ 2 / (3 * D) := by
  set q := Real.sqrt 2
  have hq : q ≠ 0 := sqrt_two_pos.ne'
  have hq2 : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv3 : ((b - a) / q) ^ 3 = (b - a) ^ 3 / (2 * q) := by
    rw [div_pow, pow_succ q 2, hq2]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div,
    integral_sub_sq, integral_sub_sq]
  simp only [smul_eq_mul, sub_self, show a + (b - a) / q - a = (b - a) / q by ring,
    show b - (a + (b - a) / q) = (b - a) - (b - a) / q by ring, hdiv3]
  calc (((b - a) ^ 3 / (2 * q) - 0 ^ 3) / 3 / (D * (b - a)) +
        (((b - a) - (b - a) / q) * ((b - a) / D) -
          ((b - a) ^ 3 - (b - a) ^ 3 / (2 * q)) / 3 / (D * (b - a))))
      = ((2 * q - 2) * (b - a) ^ 2) / (3 * D * q) := by field_simp; ring
    _ = ((2 * q - q ^ 2) * (b - a) ^ 2) / (3 * D * q) := by rw [hq2]
    _ = (2 - q) * (b - a) ^ 2 / (3 * D) := by field_simp

private lemma integral_right_quad_band {z w D : ℝ} (hzw : z < w) (hD : D ≠ 0) :
    (∫ r in z..(w - (w - z) / Real.sqrt 2),
      ((w - z) / D - (w - r) ^ 2 / (D * (w - z)))) +
      (∫ r in (w - (w - z) / Real.sqrt 2)..w, (w - r) ^ 2 / (D * (w - z))) =
      (2 - Real.sqrt 2) * (w - z) ^ 2 / (3 * D) := by
  set q := Real.sqrt 2
  have hq : q ≠ 0 := sqrt_two_pos.ne'
  have hq2 : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv3 : ((w - z) / q) ^ 3 = (w - z) ^ 3 / (2 * q) := by
    rw [div_pow, pow_succ q 2, hq2]
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr hzw.ne'
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_const_sub_sq, integral_const_sub_sq]
  simp only [smul_eq_mul, sub_self,
    show w - (w - (w - z) / q) = (w - z) / q by ring,
    show w - (w - z) / q - z = (w - z) - (w - z) / q by ring, hdiv3]
  calc (((w - z) - (w - z) / q) * ((w - z) / D) -
          ((w - z) ^ 3 - (w - z) ^ 3 / (2 * q)) / 3 / (D * (w - z))) +
        ((w - z) ^ 3 / (2 * q) - 0 ^ 3) / 3 / (D * (w - z))
      = ((2 * q - 2) * (w - z) ^ 2) / (3 * D * q) := by field_simp; ring
    _ = ((2 * q - q ^ 2) * (w - z) ^ 2) / (3 * D * q) := by rw [hq2]
    _ = (2 - q) * (w - z) ^ 2 / (3 * D) := by field_simp

private lemma integral_mid_lin_band {b c D : ℝ} (hD : D ≠ 0) :
    (∫ r in b..((b + c) / 2), (2 * r - 2 * b) / D) +
      (∫ r in ((b + c) / 2)..c, (2 * c - 2 * r) / D) =
      (c - b) ^ 2 / (2 * D) := by
  have h1 : ∫ r in b..((b + c) / 2), r = (((b + c) / 2) ^ 2 - b ^ 2) / 2 := by simp
  have h2 : ∫ r in ((b + c) / 2)..c, r = (c ^ 2 - ((b + c) / 2) ^ 2) / 2 := by simp
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
  simp only [smul_eq_mul]; field_simp; ring

/-! ### 2. Pessimistic and Expected-Value Reduced Distribution Complements and Inverses -/

/-- Left tail evaluation of `reducedTriPesUD` for `x ≤ a`. -/
@[simp, grind =] theorem reducedTriPesUD_of_le_left {a b c θl θr α x : ℝ} (hx : x ≤ a) :
    reducedTriPesUD a b c θl θr α x = 0 := by
  rw [reducedTriPesUD_eq_opt_one_sub]; exact reducedTriOptUD_of_le_left hx

/-- Right tail evaluation of `reducedTriPesUD` for `c ≤ x` when `a < b < c`. -/
@[simp, grind =] theorem reducedTriPesUD_of_ge_right {a b c θl θr α x : ℝ} (hab : a < b)
    (hbc : b < c) (hx : c ≤ x) : reducedTriPesUD a b c θl θr α x = 1 := by
  rw [reducedTriPesUD_eq_opt_one_sub]; exact reducedTriOptUD_of_ge_right hab hbc hx

/-- Range bound `reducedTriPesUD a b c θl θr α x ∈ [0, 1]`. -/
theorem reducedTriPesUD_mem_Icc {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTriPesUD a b c θl θr α x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [reducedTriPesUD_eq_opt_one_sub]
  exact reducedTriOptUD_mem_Icc hab hbc hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩ x

/-- Realizability of `reducedTriPesUD` as an uncertainty distribution. -/
theorem isUncertaintyDist_reducedTriPesUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsUncertaintyDist (reducedTriPesUD a b c θl θr α) :=
  (isRegularUD_reducedTriPesUD hab hbc hθl hθr hα).isUncertaintyDist
    (reducedTriPesUD_mem_Icc hab hbc hθl hθr hα)

/-- Left tail evaluation of `reducedTriExpUD` for `x ≤ a`. -/
@[simp, grind =] theorem reducedTriExpUD_of_le_left {a b c θl θr x : ℝ} (hx : x ≤ a) :
    reducedTriExpUD a b c θl θr x = 0 := by
  rw [reducedTriExpUD_eq_opt_half]; exact reducedTriOptUD_of_le_left hx

/-- Right tail evaluation of `reducedTriExpUD` for `c ≤ x` when `a < b < c`. -/
@[simp, grind =] theorem reducedTriExpUD_of_ge_right {a b c θl θr x : ℝ} (hab : a < b)
    (hbc : b < c) (hx : c ≤ x) : reducedTriExpUD a b c θl θr x = 1 := by
  rw [reducedTriExpUD_eq_opt_half]; exact reducedTriOptUD_of_ge_right hab hbc hx

/-- Range bound `reducedTriExpUD a b c θl θr x ∈ [0, 1]`. -/
theorem reducedTriExpUD_mem_Icc {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    reducedTriExpUD a b c θl θr x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [reducedTriExpUD_eq_opt_half]
  exact reducedTriOptUD_mem_Icc hab hbc hθl hθr (by norm_num) x

/-- Explicit 4-branch quantile inverse $\Phi_{\tilde{\xi}_{\inf}}^{-1}(\gamma; \alpha)$ for
`reducedTriPesUD`. -/
noncomputable def reducedTriPesInv (a b c θl θr α γ : ℝ) : ℝ :=
  reducedTriOptInv a b c θl θr (1 - α) γ

/-- Definitional unfolding of `reducedTriPesInv`. -/
theorem reducedTriPesInv_def (a b c θl θr α γ : ℝ) :
    reducedTriPesInv a b c θl θr α γ = reducedTriOptInv a b c θl θr (1 - α) γ := rfl

/-- Right-inverse identity `reducedTriPesUD a b c θl θr α (reducedTriPesInv ... γ) = γ` for
`γ ∈ (0, 1)`. -/
theorem reducedTriPesUD_reducedTriPesInv {a b c θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    reducedTriPesUD a b c θl θr α (reducedTriPesInv a b c θl θr α γ) = γ := by
  rw [reducedTriPesUD_eq_opt_one_sub, reducedTriPesInv_def]
  exact reducedTriOptUD_reducedTriOptInv hab hbc hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ hγ

/-- Identification of the canonical quantile inverse `invUD (reducedTriPesUD ...)` with
`reducedTriPesInv` on `(0, 1)`. -/
theorem invUD_reducedTriPesUD {a b c θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTriPesUD a b c θl θr α) γ = reducedTriPesInv a b c θl θr α γ := by
  rw [show reducedTriPesUD a b c θl θr α = reducedTriOptUD a b c θl θr (1 - α) from
      funext (reducedTriPesUD_eq_opt_one_sub a b c θl θr α), reducedTriPesInv_def]
  exact invUD_reducedTriOptUD hab hbc hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩ hγ

/-- Left tail evaluation of `reducedTraPesUD` for `x ≤ a`. -/
@[simp, grind =] theorem reducedTraPesUD_of_le_left {a b c d θl θr α x : ℝ} (hx : x ≤ a) :
    reducedTraPesUD a b c d θl θr α x = 0 := by
  rw [reducedTraPesUD_eq_opt_one_sub]; exact reducedTraOptUD_of_le_left hx

/-- Right tail evaluation of `reducedTraPesUD` for `d ≤ x` when `a < b < c < d`. -/
@[simp, grind =] theorem reducedTraPesUD_of_ge_right {a b c d θl θr α x : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hx : d ≤ x) : reducedTraPesUD a b c d θl θr α x = 1 := by
  rw [reducedTraPesUD_eq_opt_one_sub]; exact reducedTraOptUD_of_ge_right hab hbc hcd hx

/-- Range bound `reducedTraPesUD a b c d θl θr α x ∈ [0, 1]`. -/
theorem reducedTraPesUD_mem_Icc {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    reducedTraPesUD a b c d θl θr α x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [reducedTraPesUD_eq_opt_one_sub]
  exact reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩ x

/-- Realizability of `reducedTraPesUD` as an uncertainty distribution. -/
theorem isUncertaintyDist_reducedTraPesUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsUncertaintyDist (reducedTraPesUD a b c d θl θr α) :=
  (isRegularUD_reducedTraPesUD hab hbc hcd hθl hθr hα).isUncertaintyDist
    (reducedTraPesUD_mem_Icc hab hbc hcd hθl hθr hα)

/-- Left tail evaluation of `reducedTraExpUD` for `x ≤ a`. -/
@[simp, grind =] theorem reducedTraExpUD_of_le_left {a b c d θl θr x : ℝ} (hx : x ≤ a) :
    reducedTraExpUD a b c d θl θr x = 0 := by
  rw [reducedTraExpUD_eq_opt_half]; exact reducedTraOptUD_of_le_left hx

/-- Right tail evaluation of `reducedTraExpUD` for `d ≤ x` when `a < b < c < d`. -/
@[simp, grind =] theorem reducedTraExpUD_of_ge_right {a b c d θl θr x : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hx : d ≤ x) : reducedTraExpUD a b c d θl θr x = 1 := by
  rw [reducedTraExpUD_eq_opt_half]; exact reducedTraOptUD_of_ge_right hab hbc hcd hx

/-- Range bound `reducedTraExpUD a b c d θl θr x ∈ [0, 1]`. -/
theorem reducedTraExpUD_mem_Icc {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    reducedTraExpUD a b c d θl θr x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [reducedTraExpUD_eq_opt_half]
  exact reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr (by norm_num) x

/-- Explicit 6-branch quantile inverse $\Phi_{\tilde{\xi}_{\inf}}^{-1}(\gamma; \alpha)$ for
`reducedTraPesUD`. -/
noncomputable def reducedTraPesInv (a b c d θl θr α γ : ℝ) : ℝ :=
  reducedTraOptInv a b c d θl θr (1 - α) γ

/-- Definitional unfolding of `reducedTraPesInv`. -/
theorem reducedTraPesInv_def (a b c d θl θr α γ : ℝ) :
    reducedTraPesInv a b c d θl θr α γ = reducedTraOptInv a b c d θl θr (1 - α) γ := rfl

/-- Right-inverse identity `reducedTraPesUD a b c d θl θr α (reducedTraPesInv ... γ) = γ` for
`γ ∈ (0, 1)`. -/
theorem reducedTraPesUD_reducedTraPesInv {a b c d θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    reducedTraPesUD a b c d θl θr α (reducedTraPesInv a b c d θl θr α γ) = γ := by
  rw [reducedTraPesUD_eq_opt_one_sub, reducedTraPesInv_def]
  exact reducedTraOptUD_reducedTraOptInv hab hbc hcd hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ hγ

/-- Identification of the canonical quantile inverse `invUD (reducedTraPesUD ...)` with
`reducedTraPesInv` on `(0, 1)`. -/
theorem invUD_reducedTraPesUD {a b c d θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTraPesUD a b c d θl θr α) γ = reducedTraPesInv a b c d θl θr α γ := by
  rw [show reducedTraPesUD a b c d θl θr α = reducedTraOptUD a b c d θl θr (1 - α) from
      funext (reducedTraPesUD_eq_opt_one_sub a b c d θl θr α), reducedTraPesInv_def]
  exact invUD_reducedTraOptUD hab hbc hcd hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩ hγ

private lemma reducedUD_support_props {Φ : ℝ → ℝ} {a z : ℝ} (hreg : IsRegularUD Φ)
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ x ≤ a, Φ x = 0)
    (hz : ∀ x ≥ z, Φ x = 1) :
    ((∫ γ in (0 : ℝ)..1, invUD Φ γ) = a + ∫ r in a..z, (1 - Φ r)) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, invUD Φ γ ∈ Set.Icc a z) ∧
      MeasureTheory.IntegrableOn (invUD Φ) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := by
  rcases isUncertaintyDist_iff_exists.mp (hreg.isUncertaintyDist hIcc) with
    ⟨Γ, inst, M, hM, ξ, hξ, hdist⟩
  have hreg' : IsRegularUD (uncertaintyDist M ξ) := hdist ▸ hreg
  have ha' : ∀ x ≤ a, uncertaintyDist M ξ x = 0 := fun x hx => hdist.symm ▸ ha x hx
  have hz' : ∀ x ≥ z, uncertaintyDist M ξ x = 1 := fun x hx => hdist.symm ▸ hz x hx
  have hev := @expectedVal_eq_add_intervalIntegral_of_support_Icc Γ inst M hM ξ hξ hreg' a z
    ha' hz'
  have hint := @integrableOn_invUD_of_support_Icc Γ inst M hM ξ hξ hreg' a z ha' hz'
  simp_rw [hdist] at hev hint
  exact ⟨hev.2.symm.trans hev.1, hint.1, hint.2⟩

/-! ### 3. Closed-Form Expected-Value and Quantile Integrals: Triangular Reductions -/

/-- Closed-form tail integral `a + ∫ r in a..c, (1 - reducedTriOptUD a b c θl θr α r)` for
`a < b < c`. -/
theorem integral_one_sub_reducedTriOptUD {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (θl θr α : ℝ) :
    a + ∫ r in a..c, (1 - reducedTriOptUD a b c θl θr α r) =
      (a + b + c) / 3 + (α * θl - (1 - α) * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  set s := α * θl - (1 - α) * θr
  let m₁ := a + (b - a) / Real.sqrt 2
  let m₂ := c - (c - b) / Real.sqrt 2
  rcases mid_left_bounds hab with ⟨ham₁, hm₁b⟩
  rcases mid_right_bounds hbc with ⟨hbm₂, hm₂c⟩
  have hca : c - a ≠ 0 := sub_ne_zero.mpr (hab.trans hbc).ne'
  have hcont_tri : Continuous (fun r => 1 - triangularUD a b c r) :=
    continuous_const.sub (continuous_triangularUD hab hbc)
  have hcont_diff : Continuous (fun r => triangularUD a b c r - reducedTriOptUD a b c θl θr α r) :=
    (continuous_triangularUD hab hbc).sub (continuous_reducedTriOptUD hab hbc)
  have hsplit_sum : (∫ r in a..c, (1 - reducedTriOptUD a b c θl θr α r)) =
      (∫ r in a..c, (1 - triangularUD a b c r)) +
        ∫ r in a..c, (triangularUD a b c r - reducedTriOptUD a b c θl θr α r) := by
    rw [← intervalIntegral.integral_add (hcont_tri.intervalIntegrable a c)
      (hcont_diff.intervalIntegrable a c)]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [hsplit_sum, ← add_assoc, integral_one_sub_triangularUD hab hbc]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable a b) (hcont_diff.intervalIntegrable b c),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable a m₁) (hcont_diff.intervalIntegrable m₁ b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable b m₂) (hcont_diff.intervalIntegrable m₂ c)]
  have heq1 : (Set.uIoo a m₁).EqOn
      (fun r => triangularUD a b c r - reducedTriOptUD a b c θl θr α r)
      (fun r => s * ((r - a) ^ 2 / ((c - a) * (b - a)))) := by
    rw [Set.uIoo_of_lt ham₁]; intro r ⟨h1, h2⟩
    dsimp only; rw [triangularUD_def, reducedTriOptUD_def]
    simp only [not_le.mpr h1, (h2.trans hm₁b).le, h2.le, ↓reduceIte]
    dsimp only [s]; ring
  have heq2 : (Set.uIoo m₁ b).EqOn
      (fun r => triangularUD a b c r - reducedTriOptUD a b c θl θr α r)
      (fun r => s * ((b - a) / (c - a) - (r - a) ^ 2 / ((c - a) * (b - a)))) := by
    rw [Set.uIoo_of_lt hm₁b]; intro r ⟨h1, h2⟩
    dsimp only; rw [triangularUD_def, reducedTriOptUD_def]
    simp only [not_le.mpr (ham₁.trans h1), not_le.mpr h1, h2.le, h2, ↓reduceIte]
    dsimp only [s]; ring
  have heq3 : (Set.uIoo b m₂).EqOn
      (fun r => triangularUD a b c r - reducedTriOptUD a b c θl θr α r)
      (fun r => s * ((c - b) / (c - a) - (c - r) ^ 2 / ((c - a) * (c - b)))) := by
    rw [Set.uIoo_of_lt hbm₂]; intro r ⟨h1, h2⟩
    dsimp only; rw [triangularUD_def, reducedTriOptUD_def]
    simp only [not_le.mpr (hab.trans h1), not_le.mpr (hm₁b.trans h1), not_le.mpr h1,
      not_lt.mpr h1.le, h1.ne', (h2.trans hm₂c).le, h2.le, ↓reduceIte]
    dsimp only [s]; ring
  have heq4 : (Set.uIoo m₂ c).EqOn
      (fun r => triangularUD a b c r - reducedTriOptUD a b c θl θr α r)
      (fun r => s * ((c - r) ^ 2 / ((c - a) * (c - b)))) := by
    rw [Set.uIoo_of_lt hm₂c]; intro r ⟨h1, h2⟩
    dsimp only; rw [triangularUD_def, reducedTriOptUD_def]
    simp only [not_le.mpr ((hab.trans hbm₂).trans h1), not_le.mpr ((hm₁b.trans hbm₂).trans h1),
      not_le.mpr (hbm₂.trans h1), not_lt.mpr (hbm₂.trans h1).le, (hbm₂.trans h1).ne',
      not_le.mpr h1, h2.le, h2, ↓reduceIte]
    dsimp only [s]; ring
  rw [intervalIntegral.integral_congr_uIoo heq1, intervalIntegral.integral_congr_uIoo heq2,
    intervalIntegral.integral_congr_uIoo heq3, intervalIntegral.integral_congr_uIoo heq4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← mul_add, ← mul_add,
    integral_left_quad_band hab hca, integral_right_quad_band hbc hca]
  ring

/-- Closed-form expected value of an uncertain variable with distribution
`reducedTriOptUD a b c θl θr α`. -/
theorem expectedVal_of_reducedTriOptUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c θl θr α : ℝ} (hξ : Measurable ξ)
    (hab : a < b) (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hdist : uncertaintyDist M ξ = reducedTriOptUD a b c θl θr α) :
    expectedVal M ξ =
      (a + b + c) / 3 + (α * θl - (1 - α) * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) :=
    hdist ▸ isRegularUD_reducedTriOptUD hab hbc hθl hθr hα
  rw [(expectedVal_eq_add_intervalIntegral_of_support_Icc hξ hreg
    (fun x hx => by rw [hdist]; exact reducedTriOptUD_of_le_left hx)
    (fun x hx => by rw [hdist]; exact reducedTriOptUD_of_ge_right hab hbc hx)).1]
  simp_rw [hdist]
  exact integral_one_sub_reducedTriOptUD hab hbc θl θr α

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, invUD (reducedTriOptUD a b c θl θr α) γ`. -/
theorem integral_invUD_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTriOptUD a b c θl θr α) γ) =
      (a + b + c) / 3 + (α * θl - (1 - α) * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  rw [(reducedUD_support_props (isRegularUD_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_mem_Icc hab hbc hθl hθr hα) (fun _ hx => reducedTriOptUD_of_le_left hx)
    (fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx)).1]
  exact integral_one_sub_reducedTriOptUD hab hbc θl θr α

/-- Agreement of the interval integrals of `invUD (reducedTriOptUD ...)` and `reducedTriOptInv`
over `0..1`. -/
theorem integral_invUD_reducedTriOptUD_eq_reducedTriOptInv {a b c θl θr α : ℝ}
    (hab : a < b) (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTriOptUD a b c θl θr α) γ) =
      ∫ γ in (0 : ℝ)..1, reducedTriOptInv a b c θl θr α γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun γ hγ =>
    invUD_reducedTriOptUD hab hbc hθl hθr hα hγ

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, reducedTriOptInv a b c θl θr α γ`. -/
theorem integral_reducedTriOptInv {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, reducedTriOptInv a b c θl θr α γ) =
      (a + b + c) / 3 + (α * θl - (1 - α) * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  rw [← integral_invUD_reducedTriOptUD_eq_reducedTriOptInv hab hbc hθl hθr hα]
  exact integral_invUD_reducedTriOptUD hab hbc hθl hθr hα

/-- Closed-form tail integral `a + ∫ r in a..c, (1 - reducedTriPesUD a b c θl θr α r)` for
`a < b < c`. -/
theorem integral_one_sub_reducedTriPesUD {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (θl θr α : ℝ) :
    a + ∫ r in a..c, (1 - reducedTriPesUD a b c θl θr α r) =
      (a + b + c) / 3 + ((1 - α) * θl - α * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  simp_rw [reducedTriPesUD_eq_opt_one_sub]
  rw [integral_one_sub_reducedTriOptUD hab hbc, sub_sub_cancel]

/-- Closed-form expected value of an uncertain variable with distribution
`reducedTriPesUD a b c θl θr α`. -/
theorem expectedVal_of_reducedTriPesUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c θl θr α : ℝ} (hξ : Measurable ξ)
    (hab : a < b) (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hdist : uncertaintyDist M ξ = reducedTriPesUD a b c θl θr α) :
    expectedVal M ξ =
      (a + b + c) / 3 + ((1 - α) * θl - α * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  have hdist' : uncertaintyDist M ξ = reducedTriOptUD a b c θl θr (1 - α) :=
    hdist.trans (funext (reducedTriPesUD_eq_opt_one_sub a b c θl θr α))
  rw [expectedVal_of_reducedTriOptUD hξ hab hbc hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ hdist', sub_sub_cancel]

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, invUD (reducedTriPesUD a b c θl θr α) γ`. -/
theorem integral_invUD_reducedTriPesUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTriPesUD a b c θl θr α) γ) =
      (a + b + c) / 3 + ((1 - α) * θl - α * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  rw [show reducedTriPesUD a b c θl θr α = reducedTriOptUD a b c θl θr (1 - α) from
      funext (reducedTriPesUD_eq_opt_one_sub a b c θl θr α),
    integral_invUD_reducedTriOptUD hab hbc hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩,
    sub_sub_cancel]

/-- Agreement of the interval integrals of `invUD (reducedTriPesUD ...)` and `reducedTriPesInv`
over `0..1`. -/
theorem integral_invUD_reducedTriPesUD_eq_reducedTriPesInv {a b c θl θr α : ℝ}
    (hab : a < b) (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTriPesUD a b c θl θr α) γ) =
      ∫ γ in (0 : ℝ)..1, reducedTriPesInv a b c θl θr α γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun γ hγ =>
    invUD_reducedTriPesUD hab hbc hθl hθr hα hγ

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, reducedTriPesInv a b c θl θr α γ`. -/
theorem integral_reducedTriPesInv {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, reducedTriPesInv a b c θl θr α γ) =
      (a + b + c) / 3 + ((1 - α) * θl - α * θr) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  rw [← integral_invUD_reducedTriPesUD_eq_reducedTriPesInv hab hbc hθl hθr hα]
  exact integral_invUD_reducedTriPesUD hab hbc hθl hθr hα

/-- Closed-form tail integral `a + ∫ r in a..c, (1 - reducedTriExpUD a b c θl θr r)` for
`a < b < c`. -/
theorem integral_one_sub_reducedTriExpUD {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (θl θr : ℝ) :
    a + ∫ r in a..c, (1 - reducedTriExpUD a b c θl θr r) =
      (a + b + c) / 3 + ((θl - θr) / 2) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  simp_rw [reducedTriExpUD_eq_opt_half]
  rw [integral_one_sub_reducedTriOptUD hab hbc]
  ring

/-- Closed-form expected value of an uncertain variable with distribution
`reducedTriExpUD a b c θl θr`. -/
theorem expectedVal_of_reducedTriExpUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c θl θr : ℝ} (hξ : Measurable ξ)
    (hab : a < b) (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hdist : uncertaintyDist M ξ = reducedTriExpUD a b c θl θr) :
    expectedVal M ξ =
      (a + b + c) / 3 + ((θl - θr) / 2) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  have hdist' : uncertaintyDist M ξ = reducedTriOptUD a b c θl θr (1 / 2) :=
    hdist.trans (funext (reducedTriExpUD_eq_opt_half a b c θl θr))
  rw [expectedVal_of_reducedTriOptUD hξ hab hbc hθl hθr (by norm_num) hdist']
  ring

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, invUD (reducedTriExpUD a b c θl θr) γ`. -/
theorem integral_invUD_reducedTriExpUD {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTriExpUD a b c θl θr) γ) =
      (a + b + c) / 3 + ((θl - θr) / 2) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  rw [show reducedTriExpUD a b c θl θr = reducedTriOptUD a b c θl θr (1 / 2) from
      funext (reducedTriExpUD_eq_opt_half a b c θl θr),
    integral_invUD_reducedTriOptUD hab hbc hθl hθr (by norm_num)]
  ring

/-- Agreement of the interval integrals of `invUD (reducedTriExpUD ...)` and `reducedTriExpInv`
over `0..1`. -/
theorem integral_invUD_reducedTriExpUD_eq_reducedTriExpInv {a b c θl θr : ℝ}
    (hab : a < b) (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTriExpUD a b c θl θr) γ) =
      ∫ γ in (0 : ℝ)..1, reducedTriExpInv a b c θl θr γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun γ hγ =>
    invUD_reducedTriExpUD hab hbc hθl hθr hγ

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, reducedTriExpInv a b c θl θr γ`. -/
theorem integral_reducedTriExpInv {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, reducedTriExpInv a b c θl θr γ) =
      (a + b + c) / 3 + ((θl - θr) / 2) *
        ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (c - b) ^ 2) / (3 * (c - a))) := by
  rw [← integral_invUD_reducedTriExpUD_eq_reducedTriExpInv hab hbc hθl hθr]
  exact integral_invUD_reducedTriExpUD hab hbc hθl hθr

/-! ### 4. Closed-Form Expected-Value and Quantile Integrals: Trapezoidal Reductions -/

/-- Closed-form tail integral `a + ∫ r in a..d, (1 - reducedTraOptUD a b c d θl θr α r)` for
`a < b < c < d`. -/
theorem integral_one_sub_reducedTraOptUD {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (θl θr α : ℝ) :
    a + ∫ r in a..d, (1 - reducedTraOptUD a b c d θl θr α r) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        (α * θl - (1 - α) * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  set D := d + c - a - b
  set s := α * θl - (1 - α) * θr
  let p₁ := a + (b - a) / Real.sqrt 2
  let p₂ := (b + c) / 2
  let p₃ := d - (d - c) / Real.sqrt 2
  rcases mid_left_bounds hab with ⟨hap₁, hp₁b⟩
  rcases mid_right_bounds hcd with ⟨hcp₃, hp₃d⟩
  have hbp₂ : b < (b + c) / 2 := by linarith
  have hp₂c : (b + c) / 2 < c := by linarith
  have hD : D ≠ 0 := by dsimp only [D]; linarith
  have hcont_tra : Continuous (fun r => 1 - trapezoidalUD a b c d r) :=
    continuous_const.sub (continuous_trapezoidalUD hab hbc hcd)
  have hcont_diff : Continuous
      (fun r => trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r) :=
    (continuous_trapezoidalUD hab hbc hcd).sub (continuous_reducedTraOptUD hab hbc hcd)
  have hsplit_sum : (∫ r in a..d, (1 - reducedTraOptUD a b c d θl θr α r)) =
      (∫ r in a..d, (1 - trapezoidalUD a b c d r)) +
        ∫ r in a..d, (trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r) := by
    rw [← intervalIntegral.integral_add (hcont_tra.intervalIntegrable a d)
      (hcont_diff.intervalIntegrable a d)]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [hsplit_sum, ← add_assoc, integral_one_sub_trapezoidalUD hab hbc hcd,
    show ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) / (3 * (d + c - a - b)) =
      (1 / (3 * D)) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) by
      dsimp only [D]; ring]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable a c) (hcont_diff.intervalIntegrable c d),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable a b) (hcont_diff.intervalIntegrable b c),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable a p₁) (hcont_diff.intervalIntegrable p₁ b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable b p₂) (hcont_diff.intervalIntegrable p₂ c),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable c p₃) (hcont_diff.intervalIntegrable p₃ d)]
  have heq1 : (Set.uIoo a p₁).EqOn
      (fun r => trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r)
      (fun r => s * ((r - a) ^ 2 / (D * (b - a)))) := by
    rw [Set.uIoo_of_lt hap₁]; intro r ⟨h1, h2⟩
    dsimp only; rw [trapezoidalUD_def, reducedTraOptUD_def]
    simp only [not_le.mpr h1, (h2.trans hp₁b).le, h2.le, ↓reduceIte]
    dsimp only [D, s]; ring
  have heq2 : (Set.uIoo p₁ b).EqOn
      (fun r => trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r)
      (fun r => s * ((b - a) / D - (r - a) ^ 2 / (D * (b - a)))) := by
    rw [Set.uIoo_of_lt hp₁b]; intro r ⟨h1, h2⟩
    dsimp only; rw [trapezoidalUD_def, reducedTraOptUD_def]
    simp only [not_le.mpr (hap₁.trans h1), not_le.mpr h1, h2.le, h2, ↓reduceIte]
    dsimp only [D, s]; ring
  have heq3 : (Set.uIoo b p₂).EqOn
      (fun r => trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r)
      (fun r => s * ((2 * r - 2 * b) / D)) := by
    rw [Set.uIoo_of_lt hbp₂]; intro r ⟨h1, h2⟩
    dsimp only; rw [trapezoidalUD_def, reducedTraOptUD_def]
    simp only [not_le.mpr (hab.trans h1), not_le.mpr (hp₁b.trans h1), not_le.mpr h1,
      not_lt.mpr h1.le, h1.ne', (h2.trans hp₂c).le, h2.le, ↓reduceIte]
    dsimp only [D, s]; ring
  have heq4 : (Set.uIoo p₂ c).EqOn
      (fun r => trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r)
      (fun r => s * ((2 * c - 2 * r) / D)) := by
    rw [Set.uIoo_of_lt hp₂c]; intro r ⟨h1, h2⟩
    dsimp only; rw [trapezoidalUD_def, reducedTraOptUD_def]
    simp only [not_le.mpr ((hab.trans hbp₂).trans h1), not_le.mpr ((hp₁b.trans hbp₂).trans h1),
      not_le.mpr (hbp₂.trans h1), not_lt.mpr (hbp₂.trans h1).le, (hbp₂.trans h1).ne',
      not_le.mpr h1, h2.le, h2, ↓reduceIte]
    dsimp only [D, s]; ring
  have heq5 : (Set.uIoo c p₃).EqOn
      (fun r => trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r)
      (fun r => s * ((d - c) / D - (d - r) ^ 2 / (D * (d - c)))) := by
    rw [Set.uIoo_of_lt hcp₃]; intro r ⟨h1, h2⟩
    dsimp only; rw [trapezoidalUD_def, reducedTraOptUD_def]
    simp only [not_le.mpr (((hab.trans hbc).trans h1)),
      not_le.mpr (((hp₁b.trans hbc).trans h1)),
      not_le.mpr (hbc.trans h1), not_lt.mpr (hbc.trans h1).le, (hbc.trans h1).ne',
      not_le.mpr (hp₂c.trans h1), not_le.mpr h1, not_lt.mpr h1.le, h1.ne',
      (h2.trans hp₃d).le, h2.le, ↓reduceIte]
    dsimp only [D, s]; ring
  have heq6 : (Set.uIoo p₃ d).EqOn
      (fun r => trapezoidalUD a b c d r - reducedTraOptUD a b c d θl θr α r)
      (fun r => s * ((d - r) ^ 2 / (D * (d - c)))) := by
    rw [Set.uIoo_of_lt hp₃d]; intro r ⟨h1, h2⟩
    dsimp only; rw [trapezoidalUD_def, reducedTraOptUD_def]
    simp only [not_le.mpr (((hab.trans hbc).trans hcp₃).trans h1),
      not_le.mpr (((hp₁b.trans hbc).trans hcp₃).trans h1),
      not_le.mpr ((hbc.trans hcp₃).trans h1),
      not_lt.mpr ((hbc.trans hcp₃).trans h1).le, ((hbc.trans hcp₃).trans h1).ne',
      not_le.mpr ((hp₂c.trans hcp₃).trans h1), not_le.mpr (hcp₃.trans h1),
      not_lt.mpr (hcp₃.trans h1).le, (hcp₃.trans h1).ne',
      not_le.mpr h1, h2.le, h2, ↓reduceIte]
    dsimp only [D, s]; ring
  rw [intervalIntegral.integral_congr_uIoo heq1, intervalIntegral.integral_congr_uIoo heq2,
    intervalIntegral.integral_congr_uIoo heq3, intervalIntegral.integral_congr_uIoo heq4,
    intervalIntegral.integral_congr_uIoo heq5, intervalIntegral.integral_congr_uIoo heq6,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← mul_add, ← mul_add, ← mul_add, ← mul_add,
    integral_left_quad_band hab hD, integral_mid_lin_band hD, integral_right_quad_band hcd hD]
  ring

/-- Closed-form expected value of an uncertain variable with distribution
`reducedTraOptUD a b c d θl θr α`. -/
theorem expectedVal_of_reducedTraOptUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c d θl θr α : ℝ} (hξ : Measurable ξ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hdist : uncertaintyDist M ξ = reducedTraOptUD a b c d θl θr α) :
    expectedVal M ξ =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        (α * θl - (1 - α) * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  have hreg : IsRegularUD (uncertaintyDist M ξ) :=
    hdist ▸ isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα
  rw [(expectedVal_eq_add_intervalIntegral_of_support_Icc hξ hreg
    (fun x hx => by rw [hdist]; exact reducedTraOptUD_of_le_left hx)
    (fun x hx => by rw [hdist]; exact reducedTraOptUD_of_ge_right hab hbc hcd hx)).1]
  simp_rw [hdist]
  exact integral_one_sub_reducedTraOptUD hab hbc hcd θl θr α

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, invUD (reducedTraOptUD a b c d θl θr α) γ`. -/
theorem integral_invUD_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTraOptUD a b c d θl θr α) γ) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        (α * θl - (1 - α) * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  rw [(reducedUD_support_props (isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr hα) (fun _ hx => reducedTraOptUD_of_le_left hx)
    (fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx)).1]
  exact integral_one_sub_reducedTraOptUD hab hbc hcd θl θr α

/-- Agreement of the interval integrals of `invUD (reducedTraOptUD ...)` and `reducedTraOptInv`
over `0..1`. -/
theorem integral_invUD_reducedTraOptUD_eq_reducedTraOptInv {a b c d θl θr α : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTraOptUD a b c d θl θr α) γ) =
      ∫ γ in (0 : ℝ)..1, reducedTraOptInv a b c d θl θr α γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun γ hγ =>
    invUD_reducedTraOptUD hab hbc hcd hθl hθr hα hγ

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, reducedTraOptInv a b c d θl θr α γ`. -/
theorem integral_reducedTraOptInv {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, reducedTraOptInv a b c d θl θr α γ) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        (α * θl - (1 - α) * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  rw [← integral_invUD_reducedTraOptUD_eq_reducedTraOptInv hab hbc hcd hθl hθr hα]
  exact integral_invUD_reducedTraOptUD hab hbc hcd hθl hθr hα

/-- Closed-form tail integral `a + ∫ r in a..d, (1 - reducedTraPesUD a b c d θl θr α r)` for
`a < b < c < d`. -/
theorem integral_one_sub_reducedTraPesUD {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (θl θr α : ℝ) :
    a + ∫ r in a..d, (1 - reducedTraPesUD a b c d θl θr α r) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((1 - α) * θl - α * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  simp_rw [reducedTraPesUD_eq_opt_one_sub]
  rw [integral_one_sub_reducedTraOptUD hab hbc hcd, sub_sub_cancel]

/-- Closed-form expected value of an uncertain variable with distribution
`reducedTraPesUD a b c d θl θr α`. -/
theorem expectedVal_of_reducedTraPesUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c d θl θr α : ℝ} (hξ : Measurable ξ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hdist : uncertaintyDist M ξ = reducedTraPesUD a b c d θl θr α) :
    expectedVal M ξ =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((1 - α) * θl - α * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  have hdist' : uncertaintyDist M ξ = reducedTraOptUD a b c d θl θr (1 - α) :=
    hdist.trans (funext (reducedTraPesUD_eq_opt_one_sub a b c d θl θr α))
  rw [expectedVal_of_reducedTraOptUD hξ hab hbc hcd hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ hdist', sub_sub_cancel]

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, invUD (reducedTraPesUD a b c d θl θr α) γ`. -/
theorem integral_invUD_reducedTraPesUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTraPesUD a b c d θl θr α) γ) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((1 - α) * θl - α * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  rw [show reducedTraPesUD a b c d θl θr α = reducedTraOptUD a b c d θl θr (1 - α) from
      funext (reducedTraPesUD_eq_opt_one_sub a b c d θl θr α),
    integral_invUD_reducedTraOptUD hab hbc hcd hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩,
    sub_sub_cancel]

/-- Agreement of the interval integrals of `invUD (reducedTraPesUD ...)` and `reducedTraPesInv`
over `0..1`. -/
theorem integral_invUD_reducedTraPesUD_eq_reducedTraPesInv {a b c d θl θr α : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTraPesUD a b c d θl θr α) γ) =
      ∫ γ in (0 : ℝ)..1, reducedTraPesInv a b c d θl θr α γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun γ hγ =>
    invUD_reducedTraPesUD hab hbc hcd hθl hθr hα hγ

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, reducedTraPesInv a b c d θl θr α γ`. -/
theorem integral_reducedTraPesInv {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, reducedTraPesInv a b c d θl θr α γ) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((1 - α) * θl - α * θr) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  rw [← integral_invUD_reducedTraPesUD_eq_reducedTraPesInv hab hbc hcd hθl hθr hα]
  exact integral_invUD_reducedTraPesUD hab hbc hcd hθl hθr hα

/-- Closed-form tail integral `a + ∫ r in a..d, (1 - reducedTraExpUD a b c d θl θr r)` for
`a < b < c < d`. -/
theorem integral_one_sub_reducedTraExpUD {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (θl θr : ℝ) :
    a + ∫ r in a..d, (1 - reducedTraExpUD a b c d θl θr r) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((θl - θr) / 2) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  simp_rw [reducedTraExpUD_eq_opt_half]
  rw [integral_one_sub_reducedTraOptUD hab hbc hcd]
  ring

/-- Closed-form expected value of an uncertain variable with distribution
`reducedTraExpUD a b c d θl θr`. -/
theorem expectedVal_of_reducedTraExpUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} {a b c d θl θr : ℝ} (hξ : Measurable ξ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hdist : uncertaintyDist M ξ = reducedTraExpUD a b c d θl θr) :
    expectedVal M ξ =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((θl - θr) / 2) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  have hdist' : uncertaintyDist M ξ = reducedTraOptUD a b c d θl θr (1 / 2) :=
    hdist.trans (funext (reducedTraExpUD_eq_opt_half a b c d θl θr))
  rw [expectedVal_of_reducedTraOptUD hξ hab hbc hcd hθl hθr (by norm_num) hdist']
  ring

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, invUD (reducedTraExpUD a b c d θl θr) γ`. -/
theorem integral_invUD_reducedTraExpUD {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTraExpUD a b c d θl θr) γ) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((θl - θr) / 2) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  rw [show reducedTraExpUD a b c d θl θr = reducedTraOptUD a b c d θl θr (1 / 2) from
      funext (reducedTraExpUD_eq_opt_half a b c d θl θr),
    integral_invUD_reducedTraOptUD hab hbc hcd hθl hθr (by norm_num)]
  ring

/-- Agreement of the interval integrals of `invUD (reducedTraExpUD ...)` and `reducedTraExpInv`
over `0..1`. -/
theorem integral_invUD_reducedTraExpUD_eq_reducedTraExpInv {a b c d θl θr : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, invUD (reducedTraExpUD a b c d θl θr) γ) =
      ∫ γ in (0 : ℝ)..1, reducedTraExpInv a b c d θl θr γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun γ hγ =>
    invUD_reducedTraExpUD hab hbc hcd hθl hθr hγ

/-- Closed-form quantile integral `∫ γ in (0 : ℝ)..1, reducedTraExpInv a b c d θl θr γ`. -/
theorem integral_reducedTraExpInv {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    (∫ γ in (0 : ℝ)..1, reducedTraExpInv a b c d θl θr γ) =
      (1 / (3 * (d + c - a - b))) * ((d ^ 3 - c ^ 3) / (d - c) - (b ^ 3 - a ^ 3) / (b - a)) +
        ((θl - θr) / 2) *
          ((2 - Real.sqrt 2) * ((b - a) ^ 2 + (d - c) ^ 2) / (3 * (d + c - a - b)) +
            (c - b) ^ 2 / (2 * (d + c - a - b))) := by
  rw [← integral_invUD_reducedTraExpUD_eq_reducedTraExpInv hab hbc hcd hθl hθr]
  exact integral_invUD_reducedTraExpUD hab hbc hcd hθl hθr

/-! ### 5. Positivity and Integrability Helpers for Nonnegatively Supported Reduced Distributions -/

/-- Support enclosure `invUD (reducedTriOptUD a b c θl θr α) γ ∈ [a, c]` for `γ ∈ (0, 1)`. -/
theorem invUD_reducedTriOptUD_mem_Icc {a b c θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTriOptUD a b c θl θr α) γ ∈ Set.Icc a c :=
  (reducedUD_support_props (isRegularUD_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_mem_Icc hab hbc hθl hθr hα) (fun _ hx => reducedTriOptUD_of_le_left hx)
    (fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx)).2.1 γ hγ

/-- Integrability of `invUD (reducedTriOptUD a b c θl θr α)` on `(0, 1)`. -/
theorem integrableOn_invUD_reducedTriOptUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (invUD (reducedTriOptUD a b c θl θr α)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume :=
  (reducedUD_support_props (isRegularUD_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_mem_Icc hab hbc hθl hθr hα) (fun _ hx => reducedTriOptUD_of_le_left hx)
    (fun _ hx => reducedTriOptUD_of_ge_right hab hbc hx)).2.2

/-- Zero evaluation `reducedTriOptUD a b c θl θr α 0 = 0` when `0 ≤ a`. -/
theorem reducedTriOptUD_apply_zero {a : ℝ} (ha0 : 0 ≤ a) (b c θl θr α : ℝ) :
    reducedTriOptUD a b c θl θr α 0 = 0 :=
  reducedTriOptUD_of_le_left ha0

/-- Strict positivity `0 < invUD (reducedTriOptUD a b c θl θr α) γ` for `γ ∈ (0, 1)` when `0 ≤ a`.
-/
theorem invUD_reducedTriOptUD_pos {a b c θl θr α γ : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invUD (reducedTriOptUD a b c θl θr α) γ :=
  invUD_pos_of_apply_zero (isRegularUD_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_mem_Icc hab hbc hθl hθr hα) (reducedTriOptUD_apply_zero ha0 b c θl θr α) hγ

/-- Strict positivity `0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTriOptUD a b c θl θr α) γ` when
`0 ≤ a`. -/
theorem integral_invUD_reducedTriOptUD_pos {a b c θl θr α : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTriOptUD a b c θl θr α) γ :=
  intervalIntegral_invUD_pos_of_apply_zero (isRegularUD_reducedTriOptUD hab hbc hθl hθr hα)
    (reducedTriOptUD_mem_Icc hab hbc hθl hθr hα) (reducedTriOptUD_apply_zero ha0 b c θl θr α)
    (integrableOn_invUD_reducedTriOptUD hab hbc hθl hθr hα)

/-- Integrability of `invUD (reducedTriPesUD a b c θl θr α)` on `(0, 1)`. -/
theorem integrableOn_invUD_reducedTriPesUD {a b c θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (invUD (reducedTriPesUD a b c θl θr α)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume := by
  rw [show reducedTriPesUD a b c θl θr α = reducedTriOptUD a b c θl θr (1 - α) from
      funext (reducedTriPesUD_eq_opt_one_sub a b c θl θr α)]
  exact integrableOn_invUD_reducedTriOptUD hab hbc hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Zero evaluation `reducedTriPesUD a b c θl θr α 0 = 0` when `0 ≤ a`. -/
theorem reducedTriPesUD_apply_zero {a : ℝ} (ha0 : 0 ≤ a) (b c θl θr α : ℝ) :
    reducedTriPesUD a b c θl θr α 0 = 0 :=
  reducedTriPesUD_of_le_left ha0

/-- Strict positivity `0 < invUD (reducedTriPesUD a b c θl θr α) γ` for `γ ∈ (0, 1)` when `0 ≤ a`.
-/
theorem invUD_reducedTriPesUD_pos {a b c θl θr α γ : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invUD (reducedTriPesUD a b c θl θr α) γ := by
  rw [show reducedTriPesUD a b c θl θr α = reducedTriOptUD a b c θl θr (1 - α) from
      funext (reducedTriPesUD_eq_opt_one_sub a b c θl θr α)]
  exact invUD_reducedTriOptUD_pos ha0 hab hbc hθl hθr ⟨by linarith [hα.2], by linarith [hα.1]⟩ hγ

/-- Strict positivity `0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTriPesUD a b c θl θr α) γ` when
`0 ≤ a`. -/
theorem integral_invUD_reducedTriPesUD_pos {a b c θl θr α : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTriPesUD a b c θl θr α) γ := by
  rw [show reducedTriPesUD a b c θl θr α = reducedTriOptUD a b c θl θr (1 - α) from
      funext (reducedTriPesUD_eq_opt_one_sub a b c θl θr α)]
  exact integral_invUD_reducedTriOptUD_pos ha0 hab hbc hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Integrability of `invUD (reducedTriExpUD a b c θl θr)` on `(0, 1)`. -/
theorem integrableOn_invUD_reducedTriExpUD {a b c θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (invUD (reducedTriExpUD a b c θl θr)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume := by
  rw [show reducedTriExpUD a b c θl θr = reducedTriOptUD a b c θl θr (1 / 2) from
      funext (reducedTriExpUD_eq_opt_half a b c θl θr)]
  exact integrableOn_invUD_reducedTriOptUD hab hbc hθl hθr (by norm_num)

/-- Zero evaluation `reducedTriExpUD a b c θl θr 0 = 0` when `0 ≤ a`. -/
theorem reducedTriExpUD_apply_zero {a : ℝ} (ha0 : 0 ≤ a) (b c θl θr : ℝ) :
    reducedTriExpUD a b c θl θr 0 = 0 :=
  reducedTriExpUD_of_le_left ha0

/-- Strict positivity `0 < invUD (reducedTriExpUD a b c θl θr) γ` for `γ ∈ (0, 1)` when `0 ≤ a`. -/
theorem invUD_reducedTriExpUD_pos {a b c θl θr γ : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invUD (reducedTriExpUD a b c θl θr) γ := by
  rw [show reducedTriExpUD a b c θl θr = reducedTriOptUD a b c θl θr (1 / 2) from
      funext (reducedTriExpUD_eq_opt_half a b c θl θr)]
  exact invUD_reducedTriOptUD_pos ha0 hab hbc hθl hθr (by norm_num) hγ

/-- Strict positivity `0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTriExpUD a b c θl θr) γ` when `0 ≤ a`.
-/
theorem integral_invUD_reducedTriExpUD_pos {a b c θl θr : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTriExpUD a b c θl θr) γ := by
  rw [show reducedTriExpUD a b c θl θr = reducedTriOptUD a b c θl θr (1 / 2) from
      funext (reducedTriExpUD_eq_opt_half a b c θl θr)]
  exact integral_invUD_reducedTriOptUD_pos ha0 hab hbc hθl hθr (by norm_num)

/-- Support enclosure `invUD (reducedTraOptUD a b c d θl θr α) γ ∈ [a, d]` for `γ ∈ (0, 1)`. -/
theorem invUD_reducedTraOptUD_mem_Icc {a b c d θl θr α γ : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD (reducedTraOptUD a b c d θl θr α) γ ∈ Set.Icc a d :=
  (reducedUD_support_props (isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr hα) (fun _ hx => reducedTraOptUD_of_le_left hx)
    (fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx)).2.1 γ hγ

/-- Integrability of `invUD (reducedTraOptUD a b c d θl θr α)` on `(0, 1)`. -/
theorem integrableOn_invUD_reducedTraOptUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (invUD (reducedTraOptUD a b c d θl θr α)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume :=
  (reducedUD_support_props (isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr hα) (fun _ hx => reducedTraOptUD_of_le_left hx)
    (fun _ hx => reducedTraOptUD_of_ge_right hab hbc hcd hx)).2.2

/-- Zero evaluation `reducedTraOptUD a b c d θl θr α 0 = 0` when `0 ≤ a`. -/
theorem reducedTraOptUD_apply_zero {a : ℝ} (ha0 : 0 ≤ a) (b c d θl θr α : ℝ) :
    reducedTraOptUD a b c d θl θr α 0 = 0 :=
  reducedTraOptUD_of_le_left ha0

/-- Strict positivity `0 < invUD (reducedTraOptUD a b c d θl θr α) γ` for `γ ∈ (0, 1)` when `0 ≤ a`.
-/
theorem invUD_reducedTraOptUD_pos {a b c d θl θr α γ : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invUD (reducedTraOptUD a b c d θl θr α) γ :=
  invUD_pos_of_apply_zero (isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_apply_zero ha0 b c d θl θr α) hγ

/-- Strict positivity `0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTraOptUD a b c d θl θr α) γ` when
`0 ≤ a`. -/
theorem integral_invUD_reducedTraOptUD_pos {a b c d θl θr α : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTraOptUD a b c d θl θr α) γ :=
  intervalIntegral_invUD_pos_of_apply_zero (isRegularUD_reducedTraOptUD hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_mem_Icc hab hbc hcd hθl hθr hα)
    (reducedTraOptUD_apply_zero ha0 b c d θl θr α)
    (integrableOn_invUD_reducedTraOptUD hab hbc hcd hθl hθr hα)

/-- Integrability of `invUD (reducedTraPesUD a b c d θl θr α)` on `(0, 1)`. -/
theorem integrableOn_invUD_reducedTraPesUD {a b c d θl θr α : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (invUD (reducedTraPesUD a b c d θl θr α)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume := by
  rw [show reducedTraPesUD a b c d θl θr α = reducedTraOptUD a b c d θl θr (1 - α) from
      funext (reducedTraPesUD_eq_opt_one_sub a b c d θl θr α)]
  exact integrableOn_invUD_reducedTraOptUD hab hbc hcd hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Zero evaluation `reducedTraPesUD a b c d θl θr α 0 = 0` when `0 ≤ a`. -/
theorem reducedTraPesUD_apply_zero {a : ℝ} (ha0 : 0 ≤ a) (b c d θl θr α : ℝ) :
    reducedTraPesUD a b c d θl θr α 0 = 0 :=
  reducedTraPesUD_of_le_left ha0

/-- Strict positivity `0 < invUD (reducedTraPesUD a b c d θl θr α) γ` for `γ ∈ (0, 1)` when `0 ≤ a`.
-/
theorem invUD_reducedTraPesUD_pos {a b c d θl θr α γ : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invUD (reducedTraPesUD a b c d θl θr α) γ := by
  rw [show reducedTraPesUD a b c d θl θr α = reducedTraOptUD a b c d θl θr (1 - α) from
      funext (reducedTraPesUD_eq_opt_one_sub a b c d θl θr α)]
  exact invUD_reducedTraOptUD_pos ha0 hab hbc hcd hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ hγ

/-- Strict positivity `0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTraPesUD a b c d θl θr α) γ` when
`0 ≤ a`. -/
theorem integral_invUD_reducedTraPesUD_pos {a b c d θl θr α : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTraPesUD a b c d θl θr α) γ := by
  rw [show reducedTraPesUD a b c d θl θr α = reducedTraOptUD a b c d θl θr (1 - α) from
      funext (reducedTraPesUD_eq_opt_one_sub a b c d θl θr α)]
  exact integral_invUD_reducedTraOptUD_pos ha0 hab hbc hcd hθl hθr
    ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Integrability of `invUD (reducedTraExpUD a b c d θl θr)` on `(0, 1)`. -/
theorem integrableOn_invUD_reducedTraExpUD {a b c d θl θr : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1) (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (invUD (reducedTraExpUD a b c d θl θr)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume := by
  rw [show reducedTraExpUD a b c d θl θr = reducedTraOptUD a b c d θl θr (1 / 2) from
      funext (reducedTraExpUD_eq_opt_half a b c d θl θr)]
  exact integrableOn_invUD_reducedTraOptUD hab hbc hcd hθl hθr (by norm_num)

/-- Zero evaluation `reducedTraExpUD a b c d θl θr 0 = 0` when `0 ≤ a`. -/
theorem reducedTraExpUD_apply_zero {a : ℝ} (ha0 : 0 ≤ a) (b c d θl θr : ℝ) :
    reducedTraExpUD a b c d θl θr 0 = 0 :=
  reducedTraExpUD_of_le_left ha0

/-- Strict positivity `0 < invUD (reducedTraExpUD a b c d θl θr) γ` for `γ ∈ (0, 1)` when `0 ≤ a`.
-/
theorem invUD_reducedTraExpUD_pos {a b c d θl θr γ : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invUD (reducedTraExpUD a b c d θl θr) γ := by
  rw [show reducedTraExpUD a b c d θl θr = reducedTraOptUD a b c d θl θr (1 / 2) from
      funext (reducedTraExpUD_eq_opt_half a b c d θl θr)]
  exact invUD_reducedTraOptUD_pos ha0 hab hbc hcd hθl hθr (by norm_num) hγ

/-- Strict positivity `0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTraExpUD a b c d θl θr) γ` when
`0 ≤ a`. -/
theorem integral_invUD_reducedTraExpUD_pos {a b c d θl θr : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hθl : θl ∈ Set.Icc (0 : ℝ) 1)
    (hθr : θr ∈ Set.Icc (0 : ℝ) 1) :
    0 < ∫ γ in (0 : ℝ)..1, invUD (reducedTraExpUD a b c d θl θr) γ := by
  rw [show reducedTraExpUD a b c d θl θr = reducedTraOptUD a b c d θl θr (1 / 2) from
      funext (reducedTraExpUD_eq_opt_half a b c d θl θr)]
  exact integral_invUD_reducedTraOptUD_pos ha0 hab hbc hcd hθl hθr (by norm_num)

end Papers.arxiv_2302_01710
