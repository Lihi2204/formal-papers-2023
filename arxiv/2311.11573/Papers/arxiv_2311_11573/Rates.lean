module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carina Geldhauser, Michael Herrmann, Dirk
   Janßen, "Traveling phase interfaces in viscous forward-backward diffusion equations",
   arXiv:2311.11573, https://arxiv.org/abs/2311.11573, DOI:
   https://doi.org/10.1007/s10884-024-10382-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Exponential Rates and Auxiliary Quantities for Traveling Waves

This module formalizes the exponential rates $\lambda_\pm$ and $\mu_\pm$ of the piecewise-autonomous
traveling-wave ODE, together with the auxiliary jump quantities $\tau_{--}, \tau_{-+}, \tau_{+-},
\tau_{++}$, their order relations, Vieta and characteristic identities, the sign estimates on
$\tau_{\pm\pm}$, and the small-viscosity ($\nu \to 0^+$) and bilinear-limit
($\kappa \to 0^+$) asymptotic expansions for Carina Geldhauser, Michael Herrmann, and Dirk Janßen,
*Traveling phase interfaces in viscous forward-backward diffusion equations*
(`arXiv:2311.11573v1`, `paper.tex`).

## Main declarations

* `lambdaMinus`, `lambdaPlus`: Outer-interval exponential rates $\lambda_-, \lambda_+$.
* `muMinus`, `muPlus`: Spinodal-interval exponential rates $\mu_-, \mu_+$.
* `tauMM`, `tauMP`, `tauPM`, `tauPP`: Auxiliary jump quantities
  $\tau_{--}, \tau_{-+}, \tau_{+-}, \tau_{++}$.
* Order relations, Vieta relations, closed radical forms, and characteristic
  equations: `lambdaMinus_lt_zero`, `lambdaPlus_pos`, `lambdaMinus_lt_lambdaPlus`,
  `muMinus_lt_zero`, `muPlus_pos`, `muMinus_lt_muPlus`, `lambdaPlus_add_lambdaMinus`,
  `lambdaPlus_mul_lambdaMinus`, `lambdaPlus_sub_lambdaMinus`, `lambdaMinus_char_eq`,
  `lambdaPlus_char_eq`, `muPlus_add_muMinus`, `muPlus_mul_muMinus`, `muPlus_sub_muMinus`,
  `muPlus_sub_muMinus_of_pos`, `muMinus_char_eq`, `muPlus_char_eq`, `tauPP_sub_tauPM`,
  `tauMP_sub_tauMM`, `tauPP_sub_tauPM_pos`, `tauMP_sub_tauMM_pos`, `tauMM_sub_tauPM`,
  `tauMP_sub_tauPP`, `tauMP_mul_tauPM_sub_tauMM_mul_tauPP`.
* Sign estimates for $\tau_{\pm\pm}$: `tauMM_neg`, `tauMP_pos`, `tauPM_neg`,
  `tauPP_neg`, `tau_signs`.
* Small-$\nu$ asymptotic expansions as $\nu \to 0^+$: `lambdaMinus_asymp_nu`,
  `lambdaPlus_asymp_nu`, `muMinus_asymp_nu`, `muPlus_asymp_nu`,
  `lambdaPlus_sub_lambdaMinus_asymp_nu`, `lambdaPlus_sub_lambdaMinus_asymp_nu_one`,
  `tauMM_asymp_nu`, `tauMP_asymp_nu`, `tauPM_asymp_nu`, `tauPP_asymp_nu`, `tendsto_lambdaPlus_nu`,
  `tendsto_muMinus_nu`, `tendsto_tauMP_nu`.
* Small-$\kappa$ asymptotic expansions as $\kappa \to 0^+$ (`\label{X1}` and lines 1289–1301):
  `muMinus_asymp_kappa`, `muPlus_asymp_kappa_refined`, `muPlus_asymp_kappa`, `tauMM_asymp_kappa`,
  `tauMP_asymp_kappa`, `tauPM_asymp_kappa`, `tauPP_asymp_kappa`, `tendsto_muMinus_kappa`,
  `tendsto_tauMP_kappa`, `tendsto_tauPP_kappa`.

## Source correspondence

* Lines 658–663: `lambdaMinus`, `lambdaPlus`, `muMinus`, `muPlus`.
* Lines 667–670: `lambdaMinus_lt_zero`, `lambdaPlus_pos`, `muMinus_lt_zero`,
  `muPlus_pos`.
* Lines 674–686: `lambdaMinus_asymp_nu`,
  `lambdaPlus_asymp_nu`, `muMinus_asymp_nu`, `muPlus_asymp_nu`.
* Lines 692–741: `tauMM`, `tauMP`, `tauPM`,
  `tauPP`, `tauMM_neg`, `tauMP_pos`, `tauPM_neg`, `tauPP_neg`, `tau_signs`.
* Lines 1055–1075:
  `lambdaPlus_sub_lambdaMinus_asymp_nu`, `lambdaPlus_sub_lambdaMinus_asymp_nu_one`,
  `tauMM_asymp_nu`, `tauMP_asymp_nu`, `tauPM_asymp_nu`, `tauPP_asymp_nu`.
* Lines 1284–1301 (`\label{X1}` and display equations for $\tau_{\pm\pm}$ as $\kappa \to 0^+$):
  `muMinus_asymp_kappa`, `muPlus_asymp_kappa_refined`, `muPlus_asymp_kappa`, `tauMM_asymp_kappa`,
  `tauMP_asymp_kappa`, `tauPM_asymp_kappa`, `tauPP_asymp_kappa`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter

namespace Papers.arxiv_2311_11573

/-! ### Definitions of exponential rates and auxiliary quantities -/

/-- Negative exponential rate $\lambda_-$ of the traveling-wave ODE on $I_- \cup I_+$. -/
noncomputable def lambdaMinus (ν S : ℝ) : ℝ :=
  -1 / (2 * ν ^ 2 * S) - Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2)

/-- Positive exponential rate $\lambda_+$ of the traveling-wave ODE on $I_- \cup I_+$. -/
noncomputable def lambdaPlus (ν S : ℝ) : ℝ :=
  -1 / (2 * ν ^ 2 * S) + Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2)

/-- Negative exponential rate $\mu_-$ of the traveling-wave ODE inside the spinodal interval
$I_0$. -/
noncomputable def muMinus (ν κ S : ℝ) : ℝ :=
  (1 - κ) / (2 * ν ^ 2 * S * κ) -
    Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2)

/-- Positive exponential rate $\mu_+$ of the traveling-wave ODE inside the spinodal interval
$I_0$. -/
noncomputable def muPlus (ν κ S : ℝ) : ℝ :=
  (1 - κ) / (2 * ν ^ 2 * S * κ) +
    Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2)

/-- Auxiliary matching quantity $\tau_{--} = -\lambda_- + \mu_- - (\nu^2 S \kappa)^{-1}$. -/
noncomputable def tauMM (ν κ S : ℝ) : ℝ :=
  -lambdaMinus ν S + muMinus ν κ S - 1 / (ν ^ 2 * S * κ)

/-- Auxiliary matching quantity $\tau_{-+} = -\lambda_- + \mu_+ - (\nu^2 S \kappa)^{-1}$. -/
noncomputable def tauMP (ν κ S : ℝ) : ℝ :=
  -lambdaMinus ν S + muPlus ν κ S - 1 / (ν ^ 2 * S * κ)

/-- Auxiliary matching quantity $\tau_{+-} = -\lambda_+ + \mu_- - (\nu^2 S \kappa)^{-1}$. -/
noncomputable def tauPM (ν κ S : ℝ) : ℝ :=
  -lambdaPlus ν S + muMinus ν κ S - 1 / (ν ^ 2 * S * κ)

/-- Auxiliary matching quantity $\tau_{++} = -\lambda_+ + \mu_+ - (\nu^2 S \kappa)^{-1}$. -/
noncomputable def tauPP (ν κ S : ℝ) : ℝ :=
  -lambdaPlus ν S + muPlus ν κ S - 1 / (ν ^ 2 * S * κ)

/-- Definitional formula for `lambdaMinus`. -/
theorem lambdaMinus_def (ν S : ℝ) :
    lambdaMinus ν S = -1 / (2 * ν ^ 2 * S) - Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) :=
  rfl

/-- Definitional formula for `lambdaPlus`. -/
theorem lambdaPlus_def (ν S : ℝ) :
    lambdaPlus ν S = -1 / (2 * ν ^ 2 * S) + Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) :=
  rfl

/-- Definitional formula for `muMinus`. -/
theorem muMinus_def (ν κ S : ℝ) :
    muMinus ν κ S =
      (1 - κ) / (2 * ν ^ 2 * S * κ) -
        Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) := rfl

/-- Definitional formula for `muPlus`. -/
theorem muPlus_def (ν κ S : ℝ) :
    muPlus ν κ S =
      (1 - κ) / (2 * ν ^ 2 * S * κ) +
        Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) := rfl

/-- Definitional formula for `tauMM`. -/
theorem tauMM_def (ν κ S : ℝ) :
    tauMM ν κ S = -lambdaMinus ν S + muMinus ν κ S - 1 / (ν ^ 2 * S * κ) := rfl

/-- Definitional formula for `tauMP`. -/
theorem tauMP_def (ν κ S : ℝ) :
    tauMP ν κ S = -lambdaMinus ν S + muPlus ν κ S - 1 / (ν ^ 2 * S * κ) := rfl

/-- Definitional formula for `tauPM`. -/
theorem tauPM_def (ν κ S : ℝ) :
    tauPM ν κ S = -lambdaPlus ν S + muMinus ν κ S - 1 / (ν ^ 2 * S * κ) := rfl

/-- Definitional formula for `tauPP`. -/
theorem tauPP_def (ν κ S : ℝ) :
    tauPP ν κ S = -lambdaPlus ν S + muPlus ν κ S - 1 / (ν ^ 2 * S * κ) := rfl

/-! ### Radical simplifications, order relations, Vieta identities, and characteristic equations -/

private lemma lambda_sqrt_eq {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) =
      Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) / (2 * ν ^ 2 * S) := by
  have hd : 0 < 2 * ν ^ 2 * S := by positivity
  have hsq :
      (1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2 =
        (1 + 4 * ν ^ 2 * S ^ 2) / (2 * ν ^ 2 * S) ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]

/-- Single-fraction representation of $\lambda_-$ for $\nu > 0$ and $S > 0$. -/
theorem lambdaMinus_eq_div {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaMinus ν S = (-1 - Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2)) / (2 * ν ^ 2 * S) := by
  rw [lambdaMinus_def, lambda_sqrt_eq hν hS]
  ring

/-- Single-fraction representation of $\lambda_+$ for $\nu > 0$ and $S > 0$. -/
theorem lambdaPlus_eq_div {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaPlus ν S = (Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) - 1) / (2 * ν ^ 2 * S) := by
  rw [lambdaPlus_def, lambda_sqrt_eq hν hS]
  ring

private lemma mu_sqrt_eq {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) =
      Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) / (2 * ν ^ 2 * S * |κ|) := by
  have hκ_abs : 0 < |κ| := abs_pos.mpr hκ
  have hd : 0 < 2 * ν ^ 2 * S * |κ| := by positivity
  have hsq :
      ((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2 =
        ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) / (2 * ν ^ 2 * S * |κ|) ^ 2 := by
    have hκ2 : |κ| ^ 2 = κ ^ 2 := sq_abs κ
    field_simp
    rw [hκ2]
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]

/-- Single-fraction representation of $\mu_-$ for $\nu > 0$, $\kappa > 0$, and $S > 0$. -/
theorem muMinus_eq_div {ν κ S : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hS : 0 < S) :
    muMinus ν κ S =
      (1 - κ - Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2)) / (2 * ν ^ 2 * S * κ) := by
  rw [muMinus_def, mu_sqrt_eq hν hκ.ne' hS, abs_of_pos hκ]
  ring

/-- Single-fraction representation of $\mu_+$ for $\nu > 0$, $\kappa > 0$, and $S > 0$. -/
theorem muPlus_eq_div {ν κ S : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hS : 0 < S) :
    muPlus ν κ S =
      (1 - κ + Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2)) / (2 * ν ^ 2 * S * κ) := by
  rw [muPlus_def, mu_sqrt_eq hν hκ.ne' hS, abs_of_pos hκ]
  ring

/-- For $\nu > 0$ and $S > 0$, the outer rate $\lambda_-$ is strictly negative. -/
theorem lambdaMinus_lt_zero {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) : lambdaMinus ν S < 0 := by
  rw [lambdaMinus_eq_div hν hS]
  have hd : 0 < 2 * ν ^ 2 * S := by positivity
  have hnum : -1 - Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) < 0 := by
    have h0 : 0 ≤ Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) := Real.sqrt_nonneg _
    linarith
  exact div_neg_of_neg_of_pos hnum hd

/-- For $\nu > 0$ and $S > 0$, the outer rate $\lambda_+$ is strictly positive. -/
theorem lambdaPlus_pos {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) : 0 < lambdaPlus ν S := by
  rw [lambdaPlus_eq_div hν hS]
  have hd : 0 < 2 * ν ^ 2 * S := by positivity
  have hgt : 1 < Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) := by
    have h4 : 0 < 4 * ν ^ 2 * S ^ 2 := by positivity
    simpa using Real.sqrt_lt_sqrt (by norm_num) (by linarith : (1 : ℝ) < 1 + 4 * ν ^ 2 * S ^ 2)
  exact div_pos (sub_pos.mpr hgt) hd

/-- For $\nu > 0$ and $S > 0$, $\lambda_- < \lambda_+$. -/
theorem lambdaMinus_lt_lambdaPlus {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaMinus ν S < lambdaPlus ν S :=
  (lambdaMinus_lt_zero hν hS).trans (lambdaPlus_pos hν hS)

/-- For $\nu > 0$ and $S > 0$, $\lambda_- \neq 0$. -/
theorem lambdaMinus_ne_zero {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) : lambdaMinus ν S ≠ 0 :=
  (lambdaMinus_lt_zero hν hS).ne

/-- For $\nu > 0$ and $S > 0$, $\lambda_+ \neq 0$. -/
theorem lambdaPlus_ne_zero {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) : lambdaPlus ν S ≠ 0 :=
  (lambdaPlus_pos hν hS).ne'

private lemma abs_mu_drift_lt_sqrt {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    |(1 - κ) / (2 * ν ^ 2 * S * κ)| <
      Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) := by
  have hκ_abs : 0 < |κ| := abs_pos.mpr hκ
  have hd : 0 < 2 * ν ^ 2 * S * |κ| := by positivity
  have h4 : 0 < 4 * ν ^ 2 * S ^ 2 * κ ^ 2 := by positivity
  have hlt : |1 - κ| < Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs (1 - κ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ h4)
  have habs_div :
      |(1 - κ) / (2 * ν ^ 2 * S * κ)| = |1 - κ| / (2 * ν ^ 2 * S * |κ|) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * ν ^ 2 * S)]
  rw [habs_div, mu_sqrt_eq hν hκ hS]
  exact div_lt_div_of_pos_right hlt hd

/-- For $\nu > 0$, $\kappa \neq 0$, and $S > 0$, the inner rate $\mu_-$ is strictly negative. -/
theorem muMinus_lt_zero {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    muMinus ν κ S < 0 := by
  rw [muMinus_def]
  have hlt := (abs_lt.mp (abs_mu_drift_lt_sqrt hν hκ hS)).2
  linarith

/-- For $\nu > 0$, $\kappa \neq 0$, and $S > 0$, the inner rate $\mu_+$ is strictly positive. -/
theorem muPlus_pos {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    0 < muPlus ν κ S := by
  rw [muPlus_def]
  have hlt := (abs_lt.mp (abs_mu_drift_lt_sqrt hν hκ hS)).1
  linarith

/-- For $\nu > 0$, $\kappa \neq 0$, and $S > 0$, $\mu_- < \mu_+$. -/
theorem muMinus_lt_muPlus {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    muMinus ν κ S < muPlus ν κ S :=
  (muMinus_lt_zero hν hκ hS).trans (muPlus_pos hν hκ hS)

/-- For $\nu > 0$, $\kappa \neq 0$, and $S > 0$, $\mu_- \neq 0$. -/
theorem muMinus_ne_zero {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    muMinus ν κ S ≠ 0 :=
  (muMinus_lt_zero hν hκ hS).ne

/-- For $\nu > 0$, $\kappa \neq 0$, and $S > 0$, $\mu_+ \neq 0$. -/
theorem muPlus_ne_zero {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    muPlus ν κ S ≠ 0 :=
  (muPlus_pos hν hκ hS).ne'

/-- Vieta sum relation $\lambda_+ + \lambda_- = -(\nu^2 S)^{-1}$ for $\nu > 0$ and $S > 0$. -/
theorem lambdaPlus_add_lambdaMinus {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaPlus ν S + lambdaMinus ν S = -1 / (ν ^ 2 * S) := by
  rw [lambdaPlus_eq_div hν hS, lambdaMinus_eq_div hν hS]; field_simp; ring

/-- Vieta product relation $\lambda_+ \lambda_- = -\nu^{-2}$ for $\nu > 0$ and $S > 0$. -/
theorem lambdaPlus_mul_lambdaMinus {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaPlus ν S * lambdaMinus ν S = -1 / ν ^ 2 := by
  have hsq : Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) ^ 2 = 1 + 4 * ν ^ 2 * S ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [lambdaPlus_eq_div hν hS, lambdaMinus_eq_div hν hS]; field_simp; linear_combination -hsq

/-- Difference formula $\lambda_+ - \lambda_- = \sqrt{1 + 4 \nu^2 S^2} / (\nu^2 S)$ for $\nu > 0$
and $S > 0$. -/
theorem lambdaPlus_sub_lambdaMinus {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaPlus ν S - lambdaMinus ν S = Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) / (ν ^ 2 * S) := by
  rw [lambdaPlus_eq_div hν hS, lambdaMinus_eq_div hν hS]; field_simp; ring

/-- Characteristic equation $\nu^2 S \lambda_-^2 + \lambda_- - S = 0$ for $\nu > 0$ and $S > 0$. -/
theorem lambdaMinus_char_eq {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    ν ^ 2 * S * (lambdaMinus ν S) ^ 2 + lambdaMinus ν S - S = 0 := by
  have hsq : Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) ^ 2 = 1 + 4 * ν ^ 2 * S ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [lambdaMinus_eq_div hν hS]
  generalize Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) = r at hsq ⊢
  field_simp; linear_combination hsq

/-- Characteristic equation $\nu^2 S \lambda_+^2 + \lambda_+ - S = 0$ for $\nu > 0$ and $S > 0$. -/
theorem lambdaPlus_char_eq {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    ν ^ 2 * S * (lambdaPlus ν S) ^ 2 + lambdaPlus ν S - S = 0 := by
  have hsq : Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) ^ 2 = 1 + 4 * ν ^ 2 * S ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [lambdaPlus_eq_div hν hS]
  generalize Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) = r at hsq ⊢
  field_simp; linear_combination hsq

/-- Characteristic equation $\nu^2 S \mu_-^2 - \frac{1 - \kappa}{\kappa} \mu_- - S = 0$ for
$\nu > 0$, $\kappa \neq 0$, and $S > 0$. -/
theorem muMinus_char_eq {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    ν ^ 2 * S * (muMinus ν κ S) ^ 2 - (1 - κ) / κ * muMinus ν κ S - S = 0 := by
  have hr :
      Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) ^ 2 =
        ((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hν0 : ν ≠ 0 := hν.ne'; have hS0 : S ≠ 0 := hS.ne'
  rw [muMinus_def]
  generalize Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) = r at hr ⊢
  field_simp at hr ⊢; linear_combination hr

/-- Characteristic equation $\nu^2 S \mu_+^2 - \frac{1 - \kappa}{\kappa} \mu_+ - S = 0$ for
$\nu > 0$, $\kappa \neq 0$, and $S > 0$. -/
theorem muPlus_char_eq {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    ν ^ 2 * S * (muPlus ν κ S) ^ 2 - (1 - κ) / κ * muPlus ν κ S - S = 0 := by
  have hr :
      Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) ^ 2 =
        ((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hν0 : ν ≠ 0 := hν.ne'; have hS0 : S ≠ 0 := hS.ne'
  rw [muPlus_def]
  generalize Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) = r at hr ⊢
  field_simp at hr ⊢; linear_combination hr

/-- Vieta sum relation $\mu_+ + \mu_- = (1 - \kappa) / (\nu^2 S \kappa)$ for $\nu > 0$,
$\kappa \neq 0$, and $S > 0$. -/
theorem muPlus_add_muMinus {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    muPlus ν κ S + muMinus ν κ S = (1 - κ) / (ν ^ 2 * S * κ) := by
  have hdiff : muPlus ν κ S - muMinus ν κ S ≠ 0 := sub_ne_zero.mpr (muMinus_lt_muPlus hν hκ hS).ne'
  have hsub := congr_arg₂ (· - ·) (muPlus_char_eq hν hκ hS) (muMinus_char_eq hν hκ hS)
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  have hfac :
      (muPlus ν κ S - muMinus ν κ S) *
          (ν ^ 2 * S * κ * (muPlus ν κ S + muMinus ν κ S) - (1 - κ)) = 0 := by
    field_simp at hsub
    linear_combination hsub
  have hzero := (mul_eq_zero.mp hfac).resolve_left hdiff
  field_simp
  linarith

/-- Vieta product relation $\mu_+ \mu_- = -\nu^{-2}$ for $\nu > 0$, $\kappa \neq 0$, and
$S > 0$. -/
theorem muPlus_mul_muMinus {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    muPlus ν κ S * muMinus ν κ S = -1 / ν ^ 2 := by
  have hsq :
      Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) ^ 2 =
        (1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hκ_abs : |κ| ≠ 0 := abs_ne_zero.mpr hκ
  have hκ2 : |κ| ^ 2 = κ ^ 2 := sq_abs κ
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  rw [muPlus_def, muMinus_def, mu_sqrt_eq hν hκ hS]
  generalize Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) = r at hsq ⊢
  field_simp
  linear_combination -κ ^ 2 * hsq + ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) * hκ2

/-- Difference formula $\mu_+ - \mu_- = \sqrt{(1 - \kappa)^2 + 4 \nu^2 S^2 \kappa^2} /
(\nu^2 S |\kappa|)$ for $\nu > 0$, $\kappa \neq 0$, and $S > 0$. -/
theorem muPlus_sub_muMinus {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    muPlus ν κ S - muMinus ν κ S =
      Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) / (ν ^ 2 * S * |κ|) := by
  have hκ_abs : |κ| ≠ 0 := abs_ne_zero.mpr hκ
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  rw [muPlus_def, muMinus_def, mu_sqrt_eq hν hκ hS]
  field_simp
  ring

/-- Difference formula $\mu_+ - \mu_- = \sqrt{(1 - \kappa)^2 + 4 \nu^2 S^2 \kappa^2} /
(\nu^2 S \kappa)$ when $\nu > 0$, $\kappa > 0$, and $S > 0$. -/
theorem muPlus_sub_muMinus_of_pos {ν κ S : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hS : 0 < S) :
    muPlus ν κ S - muMinus ν κ S =
      Real.sqrt ((1 - κ) ^ 2 + 4 * ν ^ 2 * S ^ 2 * κ ^ 2) / (ν ^ 2 * S * κ) := by
  rw [muPlus_sub_muMinus hν hκ.ne' hS, abs_of_pos hκ]

/-- Difference identity $\tau_{++} - \tau_{+-} = \mu_+ - \mu_-$. -/
theorem tauPP_sub_tauPM (ν κ S : ℝ) :
    tauPP ν κ S - tauPM ν κ S = muPlus ν κ S - muMinus ν κ S := by rw [tauPP_def, tauPM_def]; ring

/-- Difference identity $\tau_{-+} - \tau_{--} = \mu_+ - \mu_-$. -/
theorem tauMP_sub_tauMM (ν κ S : ℝ) :
    tauMP ν κ S - tauMM ν κ S = muPlus ν κ S - muMinus ν κ S := by rw [tauMP_def, tauMM_def]; ring

/-- Difference identity $\tau_{--} - \tau_{+-} = \lambda_+ - \lambda_-$. -/
theorem tauMM_sub_tauPM (ν κ S : ℝ) :
    tauMM ν κ S - tauPM ν κ S = lambdaPlus ν S - lambdaMinus ν S := by
  rw [tauMM_def, tauPM_def]; ring

/-- Difference identity $\tau_{-+} - \tau_{++} = \lambda_+ - \lambda_-$. -/
theorem tauMP_sub_tauPP (ν κ S : ℝ) :
    tauMP ν κ S - tauPP ν κ S = lambdaPlus ν S - lambdaMinus ν S := by
  rw [tauMP_def, tauPP_def]; ring

/-- Determinant identity $\tau_{-+} \tau_{+-} - \tau_{--} \tau_{++} =
-(\lambda_+ - \lambda_-)(\mu_+ - \mu_-)$ for the $2 \times 2$ matching matrix. -/
theorem tauMP_mul_tauPM_sub_tauMM_mul_tauPP (ν κ S : ℝ) :
    tauMP ν κ S * tauPM ν κ S - tauMM ν κ S * tauPP ν κ S =
      -(lambdaPlus ν S - lambdaMinus ν S) * (muPlus ν κ S - muMinus ν κ S) := by
  rw [tauMM_def, tauMP_def, tauPM_def, tauPP_def]; ring

/-- Strict positivity $\tau_{++} - \tau_{+-} > 0$ for $\nu > 0$, $\kappa \neq 0$, and $S > 0$. -/
theorem tauPP_sub_tauPM_pos {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    0 < tauPP ν κ S - tauPM ν κ S := by
  rw [tauPP_sub_tauPM]; exact sub_pos.mpr (muMinus_lt_muPlus hν hκ hS)

/-- Strict positivity $\tau_{-+} - \tau_{--} > 0$ for $\nu > 0$, $\kappa \neq 0$, and $S > 0$. -/
theorem tauMP_sub_tauMM_pos {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) :
    0 < tauMP ν κ S - tauMM ν κ S := by
  rw [tauMP_sub_tauMM]; exact sub_pos.mpr (muMinus_lt_muPlus hν hκ hS)

/-! ### Sign estimates for $\tau_{\pm\pm}$ -/

private lemma nu_mul_lambda_sqrt {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) :
    ν * Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) =
      Real.sqrt (κ ^ 2 * (1 / (2 * ν * S * κ)) ^ 2 + 1) := by
  have hν_eq : ν = Real.sqrt (ν ^ 2) := (Real.sqrt_sq hν.le).symm
  nth_rw 1 [hν_eq]
  rw [← Real.sqrt_mul (sq_nonneg ν)]
  congr 1
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  have hκ0 : κ ≠ 0 := hκ₀.ne'
  field_simp

private lemma nu_mul_mu_sqrt {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) :
    ν * Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) =
      Real.sqrt ((1 - κ) ^ 2 * (1 / (2 * ν * S * κ)) ^ 2 + 1) := by
  have hν_eq : ν = Real.sqrt (ν ^ 2) := (Real.sqrt_sq hν.le).symm
  nth_rw 1 [hν_eq]
  rw [← Real.sqrt_mul (sq_nonneg ν)]
  congr 1
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  have hκ0 : κ ≠ 0 := hκ₀.ne'
  field_simp

private lemma nu_mul_tau_drift {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) :
    ν * (-(-1 / (2 * ν ^ 2 * S)) + (1 - κ) / (2 * ν ^ 2 * S * κ) - 1 / (ν ^ 2 * S * κ)) =
      -(1 / (2 * ν * S * κ)) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  have hκ0 : κ ≠ 0 := hκ₀.ne'
  field_simp
  ring

private lemma sqrt_sq_add_one_lt {t : ℝ} (ht : 0 < t) : Real.sqrt (t ^ 2 + 1) < t + 1 := by
  have hpos : 0 ≤ t + 1 := by linarith
  rw [← Real.sqrt_sq hpos]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma one_lt_sqrt_sq_add_one {t : ℝ} (ht : 0 < t) : 1 < Real.sqrt (t ^ 2 + 1) := by
  simpa using Real.sqrt_lt_sqrt (by norm_num) (by nlinarith : (1 : ℝ) < t ^ 2 + 1)

private lemma self_lt_sqrt_sq_add_one {t : ℝ} (ht : 0 ≤ t) : t < Real.sqrt (t ^ 2 + 1) := by
  conv_lhs => rw [← Real.sqrt_sq ht]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

/-- For $\nu > 0$, $S > 0$, and $0 < \kappa < 1$, the auxiliary quantity $\tau_{--}$ is strictly
negative. -/
theorem tauMM_neg {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    tauMM ν κ S < 0 := by
  set θ := 1 / (2 * ν * S * κ)
  have hθ : 0 < θ := by positivity
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hid :
      ν * tauMM ν κ S =
        -θ + Real.sqrt (κ ^ 2 * θ ^ 2 + 1) - Real.sqrt ((1 - κ) ^ 2 * θ ^ 2 + 1) := by
    rw [tauMM_def, lambdaMinus_def, muMinus_def]
    linear_combination
      nu_mul_tau_drift hν hS hκ₀ + nu_mul_lambda_sqrt hν hS hκ₀ - nu_mul_mu_sqrt hν hS hκ₀
  have hub : Real.sqrt (κ ^ 2 * θ ^ 2 + 1) < κ * θ + 1 := by
    simpa [mul_pow] using sqrt_sq_add_one_lt (mul_pos hκ₀ hθ)
  have hlb : 1 < Real.sqrt ((1 - κ) ^ 2 * θ ^ 2 + 1) := by
    simpa [mul_pow] using one_lt_sqrt_sq_add_one (mul_pos h1κ hθ)
  nlinarith

/-- For $\nu > 0$, $S > 0$, and $0 < \kappa < 1$, the auxiliary quantity $\tau_{-+}$ is strictly
positive. -/
theorem tauMP_pos {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    0 < tauMP ν κ S := by
  set θ := 1 / (2 * ν * S * κ)
  have hθ : 0 < θ := by positivity
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hid :
      ν * tauMP ν κ S =
        -θ + Real.sqrt (κ ^ 2 * θ ^ 2 + 1) + Real.sqrt ((1 - κ) ^ 2 * θ ^ 2 + 1) := by
    rw [tauMP_def, lambdaMinus_def, muPlus_def]
    linear_combination
      nu_mul_tau_drift hν hS hκ₀ + nu_mul_lambda_sqrt hν hS hκ₀ + nu_mul_mu_sqrt hν hS hκ₀
  have hlb1 : κ * θ < Real.sqrt (κ ^ 2 * θ ^ 2 + 1) := by
    simpa [mul_pow] using self_lt_sqrt_sq_add_one (mul_pos hκ₀ hθ).le
  have hlb2 : (1 - κ) * θ < Real.sqrt ((1 - κ) ^ 2 * θ ^ 2 + 1) := by
    simpa [mul_pow] using self_lt_sqrt_sq_add_one (mul_pos h1κ hθ).le
  have hprod : 0 < ν * tauMP ν κ S := by linarith
  exact (mul_pos_iff_of_pos_left hν).mp hprod

/-- For $\nu > 0$, $S > 0$, and $0 < \kappa < 1$, the auxiliary quantity $\tau_{++}$ is strictly
negative. -/
theorem tauPP_neg {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    tauPP ν κ S < 0 := by
  set θ := 1 / (2 * ν * S * κ)
  have hθ : 0 < θ := by positivity
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hid :
      ν * tauPP ν κ S =
        -θ - Real.sqrt (κ ^ 2 * θ ^ 2 + 1) + Real.sqrt ((1 - κ) ^ 2 * θ ^ 2 + 1) := by
    rw [tauPP_def, lambdaPlus_def, muPlus_def]
    linear_combination
      nu_mul_tau_drift hν hS hκ₀ - nu_mul_lambda_sqrt hν hS hκ₀ + nu_mul_mu_sqrt hν hS hκ₀
  have hlb : 1 < Real.sqrt (κ ^ 2 * θ ^ 2 + 1) := by
    simpa [mul_pow] using one_lt_sqrt_sq_add_one (mul_pos hκ₀ hθ)
  have hub : Real.sqrt ((1 - κ) ^ 2 * θ ^ 2 + 1) < (1 - κ) * θ + 1 := by
    simpa [mul_pow] using sqrt_sq_add_one_lt (mul_pos h1κ hθ)
  nlinarith

/-- For $\nu > 0$, $S > 0$, and $0 < \kappa < 1$, the auxiliary quantity $\tau_{+-}$ is strictly
negative. -/
theorem tauPM_neg {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    tauPM ν κ S < 0 :=
  (sub_pos.mp (tauPP_sub_tauPM_pos hν hκ₀.ne' hS)).trans (tauPP_neg hν hS hκ₀ hκ₁)

/-- Combined sign estimates $\tau_{--} < 0$, $\tau_{-+} > 0$, $\tau_{+-} < 0$, and $\tau_{++} < 0$
for all $\nu > 0$, $S > 0$, and $0 < \kappa < 1$. -/
theorem tau_signs {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    tauMM ν κ S < 0 ∧ 0 < tauMP ν κ S ∧ tauPM ν κ S < 0 ∧ tauPP ν κ S < 0 :=
  ⟨tauMM_neg hν hS hκ₀ hκ₁, tauMP_pos hν hS hκ₀ hκ₁,
    tauPM_neg hν hS hκ₀ hκ₁, tauPP_neg hν hS hκ₀ hκ₁⟩

/-! ### Small-$\nu$ asymptotic expansions ($\nu \to 0^+$) -/

private lemma sqrt_one_add_sub_linear {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + x) - (1 + x / 2) =
      -x ^ 2 / (4 * (Real.sqrt (1 + x) + 1 + x / 2)) := by
  have hden_pos : 0 < Real.sqrt (1 + x) + 1 + x / 2 := by
    have h0 : 0 ≤ Real.sqrt (1 + x) := Real.sqrt_nonneg _
    linarith
  have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hden_ne : 4 * (Real.sqrt (1 + x) + 1 + x / 2) ≠ 0 := by positivity
  rw [eq_div_iff hden_ne]
  linear_combination 4 * hsq

private lemma norm_sqrt_one_add_sub_linear_le {x : ℝ} (hx : 0 ≤ x) :
    ‖Real.sqrt (1 + x) - (1 + x / 2)‖ ≤ x ^ 2 / 8 := by
  rw [sqrt_one_add_sub_linear hx, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg x)]
  have h1 : 1 ≤ Real.sqrt (1 + x) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + x)
  have hden : 8 ≤ 4 * (Real.sqrt (1 + x) + 1 + x / 2) := by linarith
  rw [abs_of_pos (by linarith)]
  exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) hden

private lemma eventually_Ioo_nhdsWithin_zero {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioo 0 δ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with x hxpos hxlt
  exact ⟨hxpos, hxlt⟩

private lemma isBigO_pow_one (k : ℕ) :
    (fun x : ℝ ↦ x ^ k) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_Ioo_nhdsWithin_zero zero_lt_one] with x ⟨hx0, hx1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0.le k), abs_one, one_mul]
  exact pow_le_one₀ hx0.le hx1.le

private lemma tendsto_of_sub_isBigO_pow {f : ℝ → ℝ} {c : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hO : (fun x ↦ f x - c) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x ↦ x ^ k)) :
    Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ k) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ k) := continuous_pow k
    simpa [zero_pow hk] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hsub : Tendsto (fun x ↦ f x - c) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
    hO.trans_tendsto hpow
  simpa using hsub.add_const c

private lemma lambda_rad_sub_nu {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    ‖Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) - (1 / (2 * ν ^ 2 * S) + S)‖ ≤
      S ^ 3 * ‖ν ^ 2‖ := by
  have hd : 0 < 2 * ν ^ 2 * S := by positivity
  have hrew :
      Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) - (1 / (2 * ν ^ 2 * S) + S) =
        (Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) - (1 + (4 * ν ^ 2 * S ^ 2) / 2)) /
          (2 * ν ^ 2 * S) := by
    rw [lambda_sqrt_eq hν hS]
    field_simp
    ring
  rw [hrew, norm_div, Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (sq_nonneg ν)]
  have hb := norm_sqrt_one_add_sub_linear_le (by positivity : 0 ≤ 4 * ν ^ 2 * S ^ 2)
  rw [div_le_iff₀ hd]
  calc
    ‖Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) - (1 + 4 * ν ^ 2 * S ^ 2 / 2)‖
      ≤ (4 * ν ^ 2 * S ^ 2) ^ 2 / 8 := hb
    _ = S ^ 3 * ν ^ 2 * (2 * ν ^ 2 * S) := by ring

/-- Small-$\nu$ asymptotic expansion $\lambda_- = -(\nu^2 S)^{-1} - S + O(\nu^2)$ as $\nu \to
0^+$. -/
theorem lambdaMinus_asymp_nu {S : ℝ} (hS : 0 < S) :
    (fun ν ↦ lambdaMinus ν S - (-1 / (ν ^ 2 * S) - S)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ν ↦ ν ^ 2) := by
  refine IsBigO.of_bound (S ^ 3) ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have heq :
      lambdaMinus ν S - (-1 / (ν ^ 2 * S) - S) =
        -(Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) - (1 / (2 * ν ^ 2 * S) + S)) := by
    have hν0 : ν ≠ 0 := hν.ne'
    have hS0 : S ≠ 0 := hS.ne'
    rw [lambdaMinus_def]
    field_simp
    ring
  rw [heq, norm_neg]
  exact lambda_rad_sub_nu hν hS

/-- Small-$\nu$ asymptotic expansion $\lambda_+ = S + O(\nu^2)$ as $\nu \to 0^+$. -/
theorem lambdaPlus_asymp_nu {S : ℝ} (hS : 0 < S) :
    (fun ν ↦ lambdaPlus ν S - S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  refine IsBigO.of_bound (S ^ 3) ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have heq :
      lambdaPlus ν S - S =
        Real.sqrt ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2) - (1 / (2 * ν ^ 2 * S) + S) := by
    rw [lambdaPlus_def]
    ring
  rw [heq]
  exact lambda_rad_sub_nu hν hS

private lemma one_sub_kappa_div {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ : κ ≠ 0) :
    (1 - κ) / (ν ^ 2 * S * κ) = 1 / (ν ^ 2 * S * κ) - 1 / (ν ^ 2 * S) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  field_simp

private lemma mu_rad_sub {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ‖Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) -
        ((1 - κ) / (2 * ν ^ 2 * S * κ) + S * κ / (1 - κ))‖ ≤
      S ^ 3 * κ ^ 3 / (1 - κ) ^ 3 * ν ^ 2 := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hν0 : ν ≠ 0 := hν.ne'
  have hS0 : S ≠ 0 := hS.ne'
  have hκ0 : κ ≠ 0 := hκ₀.ne'
  have h1κ0 : 1 - κ ≠ 0 := h1κ.ne'
  set A := (1 - κ) / (2 * ν ^ 2 * S * κ)
  have hA : 0 < A := by positivity
  set x := 4 * ν ^ 2 * S ^ 2 * κ ^ 2 / (1 - κ) ^ 2
  have hx : 0 ≤ x := by positivity
  have hrad : Real.sqrt (A ^ 2 + 1 / ν ^ 2) = A * Real.sqrt (1 + x) := by
    conv_rhs => rw [← Real.sqrt_sq hA.le, ← Real.sqrt_mul (sq_nonneg A)]
    congr 1; simp only [A, x]; field_simp; ring
  have hlin : A * (1 + x / 2) = A + S * κ / (1 - κ) := by
    simp only [A, x]; field_simp; ring
  have hdiff :
      Real.sqrt (A ^ 2 + 1 / ν ^ 2) - (A + S * κ / (1 - κ)) =
        A * (Real.sqrt (1 + x) - (1 + x / 2)) := by
    rw [hrad, ← hlin, mul_sub]
  rw [hdiff, norm_mul, Real.norm_of_nonneg hA.le]
  calc
    A * ‖Real.sqrt (1 + x) - (1 + x / 2)‖ ≤ A * (x ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left (norm_sqrt_one_add_sub_linear_le hx) hA.le
    _ = S ^ 3 * κ ^ 3 / (1 - κ) ^ 3 * ν ^ 2 := by simp only [A, x]; field_simp; ring

/-- Small-$\nu$ asymptotic expansion $\mu_- = -S \kappa / (1 - \kappa) + O(\nu^2)$ as $\nu \to
0^+$. -/
theorem muMinus_asymp_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ muMinus ν κ S - (-(S * κ) / (1 - κ))) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ν ↦ ν ^ 2) := by
  refine IsBigO.of_bound (S ^ 3 * κ ^ 3 / (1 - κ) ^ 3) ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have heq :
      muMinus ν κ S - (-(S * κ) / (1 - κ)) =
        -(Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) -
            ((1 - κ) / (2 * ν ^ 2 * S * κ) + S * κ / (1 - κ))) := by
    rw [muMinus_def]; ring
  rw [heq, norm_neg, Real.norm_of_nonneg (sq_nonneg ν)]
  exact mu_rad_sub hν hS hκ₀ hκ₁

/-- Small-$\nu$ asymptotic expansion
$\mu_+ = (1 - \kappa) / (\nu^2 S \kappa) + S \kappa / (1 - \kappa) + O(\nu^2)$ as $\nu \to 0^+$. -/
theorem muPlus_asymp_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ muPlus ν κ S - ((1 - κ) / (ν ^ 2 * S * κ) + S * κ / (1 - κ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  refine IsBigO.of_bound (S ^ 3 * κ ^ 3 / (1 - κ) ^ 3) ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have heq :
      muPlus ν κ S - ((1 - κ) / (ν ^ 2 * S * κ) + S * κ / (1 - κ)) =
        Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) -
          ((1 - κ) / (2 * ν ^ 2 * S * κ) + S * κ / (1 - κ)) := by
    rw [muPlus_def]; ring
  rw [heq, Real.norm_of_nonneg (sq_nonneg ν)]
  exact mu_rad_sub hν hS hκ₀ hκ₁

/-- Small-$\nu$ asymptotic expansion $(\lambda_+ - \lambda_-) - (\nu^2 S)^{-1} = O(1)$ as
$\nu \to 0^+$. -/
theorem lambdaPlus_sub_lambdaMinus_asymp_nu_one {S : ℝ} (hS : 0 < S) :
    (fun ν ↦ (lambdaPlus ν S - lambdaMinus ν S) - 1 / (ν ^ 2 * S))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 := (lambdaPlus_asymp_nu hS).trans (isBigO_pow_one 2)
  have h2 := (lambdaMinus_asymp_nu hS).trans (isBigO_pow_one 2)
  have h3 : (fun _ : ℝ ↦ 2 * S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const (2 * S) one_ne_zero _
  refine ((h1.sub h2).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with ν _
  ring

/-- Small-$\nu$ relative asymptotic expansion
$\lambda_+ - \lambda_- = (\nu^2 S)^{-1}(1 + O(\nu^2))$ as $\nu \to 0^+$. -/
theorem lambdaPlus_sub_lambdaMinus_asymp_nu {S : ℝ} (hS : 0 < S) :
    (fun ν ↦ (lambdaPlus ν S - lambdaMinus ν S) - 1 / (ν ^ 2 * S))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ (1 / (ν ^ 2 * S)) * ν ^ 2) := by
  have hconst :
      (fun _ : ℝ ↦ (1 : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ (1 / (ν ^ 2 * S)) * ν ^ 2) := by
    refine IsBigO.of_bound S ?_
    filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
    have hν0 : ν ≠ 0 := hν.ne'
    have hS0 : S ≠ 0 := hS.ne'
    have heq : 1 / (ν ^ 2 * S) * ν ^ 2 = 1 / S := by field_simp
    rw [heq, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / S), norm_one, mul_one_div_cancel hS0]
  exact (lambdaPlus_sub_lambdaMinus_asymp_nu_one hS).trans hconst

/-- Small-$\nu$ asymptotic expansion $\tau_{--} = -(1 - \kappa) / (\nu^2 S \kappa) + O(1)$ as
$\nu \to 0^+$. -/
theorem tauMM_asymp_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ tauMM ν κ S - (-(1 - κ) / (ν ^ 2 * S * κ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 := (lambdaMinus_asymp_nu hS).trans (isBigO_pow_one 2)
  have h2 := (muMinus_asymp_nu hS hκ₀ hκ₁).trans (isBigO_pow_one 2)
  have h3 : (fun _ : ℝ ↦ S - S * κ / (1 - κ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  refine ((h2.sub h1).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  rw [tauMM_def]
  linear_combination -(one_sub_kappa_div hν hS hκ₀.ne')

/-- Small-$\nu$ asymptotic expansion $\tau_{-+} = S / (1 - \kappa) + O(\nu^2)$ as $\nu \to 0^+$. -/
theorem tauMP_asymp_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ tauMP ν κ S - S / (1 - κ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  have hS_add : S + S * κ / (1 - κ) = S / (1 - κ) := by
    have h1κ0 : 1 - κ ≠ 0 := (sub_pos.mpr hκ₁).ne'
    field_simp; ring
  refine ((muPlus_asymp_nu hS hκ₀ hκ₁).sub (lambdaMinus_asymp_nu hS)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  rw [tauMP_def]
  linear_combination -(one_sub_kappa_div hν hS hκ₀.ne') - hS_add

/-- Small-$\nu$ asymptotic expansion $\tau_{+-} = -(\nu^2 S \kappa)^{-1} + O(1)$ as $\nu \to
0^+$. -/
theorem tauPM_asymp_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ tauPM ν κ S - (-1 / (ν ^ 2 * S * κ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 := (lambdaPlus_asymp_nu hS).trans (isBigO_pow_one 2)
  have h2 := (muMinus_asymp_nu hS hκ₀ hκ₁).trans (isBigO_pow_one 2)
  have h3 :
      (fun _ : ℝ ↦ -S - S * κ / (1 - κ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  refine ((h2.sub h1).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with ν _
  rw [tauPM_def]; ring

/-- Small-$\nu$ asymptotic expansion $\tau_{++} = -(\nu^2 S)^{-1} + O(1)$ as $\nu \to 0^+$. -/
theorem tauPP_asymp_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ tauPP ν κ S - (-1 / (ν ^ 2 * S)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 := (lambdaPlus_asymp_nu hS).trans (isBigO_pow_one 2)
  have h2 := (muPlus_asymp_nu hS hκ₀ hκ₁).trans (isBigO_pow_one 2)
  have h3 : (fun _ : ℝ ↦ S * κ / (1 - κ) - S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  refine ((h2.sub h1).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  rw [tauPP_def]
  linear_combination -(one_sub_kappa_div hν hS hκ₀.ne')

/-- Vanishing-viscosity limit $\lambda_+ \to S$ as $\nu \to 0^+$. -/
theorem tendsto_lambdaPlus_nu {S : ℝ} (hS : 0 < S) :
    Tendsto (fun ν ↦ lambdaPlus ν S) (nhdsWithin 0 (Set.Ioi 0)) (nhds S) :=
  tendsto_of_sub_isBigO_pow (by norm_num) (lambdaPlus_asymp_nu hS)

/-- Vanishing-viscosity limit $\mu_- \to -S \kappa / (1 - \kappa)$ as $\nu \to 0^+$. -/
theorem tendsto_muMinus_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    Tendsto (fun ν ↦ muMinus ν κ S) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(S * κ) / (1 - κ))) :=
  tendsto_of_sub_isBigO_pow (by norm_num) (muMinus_asymp_nu hS hκ₀ hκ₁)

/-- Vanishing-viscosity limit $\tau_{-+} \to S / (1 - \kappa)$ as $\nu \to 0^+$. -/
theorem tendsto_tauMP_nu {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    Tendsto (fun ν ↦ tauMP ν κ S) (nhdsWithin 0 (Set.Ioi 0)) (nhds (S / (1 - κ))) :=
  tendsto_of_sub_isBigO_pow (by norm_num) (tauMP_asymp_nu hS hκ₀ hκ₁)

/-! ### Small-$\kappa$ asymptotic expansions ($\kappa \to 0^+$) -/

private lemma mu_rad_sub_kappa {ν κ S : ℝ} (hν : 0 < ν) (hS : 0 < S)
    (hκ₀ : 0 < κ) (hκ_half : κ < 1 / 2) :
    ‖Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) -
        ((1 - κ) / (2 * ν ^ 2 * S * κ) + S * κ / (1 - κ))‖ ≤
      8 * ν ^ 2 * S ^ 3 * κ ^ 3 := by
  have hκ₁ : κ < 1 := by linarith
  have hbase := mu_rad_sub hν hS hκ₀ hκ₁
  have h1κ : (1 : ℝ) / 2 < 1 - κ := by linarith
  have hpow : (1 / 2 : ℝ) ^ 3 ≤ (1 - κ) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h1κ.le 3
  have hstep : S ^ 3 * κ ^ 3 / (1 - κ) ^ 3 ≤ S ^ 3 * κ ^ 3 / ((1 / 2 : ℝ) ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have h8 : S ^ 3 * κ ^ 3 / ((1 / 2 : ℝ) ^ 3) * ν ^ 2 = 8 * ν ^ 2 * S ^ 3 * κ ^ 3 := by ring
  exact hbase.trans ((mul_le_mul_of_nonneg_right hstep (sq_nonneg ν)).trans_eq h8)

/-- Small-$\kappa$ asymptotic expansion $\mu_- = -S \kappa + O(\kappa^2)$ as $\kappa \to 0^+$ for
fixed $\nu > 0$ and $S > 0$. -/
theorem muMinus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ muMinus ν κ S - (-S * κ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ ^ 2) := by
  refine IsBigO.of_bound (2 * S + 8 * ν ^ 2 * S ^ 3) ?_
  filter_upwards [eventually_Ioo_nhdsWithin_zero (by norm_num : (0 : ℝ) < 1 / 2)] with κ
    ⟨hκ₀, hκ_half⟩
  have h1κ_pos : 0 < 1 - κ := by linarith
  have h2κ : 0 < 1 - 2 * κ := by linarith
  have heq :
      muMinus ν κ S - (-S * κ) =
        -(S * κ ^ 2 / (1 - κ)) -
          (Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) -
            ((1 - κ) / (2 * ν ^ 2 * S * κ) + S * κ / (1 - κ))) := by
    have h1κ0 : 1 - κ ≠ 0 := h1κ_pos.ne'
    rw [muMinus_def]
    field_simp
    ring
  rw [heq, Real.norm_of_nonneg (sq_nonneg κ)]
  have h1 : ‖-(S * κ ^ 2 / (1 - κ))‖ ≤ 2 * S * κ ^ 2 := by
    rw [norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ h1κ_pos]
    have hid : 2 * S * κ ^ 2 * (1 - κ) - S * κ ^ 2 = S * κ ^ 2 * (1 - 2 * κ) := by ring
    have hnn : 0 ≤ S * κ ^ 2 * (1 - 2 * κ) := by positivity
    linarith
  have h2 := mu_rad_sub_kappa hν hS hκ₀ hκ_half
  have h3 : 2 * S * κ ^ 2 + 8 * ν ^ 2 * S ^ 3 * κ ^ 3 ≤ (2 * S + 8 * ν ^ 2 * S ^ 3) * κ ^ 2 := by
    have hid :
        (2 * S + 8 * ν ^ 2 * S ^ 3) * κ ^ 2 - (2 * S * κ ^ 2 + 8 * ν ^ 2 * S ^ 3 * κ ^ 3) =
          8 * ν ^ 2 * S ^ 3 * κ ^ 2 * (1 - κ) := by ring
    have hnn : 0 ≤ 8 * ν ^ 2 * S ^ 3 * κ ^ 2 * (1 - κ) := by positivity
    linarith
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans h3)

/-- Refined small-$\kappa$ asymptotic expansion
$\mu_+ = (\nu^2 S \kappa)^{-1} - (\nu^2 S)^{-1} + O(\kappa)$ as $\kappa \to 0^+$ for fixed
$\nu > 0$ and $S > 0$. -/
theorem muPlus_asymp_kappa_refined {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ muPlus ν κ S - (1 / (ν ^ 2 * S * κ) - 1 / (ν ^ 2 * S)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine IsBigO.of_bound (2 * S + 8 * ν ^ 2 * S ^ 3) ?_
  filter_upwards [eventually_Ioo_nhdsWithin_zero (by norm_num : (0 : ℝ) < 1 / 2)] with κ
    ⟨hκ₀, hκ_half⟩
  have h1κ_pos : 0 < 1 - κ := by linarith
  have h2κ : 0 < 1 - 2 * κ := by linarith
  have heq :
      muPlus ν κ S - (1 / (ν ^ 2 * S * κ) - 1 / (ν ^ 2 * S)) =
        S * κ / (1 - κ) +
          (Real.sqrt (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2) -
            ((1 - κ) / (2 * ν ^ 2 * S * κ) + S * κ / (1 - κ))) := by
    rw [muPlus_def]
    linear_combination one_sub_kappa_div hν hS hκ₀.ne'
  rw [heq, Real.norm_of_nonneg hκ₀.le]
  have h1 : ‖S * κ / (1 - κ)‖ ≤ 2 * S * κ := by
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h1κ_pos]
    have hid : 2 * S * κ * (1 - κ) - S * κ = S * κ * (1 - 2 * κ) := by ring
    have hnn : 0 ≤ S * κ * (1 - 2 * κ) := by positivity
    linarith
  have h2 := mu_rad_sub_kappa hν hS hκ₀ hκ_half
  have h3 : 2 * S * κ + 8 * ν ^ 2 * S ^ 3 * κ ^ 3 ≤ (2 * S + 8 * ν ^ 2 * S ^ 3) * κ := by
    have hid :
        (2 * S + 8 * ν ^ 2 * S ^ 3) * κ - (2 * S * κ + 8 * ν ^ 2 * S ^ 3 * κ ^ 3) =
          8 * ν ^ 2 * S ^ 3 * κ * (1 - κ) * (1 + κ) := by ring
    have hnn : 0 ≤ 8 * ν ^ 2 * S ^ 3 * κ * (1 - κ) * (1 + κ) := by positivity
    linarith
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)

/-- Small-$\kappa$ asymptotic expansion $\mu_+ = (\nu^2 S \kappa)^{-1} + O(1)$ as $\kappa \to 0^+$
for fixed $\nu > 0$ and $S > 0$. -/
theorem muPlus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ muPlus ν κ S - 1 / (ν ^ 2 * S * κ))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hk : (fun κ : ℝ ↦ κ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa [pow_one] using isBigO_pow_one 1
  have h1 := (muPlus_asymp_kappa_refined hν hS).trans hk
  have h2 : (fun _ : ℝ ↦ -1 / (ν ^ 2 * S)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with κ _; ring

private lemma muMinus_isBigO_one_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ muMinus ν κ S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 := (muMinus_asymp_kappa hν hS).trans (isBigO_pow_one 2)
  have hk : (fun κ : ℝ ↦ κ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa [pow_one] using isBigO_pow_one 1
  simpa using h1.add (hk.const_mul_left (-S))

/-- Small-$\kappa$ asymptotic expansion $\tau_{--} = -(\nu^2 S \kappa)^{-1} + O(1)$ as
$\kappa \to 0^+$ for fixed $\nu > 0$ and $S > 0$. -/
theorem tauMM_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ tauMM ν κ S - (-1 / (ν ^ 2 * S * κ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hc : (fun _ : ℝ ↦ -lambdaMinus ν S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  refine (hc.add (muMinus_isBigO_one_kappa hν hS)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with κ _; rw [tauMM_def]; ring

/-- Small-$\kappa$ asymptotic expansion $\tau_{-+} = \lambda_+ + O(\kappa)$ as $\kappa \to 0^+$ for
fixed $\nu > 0$ and $S > 0$. -/
theorem tauMP_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ tauMP ν κ S - lambdaPlus ν S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine (muPlus_asymp_kappa_refined hν hS).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with κ _
  rw [tauMP_def]; linear_combination lambdaPlus_add_lambdaMinus hν hS

/-- Small-$\kappa$ asymptotic expansion $\tau_{+-} = -(\nu^2 S \kappa)^{-1} + O(1)$ as
$\kappa \to 0^+$ for fixed $\nu > 0$ and $S > 0$. -/
theorem tauPM_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ tauPM ν κ S - (-1 / (ν ^ 2 * S * κ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hc : (fun _ : ℝ ↦ -lambdaPlus ν S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  refine (hc.add (muMinus_isBigO_one_kappa hν hS)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with κ _; rw [tauPM_def]; ring

/-- Small-$\kappa$ asymptotic expansion $\tau_{++} = \lambda_- + O(\kappa)$ as $\kappa \to 0^+$ for
fixed $\nu > 0$ and $S > 0$. -/
theorem tauPP_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ tauPP ν κ S - lambdaMinus ν S) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine (muPlus_asymp_kappa_refined hν hS).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with κ _
  rw [tauPP_def]; linear_combination lambdaPlus_add_lambdaMinus hν hS

/-- Bilinear limit $\mu_- \to 0$ as $\kappa \to 0^+$ for fixed $\nu > 0$ and $S > 0$. -/
theorem tendsto_muMinus_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    Tendsto (fun κ ↦ muMinus ν κ S) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : (fun κ ↦ muMinus ν κ S - (-S * κ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
    refine (muMinus_asymp_kappa hν hS).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_Ioo_nhdsWithin_zero zero_lt_one] with κ ⟨hκ0, hκ1⟩
    rw [Real.norm_of_nonneg (sq_nonneg κ), Real.norm_of_nonneg hκ0.le, one_mul]; nlinarith
  have h2 : (fun κ : ℝ ↦ -S * κ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) :=
    (isBigO_refl (fun κ : ℝ ↦ κ) _).const_mul_left (-S)
  exact tendsto_of_sub_isBigO_pow one_ne_zero (by simpa [pow_one] using h1.add h2)

/-- Bilinear limit $\tau_{-+} \to \lambda_+$ as $\kappa \to 0^+$ for fixed $\nu > 0$ and $S > 0$. -/
theorem tendsto_tauMP_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    Tendsto (fun κ ↦ tauMP ν κ S) (nhdsWithin 0 (Set.Ioi 0)) (nhds (lambdaPlus ν S)) :=
  tendsto_of_sub_isBigO_pow one_ne_zero (by simpa [pow_one] using tauMP_asymp_kappa hν hS)

/-- Bilinear limit $\tau_{++} \to \lambda_-$ as $\kappa \to 0^+$ for fixed $\nu > 0$ and $S > 0$. -/
theorem tendsto_tauPP_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    Tendsto (fun κ ↦ tauPP ν κ S) (nhdsWithin 0 (Set.Ioi 0)) (nhds (lambdaMinus ν S)) :=
  tendsto_of_sub_isBigO_pow one_ne_zero (by simpa [pow_one] using tauPP_asymp_kappa hν hS)

end Papers.arxiv_2311_11573
