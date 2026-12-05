module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy,
"Discrete-Time High Order Tuner With A Time-Varying Learning Rate", arXiv:2303.10250,
https://arxiv.org/abs/2303.10250. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10250.GainBounds

/-!
# Lyapunov Functional and One-Step Descent Analysis of the High-Order Tuner

This module formalizes the convergence rate constants, candidate quadratic Lyapunov functional,
and one-step Lyapunov descent inequality from Section 4 of `arXiv:2303.10250` (`\eqref{eq:mu}`,
`\eqref{eq:c1}`, `\eqref{eq:c2}`, `\eqref{eq:lyap}`, and the increment analysis of Theorem 4.1):

1. **Exponential convergence rate constants (`\eqref{eq:c1}`, `\eqref{eq:c2}`, `\eqref{eq:mu}`)**:
   `rateConstOne`, `rateConstTwo`, `lyapunovDecayRate`, together with `rateConstOne_nonneg`,
   `rateConstOne_pos`, `rateConstTwo_pos`, `lyapunovDecayRate_nonneg`, and `lyapunovDecayRate_pos`.
2. **Candidate Lyapunov functional (`\eqref{eq:lyap}`) and quadratic sandwich bounds**:
   `tunerLyapunov`, `fMaxInv_mul_errNormSq_le_tunerLyapunov`, and
   `tunerLyapunov_le_fMinInv_mul_errNormSq`.
3. **One-step Lyapunov increment identity and descent inequality (`main.tex` lines 292–389)**:
   `tunerAuxCoeff`, `quadForm_inv_posDef_cauchy_schwarz`, `inner_sq_div_tunerNormalizer_le`,
   `tunerLyapunov_sub_eq`, `coeff_s1_sq_nonpos`, `tunerLyapunov_sub_le_rateConsts`, and
   `tunerLyapunov_sub_le_neg_mu`.

## Main declarations

* `Papers.arxiv_2303_10250.rateConstOne`, `Papers.arxiv_2303_10250.rateConstTwo`,
  `Papers.arxiv_2303_10250.lyapunovDecayRate`, `Papers.arxiv_2303_10250.rateConstOne_nonneg`,
  `Papers.arxiv_2303_10250.rateConstOne_pos`, `Papers.arxiv_2303_10250.rateConstTwo_pos`,
  `Papers.arxiv_2303_10250.lyapunovDecayRate_nonneg`,
  `Papers.arxiv_2303_10250.lyapunovDecayRate_pos`.
* `Papers.arxiv_2303_10250.tunerLyapunov`,
  `Papers.arxiv_2303_10250.fMaxInv_mul_errNormSq_le_tunerLyapunov`,
  `Papers.arxiv_2303_10250.tunerLyapunov_le_fMinInv_mul_errNormSq`,
  `Papers.arxiv_2303_10250.tunerAuxCoeff`.
* `Papers.arxiv_2303_10250.quadForm_inv_posDef_cauchy_schwarz`,
  `Papers.arxiv_2303_10250.inner_sq_div_tunerNormalizer_le`,
  `Papers.arxiv_2303_10250.tunerLyapunov_sub_eq`,
  `Papers.arxiv_2303_10250.coeff_s1_sq_nonpos`,
  `Papers.arxiv_2303_10250.tunerLyapunov_sub_le_rateConsts`,
  `Papers.arxiv_2303_10250.tunerLyapunov_sub_le_neg_mu`.

## Source correspondence

`main.tex` (compiled lines 222–389):
* `\eqref{eq:mu}`, `\eqref{eq:c1}`, `\eqref{eq:c2}` (lines 223–233): `rateConstOne`,
  `rateConstTwo`, `lyapunovDecayRate`.
* `\eqref{eq:lyap}` (lines 288–291): `tunerLyapunov`.
* Theorem 4.1 increment expansion and descent (lines 292–389): `tunerAuxCoeff`,
  `quadForm_inv_posDef_cauchy_schwarz`, `inner_sq_div_tunerNormalizer_le`, `tunerLyapunov_sub_eq`,
  `coeff_s1_sq_nonpos`, `tunerLyapunov_sub_le_rateConsts`, `tunerLyapunov_sub_le_neg_mu`.

## Formalization Notes

* Section 4 (`\eqref{eq:c2}` and proof of Theorem 4.1, lines 231–233 and 366–384): in the
  increment bound at line 366, the coefficient of
  `((1 - \beta)^2 / \eta) (\theta_k - \vartheta_k)^\top F_{k-1}^{-1} (\theta_k - \vartheta_k)` is
  `\frac{\kappa\eta\mathcal{N}_k}{\lambda[(\eta - \kappa)\mathcal{N}_k + \kappa]}`
  `+ 2 + 2 A_k \mathcal{N}_k`, which contributes `(1 - \beta)^2 (2 / \eta)` when expanded. Dropping
  the literal formula `rateConstTwo` in `\eqref{eq:c2}`, whereas the exact one-step descent bound
  `tunerLyapunov_sub_le_rateConsts` uses `rateConstTwoEff` with `2 / \eta` included inside the
  bracket (which remains nonnegative under `IsAdmissibleHyperparams` because
  `\eta \ge \eta_{\mathrm{thresh},1}` implies
  `\kappa / (\lambda(\eta - \kappa)) + 4\lambda / \eta^2 \le 2 / \eta`).
-/

@[expose] public section

open Filter InnerProductSpace
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2303_10250

/-! ### 1. Exponential Convergence Rate Constants -/

section RateConstants

/-- First Lyapunov rate constant `\eqref{eq:c1}`: `c_1 = (1 - 1 / \lambda) F_{\max}^{-1}`. -/
noncomputable def rateConstOne (lmd Fmax : ℝ) : ℝ :=
  (1 - 1 / lmd) * Fmax⁻¹

/-- Definitional expansion of `rateConstOne`. -/
theorem rateConstOne_def (lmd Fmax : ℝ) :
    rateConstOne lmd Fmax = (1 - 1 / lmd) * Fmax⁻¹ := rfl

/-- Second Lyapunov rate constant `\eqref{eq:c2}`:
`c_2 = (1 - (1 - \beta)^2 [1/\lambda + \kappa/(\lambda(\eta - \kappa)) + 4\lambda/\eta^2])
F_{\max}^{-1}`. -/
noncomputable def rateConstTwo (lmd κ β η Fmax : ℝ) : ℝ :=
  (1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 4 * lmd / η ^ 2)) * Fmax⁻¹

/-- Definitional expansion of `rateConstTwo`. -/
theorem rateConstTwo_def (lmd κ β η Fmax : ℝ) :
    rateConstTwo lmd κ β η Fmax =
      (1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 4 * lmd / η ^ 2)) * Fmax⁻¹ := rfl

/-- Effective second Lyapunov rate constant retaining the `+ 2 / \eta` contribution from
`main.tex` line 366:
`c_{2,\mathrm{eff}} = (1 - (1 - \beta)^2 [1/\lambda + \kappa/(\lambda(\eta - \kappa)) + 2/\eta +
4\lambda/\eta^2]) F_{\max}^{-1}`. -/
noncomputable def rateConstTwoEff (lmd κ β η Fmax : ℝ) : ℝ :=
  (1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2)) * Fmax⁻¹

/-- Definitional expansion of `rateConstTwoEff`. -/
theorem rateConstTwoEff_def (lmd κ β η Fmax : ℝ) :
    rateConstTwoEff lmd κ β η Fmax =
      (1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2)) *
        Fmax⁻¹ := rfl

/-- Overall Lyapunov decay rate `\eqref{eq:mu}`: `\mu = \min\{c_1, c_2\}`. -/
noncomputable def lyapunovDecayRate (lmd κ β η Fmax : ℝ) : ℝ :=
  min (rateConstOne lmd Fmax) (rateConstTwo lmd κ β η Fmax)

/-- Definitional expansion of `lyapunovDecayRate`. -/
theorem lyapunovDecayRate_def (lmd κ β η Fmax : ℝ) :
    lyapunovDecayRate lmd κ β η Fmax =
      min (rateConstOne lmd Fmax) (rateConstTwo lmd κ β η Fmax) := rfl

/-- Effective overall Lyapunov decay rate `\mu_{\mathrm{eff}} = \min\{c_1, c_{2,\mathrm{eff}}\}`
governing the one-step Lyapunov descent inequality. -/
noncomputable def lyapunovDecayRateEff (lmd κ β η Fmax : ℝ) : ℝ :=
  min (rateConstOne lmd Fmax) (rateConstTwoEff lmd κ β η Fmax)

/-- Definitional expansion of `lyapunovDecayRateEff`. -/
theorem lyapunovDecayRateEff_def (lmd κ β η Fmax : ℝ) :
    lyapunovDecayRateEff lmd κ β η Fmax =
      min (rateConstOne lmd Fmax) (rateConstTwoEff lmd κ β η Fmax) := rfl

/-- Nonnegativity of `rateConstOne lmd Fmax` when `1 ≤ lmd` and `0 < Fmax`. -/
theorem rateConstOne_nonneg {lmd Fmax : ℝ} (hlmd : 1 ≤ lmd) (hFmax : 0 < Fmax) :
    0 ≤ rateConstOne lmd Fmax := by
  rw [rateConstOne_def]
  have h1 : 1 / lmd ≤ 1 := div_le_one_of_le₀ hlmd (zero_le_one.trans hlmd)
  exact mul_nonneg (sub_nonneg.mpr h1) (inv_pos.mpr hFmax).le

/-- Strict positivity of `rateConstOne lmd Fmax` when `1 < lmd` and `0 < Fmax`. -/
theorem rateConstOne_pos {lmd Fmax : ℝ} (hlmd : 1 < lmd) (hFmax : 0 < Fmax) :
    0 < rateConstOne lmd Fmax := by
  rw [rateConstOne_def]
  have h1 : 1 / lmd < 1 := div_lt_one (zero_lt_one.trans hlmd) |>.mpr hlmd
  exact mul_pos (sub_pos.mpr h1) (inv_pos.mpr hFmax)

/-- Inequality `κ / (λ (η - κ)) + 4 λ / η² ≤ 2 / η` for `η ≥ etaThresholdOne λ κ`. -/
theorem bracket_le_two_div_eta {lmd κ η : ℝ} (hlmd : 1 ≤ lmd) (hκ : 0 < κ) (hκ2 : κ < 2 * lmd)
    (hη1 : etaThresholdOne lmd κ ≤ η) :
    κ / (lmd * (η - κ)) + 4 * lmd / η ^ 2 ≤ 2 / η := by
  have hκη : κ < η := (etaThresholdOne_gt_kappa hlmd hκ2).trans_le hη1
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  have hη_pos : 0 < η := hκ.trans hκη
  have hsub_pos : 0 < η - κ := sub_pos.mpr hκη
  have hq1 := quad_eta_one_nonneg hlmd hκ hκ2 hη1
  have hden_pos : 0 < lmd * η ^ 2 * (η - κ) := by positivity
  rw [← sub_nonneg]
  have hdiff :
      2 / η - (κ / (lmd * (η - κ)) + 4 * lmd / η ^ 2) =
        ((2 * lmd - κ) * η ^ 2 - 2 * lmd * (κ + 2 * lmd) * η + 4 * lmd ^ 2 * κ) /
          (lmd * η ^ 2 * (η - κ)) := by
    field_simp [hlmd_pos.ne', hη_pos.ne', hsub_pos.ne']
    ring
  rw [hdiff]
  exact div_nonneg hq1 hden_pos.le

/-- Strict inequality `κ / (λ (η - κ)) + 4 λ / η² < 4 / η` under `IsAdmissibleHyperparams`. -/
theorem bracket_lt_four_div_eta {lmd κ β η : ℝ} (h : IsAdmissibleHyperparams lmd κ β η) :
    κ / (lmd * (η - κ)) + 4 * lmd / η ^ 2 < 4 / η := by
  have hη_pos : 0 < η := h.2.1.trans h.kappa_lt_eta
  have h2 := bracket_le_two_div_eta h.1 h.2.1 h.2.2.1 ((le_max_left _ _).trans h.2.2.2.2.2)
  have hpos : 0 < 2 / η := div_pos zero_lt_two hη_pos
  have h4 : 4 / η = 2 / η + 2 / η := by ring
  rw [h4]
  linarith

/-- Nonnegativity of `rateConstTwoEff lmd κ β η Fmax` under `IsAdmissibleHyperparams` and
`0 < Fmax`. -/
theorem rateConstTwoEff_nonneg {lmd κ β η Fmax : ℝ} (h : IsAdmissibleHyperparams lmd κ β η)
    (hFmax : 0 < Fmax) :
    0 ≤ rateConstTwoEff lmd κ β η Fmax := by
  rw [rateConstTwoEff_def]
  refine mul_nonneg ?_ (inv_pos.mpr hFmax).le
  have hlmd : 1 ≤ lmd := h.1
  have hκ : 0 < κ := h.2.1
  have hβ0 : 0 < β := h.2.2.2.1
  have hβ2 : β < 2 := h.2.2.2.2.1
  have hη1 : etaThresholdOne lmd κ ≤ η := (le_max_left _ _).trans h.2.2.2.2.2
  have hη2 : etaThresholdTwo lmd β ≤ η := (le_max_right _ _).trans h.2.2.2.2.2
  have hη_pos : 0 < η := hκ.trans h.kappa_lt_eta
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  by_cases hβ1 : β = 1
  · subst hβ1
    simp
  · have hb_pos : 0 < (1 - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hβ1))
    have hb_lt_one : (1 - β) ^ 2 < 1 := by nlinarith
    have hden2 : 0 < lmd - (1 - β) ^ 2 := by linarith
    rw [etaThresholdTwo_def, div_le_iff₀ hden2] at hη2
    have hbound2 : (1 - β) ^ 2 * (1 / lmd + 4 / η) ≤ 1 := by
      have hmul : (1 - β) ^ 2 * (η + 4 * lmd) ≤ lmd * η := by linarith
      have hden3 : 0 < lmd * η := mul_pos hlmd_pos hη_pos
      calc (1 - β) ^ 2 * (1 / lmd + 4 / η)
          = ((1 - β) ^ 2 * (η + 4 * lmd)) / (lmd * η) := by
            field_simp [hlmd_pos.ne', hη_pos.ne']
        _ ≤ (lmd * η) / (lmd * η) := div_le_div_of_nonneg_right hmul hden3.le
        _ = 1 := div_self hden3.ne'
    have hbr := bracket_le_two_div_eta hlmd hκ h.2.2.1 hη1
    have h4 : 4 / η = 2 / η + 2 / η := by ring
    have hle :
        (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2) ≤
          (1 - β) ^ 2 * (1 / lmd + 4 / η) := by
      refine mul_le_mul_of_nonneg_left ?_ hb_pos.le
      rw [h4]
      linarith
    linarith

/-- Strict positivity of `rateConstTwoEff lmd κ β η Fmax` when `IsAdmissibleHyperparams` holds
with strict inequality `max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η` (or `β = 1`) and
`0 < Fmax`. -/
theorem rateConstTwoEff_pos {lmd κ β η Fmax : ℝ} (h : IsAdmissibleHyperparams lmd κ β η)
    (hη_strict : β = 1 ∨ max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η)
    (hFmax : 0 < Fmax) :
    0 < rateConstTwoEff lmd κ β η Fmax := by
  rw [rateConstTwoEff_def]
  refine mul_pos ?_ (inv_pos.mpr hFmax)
  have hlmd : 1 ≤ lmd := h.1
  have hκ : 0 < κ := h.2.1
  have hβ0 : 0 < β := h.2.2.2.1
  have hβ2 : β < 2 := h.2.2.2.2.1
  have hη1 : etaThresholdOne lmd κ ≤ η := (le_max_left _ _).trans h.2.2.2.2.2
  have hη_pos : 0 < η := hκ.trans h.kappa_lt_eta
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  rcases hη_strict with rfl | hη_lt
  · simp
  · by_cases hβ1 : β = 1
    · subst hβ1
      simp
    · have hb_pos : 0 < (1 - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hβ1))
      have hb_lt_one : (1 - β) ^ 2 < 1 := by nlinarith
      have hden2 : 0 < lmd - (1 - β) ^ 2 := by linarith
      have hη2_lt : etaThresholdTwo lmd β < η := (le_max_right _ _).trans_lt hη_lt
      rw [etaThresholdTwo_def, div_lt_iff₀ hden2] at hη2_lt
      have hbound2 : (1 - β) ^ 2 * (1 / lmd + 4 / η) < 1 := by
        have hmul : (1 - β) ^ 2 * (η + 4 * lmd) < lmd * η := by linarith
        have hden3 : 0 < lmd * η := mul_pos hlmd_pos hη_pos
        calc (1 - β) ^ 2 * (1 / lmd + 4 / η)
            = ((1 - β) ^ 2 * (η + 4 * lmd)) / (lmd * η) := by
              field_simp [hlmd_pos.ne', hη_pos.ne']
          _ < (lmd * η) / (lmd * η) := div_lt_div_of_pos_right hmul hden3
          _ = 1 := div_self hden3.ne'
      have hbr := bracket_le_two_div_eta hlmd hκ h.2.2.1 hη1
      have h4 : 4 / η = 2 / η + 2 / η := by ring
      have hle :
          (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2) ≤
            (1 - β) ^ 2 * (1 / lmd + 4 / η) := by
        refine mul_le_mul_of_nonneg_left ?_ hb_pos.le
        rw [h4]
        linarith
      linarith

/-- Strict positivity of `rateConstTwo lmd κ β η Fmax` under `IsAdmissibleHyperparams` and
`0 < Fmax`. -/
theorem rateConstTwo_pos {lmd κ β η Fmax : ℝ} (h : IsAdmissibleHyperparams lmd κ β η)
    (hFmax : 0 < Fmax) :
    0 < rateConstTwo lmd κ β η Fmax := by
  rw [rateConstTwo_def]
  refine mul_pos ?_ (inv_pos.mpr hFmax)
  have hlmd : 1 ≤ lmd := h.1
  have hκ : 0 < κ := h.2.1
  have hβ0 : 0 < β := h.2.2.2.1
  have hβ2 : β < 2 := h.2.2.2.2.1
  have hη2 : etaThresholdTwo lmd β ≤ η := (le_max_right _ _).trans h.2.2.2.2.2
  have hη_pos : 0 < η := hκ.trans h.kappa_lt_eta
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  by_cases hβ1 : β = 1
  · subst hβ1
    simp
  · have hb_pos : 0 < (1 - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hβ1))
    have hb_lt_one : (1 - β) ^ 2 < 1 := by nlinarith
    have hden2 : 0 < lmd - (1 - β) ^ 2 := by linarith
    rw [etaThresholdTwo_def, div_le_iff₀ hden2] at hη2
    have hbound2 : (1 - β) ^ 2 * (1 / lmd + 4 / η) ≤ 1 := by
      have hmul : (1 - β) ^ 2 * (η + 4 * lmd) ≤ lmd * η := by linarith
      have hden3 : 0 < lmd * η := mul_pos hlmd_pos hη_pos
      calc (1 - β) ^ 2 * (1 / lmd + 4 / η)
          = ((1 - β) ^ 2 * (η + 4 * lmd)) / (lmd * η) := by
            field_simp [hlmd_pos.ne', hη_pos.ne']
        _ ≤ (lmd * η) / (lmd * η) := div_le_div_of_nonneg_right hmul hden3.le
        _ = 1 := div_self hden3.ne'
    have hbr := bracket_lt_four_div_eta h
    have hstrict :
        (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 4 * lmd / η ^ 2) <
          (1 - β) ^ 2 * (1 / lmd + 4 / η) := by
      refine mul_lt_mul_of_pos_left ?_ hb_pos
      linarith
    linarith

/-- Nonnegativity of `lyapunovDecayRate` under `IsAdmissibleHyperparams` and `0 < Fmax`. -/
theorem lyapunovDecayRate_nonneg {lmd κ β η Fmax : ℝ} (h : IsAdmissibleHyperparams lmd κ β η)
    (hFmax : 0 < Fmax) :
    0 ≤ lyapunovDecayRate lmd κ β η Fmax :=
  le_min (rateConstOne_nonneg h.1 hFmax) (rateConstTwo_pos h hFmax).le

/-- Strict positivity of `lyapunovDecayRate` when `1 < lmd` under `IsAdmissibleHyperparams` and
`0 < Fmax`. -/
theorem lyapunovDecayRate_pos {lmd κ β η Fmax : ℝ} (hlmd : 1 < lmd)
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmax : 0 < Fmax) :
    0 < lyapunovDecayRate lmd κ β η Fmax :=
  lt_min (rateConstOne_pos hlmd hFmax) (rateConstTwo_pos h hFmax)

/-- Nonnegativity of `lyapunovDecayRateEff` under `IsAdmissibleHyperparams` and `0 < Fmax`. -/
theorem lyapunovDecayRateEff_nonneg {lmd κ β η Fmax : ℝ} (h : IsAdmissibleHyperparams lmd κ β η)
    (hFmax : 0 < Fmax) :
    0 ≤ lyapunovDecayRateEff lmd κ β η Fmax :=
  le_min (rateConstOne_nonneg h.1 hFmax) (rateConstTwoEff_nonneg h hFmax)

/-- Strict positivity of `lyapunovDecayRateEff` when `1 < lmd`, `IsAdmissibleHyperparams` holds
with `β = 1 ∨ max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η`, and `0 < Fmax`. -/
theorem lyapunovDecayRateEff_pos {lmd κ β η Fmax : ℝ} (hlmd : 1 < lmd)
    (h : IsAdmissibleHyperparams lmd κ β η)
    (hη_strict : β = 1 ∨ max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η)
    (hFmax : 0 < Fmax) :
    0 < lyapunovDecayRateEff lmd κ β η Fmax :=
  lt_min (rateConstOne_pos hlmd hFmax) (rateConstTwoEff_pos h hη_strict hFmax)

end RateConstants

/-! ### 2. Candidate Lyapunov Functional and Quadratic Sandwich Bounds -/

section LyapunovFunctional

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Candidate quadratic Lyapunov functional `\eqref{eq:lyap}`:
`V(F, ϑ, θ) = (ϑ - θ*)ᵀ F⁻¹ (ϑ - θ*) + (θ - ϑ)ᵀ F⁻¹ (θ - ϑ)`. -/
noncomputable def tunerLyapunov (F : Matrix ι ι ℝ) (θStar ϑ θ : EuclideanSpace ℝ ι) : ℝ :=
  (ϑ - θStar).ofLp ⬝ᵥ F⁻¹ *ᵥ (ϑ - θStar).ofLp +
    (θ - ϑ).ofLp ⬝ᵥ F⁻¹ *ᵥ (θ - ϑ).ofLp

/-- Definitional expansion of `tunerLyapunov`. -/
theorem tunerLyapunov_def (F : Matrix ι ι ℝ) (θStar ϑ θ : EuclideanSpace ℝ ι) :
    tunerLyapunov F θStar ϑ θ =
      (ϑ - θStar).ofLp ⬝ᵥ F⁻¹ *ᵥ (ϑ - θStar).ofLp +
        (θ - ϑ).ofLp ⬝ᵥ F⁻¹ *ᵥ (θ - ϑ).ofLp := rfl

omit [DecidableEq ι] in
private lemma inner_ofLp_self_eq_norm_sq (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  have hi := real_inner_self_eq_norm_sq v
  simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    dotProduct] using hi

/-- Lower quadratic bound `F_{\max}^{-1} (‖ϑ - θ*‖² + ‖θ - ϑ‖²) ≤ V(F, ϑ, θ)` when `F.PosDef`
and `F ≤ Fmax • I` (`0 < Fmax`). -/
theorem fMaxInv_mul_errNormSq_le_tunerLyapunov {F : Matrix ι ι ℝ} (hF : F.PosDef) {Fmax : ℝ}
    (hFmax : 0 < Fmax) (hFle : F ≤ Fmax • (1 : Matrix ι ι ℝ))
    (θStar ϑ θ : EuclideanSpace ℝ ι) :
    Fmax⁻¹ * (‖ϑ - θStar‖ ^ 2 + ‖θ - ϑ‖ ^ 2) ≤ tunerLyapunov F θStar ϑ θ := by
  have hinv := (posDef_le_smul_one_iff_inv_le_inv hF hFmax).mp hFle
  have hquad1 := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (ϑ - θStar).ofLp
  have hquad2 := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (θ - ϑ).ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, inner_ofLp_self_eq_norm_sq] at hquad1 hquad2
  rw [tunerLyapunov_def]
  linarith

/-- Upper quadratic bound `V(F, ϑ, θ) ≤ F_{\min}^{-1} (‖ϑ - θ*‖² + ‖θ - ϑ‖²)` when `F.PosDef`
and `Fmin • I ≤ F` (`0 < Fmin`). -/
theorem tunerLyapunov_le_fMinInv_mul_errNormSq {F : Matrix ι ι ℝ} (hF : F.PosDef) {Fmin : ℝ}
    (hFmin : 0 < Fmin) (hFge : Fmin • (1 : Matrix ι ι ℝ) ≤ F)
    (θStar ϑ θ : EuclideanSpace ℝ ι) :
    tunerLyapunov F θStar ϑ θ ≤ Fmin⁻¹ * (‖ϑ - θStar‖ ^ 2 + ‖θ - ϑ‖ ^ 2) := by
  have hinv := (smul_one_le_posDef_iff_inv_le hF hFmin).mp hFge
  have hquad1 := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (ϑ - θStar).ofLp
  have hquad2 := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (θ - ϑ).ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, inner_ofLp_self_eq_norm_sq] at hquad1 hquad2
  rw [tunerLyapunov_def]
  linarith

end LyapunovFunctional

/-! ### 3. Exact Increment Expansion and One-Step Lyapunov Descent -/

section OneStepDescent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary scalar `A_k = \frac{2 \lambda}{\eta^2 \mathcal{N}_k^3}
[(\eta - \kappa)\mathcal{N}_k + \kappa](\mathcal{N}_k - 1)` from the proof of Theorem 4.1. -/
noncomputable def tunerAuxCoeff (lmd κ η N : ℝ) : ℝ :=
  2 * lmd / (η ^ 2 * N ^ 3) * (((η - κ) * N + κ) * (N - 1))

/-- Definitional expansion of `tunerAuxCoeff`. -/
theorem tunerAuxCoeff_def (lmd κ η N : ℝ) :
    tunerAuxCoeff lmd κ η N =
      2 * lmd / (η ^ 2 * N ^ 3) * (((η - κ) * N + κ) * (N - 1)) := rfl

/-- Nonnegativity of `tunerAuxCoeff lmd κ η N` when `0 ≤ lmd`, `0 ≤ κ ≤ η`, and `1 ≤ N`. -/
theorem tunerAuxCoeff_nonneg {lmd κ η N : ℝ} (hlmd : 0 ≤ lmd) (hκ : 0 ≤ κ) (hκη : κ ≤ η)
    (hN : 1 ≤ N) :
    0 ≤ tunerAuxCoeff lmd κ η N := by
  rw [tunerAuxCoeff_def]
  have hsub : 0 ≤ η - κ := sub_nonneg.mpr hκη
  have hN1 : 0 ≤ N - 1 := sub_nonneg.mpr hN
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hfac : 0 ≤ (η - κ) * N + κ := by positivity
  positivity

/-- Upper bound `tunerAuxCoeff lmd κ η N * N ≤ 2 * lmd / η` (`main.tex` line 376). -/
theorem tunerAuxCoeff_mul_normalizer_le {lmd κ η N : ℝ} (hlmd : 0 ≤ lmd) (hκ : 0 ≤ κ)
    (hη : 0 < η) (hN : 1 ≤ N) :
    tunerAuxCoeff lmd κ η N * N ≤ 2 * lmd / η := by
  rw [tunerAuxCoeff_def]
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hden : 0 < η ^ 2 * N ^ 2 := by positivity
  have heq :
      2 * lmd / (η ^ 2 * N ^ 3) * (((η - κ) * N + κ) * (N - 1)) * N =
        (2 * lmd * (((η - κ) * N + κ) * (N - 1))) / (η ^ 2 * N ^ 2) := by
    field_simp [hη.ne', hN_pos.ne']
  rw [heq, div_le_div_iff₀ hden hη]
  have hid :
      2 * lmd * (η ^ 2 * N ^ 2) -
          2 * lmd * (((η - κ) * N + κ) * (N - 1)) * η =
        2 * lmd * (κ * η * (N - 1) ^ 2 + η ^ 2 * N) := by
    ring
  have hnonneg : 0 ≤ 2 * lmd * (κ * η * (N - 1) ^ 2 + η ^ 2 * N) := by positivity
  linarith

/-- Positive-definite Cauchy–Schwarz inequality:
`⟪φ, e⟫² ≤ (φᵀ F φ) * (eᵀ F⁻¹ e)` whenever `F.PosDef`. -/
theorem quadForm_inv_posDef_cauchy_schwarz {F : Matrix ι ι ℝ} (hF : F.PosDef)
    (φ e : EuclideanSpace ℝ ι) :
    ⟪φ, e⟫_ℝ ^ 2 ≤ (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) * (e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) := by
  have hsymm_F : F.IsSymm := hF.isHermitian
  have hinner : ⟪φ, e⟫_ℝ = φ.ofLp ⬝ᵥ e.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hquad_exp : ∀ t : ℝ,
      (e.ofLp - t • (F *ᵥ φ.ofLp)) ⬝ᵥ (F⁻¹ *ᵥ (e.ofLp - t • (F *ᵥ φ.ofLp))) =
        (e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) - 2 * t * (φ.ofLp ⬝ᵥ e.ofLp) +
          t ^ 2 * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) := by
    intro t
    have hFinvF : F⁻¹ *ᵥ (F *ᵥ φ.ofLp) = φ.ofLp := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit),
        Matrix.one_mulVec]
    have hFFinv : F *ᵥ (F⁻¹ *ᵥ e.ofLp) = e.ofLp := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit),
        Matrix.one_mulVec]
    have hcross : (F *ᵥ φ.ofLp) ⬝ᵥ (F⁻¹ *ᵥ e.ofLp) = φ.ofLp ⬝ᵥ e.ofLp := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hsymm_F.eq, hFFinv, dotProduct_comm]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hFinvF, dotProduct_sub, sub_dotProduct,
      sub_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross,
      dotProduct_comm (e.ofLp) (φ.ofLp), dotProduct_comm (F *ᵥ φ.ofLp) (φ.ofLp)]
    ring
  by_cases hφ0 : φ.ofLp = 0
  · rw [hinner, hφ0, zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero]
    ring_nf
    exact le_rfl
  · have hq_pos : 0 < φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp := by
      simpa [star_trivial] using hF.dotProduct_mulVec_pos hφ0
    have hnonneg := hF.inv.posSemidef.dotProduct_mulVec_nonneg
      (e.ofLp - ((φ.ofLp ⬝ᵥ e.ofLp) / (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) • (F *ᵥ φ.ofLp))
    simp only [star_trivial] at hnonneg
    rw [hquad_exp] at hnonneg
    have hclear :
        0 ≤ ((e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) -
          2 * ((φ.ofLp ⬝ᵥ e.ofLp) / (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) * (φ.ofLp ⬝ᵥ e.ofLp) +
          ((φ.ofLp ⬝ᵥ e.ofLp) / (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) ^ 2 *
            (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) :=
      mul_nonneg hnonneg hq_pos.le
    have hid :
        ((e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) -
          2 * ((φ.ofLp ⬝ᵥ e.ofLp) / (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) * (φ.ofLp ⬝ᵥ e.ofLp) +
          ((φ.ofLp ⬝ᵥ e.ofLp) / (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) ^ 2 *
            (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) =
        (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) * (e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) - (φ.ofLp ⬝ᵥ e.ofLp) ^ 2 := by
      field_simp [hq_pos.ne']
      ring
    rw [hinner]
    linarith

/-- Normalized Cauchy–Schwarz inequality (`main.tex` line 359):
`⟪φ, e⟫² / tunerNormalizer η φ F ≤ (1 / η) * (eᵀ F⁻¹ e)` when `0 < η` and `F.PosDef`. -/
theorem inner_sq_div_tunerNormalizer_le {η : ℝ} (hη : 0 < η) (φ e : EuclideanSpace ℝ ι)
    {F : Matrix ι ι ℝ} (hF : F.PosDef) :
    ⟪φ, e⟫_ℝ ^ 2 / tunerNormalizer η φ F ≤ (1 / η) * (e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) := by
  have hN_pos : 0 < tunerNormalizer η φ F := tunerNormalizer_pos hη.le φ hF.posSemidef
  have hcs := quadForm_inv_posDef_cauchy_schwarz hF φ e
  have hq_nn : 0 ≤ φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp := hF.posSemidef.dotProduct_mulVec_nonneg φ.ofLp
  have he_nn : 0 ≤ e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp := hF.inv.posSemidef.dotProduct_mulVec_nonneg e.ofLp
  rw [div_le_iff₀ hN_pos, tunerNormalizer_def]
  have h1 : η * ⟪φ, e⟫_ℝ ^ 2 ≤ (1 + η * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) * (e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) := by
    nlinarith
  have h2 :
      (1 / η) * (e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp) * (1 + η * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) =
        ((1 + η * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) * (e.ofLp ⬝ᵥ F⁻¹ *ᵥ e.ofLp)) / η := by
    field_simp [hη.ne']
  rw [h2, le_div_iff₀ hη]
  linarith

/-- Exact algebraic expansion of the one-step Lyapunov increment `\Delta V_k = V_{k+1} - V_k`
(`main.tex` lines 351–354). -/
theorem tunerLyapunov_sub_eq {lmd κ β η : ℝ} (hlmd : 0 < lmd) (hκ : 0 ≤ κ) (hκη : κ ≤ η)
    (hη : 0 < η) (φ θStar : EuclideanSpace ℝ ι) {FPrev : Matrix ι ι ℝ} (hF : FPrev.PosDef)
    (ϑ θ : EuclideanSpace ℝ ι) :
    let st := tunerStep lmd κ β η φ θStar FPrev ϑ θ
    let FNext := gainMatrixStep lmd κ η φ FPrev
    let N := tunerNormalizer η φ FPrev
    let A := tunerAuxCoeff lmd κ η N
    tunerLyapunov FNext θStar st.1 st.2 - tunerLyapunov FPrev θStar ϑ θ =
      (1 / lmd - 1) * ((ϑ - θStar).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (ϑ - θStar).ofLp) +
        ((1 - β) ^ 2 / lmd - 1) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) +
        (κ * η / (lmd * ((η - κ) * N + κ)) - 2 / N + 2 * A) * ⟪φ, ϑ - θStar⟫_ℝ ^ 2 +
        (κ * η / (lmd * ((η - κ) * N + κ)) + 2 / N + 2 * A) *
          (1 - β) ^ 2 * ⟪φ, θ - ϑ⟫_ℝ ^ 2 -
        A * (⟪φ, ϑ - θStar⟫_ℝ - (1 - β) * ⟪φ, θ - ϑ⟫_ℝ) ^ 2 := by
  dsimp only
  set e1 : EuclideanSpace ℝ ι := ϑ - θStar
  set e2 : EuclideanSpace ℝ ι := θ - ϑ
  set s1 : ℝ := ⟪φ, e1⟫_ℝ
  set s2 : ℝ := ⟪φ, e2⟫_ℝ
  set q : ℝ := φ.ofLp ⬝ᵥ FPrev *ᵥ φ.ofLp
  set N : ℝ := tunerNormalizer η φ FPrev
  set FNext : Matrix ι ι ℝ := gainMatrixStep lmd κ η φ FPrev
  set A : ℝ := tunerAuxCoeff lmd κ η N
  have hFNext : FNext.PosDef := gainMatrixStep_posDef hlmd hκ hκη φ hF
  have hFNext_inv : FNext⁻¹ =
      lmd⁻¹ • FPrev⁻¹ + (κ / (lmd * (1 + (η - κ) * q))) • outerSelf φ :=
    inv_gainMatrixStep_eq hlmd hκ hκη φ hF
  have hN_pos : 0 < N := tunerNormalizer_pos hη.le φ hF.posSemidef
  have hFNext_symm : FNext.IsSymm := isSymm_gainMatrixStep lmd κ η φ hF.isHermitian
  have hFNextInvFNext : FNext⁻¹ *ᵥ (FNext *ᵥ φ.ofLp) = φ.ofLp := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det FNext).mp hFNext.isUnit),
      Matrix.one_mulVec]
  have hinner_φ : ∀ v : EuclideanSpace ℝ ι, φ.ofLp ⬝ᵥ v.ofLp = ⟪φ, v⟫_ℝ := by
    intro v
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  -- Parameter error updates at step `k + 1`:
  set c : ℝ := (s1 + (1 - β) * s2) / N
  have hc_eq : ⟪φ, (θ - β • (θ - ϑ)) - θStar⟫_ℝ / N = c := by
    have heq : (θ - β • (θ - ϑ)) - θStar = e1 + (1 - β) • e2 := by
      dsimp [e1, e2]
      rw [sub_smul, one_smul]
      abel
    rw [heq, inner_add_right, inner_smul_right]
  have hst1_sub : (tunerStep lmd κ β η φ θStar FPrev ϑ θ).1 - θStar =
      e1 - c • WithLp.toLp 2 (FNext *ᵥ φ.ofLp) := by
    rw [tunerStep_fst, hc_eq]
    dsimp [e1, FNext]
    abel
  have hst2_sub :
      (tunerStep lmd κ β η φ θStar FPrev ϑ θ).2 -
        (tunerStep lmd κ β η φ θStar FPrev ϑ θ).1 =
      (1 - β) • e2 + c • WithLp.toLp 2 (FNext *ᵥ φ.ofLp) := by
    rw [tunerStep_snd, tunerStep_fst, hc_eq]
    dsimp [e2, FNext]
    rw [sub_smul, one_smul]
    abel
  -- Expand quadratic forms `(v ± c FNext φ)ᵀ FNext⁻¹ (v ± c FNext φ)`:
  have hquad_step : ∀ (v : EuclideanSpace ℝ ι) (t : ℝ),
      (v + t • WithLp.toLp 2 (FNext *ᵥ φ.ofLp)).ofLp ⬝ᵥ
        (FNext⁻¹ *ᵥ (v + t • WithLp.toLp 2 (FNext *ᵥ φ.ofLp)).ofLp) =
      (v.ofLp ⬝ᵥ FNext⁻¹ *ᵥ v.ofLp) + 2 * t * ⟪φ, v⟫_ℝ +
        t ^ 2 * (φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp) := by
    intro v t
    have hvec : (v + t • WithLp.toLp 2 (FNext *ᵥ φ.ofLp)).ofLp = v.ofLp + t • (FNext *ᵥ φ.ofLp) :=
      rfl
    have hFNextFNextInv : FNext *ᵥ (FNext⁻¹ *ᵥ v.ofLp) = v.ofLp := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det FNext).mp hFNext.isUnit),
        Matrix.one_mulVec]
    have hcross : (FNext *ᵥ φ.ofLp) ⬝ᵥ (FNext⁻¹ *ᵥ v.ofLp) = ⟪φ, v⟫_ℝ := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hFNext_symm.eq, hFNextFNextInv, dotProduct_comm, hinner_φ]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, hFNextInvFNext, dotProduct_add,
      add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross,
      dotProduct_comm (v.ofLp) (φ.ofLp), dotProduct_comm (FNext *ᵥ φ.ofLp) (φ.ofLp), hinner_φ]
    ring
  have hV1 :
      ((tunerStep lmd κ β η φ θStar FPrev ϑ θ).1 - θStar).ofLp ⬝ᵥ
        (FNext⁻¹ *ᵥ ((tunerStep lmd κ β η φ θStar FPrev ϑ θ).1 - θStar).ofLp) =
      (e1.ofLp ⬝ᵥ FNext⁻¹ *ᵥ e1.ofLp) - 2 * c * s1 + c ^ 2 * (φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp) := by
    rw [hst1_sub, sub_eq_add_neg, ← neg_smul, hquad_step]
    dsimp [s1]
    ring
  have hV2 :
      ((tunerStep lmd κ β η φ θStar FPrev ϑ θ).2 -
        (tunerStep lmd κ β η φ θStar FPrev ϑ θ).1).ofLp ⬝ᵥ
        (FNext⁻¹ *ᵥ ((tunerStep lmd κ β η φ θStar FPrev ϑ θ).2 -
          (tunerStep lmd κ β η φ θStar FPrev ϑ θ).1).ofLp) =
      (1 - β) ^ 2 * (e2.ofLp ⬝ᵥ FNext⁻¹ *ᵥ e2.ofLp) + 2 * c * (1 - β) * s2 +
        c ^ 2 * (φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp) := by
    rw [hst2_sub, hquad_step, inner_smul_right]
    have hsmul_q :
        ((1 - β) • e2).ofLp ⬝ᵥ (FNext⁻¹ *ᵥ ((1 - β) • e2).ofLp) =
          (1 - β) ^ 2 * (e2.ofLp ⬝ᵥ FNext⁻¹ *ᵥ e2.ofLp) := by
      change ((1 - β) • e2.ofLp) ⬝ᵥ (FNext⁻¹ *ᵥ ((1 - β) • e2.ofLp)) = _
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsmul_q]
    dsimp [s2]
    ring
  -- Substitute `FNext⁻¹` into `vᵀ FNext⁻¹ v`:
  have hFNextInv_quad : ∀ v : EuclideanSpace ℝ ι,
      v.ofLp ⬝ᵥ FNext⁻¹ *ᵥ v.ofLp =
        (1 / lmd) * (v.ofLp ⬝ᵥ FPrev⁻¹ *ᵥ v.ofLp) +
          (κ * η / (lmd * ((η - κ) * N + κ))) * ⟪φ, v⟫_ℝ ^ 2 := by
    intro v
    rw [hFNext_inv, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_outerSelf_mulVec]
    have hden_pos : 0 < 1 + (η - κ) * q := one_add_sub_pos hκη φ hF.posSemidef
    have hden2 : (η - κ) * N + κ = η * (1 + (η - κ) * q) := by
      dsimp [N, q]
      rw [tunerNormalizer_def]
      ring
    have hcoeff : κ / (lmd * (1 + (η - κ) * q)) = κ * η / (lmd * ((η - κ) * N + κ)) := by
      rw [hden2]
      field_simp [hlmd.ne', hη.ne', hden_pos.ne']
    rw [one_div, hcoeff]
  -- Evaluate `φᵀ FNext φ` and `2 c² (φᵀ FNext φ)`:
  have hφFNextφ : φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp =
      lmd * q * (1 + (η - κ) * q) / N := by
    dsimp [FNext]
    rw [gainMatrixStep_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmul3 : (FPrev * outerSelf φ * FPrev) *ᵥ φ.ofLp =
        q • (FPrev *ᵥ φ.ofLp) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        outerSelf_mulVec φ (WithLp.toLp 2 (FPrev *ᵥ φ.ofLp)), ← hinner_φ, Matrix.mulVec_smul]
    have hN1 : 0 < 1 + q * η := by
      have h0 : 0 < 1 + η * q := by simpa [N, q, tunerNormalizer_def] using hN_pos
      linarith [show q * η = η * q by ring]
    rw [hmul3, dotProduct_smul, smul_eq_mul]
    dsimp [N, q] at hN1 ⊢
    rw [tunerNormalizer_def]
    field_simp [hN1.ne']
    ring
  have hA_term : 2 * c ^ 2 * (φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp) =
      2 * A * s1 ^ 2 + 2 * A * (1 - β) ^ 2 * s2 ^ 2 - A * (s1 - (1 - β) * s2) ^ 2 := by
    rw [hφFNextφ]
    have hAq : 2 * (lmd * q * (1 + (η - κ) * q) / N) / N ^ 2 = A := by
      dsimp [A, N, q]
      rw [tunerAuxCoeff_def, tunerNormalizer_def]
      field_simp [hη.ne', hN_pos.ne']
      ring
    have hc2 : 2 * c ^ 2 * (lmd * q * (1 + (η - κ) * q) / N) =
        A * (s1 + (1 - β) * s2) ^ 2 := by
      rw [← hAq]
      dsimp [c]
      field_simp [hN_pos.ne']
    rw [hc2]
    ring
  rw [tunerLyapunov_def, tunerLyapunov_def, hV1, hV2, hFNextInv_quad e1, hFNextInv_quad e2]
  have hcross_sum : -2 * c * s1 + 2 * c * (1 - β) * s2 =
      (-2 / N) * s1 ^ 2 + (2 / N) * (1 - β) ^ 2 * s2 ^ 2 := by
    dsimp [c]
    field_simp [hN_pos.ne']
    ring
  have hsum_c2 :
      c ^ 2 * (φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp) + c ^ 2 * (φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp) =
        2 * c ^ 2 * (φ.ofLp ⬝ᵥ FNext *ᵥ φ.ofLp) := by ring
  have hdist :
      (1 - β) ^ 2 *
          (1 / lmd * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) +
            κ * η / (lmd * ((η - κ) * N + κ)) * ⟪φ, θ - ϑ⟫_ℝ ^ 2) =
        ((1 - β) ^ 2 / lmd) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) +
          (κ * η / (lmd * ((η - κ) * N + κ))) * (1 - β) ^ 2 * ⟪φ, θ - ϑ⟫_ℝ ^ 2 := by
    ring
  dsimp only [e1, e2, s1, s2] at hA_term hcross_sum ⊢
  linear_combination hA_term + hcross_sum + hsum_c2 + hdist

/-- Nonpositivity of the first inner-product coefficient in `tunerLyapunov_sub_eq` under
`IsAdmissibleHyperparams` (`main.tex` line 365). -/
theorem coeff_s1_sq_nonpos {lmd κ β η N : ℝ} (h : IsAdmissibleHyperparams lmd κ β η)
    (hN : 1 ≤ N) :
    κ * η / (lmd * ((η - κ) * N + κ)) - 2 / N + 2 * tunerAuxCoeff lmd κ η N ≤ 0 := by
  have hlmd : 1 ≤ lmd := h.1
  have hκ : 0 < κ := h.2.1
  have hκ2 : κ < 2 * lmd := h.2.2.1
  have hη1 : etaThresholdOne lmd κ ≤ η := (le_max_left _ _).trans h.2.2.2.2.2
  have hκη : κ < η := h.kappa_lt_eta
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  have hη_pos : 0 < η := hκ.trans hκη
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hsub : 0 < η - κ := sub_pos.mpr hκη
  have hfac_pos : 0 < (η - κ) * N + κ := by positivity
  have hden_pos : 0 < lmd * η ^ 2 * N ^ 3 * ((η - κ) * N + κ) := by positivity
  rw [tunerAuxCoeff_def]
  have hrew :
      κ * η / (lmd * ((η - κ) * N + κ)) - 2 / N +
          2 * (2 * lmd / (η ^ 2 * N ^ 3) * (((η - κ) * N + κ) * (N - 1))) =
        (κ * η ^ 3 * N ^ 3 - 2 * lmd * η ^ 2 * N ^ 2 * ((η - κ) * N + κ) +
          4 * lmd ^ 2 * (N - 1) * ((η - κ) * N + κ) ^ 2) /
          (lmd * η ^ 2 * N ^ 3 * ((η - κ) * N + κ)) := by
    field_simp [hlmd_pos.ne', hη_pos.ne', hN_pos.ne', hfac_pos.ne']
    ring
  rw [hrew, div_nonpos_iff]
  right
  refine ⟨?_, hden_pos.le⟩
  have hq1 := quad_eta_one_nonneg hlmd hκ hκ2 hη1
  set Q1 : ℝ := (2 * lmd - κ) * η ^ 2 - 2 * lmd * (κ + 2 * lmd) * η + 4 * lmd ^ 2 * κ
  set x : ℝ := N - 1
  have hx : 0 ≤ x := sub_nonneg.mpr hN
  have hN_eq : N = x + 1 := by dsimp [x]; ring
  have h2lmd : 0 < 2 * lmd - κ := sub_pos.mpr hκ2
  have hη_gt_2lmd : 2 * lmd < η := by
    have hq1_fac :
        Q1 = (2 * lmd - κ) * (η - κ) * (η - 2 * lmd) - κ ^ 2 * η - 2 * lmd * κ * (η - κ) := by
      dsimp [Q1]
      ring
    have hneg_rem : 0 < κ ^ 2 * η + 2 * lmd * κ * (η - κ) := by positivity
    have hprod_pos : 0 < (2 * lmd - κ) * (η - κ) * (η - 2 * lmd) := by linarith
    have hfac2 : 0 < (2 * lmd - κ) * (η - κ) := by positivity
    have hsub2 : 0 < η - 2 * lmd := pos_of_mul_pos_right hprod_pos hfac2.le
    linarith
  have hpoly :
      κ * η ^ 3 * N ^ 3 - 2 * lmd * η ^ 2 * N ^ 2 * ((η - κ) * N + κ) +
        4 * lmd ^ 2 * (N - 1) * ((η - κ) * N + κ) ^ 2 =
      -(η ^ 3 * (2 * lmd - κ)) -
        x * (η * Q1 + 2 * (2 * lmd - κ) * η ^ 3 - 4 * lmd ^ 2 * κ * η) -
        x ^ 2 * (2 * η * Q1 + (2 * lmd - κ) * η ^ 3) -
        x ^ 3 * (η * Q1 + 4 * lmd ^ 2 * κ * (η - κ)) := by
    rw [hN_eq]
    dsimp [Q1]
    ring
  rw [hpoly]
  have ht0 : 0 ≤ η ^ 3 * (2 * lmd - κ) := by positivity
  have ht1_inner : 0 ≤ η * Q1 + 2 * (2 * lmd - κ) * η ^ 3 - 4 * lmd ^ 2 * κ * η := by
    have hq_quad : 0 ≤ 2 * (2 * lmd - κ) * η ^ 2 - 4 * lmd ^ 2 * κ := by
      have hq_def :
          2 * (2 * lmd - κ) * η ^ 2 - 4 * lmd ^ 2 * κ =
            2 * Q1 + 4 * lmd * ((κ + 2 * lmd) * η - 3 * lmd * κ) := by
        dsimp [Q1]
        ring
      have hlin : 0 < (κ + 2 * lmd) * η - 3 * lmd * κ := by nlinarith
      have hlin2 : 0 ≤ 4 * lmd * ((κ + 2 * lmd) * η - 3 * lmd * κ) := by positivity
      linarith
    have hid_t1 :
        η * Q1 + 2 * (2 * lmd - κ) * η ^ 3 - 4 * lmd ^ 2 * κ * η =
          η * (Q1 + (2 * (2 * lmd - κ) * η ^ 2 - 4 * lmd ^ 2 * κ)) := by ring
    rw [hid_t1]
    positivity
  have ht1 : 0 ≤ x * (η * Q1 + 2 * (2 * lmd - κ) * η ^ 3 - 4 * lmd ^ 2 * κ * η) :=
    mul_nonneg hx ht1_inner
  have ht2 : 0 ≤ x ^ 2 * (2 * η * Q1 + (2 * lmd - κ) * η ^ 3) := by
    have : 0 ≤ 2 * η * Q1 + (2 * lmd - κ) * η ^ 3 := by positivity
    positivity
  have ht3 : 0 ≤ x ^ 3 * (η * Q1 + 4 * lmd ^ 2 * κ * (η - κ)) := by
    have : 0 ≤ η * Q1 + 4 * lmd ^ 2 * κ * (η - κ) := by positivity
    positivity
  linarith

/-- One-step Lyapunov descent inequality (`main.tex` lines 380–383):
`ΔV_k ≤ -c_1 ‖ϑ_k - θ*‖² - c_{2,\mathrm{eff}} ‖θ_k - ϑ_k‖² - A_k [⟪φ_k, ϑ_k - θ*⟫ - (1 - β)
⟪φ_k, θ_k - ϑ_k⟫]²`
whenever the hyperparameters satisfy `IsAdmissibleHyperparams`, `FPrev.PosDef`, and
`FPrev ≤ Fmax • I` (`0 < Fmax`). -/
theorem tunerLyapunov_sub_le_rateConsts {lmd κ β η Fmax : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmax : 0 < Fmax)
    (φ θStar : EuclideanSpace ℝ ι) {FPrev : Matrix ι ι ℝ} (hF : FPrev.PosDef)
    (hFle : FPrev ≤ Fmax • (1 : Matrix ι ι ℝ)) (ϑ θ : EuclideanSpace ℝ ι) :
    let st := tunerStep lmd κ β η φ θStar FPrev ϑ θ
    let FNext := gainMatrixStep lmd κ η φ FPrev
    let A := tunerAuxCoeff lmd κ η (tunerNormalizer η φ FPrev)
    tunerLyapunov FNext θStar st.1 st.2 - tunerLyapunov FPrev θStar ϑ θ ≤
      -rateConstOne lmd Fmax * ‖ϑ - θStar‖ ^ 2 -
        rateConstTwoEff lmd κ β η Fmax * ‖θ - ϑ‖ ^ 2 -
        A * (⟪φ, ϑ - θStar⟫_ℝ - (1 - β) * ⟪φ, θ - ϑ⟫_ℝ) ^ 2 := by
  dsimp only
  have hlmd : 1 ≤ lmd := h.1
  have hκ : 0 < κ := h.2.1
  have hκη : κ < η := h.kappa_lt_eta
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  have hη_pos : 0 < η := hκ.trans hκη
  set N : ℝ := tunerNormalizer η φ FPrev
  set A : ℝ := tunerAuxCoeff lmd κ η N
  have hN_ge : 1 ≤ N := one_le_tunerNormalizer hη_pos.le φ hF.posSemidef
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge
  have hsub_eq := tunerLyapunov_sub_eq (β := β) hlmd_pos hκ.le hκη.le hη_pos φ θStar hF ϑ θ
  -- Drop the nonpositive `⟪φ, ϑ - θ*⟫²` term:
  have hs1_term_nonpos :
      (κ * η / (lmd * ((η - κ) * N + κ)) - 2 / N + 2 * A) * ⟪φ, ϑ - θStar⟫_ℝ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (coeff_s1_sq_nonpos h hN_ge) (sq_nonneg _)
  -- Bound the `⟪φ, θ - ϑ⟫²` term via Cauchy–Schwarz:
  have hcs := inner_sq_div_tunerNormalizer_le hη_pos φ (θ - ϑ) hF
  have hcs_mul :
      ⟪φ, θ - ϑ⟫_ℝ ^ 2 ≤ (N / η) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) := by
    rw [div_le_iff₀ hN_pos] at hcs
    calc ⟪φ, θ - ϑ⟫_ℝ ^ 2
        ≤ (1 / η) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) * N := hcs
      _ = (N / η) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) := by ring
  have hcoeff_s2_pos :
      0 ≤ (κ * η / (lmd * ((η - κ) * N + κ)) + 2 / N + 2 * A) * (1 - β) ^ 2 := by
    have hfac_pos : 0 < lmd * ((η - κ) * N + κ) := by
      have : 0 < η - κ := sub_pos.mpr hκη
      positivity
    have hA_nn : 0 ≤ A := tunerAuxCoeff_nonneg hlmd_pos.le hκ.le hκη.le hN_ge
    positivity
  have hs2_bound :
      (κ * η / (lmd * ((η - κ) * N + κ)) + 2 / N + 2 * A) *
          (1 - β) ^ 2 * ⟪φ, θ - ϑ⟫_ℝ ^ 2 ≤
        (κ * η * N / (lmd * ((η - κ) * N + κ)) + 2 + 2 * A * N) *
          ((1 - β) ^ 2 / η) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) := by
    calc (κ * η / (lmd * ((η - κ) * N + κ)) + 2 / N + 2 * A) *
            (1 - β) ^ 2 * ⟪φ, θ - ϑ⟫_ℝ ^ 2
        ≤ (κ * η / (lmd * ((η - κ) * N + κ)) + 2 / N + 2 * A) *
            (1 - β) ^ 2 * ((N / η) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp)) :=
          mul_le_mul_of_nonneg_left hcs_mul hcoeff_s2_pos
      _ = (κ * η * N / (lmd * ((η - κ) * N + κ)) + 2 + 2 * A * N) *
            ((1 - β) ^ 2 / η) * ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) := by
          field_simp [hN_pos.ne', hη_pos.ne']
  -- Bound the bracketed coefficients (`main.tex` lines 372, 376):
  have hbr1 : κ * η * N / (lmd * ((η - κ) * N + κ)) ≤ κ * η / (lmd * (η - κ)) := by
    have hsub : 0 < η - κ := sub_pos.mpr hκη
    have hd1 : 0 < lmd * ((η - κ) * N + κ) := by positivity
    have hd2 : 0 < lmd * (η - κ) := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hid_br1 :
        κ * η * (lmd * ((η - κ) * N + κ)) - κ * η * N * (lmd * (η - κ)) =
          lmd * κ ^ 2 * η := by ring
    have hpos_br1 : 0 ≤ lmd * κ ^ 2 * η := by positivity
    linarith
  have hbr2 : A * N ≤ 2 * lmd / η :=
    tunerAuxCoeff_mul_normalizer_le hlmd_pos.le hκ.le hη_pos hN_ge
  have hquad_e2_nn : 0 ≤ (θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp :=
    hF.inv.posSemidef.dotProduct_mulVec_nonneg (θ - ϑ).ofLp
  have hquad_e1_nn : 0 ≤ (ϑ - θStar).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (ϑ - θStar).ofLp :=
    hF.inv.posSemidef.dotProduct_mulVec_nonneg (ϑ - θStar).ofLp
  have he2_coeff_bound :
      ((1 - β) ^ 2 / lmd - 1 +
          (κ * η * N / (lmd * ((η - κ) * N + κ)) + 2 + 2 * A * N) * ((1 - β) ^ 2 / η)) *
        ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) ≤
      -(1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2)) *
        ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) := by
    refine mul_le_mul_of_nonneg_right ?_ hquad_e2_nn
    have h1 :
        (κ * η * N / (lmd * ((η - κ) * N + κ)) + 2 + 2 * A * N) * ((1 - β) ^ 2 / η) ≤
          (κ * η / (lmd * (η - κ)) + 2 + 2 * (2 * lmd / η)) * ((1 - β) ^ 2 / η) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) hη_pos.le)
    have hid :
        (1 - β) ^ 2 / lmd - 1 +
            (κ * η / (lmd * (η - κ)) + 2 + 2 * (2 * lmd / η)) * ((1 - β) ^ 2 / η) =
          -(1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2)) := by
      field_simp [hlmd_pos.ne', hη_pos.ne']
      ring
    linarith
  -- Apply `Fmax⁻¹ I ≤ FPrev⁻¹` to convert quadratic forms to squared norms:
  have hinv := (posDef_le_smul_one_iff_inv_le_inv hF hFmax).mp hFle
  have hlow1 : Fmax⁻¹ * ‖ϑ - θStar‖ ^ 2 ≤ (ϑ - θStar).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (ϑ - θStar).ofLp := by
    have hq := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (ϑ - θStar).ofLp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, inner_ofLp_self_eq_norm_sq] at hq
    linarith
  have hlow2 : Fmax⁻¹ * ‖θ - ϑ‖ ^ 2 ≤ (θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp := by
    have hq := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (θ - ϑ).ofLp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, inner_ofLp_self_eq_norm_sq] at hq
    linarith
  have hc1_fac_nn : 0 ≤ 1 - 1 / lmd :=
    sub_nonneg.mpr (div_le_one_of_le₀ hlmd hlmd_pos.le)
  have hc2_fac_nn :
      0 ≤ 1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2) := by
    have hnn := rateConstTwoEff_nonneg h hFmax
    rw [rateConstTwoEff_def] at hnn
    exact nonneg_of_mul_nonneg_left hnn (inv_pos.mpr hFmax)
  have he1_final :
      (1 / lmd - 1) * ((ϑ - θStar).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (ϑ - θStar).ofLp) ≤
        -rateConstOne lmd Fmax * ‖ϑ - θStar‖ ^ 2 := by
    rw [rateConstOne_def]
    have hmul : (1 - 1 / lmd) * (Fmax⁻¹ * ‖ϑ - θStar‖ ^ 2) ≤
        (1 - 1 / lmd) * ((ϑ - θStar).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (ϑ - θStar).ofLp) :=
      mul_le_mul_of_nonneg_left hlow1 hc1_fac_nn
    linarith
  have he2_final :
      -(1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2)) *
          ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) ≤
        -rateConstTwoEff lmd κ β η Fmax * ‖θ - ϑ‖ ^ 2 := by
    rw [rateConstTwoEff_def]
    have hmul :
        (1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2)) *
            (Fmax⁻¹ * ‖θ - ϑ‖ ^ 2) ≤
          (1 - (1 - β) ^ 2 * (1 / lmd + κ / (lmd * (η - κ)) + 2 / η + 4 * lmd / η ^ 2)) *
            ((θ - ϑ).ofLp ⬝ᵥ FPrev⁻¹ *ᵥ (θ - ϑ).ofLp) :=
      mul_le_mul_of_nonneg_left hlow2 hc2_fac_nn
    linarith
  linarith

/-- One-step Lyapunov decay in terms of `μ_{\mathrm{eff}} = lyapunovDecayRateEff lmd κ β η Fmax`
(`main.tex` lines 387–388):
`ΔV_k ≤ -μ_{\mathrm{eff}} (‖ϑ_k - θ*‖² + ‖θ_k - ϑ_k‖²) ≤ 0`. -/
theorem tunerLyapunov_sub_le_neg_mu {lmd κ β η Fmax : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmax : 0 < Fmax)
    (φ θStar : EuclideanSpace ℝ ι) {FPrev : Matrix ι ι ℝ} (hF : FPrev.PosDef)
    (hFle : FPrev ≤ Fmax • (1 : Matrix ι ι ℝ)) (ϑ θ : EuclideanSpace ℝ ι) :
    let st := tunerStep lmd κ β η φ θStar FPrev ϑ θ
    let FNext := gainMatrixStep lmd κ η φ FPrev
    tunerLyapunov FNext θStar st.1 st.2 - tunerLyapunov FPrev θStar ϑ θ ≤
      -lyapunovDecayRateEff lmd κ β η Fmax * (‖ϑ - θStar‖ ^ 2 + ‖θ - ϑ‖ ^ 2) := by
  dsimp only
  have hstep := tunerLyapunov_sub_le_rateConsts h hFmax φ θStar hF hFle ϑ θ
  dsimp only at hstep
  have hη_pos : 0 < η := h.2.1.trans h.kappa_lt_eta
  have hN_ge : 1 ≤ tunerNormalizer η φ FPrev := one_le_tunerNormalizer hη_pos.le φ hF.posSemidef
  have hA_nn : 0 ≤ tunerAuxCoeff lmd κ η (tunerNormalizer η φ FPrev) :=
    tunerAuxCoeff_nonneg (zero_le_one.trans h.1) h.2.1.le h.kappa_lt_eta.le hN_ge
  have hA_term :
      0 ≤ tunerAuxCoeff lmd κ η (tunerNormalizer η φ FPrev) *
        (⟪φ, ϑ - θStar⟫_ℝ - (1 - β) * ⟪φ, θ - ϑ⟫_ℝ) ^ 2 :=
    mul_nonneg hA_nn (sq_nonneg _)
  have hc1 : lyapunovDecayRateEff lmd κ β η Fmax ≤ rateConstOne lmd Fmax := min_le_left _ _
  have hc2 : lyapunovDecayRateEff lmd κ β η Fmax ≤ rateConstTwoEff lmd κ β η Fmax :=
    min_le_right _ _
  nlinarith [sq_nonneg ‖ϑ - θStar‖, sq_nonneg ‖θ - ϑ‖]

end OneStepDescent

end Papers.arxiv_2303_10250
