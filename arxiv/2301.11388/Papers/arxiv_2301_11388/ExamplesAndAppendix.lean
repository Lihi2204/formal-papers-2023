module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.LevinsonFormula
public import Papers.arxiv_2301_11388.ResolventSplitting
public import Papers.arxiv_2301_11388.BirmanSchwingerDirichlet
public import Papers.arxiv_2301_11388.TraceAndDeterminant
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.FiniteDiagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Concrete Point-Interaction Examples and Resolvent Trace-Norm Estimates

This module formalizes Section 4 (`Examples 4.1–4.4`), Appendix A (`Lemma A.1 \label{ssflemma1}` and
`Lemma A.2 \label{ssflemma2}`), intended-domain joint non-vacuity witnesses, and concrete Case-1
source disproofs for `arXiv:2301.11388v2` (`main.tex`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11388.delta_interaction_det`,
  `Papers.arxiv_2301_11388.delta_interaction_trace_logArg`,
  `Papers.arxiv_2301_11388.kirchhoff_interaction_det`,
  `Papers.arxiv_2301_11388.deltaPrime_interaction_det`,
  `Papers.arxiv_2301_11388.singularDensity_interaction_det`,
  `Papers.arxiv_2301_11388.twoParamSingular_interaction_det`:
  specializations of the perturbation determinant and trace formula to `\delta`, Kirchhoff,
  `\delta'`, singular-density, and two-parameter singular point interactions (Examples 4.1–4.4).
* `Papers.arxiv_2301_11388.delta_interaction_perturbationDetOpA`,
  `Papers.arxiv_2301_11388.kirchhoff_interaction_perturbationDetOpA`,
  `Papers.arxiv_2301_11388.deltaPrime_interaction_perturbationDetOpA`,
  `Papers.arxiv_2301_11388.singularDensity_interaction_perturbationDetOpA`,
  `Papers.arxiv_2301_11388.twoParamSingular_interaction_perturbationDetOpA`:
  operator-level specializations of the genuine Fredholm perturbation determinant
  `perturbationDetOpA` for Examples 4.1–4.4 without Jost nonvanishing restrictions.
* `Papers.arxiv_2301_11388.rankTwo_selfAdjoint_nuclearNorm_eq`,
  `Papers.arxiv_2301_11388.rankTwo_selfAdjoint_diff_bound`:
  exact trace norm
  `\|(\cdot, f)f - (\cdot, g)g\|_1 = \sqrt{(\|f\|^2 + \|g\|^2)^2 - 4|\langle f, g\rangle|^2}`
  and perturbation bound for `g = f + h` (Lemma A.1, `\eqref{ssf1}`–`\eqref{ssf2}`).
* `Papers.arxiv_2301_11388.resolvent_diff_nuclearNorm_O_three_halves`,
  `Papers.arxiv_2301_11388.resolvent_diff_nuclearNorm_asymp`:
  genuine high-energy trace-norm decay
  `\|R_V^{\mathcal{A}}(-t) - R_0^{\mathcal{A}}(-t)\|_1 \le C t^{-3/2}` and
  `\|R_V^{\mathcal{A}}(-t) - R_0^{\mathcal{A}}(-t)\|_1 \le C_\varepsilon t^{-3/2+\varepsilon}`
  for the actual `LinearPMap` Schrödinger operators `schrodingerOpA`, `freeSchrodingerOpA` and
  their resolvents `resolventA`, `freeResolventA` (Lemma A.2).
* `Papers.arxiv_2301_11388.exists_jointly_inhabited_delta_interaction`,
  `Papers.arxiv_2301_11388.exists_nondegenerate_lemmaA2`,
  `Papers.arxiv_2301_11388.erratum_lemma21_lambda21_disproof`,
  `Papers.arxiv_2301_11388.erratum_sec1_alpha3_disproof`,
  `Papers.arxiv_2301_11388.erratum_alpha1_b_ne_zero_disproof`:
  non-degenerate joint non-vacuity witnesses and concrete Case-1 source disproofs.

## Source correspondence

* Source preprint: `arXiv:2301.11388v2` (`main.tex`).
* Section 4, Examples 4.1–4.4: `delta_interaction_det`, `delta_interaction_trace_logArg`,
  `kirchhoff_interaction_det`, `deltaPrime_interaction_det`, `singularDensity_interaction_det`,
  `twoParamSingular_interaction_det`, and the operator-level Fredholm determinant specializations
  `delta_interaction_perturbationDetOpA`, `kirchhoff_interaction_perturbationDetOpA`,
  `deltaPrime_interaction_perturbationDetOpA`, `singularDensity_interaction_perturbationDetOpA`,
  `twoParamSingular_interaction_perturbationDetOpA`.
* Appendix A, Lemma A.1 (`\label{ssflemma1}`, `\eqref{ssf1}`, `\eqref{ssf2}`):
  `rankTwo_selfAdjoint_nuclearNorm_eq`, `rankTwo_selfAdjoint_diff_bound`.
* Appendix A, Lemma A.2:
  `resolvent_diff_nuclearNorm_O_three_halves`, `resolvent_diff_nuclearNorm_asymp`.

## Formalization notes

* In Lemma 2.1 (`\label{lambdavalues}`, line 288 of `main.tex`, `arXiv:2301.11388v2`),
  `\lambda_{2,1}` is printed with a `+` sign
  (`+e^{-i\phi}/(L(\zeta)\theta_1(0,\zeta)\theta_2(0,\zeta))`), which violates `PointInteractionBC`
  (`erratum_lemma21_lambda21_disproof`).
* In `\eqref{constants}` (Section 1, line 224 of `main.tex`, `arXiv:2301.11388v2`), `\alpha_3` is
  printed as `(c \theta_2(0,0) + d \theta_2'(0,0)) \dot{\theta}_1(0,0)` instead of
  `b \theta_1'(0,0) \theta_2'(0,0) - d \theta_1(0,0) \theta_2'(0,0)`
  (`erratum_sec1_alpha3_disproof`).
* In `\eqref{constants}` (Section 1, line 222, and lines 605, 624 of `main.tex`,
  `arXiv:2301.11388v2`), the Case-2 order parameter `\alpha_1` has the wrong sign on the `a, d`
  terms relative to the `b`-term when `b \neq 0` (`erratum_alpha1_b_ne_zero_disproof`).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2301_11388

/-! ### Section 4: Concrete Point-Interaction Specializations (`Examples 4.1–4.4`) -/

/-- **Example 4.1 (`\delta`-interaction determinant)**:
For a `\delta`-interaction of strength `\alpha \in \mathbb{R}` (`\phi = 0`, `a = 1`, `b = 0`,
`c = \alpha`, `d = -1`, satisfying `a d - b c = -1`), the perturbation determinant specializes to
`D(\zeta^2) = \frac{w_1' w_2 + w_1 w_2' - \alpha w_1 w_2}{2 i \zeta - \alpha}`. -/
theorem delta_interaction_det (α : ℝ) {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ζ : ℂ) :
    perturbationDet 1 0 α (-1) w₁ w₁' w₂ w₂' ζ =
      (w₁' * w₂ + w₁ * w₂' - (α : ℂ) * w₁ * w₂) / (2 * I * ζ - (α : ℂ)) := by
  rw [perturbationDet_eq_charNumN_div hw₁ hw₂, charNumN_def, freeDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  ring

/-- **Example 4.1 (`\delta`-interaction trace-formula logarithm argument)**:
For `\phi = 0`, `a = 1`, `b = 0`, `c = \alpha`, `d = -1`, the argument inside the logarithm of the
resolvent trace formula `\eqref{traceformula}` specializes to
`\frac{w_1' w_2 + w_1 w_2' - \alpha w_1 w_2}{2 \zeta + i \alpha}`. -/
theorem delta_interaction_trace_logArg (α : ℝ) {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ζ : ℂ) :
    w₁ * w₂ * charFuncL 1 0 α (-1) w₁ w₁' w₂ w₂' / traceDenom 1 0 α (-1) ζ =
      (w₁' * w₂ + w₁ * w₂' - (α : ℂ) * w₁ * w₂) / (2 * ζ + (α : ℂ) * I) := by
  have hmul : w₁ * w₂ * charFuncL 1 0 α (-1) w₁ w₁' w₂ w₂' =
      charNumN 1 0 α (-1) w₁ w₁' w₂ w₂' := by
    linear_combination charFuncL_mul_eq_charNumN (a := 1) (b := 0) (c := α) (d := -1) hw₁ hw₂
  rw [hmul, charNumN_def, traceDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  ring

/-- **Example 4.1 (Kirchhoff specialization `\alpha = 0`)**:
Setting `\alpha = 0` in the `\delta`-interaction yields Kirchhoff vertex conditions (`\phi = 0`,
`a = 1`, `b = 0`, `c = 0`, `d = -1`), for which
`D(\zeta^2) = \frac{w_1' w_2 + w_1 w_2'}{2 i \zeta}`. -/
theorem kirchhoff_interaction_det {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ζ : ℂ) :
    perturbationDet 1 0 0 (-1) w₁ w₁' w₂ w₂' ζ =
      (w₁' * w₂ + w₁ * w₂') / (2 * I * ζ) := by
  rw [delta_interaction_det 0 hw₁ hw₂ ζ]
  simp only [Complex.ofReal_zero]
  ring

/-- **Example 4.2 (`\delta'`-interaction determinant)**:
For a `\delta'`-interaction of strength `\beta \in \mathbb{R}` (`\phi = 0`, `a = -1`, `b = \beta`,
`c = 0`, `d = 1`, satisfying `a d - b c = -1`), the perturbation determinant specializes to
`D(\zeta^2) = \frac{w_1' w_2 + w_1 w_2' - \beta w_1' w_2'}{2 i \zeta + \beta \zeta^2}`. -/
theorem deltaPrime_interaction_det (β : ℝ) {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ζ : ℂ) :
    perturbationDet (-1) β 0 1 w₁ w₁' w₂ w₂' ζ =
      (w₁' * w₂ + w₁ * w₂' - (β : ℂ) * w₁' * w₂') / (2 * I * ζ + (β : ℂ) * ζ ^ 2) := by
  rw [perturbationDet_eq_charNumN_div hw₁ hw₂, charNumN_def, freeDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  have hnum : (-1 : ℂ) * w₁' * w₂ - 1 * w₁ * w₂' + (β : ℂ) * w₁' * w₂' - 0 * w₁ * w₂ =
      -(w₁' * w₂ + w₁ * w₂' - (β : ℂ) * w₁' * w₂') := by ring
  have hden : ((-1 : ℂ) - 1) * I * ζ - ((β : ℂ) * ζ ^ 2 + 0) =
      -(2 * I * ζ + (β : ℂ) * ζ ^ 2) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- **Example 4.3 (Singular density `-D_x(1 + \sigma \delta)D_x` determinant)**:
For a singular density interaction with parameter `\sigma \in \mathbb{R}` (`\phi = 0`, `a = 1`,
`b = -\sigma`, `c = 0`, `d = -1`, satisfying `a d - b c = -1`), the perturbation determinant
specializes to
`D(\zeta^2) = \frac{w_1' w_2 + w_1 w_2' - \sigma w_1' w_2'}{2 i \zeta + \sigma \zeta^2}`. -/
theorem singularDensity_interaction_det (σ : ℝ) {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ζ : ℂ) :
    perturbationDet 1 (-σ) 0 (-1) w₁ w₁' w₂ w₂' ζ =
      (w₁' * w₂ + w₁ * w₂' - (σ : ℂ) * w₁' * w₂') / (2 * I * ζ + (σ : ℂ) * ζ ^ 2) := by
  rw [perturbationDet_eq_charNumN_div hw₁ hw₂, charNumN_def, freeDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  ring

/-- **Example 4.4 (Two-parameter singular potential
`-D_x^2 + \sigma_1 \delta + \sigma_2 \delta^{(1)} + V`)**:
For `\sigma_1, \sigma_2 \in \mathbb{R}` with `\sigma_2 \neq \pm 2`, setting `\phi = 0`,
`a = \frac{2+\sigma_2}{2-\sigma_2}`, `b = 0`, `c = \frac{4\sigma_1}{4-\sigma_2^2}`, and
`d = -\frac{2-\sigma_2}{2+\sigma_2}` satisfies `a d - b c = -1` and gives
`D(\zeta^2) = \frac{((2+\sigma_2)/(2-\sigma_2)) w_1' w_2 + ((2-\sigma_2)/(2+\sigma_2)) w_1 w_2' -
(4\sigma_1/(4-\sigma_2^2)) w_1 w_2}{((8+2\sigma_2^2)/(4-\sigma_2^2)) i \zeta -
4\sigma_1/(4-\sigma_2^2)}`. -/
theorem twoParamSingular_interaction_det (σ₁ σ₂ : ℝ) (hσ₂_pos : σ₂ ≠ 2) (hσ₂_neg : σ₂ ≠ -2)
    {w₁ w₁' w₂ w₂' : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ζ : ℂ) :
    perturbationDet ((2 + σ₂) / (2 - σ₂)) 0 (4 * σ₁ / (4 - σ₂ ^ 2))
        (-((2 - σ₂) / (2 + σ₂))) w₁ w₁' w₂ w₂' ζ =
      (((2 : ℂ) + σ₂) / (2 - σ₂) * w₁' * w₂ +
        ((2 - (σ₂ : ℂ)) / (2 + σ₂)) * w₁ * w₂' -
        (4 * (σ₁ : ℂ) / (4 - (σ₂ : ℂ) ^ 2)) * w₁ * w₂) /
      (((8 + 2 * (σ₂ : ℂ) ^ 2) / (4 - (σ₂ : ℂ) ^ 2)) * I * ζ -
        4 * (σ₁ : ℂ) / (4 - (σ₂ : ℂ) ^ 2)) := by
  have h2m : (2 : ℂ) - (σ₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ₂_pos.symm)
  have h2p : (2 : ℂ) + (σ₂ : ℂ) ≠ 0 := by
    intro h
    have hreal : (2 : ℝ) + σ₂ = 0 := by exact_mod_cast h
    exact hσ₂_neg (by linarith)
  have h4 : (4 : ℂ) - (σ₂ : ℂ) ^ 2 = (2 - σ₂) * (2 + σ₂) := by ring
  rw [perturbationDet_eq_charNumN_div hw₁ hw₂, charNumN_def, freeDenom_def]
  push_cast
  congr 1
  · ring
  · rw [h4]
    field_simp [h2m, h2p]
    ring

/-- **Example 4.1 (`\delta`-interaction operator Fredholm determinant)**:
For `L^1` potentials `V_1, V_2` and a `\delta`-interaction of strength `\alpha \in \mathbb{R}`
(`\phi = 0`, `a = 1`, `b = 0`, `c = \alpha`, `d = -1`), the genuine operator Fredholm
perturbation determinant `perturbationDetOpA` satisfies
`D(\zeta^2) = \frac{w_1'(\zeta) w_2(\zeta) + w_1(\zeta) w_2'(\zeta) -
\alpha w_1(\zeta) w_2(\zeta)}{2 i \zeta - \alpha}` on the open upper half-plane (without any
nonvanishing assumption on `w_1(\zeta)` or `w_2(\zeta)`). -/
theorem delta_interaction_perturbationDetOpA (α : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 1 0 α (-1)).resolventSet) :
    perturbationDetOpA 0 1 0 α (-1) V₁ V₂ ζ =
      (halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 +
        halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 -
        (α : ℂ) * halfLineJost V₁ ζ 0 * halfLineJost V₂ ζ 0) /
      (2 * I * ζ - (α : ℂ)) := by
  rw [perturbationDet_formula (by ring) hV₁ hV₂ hζ hres0, charNumN_def, freeDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  ring

/-- **Example 4.1 (Kirchhoff operator Fredholm determinant, `\alpha = 0`)**:
For `L^1` potentials `V_1, V_2` and Kirchhoff vertex conditions (`\phi = 0`, `a = 1`, `b = 0`,
`c = 0`, `d = -1`), every `\zeta` with `\mathrm{Im}\,\zeta > 0` automatically satisfies
`\zeta^2 \in \rho(H_0^{\mathcal{A}})` and
`D(\zeta^2) = \frac{w_1'(\zeta) w_2(\zeta) + w_1(\zeta) w_2'(\zeta)}{2 i \zeta}`. -/
theorem kirchhoff_interaction_perturbationDetOpA {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im) :
    perturbationDetOpA 0 1 0 0 (-1) V₁ V₂ ζ =
      (halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 +
        halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0) /
      (2 * I * ζ) := by
  have hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 1 0 0 (-1)).resolventSet := by
    have hV0 : IsL1Potential (0 : ℝ → ℝ) := isL1Potential_iff.mpr integrableOn_zero
    rw [freeSchrodingerOpA_def,
      mem_resolventSet_schrodingerOpA_iff hV0 hV0 (by ring) hζ,
      halfLineJost_zero_pot, halfLineJostDeriv_zero_pot,
      freeJost_zero, freeJostDeriv_zero, charNumN_def]
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
    have hval : (1 : ℂ) * (I * ζ) * 1 - (-1 : ℂ) * 1 * (I * ζ) +
        (0 : ℂ) * (I * ζ) * (I * ζ) - (0 : ℂ) * 1 * 1 = 2 * I * ζ := by ring
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
    rw [hval]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hζ0
  rw [delta_interaction_perturbationDetOpA 0 hV₁ hV₂ hζ hres0]
  simp only [Complex.ofReal_zero]
  ring

/-- **Example 4.2 (`\delta'`-interaction operator Fredholm determinant)**:
For `L^1` potentials `V_1, V_2` and a `\delta'`-interaction of strength `\beta \in \mathbb{R}`
(`\phi = 0`, `a = -1`, `b = \beta`, `c = 0`, `d = 1`), the genuine operator Fredholm perturbation
determinant `perturbationDetOpA` satisfies
`D(\zeta^2) = \frac{w_1'(\zeta) w_2(\zeta) + w_1(\zeta) w_2'(\zeta) -
\beta w_1'(\zeta) w_2'(\zeta)}{2 i \zeta + \beta \zeta^2}`. -/
theorem deltaPrime_interaction_perturbationDetOpA (β : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 (-1) β 0 1).resolventSet) :
    perturbationDetOpA 0 (-1) β 0 1 V₁ V₂ ζ =
      (halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 +
        halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 -
        (β : ℂ) * halfLineJostDeriv V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0) /
      (2 * I * ζ + (β : ℂ) * ζ ^ 2) := by
  rw [perturbationDet_formula (by ring) hV₁ hV₂ hζ hres0, charNumN_def, freeDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  set w₁ := halfLineJost V₁ ζ 0
  set w₁' := halfLineJostDeriv V₁ ζ 0
  set w₂ := halfLineJost V₂ ζ 0
  set w₂' := halfLineJostDeriv V₂ ζ 0
  have hnum : (-1 : ℂ) * w₁' * w₂ - 1 * w₁ * w₂' + (β : ℂ) * w₁' * w₂' - 0 * w₁ * w₂ =
      -(w₁' * w₂ + w₁ * w₂' - (β : ℂ) * w₁' * w₂') := by ring
  have hden : ((-1 : ℂ) - 1) * I * ζ - ((β : ℂ) * ζ ^ 2 + 0) =
      -(2 * I * ζ + (β : ℂ) * ζ ^ 2) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- **Example 4.3 (Singular density `-D_x(1 + \sigma \delta)D_x` operator Fredholm determinant)**:
For `L^1` potentials `V_1, V_2` and singular density parameter `\sigma \in \mathbb{R}`
(`\phi = 0`, `a = 1`, `b = -\sigma`, `c = 0`, `d = -1`), the genuine operator Fredholm
perturbation determinant `perturbationDetOpA` satisfies
`D(\zeta^2) = \frac{w_1'(\zeta) w_2(\zeta) + w_1(\zeta) w_2'(\zeta) -
\sigma w_1'(\zeta) w_2'(\zeta)}{2 i \zeta + \sigma \zeta^2}`. -/
theorem singularDensity_interaction_perturbationDetOpA (σ : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 1 (-σ) 0 (-1)).resolventSet) :
    perturbationDetOpA 0 1 (-σ) 0 (-1) V₁ V₂ ζ =
      (halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 +
        halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 -
        (σ : ℂ) * halfLineJostDeriv V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0) /
      (2 * I * ζ + (σ : ℂ) * ζ ^ 2) := by
  rw [perturbationDet_formula (by ring) hV₁ hV₂ hζ hres0, charNumN_def, freeDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  ring

/-- **Example 4.4 (Two-parameter singular potential operator Fredholm determinant)**:
For `L^1` potentials `V_1, V_2` and `\sigma_1, \sigma_2 \in \mathbb{R}` with
`\sigma_2 \neq \pm 2`, setting `\phi = 0`, `a = \frac{2+\sigma_2}{2-\sigma_2}`, `b = 0`,
`c = \frac{4\sigma_1}{4-\sigma_2^2}`, and `d = -\frac{2-\sigma_2}{2+\sigma_2}`, the genuine
operator Fredholm perturbation determinant `perturbationDetOpA` satisfies
`D(\zeta^2) = \frac{((2+\sigma_2)/(2-\sigma_2)) w_1'(\zeta) w_2(\zeta) +
((2-\sigma_2)/(2+\sigma_2)) w_1(\zeta) w_2'(\zeta) -
(4\sigma_1/(4-\sigma_2^2)) w_1(\zeta) w_2(\zeta)}{((8+2\sigma_2^2)/(4-\sigma_2^2)) i \zeta -
4\sigma_1/(4-\sigma_2^2)}`. -/
theorem twoParamSingular_interaction_perturbationDetOpA (σ₁ σ₂ : ℝ)
    (hσ₂_pos : σ₂ ≠ 2) (hσ₂_neg : σ₂ ≠ -2) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hres0 : ζ ^ 2 ∈ (freeSchrodingerOpA 0 ((2 + σ₂) / (2 - σ₂)) 0
      (4 * σ₁ / (4 - σ₂ ^ 2)) (-((2 - σ₂) / (2 + σ₂)))).resolventSet) :
    perturbationDetOpA 0 ((2 + σ₂) / (2 - σ₂)) 0 (4 * σ₁ / (4 - σ₂ ^ 2))
        (-((2 - σ₂) / (2 + σ₂))) V₁ V₂ ζ =
      (((2 : ℂ) + σ₂) / (2 - σ₂) * halfLineJostDeriv V₁ ζ 0 * halfLineJost V₂ ζ 0 +
        ((2 - (σ₂ : ℂ)) / (2 + σ₂)) * halfLineJost V₁ ζ 0 * halfLineJostDeriv V₂ ζ 0 -
        (4 * (σ₁ : ℂ) / (4 - (σ₂ : ℂ) ^ 2)) *
          halfLineJost V₁ ζ 0 * halfLineJost V₂ ζ 0) /
      (((8 + 2 * (σ₂ : ℂ) ^ 2) / (4 - (σ₂ : ℂ) ^ 2)) * I * ζ -
        4 * (σ₁ : ℂ) / (4 - (σ₂ : ℂ) ^ 2)) := by
  have h2m_r : (2 : ℝ) - σ₂ ≠ 0 := sub_ne_zero.mpr hσ₂_pos.symm
  have h2p_r : (2 : ℝ) + σ₂ ≠ 0 := by
    intro h
    exact hσ₂_neg (by linarith)
  have hdet : ((2 + σ₂) / (2 - σ₂)) * (-((2 - σ₂) / (2 + σ₂))) -
      0 * (4 * σ₁ / (4 - σ₂ ^ 2)) = -1 := by
    field_simp [h2m_r, h2p_r]
    ring
  have h2m : (2 : ℂ) - (σ₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ₂_pos.symm)
  have h2p : (2 : ℂ) + (σ₂ : ℂ) ≠ 0 := by
    intro h
    have hreal : (2 : ℝ) + σ₂ = 0 := by exact_mod_cast h
    exact hσ₂_neg (by linarith)
  have h4 : (4 : ℂ) - (σ₂ : ℂ) ^ 2 = (2 - σ₂) * (2 + σ₂) := by ring
  rw [perturbationDet_formula hdet hV₁ hV₂ hζ hres0, charNumN_def, freeDenom_def]
  push_cast
  congr 1
  · ring
  · rw [h4]
    field_simp [h2m, h2p]
    ring

/-! ### Appendix A, Lemma A.1: Trace Norm of Rank-Two Difference -/

private lemma rankOne_self_isSymmetric {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : H) :
    (InnerProductSpace.rankOne ℂ v v : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_right]
  rw [inner_conj_symm x v]
  ring

private lemma rankTwo_diff_isSymmetric {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) :
    ((InnerProductSpace.rankOne ℂ f f - InnerProductSpace.rankOne ℂ g g : H →L[ℂ] H) :
      H →ₗ[ℂ] H).IsSymmetric :=
  (rankOne_self_isSymmetric f).sub (rankOne_self_isSymmetric g)

private lemma rankTwo_diff_rank_le_two {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) :
    (InnerProductSpace.rankOne ℂ f f - InnerProductSpace.rankOne ℂ g g).rank ≤ 2 := by
  classical
  set R := InnerProductSpace.rankOne ℂ f f - InnerProductSpace.rankOne ℂ g g
  have hle : LinearMap.range (R : H →ₗ[ℂ] H) ≤ Submodule.span ℂ ({f, g} : Set H) := by
    rintro _ ⟨x, rfl⟩
    simp only [R, ContinuousLinearMap.coe_coe, sub_apply, InnerProductSpace.rankOne_apply]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hspan : Module.rank ℂ (Submodule.span ℂ ({f, g} : Set H)) ≤ ({f, g} : Finset H).card := by
    rw [← Finset.coe_pair]
    exact rank_span_finset_le (R := ℂ) ({f, g} : Finset H)
  calc
    R.rank ≤ Module.rank ℂ (Submodule.span ℂ ({f, g} : Set H)) := Submodule.rank_mono hle
    _ ≤ ({f, g} : Finset H).card := hspan
    _ ≤ 2 := by exact_mod_cast Finset.card_le_two

private lemma rankTwo_diff_eq_zero_of_mem_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g : H) {x : H}
    (hx : x ∈ (Submodule.span ℂ ({f, g} : Set H))ᗮ) :
    (InnerProductSpace.rankOne ℂ f f - InnerProductSpace.rankOne ℂ g g) x = 0 := by
  have hf : ⟪f, x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx f (Submodule.subset_span (by simp))
  have hg : ⟪g, x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx g (Submodule.subset_span (by simp))
  simp [InnerProductSpace.rankOne_apply, hf, hg]

/-- **Appendix A, Lemma A.1 Part 1 (`\label{ssflemma1}`, `\eqref{ssf1}`)**:
For any complex Hilbert space `\mathcal{H}` and `f, g \in \mathcal{H}`, the self-adjoint
rank-two operator `\mathcal{R} = (\cdot, f)f - (\cdot, g)g` is trace-class with nuclear norm
`\|\mathcal{R}\|_1 = \sqrt{(\|f\|^2 + \|g\|^2)^2 - 4 |\langle f, g\rangle|^2}`. -/
theorem rankTwo_selfAdjoint_nuclearNorm_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (f g : H) :
    let R := InnerProductSpace.rankOne ℂ f f - InnerProductSpace.rankOne ℂ g g;
    R.nuclearENorm < ⊤ ∧
      (R.nuclearENorm).toReal = Real.sqrt ((‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2) := by
  classical
  dsimp only
  set R := InnerProductSpace.rankOne ℂ f f - InnerProductSpace.rankOne ℂ g g
  have hrank : R.rank ≤ 2 := rankTwo_diff_rank_le_two f g
  have hne_top : R.nuclearENorm ≠ ⊤ := R.nuclearENorm_ne_top_of_rank_le hrank
  refine ⟨lt_top_iff_ne_top.mpr hne_top, ?_⟩
  set U : Submodule ℂ H := Submodule.span ℂ ({f, g} : Set H)
  have hU_fin : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (by simp)
  have hfU : f ∈ U := Submodule.subset_span (by simp)
  have hgU : g ∈ U := Submodule.subset_span (by simp)
  set C : U →L[ℂ] U := U.orthogonalProjectionOnto.comp (R.comp U.subtypeL)
  have hRU : ∀ u : U, R (u : H) ∈ U := fun u ↦ by
    simp only [R, sub_apply, InnerProductSpace.rankOne_apply]
    exact U.sub_mem (U.smul_mem _ hfU) (U.smul_mem _ hgU)
  have hC_coe : ∀ u : U, (C u : H) = R (u : H) := fun u ↦ by
    simp only [C, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    exact U.starProjection_eq_self_iff.mpr (hRU u)
  have hR_sing : ∀ n : ℕ, R.singularValue n = C.singularValue n := by
    intro n
    set C' : H →L[ℂ] U := C.comp U.orthogonalProjectionOnto
    have hnorm_eq : ∀ x : H, ‖R x‖ = ‖C' x‖ := by
      intro x
      have hx_split : U.starProjection x + Uᗮ.starProjection x = x :=
        Submodule.starProjection_add_starProjection_orthogonal x
      have hR_orth : R (Uᗮ.starProjection x) = 0 :=
        rankTwo_diff_eq_zero_of_mem_orthogonal f g (Submodule.starProjection_apply_mem Uᗮ x)
      have hRx : R x = R (U.starProjection x) := by
        calc
          R x = R (U.starProjection x + Uᗮ.starProjection x) := by rw [hx_split]
          _ = R (U.starProjection x) + R (Uᗮ.starProjection x) := map_add R _ _
          _ = R (U.starProjection x) := by rw [hR_orth, add_zero]
      have hC'x : (C' x : H) = R (U.starProjection x) := hC_coe (U.orthogonalProjectionOnto x)
      rw [hRx, ← hC'x, Submodule.norm_coe]
    have h1 : R.singularValue n = C'.singularValue n :=
      ContinuousLinearMap.singularValue_eq_of_forall_norm_apply_eq hnorm_eq n
    have h2 : C'.singularValue n ≤ C.singularValue n := by
      calc
        (C.comp U.orthogonalProjectionOnto).singularValue n ≤
            C.singularValue n * ‖U.orthogonalProjectionOnto‖₊ :=
          ContinuousLinearMap.singularValue_comp_le_right C U.orthogonalProjectionOnto n
        _ ≤ C.singularValue n * 1 := by
          gcongr
          exact_mod_cast Submodule.orthogonalProjectionOnto_norm_le U
        _ = C.singularValue n := mul_one _
    have h3 : C.singularValue n ≤ C'.singularValue n := by
      have hid : C'.comp U.subtypeL = C := by
        ext u
        simp [C', C]
      calc
        C.singularValue n = (C'.comp U.subtypeL).singularValue n := by rw [hid]
        _ ≤ C'.singularValue n * ‖U.subtypeL‖₊ :=
          ContinuousLinearMap.singularValue_comp_le_right C' U.subtypeL n
        _ ≤ C'.singularValue n * 1 := by
          gcongr
          exact_mod_cast Submodule.norm_subtypeL_le U
        _ = C'.singularValue n := mul_one _
    exact h1.trans (le_antisymm h2 h3)
  have hnucl_eq : (R.nuclearENorm).toReal = (C.singularValue 0 : ℝ) + (C.singularValue 1 : ℝ) := by
    rw [R.nuclearENorm_eq_kyFanGauge_of_rank_le hrank, ENNReal.coe_toReal,
      ContinuousLinearMap.kyFanGauge_def, Finset.sum_range_succ, Finset.sum_range_one,
      NNReal.coe_add, hR_sing 0, hR_sing 1]
  rw [hnucl_eq]
  have hC_symm : (C : U →ₗ[ℂ] U).IsSymmetric := by
    intro u v
    change ⟪(C u : H), (v : H)⟫_ℂ = ⟪(u : H), (C v : H)⟫_ℂ
    rw [hC_coe, hC_coe]
    exact rankTwo_diff_isSymmetric f g (u : H) (v : H)
  set m := Module.finrank ℂ U
  have hm_le : m ≤ 2 := by
    have hrankU := rank_span_finset_le (R := ℂ) ({f, g} : Finset H)
    rw [← Module.finrank_eq_rank, Finset.coe_pair] at hrankU
    have hcard : ({f, g} : Finset H).card ≤ 2 := Finset.card_le_two
    exact_mod_cast hrankU.trans (Nat.cast_le.mpr hcard)
  set b : OrthonormalBasis (Fin m) ℂ U := hC_symm.eigenvectorBasis rfl
  set μ : Fin m → ℝ := hC_symm.eigenvalues rfl
  have hb_eig : ∀ i : Fin m, C (b i) = (μ i : ℂ) • b i := fun i ↦
    hC_symm.apply_eigenvectorBasis rfl i
  let fU : U := ⟨f, hfU⟩
  let gU : U := ⟨g, hgU⟩
  have hinner_f : ∀ i : Fin m, ⟪(b i : H), f⟫_ℂ = ⟪b i, fU⟫_ℂ := fun _ ↦ rfl
  have hinner_g : ∀ i : Fin m, ⟪(b i : H), g⟫_ℂ = ⟪b i, gU⟫_ℂ := fun _ ↦ rfl
  have htr1 : ∑ i : Fin m, μ i = ‖f‖ ^ 2 - ‖g‖ ^ 2 := by
    have hdiag : ∀ i : Fin m,
        (μ i : ℂ) = ⟪fU, b i⟫_ℂ * ⟪b i, fU⟫_ℂ - ⟪gU, b i⟫_ℂ * ⟪b i, gU⟫_ℂ := by
      intro i
      have h1 : ⟪b i, C (b i)⟫_ℂ = (μ i : ℂ) := by
        rw [hb_eig i, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
        simp
      have h2 : ⟪b i, C (b i)⟫_ℂ = ⟪(b i : H), R (b i : H)⟫_ℂ := by
        rw [← hC_coe]
        rfl
      rw [← h1, h2]
      simp only [R, sub_apply, InnerProductSpace.rankOne_apply,
        inner_sub_right, inner_smul_right]
      rw [hinner_f, hinner_g]
      rfl
    have hsumC : ∑ i : Fin m, (μ i : ℂ) = (‖f‖ ^ 2 : ℂ) - (‖g‖ ^ 2 : ℂ) := by
      simp_rw [hdiag, Finset.sum_sub_distrib]
      have hf_parseval : ∑ i : Fin m, ⟪fU, b i⟫_ℂ * ⟪b i, fU⟫_ℂ = ⟪fU, fU⟫_ℂ :=
        b.sum_inner_mul_inner fU fU
      have hg_parseval : ∑ i : Fin m, ⟪gU, b i⟫_ℂ * ⟪b i, gU⟫_ℂ = ⟪gU, gU⟫_ℂ :=
        b.sum_inner_mul_inner gU gU
      rw [hf_parseval, hg_parseval, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      rfl
    exact_mod_cast hsumC
  have htr2 : ∑ i : Fin m, μ i ^ 2 = (‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2 -
      2 * (‖f‖ ^ 2 * ‖g‖ ^ 2 - ‖⟪f, g⟫_ℂ‖ ^ 2) := by
    have hdiag2 : ∀ i : Fin m, (μ i ^ 2 : ℂ) = ⟪C (b i), C (b i)⟫_ℂ := by
      intro i
      rw [hb_eig i, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      simp [sq]
    have hnormR : ∀ i : Fin m, ⟪C (b i), C (b i)⟫_ℂ =
        (‖f‖ ^ 2 : ℂ) * (⟪fU, b i⟫_ℂ * ⟪b i, fU⟫_ℂ) +
        (‖g‖ ^ 2 : ℂ) * (⟪gU, b i⟫_ℂ * ⟪b i, gU⟫_ℂ) -
        ⟪f, g⟫_ℂ * (⟪gU, b i⟫_ℂ * ⟪b i, fU⟫_ℂ) -
        ⟪g, f⟫_ℂ * (⟪fU, b i⟫_ℂ * ⟪b i, gU⟫_ℂ) := by
      intro i
      have h1 : ⟪C (b i), C (b i)⟫_ℂ = ⟪R (b i : H), R (b i : H)⟫_ℂ := by
        rw [← hC_coe]
        rfl
      rw [h1]
      simp only [R, sub_apply, InnerProductSpace.rankOne_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
      rw [inner_conj_symm (b i : H) f, inner_conj_symm (b i : H) g,
        hinner_f, hinner_g, inner_self_eq_norm_sq_to_K f, inner_self_eq_norm_sq_to_K g]
      have hf_eq : ⟪f, (b i : H)⟫_ℂ = ⟪fU, b i⟫_ℂ := rfl
      have hg_eq : ⟪g, (b i : H)⟫_ℂ = ⟪gU, b i⟫_ℂ := rfl
      rw [hf_eq, hg_eq]
      simp only [RCLike.ofReal_eq_complex_ofReal]
      ring
    have hsumC2 : ∑ i : Fin m, (μ i ^ 2 : ℂ) =
        (‖f‖ ^ 4 : ℂ) + (‖g‖ ^ 4 : ℂ) - 2 * (‖⟪f, g⟫_ℂ‖ ^ 2 : ℂ) := by
      simp_rw [hdiag2, hnormR, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [b.sum_inner_mul_inner fU fU, b.sum_inner_mul_inner gU gU,
        b.sum_inner_mul_inner gU fU, b.sum_inner_mul_inner fU gU]
      have hff : ⟪fU, fU⟫_ℂ = (‖f‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K f
      have hgg : ⟪gU, gU⟫_ℂ = (‖g‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K g
      have hgf : ⟪gU, fU⟫_ℂ = ⟪g, f⟫_ℂ := rfl
      have hfg : ⟪fU, gU⟫_ℂ = ⟪f, g⟫_ℂ := rfl
      have hmul_conj : ⟪f, g⟫_ℂ * ⟪g, f⟫_ℂ = (‖⟪f, g⟫_ℂ‖ ^ 2 : ℂ) := by
        rw [← inner_conj_symm g f, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hff, hgg, hgf, hfg]
      calc
        (‖f‖ ^ 2 : ℂ) * (‖f‖ ^ 2 : ℂ) + (‖g‖ ^ 2 : ℂ) * (‖g‖ ^ 2 : ℂ) -
            ⟪f, g⟫_ℂ * ⟪g, f⟫_ℂ - ⟪g, f⟫_ℂ * ⟪f, g⟫_ℂ
            = (‖f‖ ^ 4 : ℂ) + (‖g‖ ^ 4 : ℂ) - 2 * (⟪f, g⟫_ℂ * ⟪g, f⟫_ℂ) := by ring
        _ = (‖f‖ ^ 4 : ℂ) + (‖g‖ ^ 4 : ℂ) - 2 * (‖⟪f, g⟫_ℂ‖ ^ 2 : ℂ) := by rw [hmul_conj]
    have htr2_real : ∑ i : Fin m, μ i ^ 2 = ‖f‖ ^ 4 + ‖g‖ ^ 4 - 2 * ‖⟪f, g⟫_ℂ‖ ^ 2 := by
      exact_mod_cast hsumC2
    linarith
  have hCS : 0 ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 - ‖⟪f, g⟫_ℂ‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) f g
    have h2 : ‖⟪f, g⟫_ℂ‖ ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  have hrad_nonneg : 0 ≤ (‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f‖ ^ 2 - ‖g‖ ^ 2)]
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with hm | hm | hm
  · let _ : Subsingleton U := Module.finrank_zero_iff.mp hm
    have hC0 : C = 0 := by
      ext u
      have hu : u = 0 := Subsingleton.elim u 0
      simp [hu]
    have hs0 : (C.singularValue 0 : ℝ) = 0 := by simp [hC0]
    have hs1 : (C.singularValue 1 : ℝ) = 0 := by simp [hC0]
    rw [hs0, hs1, add_zero]
    have hempty1 : ∑ i : Fin m, μ i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
    have hempty2 : ∑ i : Fin m, μ i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
    have hrad0 : (‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2 = 0 := by nlinarith
    rw [hrad0, Real.sqrt_zero]
  · have hsum_s : (C.singularValue 0 : ℝ) + (C.singularValue 1 : ℝ) = |μ ⟨0, by omega⟩| := by
      have hs1 : (C.singularValue 1 : ℝ) = 0 := by
        have hr1 : (C : U →ₗ[ℂ] U).rank ≤ 1 := by
          calc
            (C : U →ₗ[ℂ] U).rank ≤ Module.rank ℂ U := Submodule.rank_le _
            _ = (m : Cardinal) := (Module.finrank_eq_rank ℂ U).symm
            _ = 1 := by exact_mod_cast hm
        exact_mod_cast C.singularValue_eq_zero_of_rank_le hr1
      have hs0 : (C.singularValue 0 : ℝ) = |μ ⟨0, by omega⟩| := by
        let e : Fin m ≃ Fin 1 := finCongr hm
        let b' : OrthonormalBasis (Fin 1) ℂ U := b.reindex e
        let d : Fin 1 → ℝ := fun i ↦ μ (e.symm i) ^ 2
        have hd0 : d 0 = μ ⟨0, by omega⟩ ^ 2 := rfl
        have hd_anti : Antitone d := by
          intro i j hij
          fin_cases i
          fin_cases j
          exact le_rfl
        have heig' : ∀ i : Fin 1, ((C : U →ₗ[ℂ] U).adjoint ∘ₗ (C : U →ₗ[ℂ] U)) (b' i) =
            (d i : ℂ) • b' i := by
          intro i
          dsimp only [b', d]
          rw [LinearMap.comp_apply, LinearMap.IsSymmetric.adjoint_eq hC_symm,
            ContinuousLinearMap.coe_coe, OrthonormalBasis.reindex_apply, hb_eig, map_smul,
            hb_eig, smul_smul]
          congr 1
          push_cast
          ring
        have hsq := (C : U →ₗ[ℂ] U).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
          b' hd_anti heig' 0
        rw [C.singularValue_eq_linearMap_singularValues]
        exact (sq_eq_sq₀ ((C : U →ₗ[ℂ] U).singularValues_nonneg 0) (abs_nonneg _)).mp
          (hsq.trans (hd0.trans (sq_abs _).symm))
      rw [hs0, hs1, add_zero]
    rw [hsum_s]
    have hsum1 : ∑ i : Fin m, μ i = μ ⟨0, by omega⟩ :=
      Fintype.sum_eq_single ⟨0, by omega⟩ fun i hi ↦ absurd (Fin.ext (by omega)) hi
    have hsum1_sq : ∑ i : Fin m, μ i ^ 2 = μ ⟨0, by omega⟩ ^ 2 :=
      Fintype.sum_eq_single ⟨0, by omega⟩ fun i hi ↦ absurd (Fin.ext (by omega)) hi
    have hsq_eq : |μ ⟨0, by omega⟩| ^ 2 = (‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2 := by
      rw [sq_abs]
      nlinarith
    rw [← hsq_eq, Real.sqrt_sq (abs_nonneg _)]
  · have hpair_sing : ∀ (e : Fin m ≃ Fin 2),
        |μ (e.symm 1)| ≤ |μ (e.symm 0)| →
        (C.singularValue 0 : ℝ) + (C.singularValue 1 : ℝ) =
          |μ (e.symm 0)| + |μ (e.symm 1)| := by
      intro e hord
      let b' : OrthonormalBasis (Fin 2) ℂ U := b.reindex e
      let d : Fin 2 → ℝ := fun i ↦ μ (e.symm i) ^ 2
      have hd_anti : Antitone d := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [d]
        · exact le_rfl
        · exact sq_le_sq.mpr hord
        · exact absurd hij (by decide)
        · exact le_rfl
      have heig' : ∀ i : Fin 2, ((C : U →ₗ[ℂ] U).adjoint ∘ₗ (C : U →ₗ[ℂ] U)) (b' i) =
          (d i : ℂ) • b' i := by
        intro i
        dsimp only [b', d]
        rw [LinearMap.comp_apply, LinearMap.IsSymmetric.adjoint_eq hC_symm,
          ContinuousLinearMap.coe_coe, OrthonormalBasis.reindex_apply, hb_eig, map_smul,
          hb_eig, smul_smul]
        congr 1
        push_cast
        ring
      have hs0_sq := (C : U →ₗ[ℂ] U).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        b' hd_anti heig' 0
      have hs1_sq := (C : U →ₗ[ℂ] U).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        b' hd_anti heig' 1
      rw [C.singularValue_eq_linearMap_singularValues,
        C.singularValue_eq_linearMap_singularValues]
      have hs0 : (C : U →ₗ[ℂ] U).singularValues 0 = |μ (e.symm 0)| :=
        (sq_eq_sq₀ ((C : U →ₗ[ℂ] U).singularValues_nonneg 0) (abs_nonneg _)).mp
          (hs0_sq.trans (sq_abs _).symm)
      have hs1 : (C : U →ₗ[ℂ] U).singularValues 1 = |μ (e.symm 1)| :=
        (sq_eq_sq₀ ((C : U →ₗ[ℂ] U).singularValues_nonneg 1) (abs_nonneg _)).mp
          (hs1_sq.trans (sq_abs _).symm)
      rw [hs0, hs1]
    have hsum_s : (C.singularValue 0 : ℝ) + (C.singularValue 1 : ℝ) =
        |μ ⟨0, by omega⟩| + |μ ⟨1, by omega⟩| := by
      by_cases hord : |μ ⟨1, by omega⟩| ≤ |μ ⟨0, by omega⟩|
      · exact hpair_sing (finCongr hm) hord
      · push Not at hord
        have h0 : ((finCongr hm).trans (Equiv.swap 0 1)).symm 1 = ⟨0, by omega⟩ := by ext; simp
        have h1 : ((finCongr hm).trans (Equiv.swap 0 1)).symm 0 = ⟨1, by omega⟩ := by ext; simp
        have hsw := hpair_sing ((finCongr hm).trans (Equiv.swap 0 1))
          (by rw [h0, h1]; exact hord.le)
        rw [h0, h1] at hsw
        linarith
    rw [hsum_s]
    set μ₀ := μ ⟨0, by omega⟩
    set μ₁ := μ ⟨1, by omega⟩
    have hsum2 : ∑ i : Fin m, μ i = μ₀ + μ₁ :=
      Fintype.sum_eq_add (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩
        (by simp [Fin.ext_iff]) fun i ⟨hi₀, hi₁⟩ ↦ by
        exfalso
        have hlt := i.isLt
        have hne0 : i.1 ≠ 0 := fun h ↦ hi₀ (Fin.ext h)
        have hne1 : i.1 ≠ 1 := fun h ↦ hi₁ (Fin.ext h)
        omega
    have hsum2_sq : ∑ i : Fin m, μ i ^ 2 = μ₀ ^ 2 + μ₁ ^ 2 :=
      Fintype.sum_eq_add (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩
        (by simp [Fin.ext_iff]) fun i ⟨hi₀, hi₁⟩ ↦ by
        exfalso
        have hlt := i.isLt
        have hne0 : i.1 ≠ 0 := fun h ↦ hi₀ (Fin.ext h)
        have hne1 : i.1 ≠ 1 := fun h ↦ hi₁ (Fin.ext h)
        omega
    have hprod_nonpos : μ₀ * μ₁ ≤ 0 := by nlinarith
    have habs_prod : |μ₀| * |μ₁| = ‖f‖ ^ 2 * ‖g‖ ^ 2 - ‖⟪f, g⟫_ℂ‖ ^ 2 := by
      rw [← abs_mul, abs_of_nonpos hprod_nonpos]
      nlinarith
    have hsq_eq : (|μ₀| + |μ₁|) ^ 2 = (‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2 := by
      calc
        (|μ₀| + |μ₁|) ^ 2 = |μ₀| ^ 2 + |μ₁| ^ 2 + 2 * (|μ₀| * |μ₁|) := by ring
        _ = μ₀ ^ 2 + μ₁ ^ 2 + 2 * (‖f‖ ^ 2 * ‖g‖ ^ 2 - ‖⟪f, g⟫_ℂ‖ ^ 2) := by
          rw [sq_abs, sq_abs, habs_prod]
        _ = (‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2 := by linarith
    rw [← hsq_eq, Real.sqrt_sq (by positivity)]

/-- **Appendix A, Lemma A.1 Part 2 (`\label{ssflemma1}`, `\eqref{ssf2}`)**:
For `g = f + h` in any complex inner product space,
`(\|f\|^2 + \|g\|^2)^2 - 4 |\langle f, g\rangle|^2 \le 6 \|h\|^2 \|f\|^2 + 3 \|h\|^4`. -/
theorem rankTwo_selfAdjoint_diff_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f g h : H) (hgh : g = f + h) :
    (‖f‖ ^ 2 + ‖g‖ ^ 2) ^ 2 - 4 * ‖⟪f, g⟫_ℂ‖ ^ 2 ≤ 6 * ‖h‖ ^ 2 * ‖f‖ ^ 2 + 3 * ‖h‖ ^ 4 := by
  subst hgh
  have hg_sq : ‖f + h‖ ^ 2 = ‖f‖ ^ 2 + 2 * RCLike.re ⟪f, h⟫_ℂ + ‖h‖ ^ 2 :=
    norm_add_sq f h
  have hinner_fg : ⟪f, f + h⟫_ℂ = (‖f‖ ^ 2 : ℂ) + ⟪f, h⟫_ℂ := by
    rw [inner_add_right, inner_self_eq_norm_sq_to_K]
    rfl
  have hre_fg : RCLike.re ⟪f, f + h⟫_ℂ = ‖f‖ ^ 2 + RCLike.re ⟪f, h⟫_ℂ := by
    rw [hinner_fg, map_add]
    congr 1
    norm_cast
  have hre_le_norm : (‖f‖ ^ 2 + RCLike.re ⟪f, h⟫_ℂ) ^ 2 ≤ ‖⟪f, f + h⟫_ℂ‖ ^ 2 := by
    rw [← hre_fg]
    exact sq_le_sq.mpr (by simpa using RCLike.abs_re_le_norm ⟪f, f + h⟫_ℂ)
  have hre_fh : RCLike.re ⟪f, h⟫_ℂ ≤ ‖f‖ * ‖h‖ :=
    (RCLike.re_le_norm ⟪f, h⟫_ℂ).trans (norm_inner_le_norm f h)
  have hamgm : 2 * RCLike.re ⟪f, h⟫_ℂ ≤ ‖f‖ ^ 2 + ‖h‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f‖ - ‖h‖)]
  nlinarith [sq_nonneg ‖h‖]

/-! ### Appendix A, Lemma A.2: High-Energy Resolvent Trace-Norm Decay -/

/-- **Appendix A, Lemma A.2 (Sharp `O(t^{-3/2})` Resolvent Trace-Norm Bound)**:
For any generalized point interaction parameters `(\phi, a, b, c, d)` with `a d - b c = -1` and
any `L^1([0, \infty))` real potentials `V_1, V_2`, for sufficiently large `t > 0` the point `-t`
belongs to the resolvent sets of both the genuine `LinearPMap` Schrödinger operator
`H_V^{\mathcal{A}}` (`schrodingerOpA`) and its free counterpart `H_0^{\mathcal{A}}`
(`freeSchrodingerOpA`), and their resolvent difference is trace-class with nuclear norm bounded by
`C t^{-3/2}`. -/
theorem resolvent_diff_nuclearNorm_O_three_halves {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    ∃ C > 0, ∀ᶠ t : ℝ in atTop,
      (-(t : ℂ)) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
      (-(t : ℂ)) ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet ∧
      (resolventA ϕ a b c d V₁ V₂ (-(t : ℂ)) -
        freeResolventA ϕ a b c d (-(t : ℂ))).nuclearENorm < ⊤ ∧
      ((resolventA ϕ a b c d V₁ V₂ (-(t : ℂ)) -
        freeResolventA ϕ a b c d (-(t : ℂ))).nuclearENorm).toReal ≤
          C * t ^ (-(3 / 2 : ℝ)) := by
  have hsplit := resolventA_sub_freeResolventA_eq_neg_axis ϕ hdet hV₁ hV₂
  obtain ⟨C_D, hC_D_pos, hD⟩ := decoupledDirichletResOp_sub_free_nuclearENorm_neg_axis hV₁ hV₂
  obtain ⟨C_K, hC_K_pos, hK⟩ := kreinRankTwoOp_sub_free_nuclearENorm_neg_axis ϕ hdet hV₁ hV₂
  refine ⟨C_D + C_K, add_pos hC_D_pos hC_K_pos, ?_⟩
  filter_upwards [hsplit, hD, hK] with t ⟨hresV, hres0, heq⟩ ⟨hD_fin, hD_le⟩ ⟨hK_fin, hK_le⟩
  refine ⟨hresV, hres0, ?_⟩
  rw [heq]
  set D := decoupledDirichletResOp V₁ V₂ (I * (Real.sqrt t : ℂ)) -
    decoupledDirichletResOp 0 0 (I * (Real.sqrt t : ℂ))
  set K := kreinRankTwoOp ϕ a b c d V₁ V₂ (I * (Real.sqrt t : ℂ)) -
    kreinRankTwoOp ϕ a b c d 0 0 (I * (Real.sqrt t : ℂ))
  have htri : (D + K).nuclearENorm ≤ D.nuclearENorm + K.nuclearENorm :=
    ContinuousLinearMap.nuclearENorm_add_le D K
  have hsum_fin : D.nuclearENorm + K.nuclearENorm < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hD_fin, hK_fin⟩
  refine ⟨lt_of_le_of_lt htri hsum_fin, ?_⟩
  have hreal := ENNReal.toReal_mono (ne_of_lt hsum_fin) htri
  rw [ENNReal.toReal_add (ne_of_lt hD_fin) (ne_of_lt hK_fin)] at hreal
  linarith

/-- **Appendix A, Lemma A.2 (`\label{ssflemma2}`, `main.tex` lines 901–1019)**:
For any generalized point interaction parameters `(\phi, a, b, c, d)` with `a d - b c = -1`,
any `L^1([0, \infty))` real potentials `V_1, V_2`, and every `\varepsilon > 0`, there exists
`C_\varepsilon > 0` such that for sufficiently large `t > 0`, `-t` lies in the resolvent sets of
both `H_V^{\mathcal{A}}` (`schrodingerOpA`) and `H_0^{\mathcal{A}}` (`freeSchrodingerOpA`), and
`\|R_V^{\mathcal{A}}(-t) - R_0^{\mathcal{A}}(-t)\|_1 \le C_\varepsilon t^{-3/2 + \varepsilon}`. -/
theorem resolvent_diff_nuclearNorm_asymp {ϕ a b c d : ℝ}
    (hdet : a * d - b * c = -1) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsL1Potential V₁) (hV₂ : IsL1Potential V₂) :
    ∀ ε > 0, ∃ C_ε > 0, ∀ᶠ t : ℝ in atTop,
      (-(t : ℂ)) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
      (-(t : ℂ)) ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet ∧
      (resolventA ϕ a b c d V₁ V₂ (-(t : ℂ)) -
        freeResolventA ϕ a b c d (-(t : ℂ))).nuclearENorm < ⊤ ∧
      ((resolventA ϕ a b c d V₁ V₂ (-(t : ℂ)) -
        freeResolventA ϕ a b c d (-(t : ℂ))).nuclearENorm).toReal ≤
          C_ε * t ^ (-(3 / 2 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C, hC_pos, hbd⟩ := resolvent_diff_nuclearNorm_O_three_halves (ϕ := ϕ) hdet hV₁ hV₂
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbd] with t ht1 ⟨hresV, hres0, hfin, hle⟩
  refine ⟨hresV, hres0, hfin, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) hC_pos.le

/-! ### Joint Intended-Domain Non-Vacuity Witnesses and Case-1 Source Disproofs -/

/-- **Intended-Domain Joint Non-Vacuity Witness (Examples 4.1–4.4)**:
The non-degenerate `\delta`-interaction of strength `\alpha = 1` (`\phi = 0`, `a = 1`, `b = 0`,
`c = 1`, `d = -1`) jointly inhabits the parameter constraint `a d - b c = -1`, the phase interval
`\phi \in [-\pi/2, \pi/2]`, the generalized point interaction matching condition
`PointInteractionBC 0 1 0 1 (-1)` on `(1, 1)` and `(1, 0)`, and yields a non-trivial
perturbation determinant `D(-1) = 4/3 \notin \{0, 1\}` at `\zeta = i`. -/
theorem exists_jointly_inhabited_delta_interaction :
    ∃ (ϕ a b c d : ℝ) (ψ₁ ψ₁' ψ₂ ψ₂' w₁ w₁' w₂ w₂' ζ : ℂ),
      a * d - b * c = -1 ∧
      ϕ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      PointInteractionBC ϕ a b c d ψ₁ ψ₁' ψ₂ ψ₂' ∧
      w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ freeDenom a b c d ζ ≠ 0 ∧
      perturbationDet a b c d w₁ w₁' w₂ w₂' ζ = 4 / 3 ∧
      perturbationDet a b c d w₁ w₁' w₂ w₂' ζ ≠ 0 ∧
      perturbationDet a b c d w₁ w₁' w₂ w₂' ζ ≠ 1 := by
  have hdet_val : perturbationDet 1 0 1 (-1) 1 (-2) 1 (-1) I = 4 / 3 := by
    rw [delta_interaction_det 1 one_ne_zero one_ne_zero I]
    simp only [Complex.ofReal_one]
    have hden : 2 * I * I - 1 = -3 := by linear_combination 2 * I_sq
    rw [hden]
    norm_num
  refine ⟨0, 1, 0, 1, -1, 1, 1, 1, 0, 1, -2, 1, -1, I, by norm_num,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    by rw [pointInteractionBC_iff]; simp, one_ne_zero, one_ne_zero, ?_,
    hdet_val, by rw [hdet_val]; norm_num, by rw [hdet_val]; norm_num⟩
  rw [freeDenom_def]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg]
  have hval : ((1 : ℂ) - -1) * I * I - (0 * I ^ 2 + 1) = -3 := by linear_combination 2 * I_sq
  rw [hval]
  norm_num

/-- **Intended-Domain Joint Non-Vacuity Witness (Lemma A.2)**:
The `\delta`-interaction parameters `\phi = 0, a = 1, b = 0, c = 1, d = -1` (`a d - b c = -1`)
together with the nonzero compactly supported indicator potentials
`V_1 = V_2 = \mathbf{1}_{(0, 1]}` jointly inhabit all hypotheses of
`resolvent_diff_nuclearNorm_O_three_halves` and `resolvent_diff_nuclearNorm_asymp` with
`V_1 \neq 0` and `V_2 \neq 0`. -/
theorem exists_nondegenerate_lemmaA2 :
    ∃ (ϕ a b c d : ℝ) (V₁ V₂ : ℝ → ℝ),
      a * d - b * c = -1 ∧
      IsL1Potential V₁ ∧ IsL1Potential V₂ ∧
      V₁ ≠ 0 ∧ V₂ ≠ 0 ∧
      ∀ ε > 0, ∃ C_ε > 0, ∀ᶠ t : ℝ in atTop,
        (-(t : ℂ)) ∈ (schrodingerOpA ϕ a b c d V₁ V₂).resolventSet ∧
        (-(t : ℂ)) ∈ (freeSchrodingerOpA ϕ a b c d).resolventSet ∧
        (resolventA ϕ a b c d V₁ V₂ (-(t : ℂ)) -
          freeResolventA ϕ a b c d (-(t : ℂ))).nuclearENorm < ⊤ ∧
        ((resolventA ϕ a b c d V₁ V₂ (-(t : ℂ)) -
          freeResolventA ϕ a b c d (-(t : ℂ))).nuclearENorm).toReal ≤
            C_ε * t ^ (-(3 / 2 : ℝ) + ε) := by
  let V : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hV_L1 : IsL1Potential V := by
    rw [isL1Potential_iff]
    exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hV_ne : V ≠ 0 := by
    intro h0
    have h1 : V 1 = 0 := congrFun h0 1
    simp [V] at h1
  have hdet : (1 : ℝ) * (-1) - 0 * 1 = -1 := by norm_num
  exact ⟨0, 1, 0, 1, -1, V, V, hdet, hV_L1, hV_L1, hV_ne, hV_ne,
    resolvent_diff_nuclearNorm_asymp (ϕ := 0) hdet hV_L1 hV_L1⟩

/-- **Case-1 Source Disproof 1 (Lemma 2.1 `\label{lambdavalues}`, `main.tex` line 288)**:
For the Kirchhoff condition (`\phi = 0`, `a = 1`, `b = 0`, `c = 0`, `d = -1`, `a d - b c = -1`),
free potential `V = 0`, `\zeta = i`, and source `(f_1, f_2) = (e^{-x}, 0)`, the `(2, 1)` entry
`\lambda_{2,1}` printed with a `+` sign (`+e^{-i\phi}/(L(\zeta) w_1 w_2)`) produces boundary values
`(\psi_1(0), \psi_2(0)) = (1/4, -1/4)` violating `PointInteractionBC 0 1 0 0 (-1)`, whereas the
corrected `kreinCoeffMatrix` (with `-e^{-i\phi}/(L(\zeta) w_1 w_2)`) satisfies
`PointInteractionBC 0 1 0 0 (-1)`. -/
theorem erratum_lemma21_lambda21_disproof :
    let Λ_printed : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun j l ↦
        match j, l with
        | 0, 0 =>
          -(((1 : ℂ) + 0 * ((-1 : ℂ) / 1)) /
            (charFuncL 1 0 0 (-1) 1 (-1) 1 (-1) * 1 ^ 2))
        | 0, 1 =>
          (((1 : ℂ) * (-1) - 0 * 0) * exp (I * (0 : ℂ))) /
            (charFuncL 1 0 0 (-1) 1 (-1) 1 (-1) * 1 * 1)
        | 1, 0 =>
          exp (-I * (0 : ℂ)) / (charFuncL 1 0 0 (-1) 1 (-1) 1 (-1) * 1 * 1)
        | 1, 1 =>
          -(((0 : ℂ) * ((-1 : ℂ) / 1) - (-1)) /
            (charFuncL 1 0 0 (-1) 1 (-1) 1 (-1) * 1 ^ 2))
    let Λ_corrected := kreinCoeffMatrix 0 1 0 0 (-1) 1 (-1) 1 (-1)
    let f₁ : ℝ → ℂ := freeJost I
    let f₂ : ℝ → ℂ := fun _ ↦ 0
    ¬ PointInteractionBC 0 1 0 0 (-1)
        (kreinIntegral (freeJost I) (freeRegular I) (freeJost I) (freeRegular I) 1 1
          Λ_printed f₁ f₂ 0 0)
        (kreinIntegralDeriv (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I)
          (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I) 1 1
          Λ_printed f₁ f₂ 0 0)
        (kreinIntegral (freeJost I) (freeRegular I) (freeJost I) (freeRegular I) 1 1
          Λ_printed f₁ f₂ 1 0)
        (kreinIntegralDeriv (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I)
          (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I) 1 1
          Λ_printed f₁ f₂ 1 0) ∧
      PointInteractionBC 0 1 0 0 (-1)
        (kreinIntegral (freeJost I) (freeRegular I) (freeJost I) (freeRegular I) 1 1
          Λ_corrected f₁ f₂ 0 0)
        (kreinIntegralDeriv (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I)
          (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I) 1 1
          Λ_corrected f₁ f₂ 0 0)
        (kreinIntegral (freeJost I) (freeRegular I) (freeJost I) (freeRegular I) 1 1
          Λ_corrected f₁ f₂ 1 0)
        (kreinIntegralDeriv (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I)
          (freeJost I) (freeJostDeriv I) (freeRegular I) (freeRegularDeriv I) 1 1
          Λ_corrected f₁ f₂ 1 0) := by
  dsimp only
  have hL : charFuncL 1 0 0 (-1) 1 (-1) 1 (-1) = -2 := by
    rw [charFuncL_def]
    norm_num
  have hint₁ : (∫ y in Ioi (0 : ℝ), freeJost I y * freeJost I y) = 1 / 2 := by
    have hfun : (fun y : ℝ ↦ freeJost I y * freeJost I y) =
        fun y : ℝ ↦ (Real.exp (-2 * y) : ℂ) := by
      ext y
      rw [freeJost_def, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination 2 * (y : ℂ) * I_mul_I
    rw [hfun]
    have hcomp := Complex.ofRealCLM.integral_comp_comm
      (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0)
    change (∫ y in Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-2 * y))) = 1 / 2
    rw [hcomp, integral_exp_mul_Ioi (by norm_num) 0]
    norm_num
  have hint₂ : (∫ y in Ioi (0 : ℝ), freeJost I y * (0 : ℂ)) = 0 := by simp
  have hI : I * I = -1 := I_mul_I
  constructor
  · intro hbc
    rw [pointInteractionBC_iff,
      kreinIntegral_zero_apply_zero (freeRegular_zero I),
      kreinIntegral_one_apply_zero (freeRegular_zero I),
      freeJost_zero, hint₁, hint₂] at hbc
    have hψ : (1 : ℂ) * ((-(((1 : ℂ) + 0 * ((-1 : ℂ) / 1)) /
        (charFuncL 1 0 0 (-1) 1 (-1) 1 (-1) * 1 ^ 2))) * (1 / 2) + _ * 0) =
        exp (I * (0 : ℂ)) * ((1 : ℂ) * (1 * ((exp (-I * (0 : ℂ)) /
          (charFuncL 1 0 0 (-1) 1 (-1) 1 (-1) * 1 * 1)) * (1 / 2) + _ * 0)) + 0 * _) := hbc.1
    rw [hL] at hψ
    norm_num at hψ
  · have hL_ne : charFuncL 1 0 0 (-1) 1 (I * I) 1 (I * I) ≠ 0 := by
      rw [hI, hL]
      norm_num
    simpa [hI] using kreinIntegral_satisfies_pointInteractionBC
      (ϕ := 0) (a := 1) (b := 0) (c := 0) (d := -1)
      (freeRegular_zero I) (freeRegularDeriv_zero I) (freeJost_zero I) (freeJostDeriv_zero I)
      (freeRegular_zero I) (freeRegularDeriv_zero I) (freeJost_zero I) (freeJostDeriv_zero I)
      one_ne_zero one_ne_zero hL_ne (freeJost I) (fun _ ↦ 0)

/-- **Case-1 Source Disproof 2 (`\eqref{constants}`, `main.tex` line 224)**:
For `a = 1`, `b = 1`, `c = 0`, `d = -1` (`a d - b c = -1`) and Case 4 boundary data
`w_1(0) = 1 \neq 0`, `w_1'(0) = 0`, `\dot{w}_1(0) = 0`, `w_2(0) = 0`, `w_2'(0) = 1`, the printed
formula `\alpha_{3,\mathrm{printed}} = (c w_2(0) + d w_2'(0))\dot{w}_1(0)` in `main.tex` line 224
evaluates to `0` (giving `S = 1`), whereas the true constant term
`\alpha_3 = b w_1'(0) w_2'(0) - d w_1(0) w_2'(0)` derived in Section 3 (line 707) evaluates to
`1 \neq 0` (giving `S = 0`). -/
theorem erratum_sec1_alpha3_disproof :
    let printedAlpha3 : ℝ → ℝ → ℂ → ℂ → ℂ → ℂ :=
      fun c d w₂₀ w₂'₀ w₁Dot₀ ↦ ((c : ℂ) * w₂₀ + (d : ℂ) * w₂'₀) * w₁Dot₀
    (1 : ℝ) * (-1) - 1 * 0 = -1 ∧
      printedAlpha3 0 (-1) 0 1 0 = 0 ∧
      alpha3 1 (-1) 1 0 1 = 1 ∧
      alpha3 1 (-1) 1 0 1 ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, by simp, ?_, ?_⟩
  · rw [alpha3_def]
    norm_num
  · rw [alpha3_def]
    norm_num

/-- **Case-1 Source Disproof 3 (`\eqref{constants}`, `main.tex` lines 222, 605, 624)**:
For `(a, b, c, d) = (2, 1, 5 / 3, 1 / 3)` (`a d - b c = -1`, `b \neq 0`) and Case 2 boundary
data `w_1(0) = 1`, `w_1'(0) = 2 / 3`, `w_2(0) = 1`, `w_2'(0) = 1` (`L(0) = 0`), the printed
formula `alpha1` vanishes (giving `Q = 2`), whereas `correctedAlpha1 = (10 / 3) i \neq 0`
(giving `Q = 1`). -/
theorem erratum_alpha1_b_ne_zero_disproof :
    (2 : ℝ) * (1 / 3) - 1 * (5 / 3) = -1 ∧
      charFuncL 2 1 (5 / 3) (1 / 3) 1 (2 / 3) 1 1 = 0 ∧
      alpha1 2 1 (1 / 3) 1 (2 / 3) 1 1 = 0 ∧
      correctedAlpha1 2 1 (1 / 3) 1 (2 / 3) 1 1 = (10 / 3 : ℂ) * I ∧
      correctedAlpha1 2 1 (1 / 3) 1 (2 / 3) 1 1 ≠ 0 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [charFuncL_def]; norm_num
  · rw [alpha1_def]; norm_num
  · rw [correctedAlpha1_def]; norm_num
  · rw [correctedAlpha1_def]; norm_num [I_ne_zero]

end Papers.arxiv_2301_11388
