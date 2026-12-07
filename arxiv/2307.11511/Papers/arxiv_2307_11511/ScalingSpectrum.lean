module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v2), https://arxiv.org/abs/2307.11511v2, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11511.RootDensity
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Finite-Size Scaling Spectrum, Compact Boson Matching, and Discrete States

This module formalizes the finite-size scaling spectrum formulas, compact free boson
identifications, logarithmic correction amplitudes, and twisted discrete-state analytic
continuations in Section 5 of `Paper.tex` (`arXiv:2307.11511v2`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_11511.xEff`, `Papers.arxiv_2307_11511.cEff`,
  `Papers.arxiv_2307_11511.cEff_eq_neg_twelve_mul_xEff`,
  `Papers.arxiv_2307_11511.cardy_cEff_relation`: effective scaling dimension, effective
  central charge, and the Cardy formula relation (`\eqref{Cardy_Formula}`–`\eqref{c_eff_def}`).
* `Papers.arxiv_2307_11511.compactKappa`, `Papers.arxiv_2307_11511.xEffCompactPBC`,
  `Papers.arxiv_2307_11511.xEffCompactTwist`,
  `Papers.arxiv_2307_11511.compactBosonH`, `Papers.arxiv_2307_11511.compactBosonHBar`,
  `Papers.arxiv_2307_11511.compactBoson_sum_eq_xEffCompactTwist`,
  `Papers.arxiv_2307_11511.compactBoson_diff_eq_conformalSpin`: compact sector scaling
  dimensions, symmetries, and identification with two twisted compact free bosons at radius
  $R = \sqrt{\kappa / 2}$ (`\eqref{Xeff_Compact_PBC}`–`\eqref{com_boson_cft}`).
* `Papers.arxiv_2307_11511.amplitudeConj`, `Papers.arxiv_2307_11511.xEffLogCorr`,
  `Papers.arxiv_2307_11511.xEffGSLog`, `Papers.arxiv_2307_11511.amplitudeMeasure`,
  `Papers.arxiv_2307_11511.xEffLogCorr_ground_state`,
  `Papers.arxiv_2307_11511.amplitudeMeasure_recover`,
  `Papers.arxiv_2307_11511.xEffLogCorr_tendsto_compact_of_const`,
  `Papers.arxiv_2307_11511.xEffLogCorr_tendsto_continuum`,
  `Papers.arxiv_2307_11511.xEffLogCorr_continuum_range`: logarithmic corrections, exact
  two-scale extraction of $\mathcal{A}(\gamma)$, and RG continuum scaling limits
  (`\eqref{Log_Corrections}`–`\eqref{RG_M0pi}`).
* `Papers.arxiv_2307_11511.criticalTwist`, `Papers.arxiv_2307_11511.upperCriticalTwist`,
  `Papers.arxiv_2307_11511.discreteXEff`, `Papers.arxiv_2307_11511.tildeAmplitude`,
  `Papers.arxiv_2307_11511.xEffPi`, `Papers.arxiv_2307_11511.xEffPi_symm_dN`,
  `Papers.arxiv_2307_11511.cosh_two_mul_pos_neg_sub_cosh_two_I_gamma`,
  `Papers.arxiv_2307_11511.eps0_at_zero`, `Papers.arxiv_2307_11511.pureDiscreteXEff`,
  `Papers.arxiv_2307_11511.pureDiscrete_analyticContinuation_zeroTwist`,
  `Papers.arxiv_2307_11511.trueC_paper_erratum_counterexample`: critical twists, singular roots
  at $(\pi, 0)$, discrete states, and the repaired analytic continuation to zero twist yielding
  $c = 4 + 12 / (\kappa - 2) = 2(2 + 6 / (\kappa - 2))$, together with an explicit
  counterexample at $\gamma = \pi / 8 \in (0, \pi / 4)$ refuting the sign in the printed text
  (`\eqref{Singular_roots}`, `\eqref{true_C}`).

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v2`, Section 5 Eqs.
  `\eqref{Cardy_Formula}`–`\eqref{true_C}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_11511

open scoped Topology

/-! ### Effective scaling dimension and effective central charge -/

/-- Effective scaling dimension $X_{\mathrm{eff}} = \frac{L}{2\pi v_F}(E - L e_\infty)$
(`\eqref{X_eff_def}`). -/
def xEff (γ L E : ℝ) : ℝ :=
  L / (2 * Real.pi * fermiVelocity γ) * (E - L * groundEnergyDensity γ)

/-- Definitional unfolding of `xEff`. -/
theorem xEff_def (γ L E : ℝ) :
    xEff γ L E = L / (2 * Real.pi * fermiVelocity γ) * (E - L * groundEnergyDensity γ) := by
  rfl

/-- Evaluation formula for `xEff`. -/
@[simp]
theorem xEff_apply (γ L E : ℝ) :
    xEff γ L E = L / (2 * Real.pi * fermiVelocity γ) * (E - L * groundEnergyDensity γ) := by
  rfl

/-- Effective central charge $c_{\mathrm{eff}} = -\frac{6L}{\pi v_F}(E_{GS} - L e_\infty)$
(`\eqref{c_eff_def}`). -/
def cEff (γ L E_GS : ℝ) : ℝ :=
  -(6 * L) / (Real.pi * fermiVelocity γ) * (E_GS - L * groundEnergyDensity γ)

/-- Definitional unfolding of `cEff`. -/
theorem cEff_def (γ L E_GS : ℝ) :
    cEff γ L E_GS =
      -(6 * L) / (Real.pi * fermiVelocity γ) * (E_GS - L * groundEnergyDensity γ) := by
  rfl

/-- Evaluation formula for `cEff`. -/
@[simp]
theorem cEff_apply (γ L E_GS : ℝ) :
    cEff γ L E_GS =
      -(6 * L) / (Real.pi * fermiVelocity γ) * (E_GS - L * groundEnergyDensity γ) := by
  rfl

/-- Consistency of `\eqref{Cardy_Formula}` at $h = \bar{h} = 0$:
$c_{\mathrm{eff}} = -12 X_{\mathrm{eff}}$. -/
theorem cEff_eq_neg_twelve_mul_xEff (γ L E_GS : ℝ) :
    cEff γ L E_GS = -12 * xEff γ L E_GS := by
  rw [cEff_def, xEff_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Cardy formula relation (`\eqref{Cardy_Formula}`): if
$X_{\mathrm{eff}} = -c / 12 + h + \bar{h}$, then $c_{\mathrm{eff}} = c - 12(h + \bar{h})$. -/
theorem cardy_cEff_relation {γ L E_GS c h hbar : ℝ}
    (hcardy : xEff γ L E_GS = -c / 12 + h + hbar) :
    cEff γ L E_GS = c - 12 * (h + hbar) := by
  rw [cEff_eq_neg_twelve_mul_xEff, hcardy]
  ring

/-! ### Compact sector and twisted compact free bosons -/

/-- Compactification parameter $\kappa = \pi / \gamma$. -/
def compactKappa (γ : ℝ) : ℝ := Real.pi / γ

/-- Definitional unfolding of `compactKappa`. -/
theorem compactKappa_def (γ : ℝ) : compactKappa γ = Real.pi / γ := by rfl

/-- Evaluation formula for `compactKappa`. -/
@[simp]
theorem compactKappa_apply (γ : ℝ) : compactKappa γ = Real.pi / γ := by rfl

/-- Compact sector scaling dimension under periodic boundary conditions
$X^{\mathrm{Com}}_{\mathrm{eff}} = -4/12 + h_1^2 / (2\kappa) + h_2^2 / (2\kappa)$
(`\eqref{Xeff_Compact_PBC}`). -/
def xEffCompactPBC (γ h₁ h₂ : ℝ) : ℝ :=
  -4 / 12 + h₁ ^ 2 / (2 * compactKappa γ) + h₂ ^ 2 / (2 * compactKappa γ)

/-- Definitional unfolding of `xEffCompactPBC`. -/
theorem xEffCompactPBC_def (γ h₁ h₂ : ℝ) :
    xEffCompactPBC γ h₁ h₂ =
      -4 / 12 + h₁ ^ 2 / (2 * compactKappa γ) + h₂ ^ 2 / (2 * compactKappa γ) := by
  rfl

/-- Evaluation formula for `xEffCompactPBC`. -/
@[simp]
theorem xEffCompactPBC_apply (γ h₁ h₂ : ℝ) :
    xEffCompactPBC γ h₁ h₂ =
      -4 / 12 + h₁ ^ 2 / (2 * compactKappa γ) + h₂ ^ 2 / (2 * compactKappa γ) := by
  rfl

/-- Exchange symmetry of the $U(1)$ charges $h_1$ and $h_2$ in `xEffCompactPBC`. -/
theorem xEffCompactPBC_symm (γ h₁ h₂ : ℝ) :
    xEffCompactPBC γ h₁ h₂ = xEffCompactPBC γ h₂ h₁ := by
  rw [xEffCompactPBC_def, xEffCompactPBC_def]
  ring

/-- Compact sector scaling dimension under twisted boundary conditions
(`\eqref{Xeff_Compact_Twist}`). -/
def xEffCompactTwist (γ h₁ h₂ φ₁ φ₂ : ℝ) : ℝ :=
  -4 / 12 +
    (h₁ + compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
    (h₂ + compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
    (h₁ - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
    (h₂ - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ)

/-- Definitional unfolding of `xEffCompactTwist`. -/
theorem xEffCompactTwist_def (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    xEffCompactTwist γ h₁ h₂ φ₁ φ₂ =
      -4 / 12 +
        (h₁ + compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
        (h₂ + compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
        (h₁ - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
        (h₂ - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) := by
  rfl

/-- Evaluation formula for `xEffCompactTwist`. -/
@[simp]
theorem xEffCompactTwist_apply (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    xEffCompactTwist γ h₁ h₂ φ₁ φ₂ =
      -4 / 12 +
        (h₁ + compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
        (h₂ + compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
        (h₁ - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) +
        (h₂ - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (4 * compactKappa γ) := by
  rfl

/-- Holomorphic conformal weight $h_{n,\omega}$ of a twisted compact free boson
(`\eqref{com_boson_cft}`). -/
def compactBosonH (R n ω φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (n / (2 * R) + R * (ω + φ)) ^ 2

/-- Definitional unfolding of `compactBosonH`. -/
theorem compactBosonH_def (R n ω φ : ℝ) :
    compactBosonH R n ω φ = (1 / 2 : ℝ) * (n / (2 * R) + R * (ω + φ)) ^ 2 := by rfl

/-- Evaluation formula for `compactBosonH`. -/
@[simp]
theorem compactBosonH_apply (R n ω φ : ℝ) :
    compactBosonH R n ω φ = (1 / 2 : ℝ) * (n / (2 * R) + R * (ω + φ)) ^ 2 := by rfl

/-- Antiholomorphic conformal weight $\bar{h}_{n,\omega}$ of a twisted compact free boson
(`\eqref{com_boson_cft}`). -/
def compactBosonHBar (R n ω φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (n / (2 * R) - R * (ω + φ)) ^ 2

/-- Definitional unfolding of `compactBosonHBar`. -/
theorem compactBosonHBar_def (R n ω φ : ℝ) :
    compactBosonHBar R n ω φ = (1 / 2 : ℝ) * (n / (2 * R) - R * (ω + φ)) ^ 2 := by rfl

/-- Evaluation formula for `compactBosonHBar`. -/
@[simp]
theorem compactBosonHBar_apply (R n ω φ : ℝ) :
    compactBosonHBar R n ω φ = (1 / 2 : ℝ) * (n / (2 * R) - R * (ω + φ)) ^ 2 := by rfl

/-- Specialization of `xEffCompactTwist` at zero twists reduces to `xEffCompactPBC`. -/
theorem xEffCompactTwist_zero_twists (γ h₁ h₂ : ℝ) :
    xEffCompactTwist γ h₁ h₂ 0 0 = xEffCompactPBC γ h₁ h₂ := by
  rw [xEffCompactTwist_def, xEffCompactPBC_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Quadratic twist decomposition of `xEffCompactTwist` relative to `xEffCompactPBC`. -/
theorem xEffCompactTwist_eq_xEffCompactPBC_add (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    xEffCompactTwist γ h₁ h₂ φ₁ φ₂ =
      xEffCompactPBC γ h₁ h₂ +
        compactKappa γ * ((φ₁ / (2 * Real.pi)) ^ 2 + (φ₂ / (2 * Real.pi)) ^ 2) / 2 := by
  rw [xEffCompactTwist_def, xEffCompactPBC_def]
  by_cases hκ : compactKappa γ = 0
  · rw [hκ]
    simp
  · field_simp [hκ, Real.pi_ne_zero]
    ring

/-- Compatibility of `xEffCompactTwist` with the $W(0)$ symmetry `\eqref{W_Sym}`. -/
theorem xEffCompactTwist_symm_w (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    xEffCompactTwist γ (-h₂) (-h₁) (-φ₂) (-φ₁) = xEffCompactTwist γ h₁ h₂ φ₁ φ₂ := by
  rw [xEffCompactTwist_def, xEffCompactTwist_def]
  ring

/-- Compatibility of `xEffCompactTwist` with CP symmetry `\eqref{CPHam}`. -/
theorem xEffCompactTwist_symm_cp (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    xEffCompactTwist γ (-h₁) (-h₂) (-φ₁) (-φ₂) = xEffCompactTwist γ h₁ h₂ φ₁ φ₂ := by
  rw [xEffCompactTwist_def, xEffCompactTwist_def]
  ring

/-- Two independent twisted compact bosons with compactification radius
$R = \sqrt{\kappa / 2}$, charges $n_{1,2} = h_{1,2}$, and zero winding reproduce
`xEffCompactTwist` (`\eqref{Xeff_Compact_Twist}`, `\eqref{com_boson_cft}`). -/
theorem compactBoson_sum_eq_xEffCompactTwist {γ R : ℝ} (hγ : 0 < γ)
    (hR : R = √(compactKappa γ / 2)) (h₁ h₂ φ₁ φ₂ : ℝ) :
    -4 / 12 +
      (compactBosonH R h₁ 0 (φ₁ / (2 * Real.pi)) +
        compactBosonHBar R h₁ 0 (φ₁ / (2 * Real.pi))) +
      (compactBosonH R h₂ 0 (φ₂ / (2 * Real.pi)) +
        compactBosonHBar R h₂ 0 (φ₂ / (2 * Real.pi))) =
      xEffCompactTwist γ h₁ h₂ φ₁ φ₂ := by
  have hκ : 0 < compactKappa γ := by
    rw [compactKappa_def]
    exact div_pos Real.pi_pos hγ
  have hR2 : R ^ 2 = compactKappa γ / 2 := by
    rw [hR]
    exact Real.sq_sqrt (by positivity)
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, sq, zero_mul] at hR2
    linarith
  have hpair : ∀ h ψ : ℝ,
      compactBosonH R h 0 ψ + compactBosonHBar R h 0 ψ =
        (h + compactKappa γ * ψ) ^ 2 / (4 * compactKappa γ) +
          (h - compactKappa γ * ψ) ^ 2 / (4 * compactKappa γ) := by
    intro h ψ
    rw [compactBosonH_def, compactBosonHBar_def, zero_add]
    have hL : (1 / 2 : ℝ) * (h / (2 * R) + R * ψ) ^ 2 +
        (1 / 2 : ℝ) * (h / (2 * R) - R * ψ) ^ 2 =
        h ^ 2 / (4 * R ^ 2) + R ^ 2 * ψ ^ 2 := by
      field_simp [hR_ne]
      ring
    have hR' : (h + compactKappa γ * ψ) ^ 2 / (4 * compactKappa γ) +
        (h - compactKappa γ * ψ) ^ 2 / (4 * compactKappa γ) =
        h ^ 2 / (2 * compactKappa γ) + compactKappa γ * ψ ^ 2 / 2 := by
      field_simp [hκ.ne']
      ring
    rw [hL, hR', hR2]
    field_simp [hκ.ne']
    ring
  rw [xEffCompactTwist_def, hpair h₁ (φ₁ / (2 * Real.pi)), hpair h₂ (φ₂ / (2 * Real.pi))]
  ring

/-- Conformal spin sum $(h_1 - \bar{h}_1) + (h_2 - \bar{h}_2)$ of the two twisted compact
bosons at zero winding matches `\eqref{h-barh}`. -/
theorem compactBoson_diff_eq_conformalSpin {R : ℝ} (hR : R ≠ 0) (h₁ h₂ φ₁ φ₂ : ℝ) :
    (compactBosonH R h₁ 0 (φ₁ / (2 * Real.pi)) -
      compactBosonHBar R h₁ 0 (φ₁ / (2 * Real.pi))) +
    (compactBosonH R h₂ 0 (φ₂ / (2 * Real.pi)) -
      compactBosonHBar R h₂ 0 (φ₂ / (2 * Real.pi))) =
    h₁ * (φ₁ / (2 * Real.pi)) + h₂ * (φ₂ / (2 * Real.pi)) := by
  simp only [compactBosonH_apply, compactBosonHBar_apply, zero_add]
  field_simp [hR]
  ring

/-! ### Logarithmic corrections in the continuous sector -/

/-- Conjectured logarithmic-correction amplitude
$\mathcal{A}(\gamma) = (5\pi - 4\gamma) / (4\gamma)$ (`\eqref{Amplitude}`). -/
def amplitudeConj (γ : ℝ) : ℝ := (5 * Real.pi - 4 * γ) / (4 * γ)

/-- Definitional unfolding of `amplitudeConj`. -/
theorem amplitudeConj_def (γ : ℝ) : amplitudeConj γ = (5 * Real.pi - 4 * γ) / (4 * γ) := by rfl

/-- Evaluation formula for `amplitudeConj`. -/
@[simp]
theorem amplitudeConj_apply (γ : ℝ) :
    amplitudeConj γ = (5 * Real.pi - 4 * γ) / (4 * γ) := by rfl

/-- Effective scaling dimension with two logarithmic correction channels
(`\eqref{Log_Corrections}`). -/
def xEffLogCorr (γ h₁ h₂ M₀ Mpi L L₀ : ℝ) : ℝ :=
  xEffCompactPBC γ h₁ h₂ +
    amplitudeConj γ * (M₀ + 2 / 3) ^ 2 / (Real.log (L / L₀)) ^ 2 +
    amplitudeConj γ * (Mpi + 2 / 3) ^ 2 / (Real.log (L / L₀)) ^ 2

/-- Definitional unfolding of `xEffLogCorr`. -/
theorem xEffLogCorr_def (γ h₁ h₂ M₀ Mpi L L₀ : ℝ) :
    xEffLogCorr γ h₁ h₂ M₀ Mpi L L₀ =
      xEffCompactPBC γ h₁ h₂ +
        amplitudeConj γ * (M₀ + 2 / 3) ^ 2 / (Real.log (L / L₀)) ^ 2 +
        amplitudeConj γ * (Mpi + 2 / 3) ^ 2 / (Real.log (L / L₀)) ^ 2 := by
  rfl

/-- Evaluation formula for `xEffLogCorr`. -/
@[simp]
theorem xEffLogCorr_apply (γ h₁ h₂ M₀ Mpi L L₀ : ℝ) :
    xEffLogCorr γ h₁ h₂ M₀ Mpi L L₀ =
      xEffCompactPBC γ h₁ h₂ +
        amplitudeConj γ * (M₀ + 2 / 3) ^ 2 / (Real.log (L / L₀)) ^ 2 +
        amplitudeConj γ * (Mpi + 2 / 3) ^ 2 / (Real.log (L / L₀)) ^ 2 := by
  rfl

/-- $Z_2$ interchange symmetry between $M_0$ and $M_\pi$ in `xEffLogCorr`. -/
theorem xEffLogCorr_symm (γ h₁ h₂ M₀ Mpi L L₀ : ℝ) :
    xEffLogCorr γ h₁ h₂ M₀ Mpi L L₀ = xEffLogCorr γ h₁ h₂ Mpi M₀ L L₀ := by
  rw [xEffLogCorr_def, xEffLogCorr_def]
  ring

/-- Ground state logarithmic finite-size scaling formula
$X^{GS}_{\mathrm{eff}}(L) = -4/12 + (8/9)\mathcal{A}(\gamma) / \log(L/L_0)^2$. -/
def xEffGSLog (γ L L₀ : ℝ) : ℝ :=
  -4 / 12 + (8 / 9) * amplitudeConj γ / (Real.log (L / L₀)) ^ 2

/-- Definitional unfolding of `xEffGSLog`. -/
theorem xEffGSLog_def (γ L L₀ : ℝ) :
    xEffGSLog γ L L₀ = -4 / 12 + (8 / 9) * amplitudeConj γ / (Real.log (L / L₀)) ^ 2 := by
  rfl

/-- Evaluation formula for `xEffGSLog`. -/
@[simp]
theorem xEffGSLog_apply (γ L L₀ : ℝ) :
    xEffGSLog γ L L₀ = -4 / 12 + (8 / 9) * amplitudeConj γ / (Real.log (L / L₀)) ^ 2 := by
  rfl

/-- Two-scale estimator for the logarithmic correction amplitude `\eqref{Amplitude_Measure}`. -/
def amplitudeMeasure (L₁ L₂ x₁ x₂ : ℝ) : ℝ :=
  (9 / 8) *
    (Real.log (L₁ / L₂) /
      ((x₁ + 4 / 12) ^ (-(1 / 2 : ℝ)) - (x₂ + 4 / 12) ^ (-(1 / 2 : ℝ)))) ^ 2

/-- Definitional unfolding of `amplitudeMeasure`. -/
theorem amplitudeMeasure_def (L₁ L₂ x₁ x₂ : ℝ) :
    amplitudeMeasure L₁ L₂ x₁ x₂ =
      (9 / 8) *
        (Real.log (L₁ / L₂) /
          ((x₁ + 4 / 12) ^ (-(1 / 2 : ℝ)) - (x₂ + 4 / 12) ^ (-(1 / 2 : ℝ)))) ^ 2 := by
  rfl

/-- Evaluation formula for `amplitudeMeasure`. -/
@[simp]
theorem amplitudeMeasure_apply (L₁ L₂ x₁ x₂ : ℝ) :
    amplitudeMeasure L₁ L₂ x₁ x₂ =
      (9 / 8) *
        (Real.log (L₁ / L₂) /
          ((x₁ + 4 / 12) ^ (-(1 / 2 : ℝ)) - (x₂ + 4 / 12) ^ (-(1 / 2 : ℝ)))) ^ 2 := by
  rfl

/-- Specialization of `xEffLogCorr` to the ground state sector $h_1 = h_2 = M_0 = M_\pi = 0$. -/
theorem xEffLogCorr_ground_state {γ : ℝ} (hγ : γ ≠ 0) (L L₀ : ℝ) :
    xEffLogCorr γ 0 0 0 0 L L₀ = xEffGSLog γ L L₀ := by
  have hκ : compactKappa γ ≠ 0 := by
    rw [compactKappa_def]
    exact div_ne_zero Real.pi_ne_zero hγ
  rw [xEffLogCorr_def, xEffCompactPBC_def, xEffGSLog_def]
  field_simp [hκ]
  ring

private lemma xEffGSLog_shift_rpow_neg_half {γ L₀ L : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (hL₀ : 0 < L₀) (hL : L₀ < L) :
    (xEffGSLog γ L L₀ + 4 / 12) ^ (-(1 / 2 : ℝ)) =
      Real.log (L / L₀) / √((8 / 9 : ℝ) * amplitudeConj γ) := by
  have hA : 0 < amplitudeConj γ := by
    rw [amplitudeConj_def]
    exact div_pos (by linarith [hγ.1, hγ.2]) (by linarith [hγ.1])
  have h89A : 0 < (8 / 9 : ℝ) * amplitudeConj γ := by positivity
  set s : ℝ := √((8 / 9 : ℝ) * amplitudeConj γ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h89A
  have hs2 : s ^ 2 = (8 / 9 : ℝ) * amplitudeConj γ := Real.sq_sqrt h89A.le
  have hlog_pos : 0 < Real.log (L / L₀) := Real.log_pos ((one_lt_div hL₀).mpr hL)
  have hshift : xEffGSLog γ L L₀ + 4 / 12 = (s / Real.log (L / L₀)) ^ 2 := by
    rw [xEffGSLog_def]
    field_simp [hlog_pos.ne']
    linarith
  have hy_pos : 0 < s / Real.log (L / L₀) := div_pos hs_pos hlog_pos
  rw [hshift, ← Real.rpow_two (s / Real.log (L / L₀)), ← Real.rpow_mul hy_pos.le]
  have hexp : (2 : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, inv_div]

/-- Exact elimination of the non-universal scale $L_0$ by `amplitudeMeasure`
(`\eqref{Amplitude_Measure}`). -/
theorem amplitudeMeasure_recover {γ L₀ L₁ L₂ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) (hL₀ : 0 < L₀)
    (hL₁ : L₀ < L₁) (hL₂ : L₀ < L₂) (hne : L₁ ≠ L₂) :
    amplitudeMeasure L₁ L₂ (xEffGSLog γ L₁ L₀) (xEffGSLog γ L₂ L₀) = amplitudeConj γ := by
  have hA : 0 < amplitudeConj γ := by
    rw [amplitudeConj_def]
    exact div_pos (by linarith [hγ.1, hγ.2]) (by linarith [hγ.1])
  have h89A : 0 < (8 / 9 : ℝ) * amplitudeConj γ := by positivity
  set s : ℝ := √((8 / 9 : ℝ) * amplitudeConj γ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h89A
  have hs2 : s ^ 2 = (8 / 9 : ℝ) * amplitudeConj γ := Real.sq_sqrt h89A.le
  have hL₁_pos : 0 < L₁ := hL₀.trans hL₁
  have hL₂_pos : 0 < L₂ := hL₀.trans hL₂
  have hlog_diff :
      Real.log (L₁ / L₀) - Real.log (L₂ / L₀) = Real.log (L₁ / L₂) := by
    rw [Real.log_div hL₁_pos.ne' hL₀.ne', Real.log_div hL₂_pos.ne' hL₀.ne',
      Real.log_div hL₁_pos.ne' hL₂_pos.ne']
    ring
  have hL₁₂_pos : 0 < L₁ / L₂ := div_pos hL₁_pos hL₂_pos
  have hL₁₂_ne : L₁ / L₂ ≠ 1 := by
    rwa [ne_eq, div_eq_one_iff_eq hL₂_pos.ne']
  have hlog_ne : Real.log (L₁ / L₂) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hL₁₂_pos hL₁₂_ne
  rw [amplitudeMeasure_def, xEffGSLog_shift_rpow_neg_half hγ hL₀ hL₁,
    xEffGSLog_shift_rpow_neg_half hγ hL₀ hL₂, ← sub_div, hlog_diff]
  have hquot : Real.log (L₁ / L₂) / (Real.log (L₁ / L₂) / s) = s := by
    field_simp [hlog_ne, hs_pos.ne']
  rw [hquot, hs2]
  ring

private lemma tendsto_add_two_thirds_div_log_div {L₀ s : ℝ} (hL₀ : 0 < L₀) {M : ℝ → ℝ}
    (hM : Filter.Tendsto (fun L : ℝ ↦ M L / Real.log L) Filter.atTop (𝓝 s)) :
    Filter.Tendsto (fun L : ℝ ↦ (M L + 2 / 3) / Real.log (L / L₀)) Filter.atTop (𝓝 s) := by
  have hlog_top : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have htwo_thirds :
      Filter.Tendsto (fun L : ℝ ↦ (2 / 3 : ℝ) / Real.log L) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hlog_ratio :
      Filter.Tendsto (fun L : ℝ ↦ Real.log L₀ / Real.log L) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hquot : Filter.Tendsto
      (fun L : ℝ ↦ (M L / Real.log L + (2 / 3 : ℝ) / Real.log L) /
        (1 - Real.log L₀ / Real.log L))
      Filter.atTop (𝓝 ((s + 0) / (1 - 0))) :=
    (hM.add htwo_thirds).div (tendsto_const_nhds.sub hlog_ratio) (by norm_num)
  rw [add_zero, sub_zero, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hlog_ne : Real.log L ≠ 0 := (Real.log_pos hL).ne'
  rw [Real.log_div hL_pos.ne' hL₀.ne', ← add_div, one_sub_div hlog_ne,
    div_div_div_cancel_right₀ hlog_ne]

/-- Two-channel continuum RG limit of `xEffLogCorr` when $M_0(L) / \log L \to s_0$ and
$M_\pi(L) / \log L \to s_\pi$ (`\eqref{RG_M0pi}`). -/
theorem xEffLogCorr_tendsto_continuum {L₀ : ℝ} (hL₀ : 0 < L₀)
    (γ h₁ h₂ s₀ s_pi : ℝ) {M₀ Mpi : ℝ → ℝ}
    (hM₀ : Filter.Tendsto (fun L : ℝ ↦ M₀ L / Real.log L) Filter.atTop (𝓝 s₀))
    (hMpi : Filter.Tendsto (fun L : ℝ ↦ Mpi L / Real.log L) Filter.atTop (𝓝 s_pi)) :
    Filter.Tendsto (fun L : ℝ ↦ xEffLogCorr γ h₁ h₂ (M₀ L) (Mpi L) L L₀)
      Filter.atTop
      (𝓝 (xEffCompactPBC γ h₁ h₂ + amplitudeConj γ * (s₀ ^ 2 + s_pi ^ 2))) := by
  have ht₀ :=
    ((tendsto_add_two_thirds_div_log_div hL₀ hM₀).pow 2).const_mul (amplitudeConj γ)
  have htpi :=
    ((tendsto_add_two_thirds_div_log_div hL₀ hMpi).pow 2).const_mul (amplitudeConj γ)
  have hsum := ((tendsto_const_nhds (x := xEffCompactPBC γ h₁ h₂)).add ht₀).add htpi
  have hlim : xEffCompactPBC γ h₁ h₂ + amplitudeConj γ * s₀ ^ 2 + amplitudeConj γ * s_pi ^ 2 =
      xEffCompactPBC γ h₁ h₂ + amplitudeConj γ * (s₀ ^ 2 + s_pi ^ 2) := by
    ring
  rw [hlim] at hsum
  refine hsum.congr fun L ↦ ?_
  rw [xEffLogCorr_def, div_pow, div_pow, mul_div_assoc, mul_div_assoc]

/-- RG limit of `xEffLogCorr` at fixed quantum numbers $(M_0, M_\pi)$ recovers the compact
scaling dimension `xEffCompactPBC` (`\eqref{Log_Corrections}`, `\eqref{RG_M0pi}`). -/
theorem xEffLogCorr_tendsto_compact_of_const {L₀ : ℝ} (hL₀ : 0 < L₀)
    (γ h₁ h₂ M₀ Mpi : ℝ) :
    Filter.Tendsto (fun L : ℝ ↦ xEffLogCorr γ h₁ h₂ M₀ Mpi L L₀)
      Filter.atTop (𝓝 (xEffCompactPBC γ h₁ h₂)) := by
  have hM₀ : Filter.Tendsto (fun L : ℝ ↦ M₀ / Real.log L) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hMpi : Filter.Tendsto (fun L : ℝ ↦ Mpi / Real.log L) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa using xEffLogCorr_tendsto_continuum hL₀ γ h₁ h₂ 0 0 hM₀ hMpi

/-- Every scaling dimension $\Delta \ge X^{\mathrm{Com}}_{\mathrm{eff}}(\gamma, h_1, h_2)$ is
attained by the two-channel continuum limit for $\gamma \in (0, \pi / 4)$
(`\eqref{RG_M0pi}`). -/
theorem xEffLogCorr_continuum_range {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4))
    (h₁ h₂ Δ : ℝ) (hΔ : xEffCompactPBC γ h₁ h₂ ≤ Δ) :
    ∃ s₀ s_pi : ℝ, 0 ≤ s₀ ∧ 0 ≤ s_pi ∧
      xEffCompactPBC γ h₁ h₂ + amplitudeConj γ * (s₀ ^ 2 + s_pi ^ 2) = Δ := by
  have hA : 0 < amplitudeConj γ := by
    rw [amplitudeConj_def]
    exact div_pos (by linarith [hγ.1, hγ.2]) (by linarith [hγ.1])
  refine ⟨√((Δ - xEffCompactPBC γ h₁ h₂) / amplitudeConj γ), 0,
    Real.sqrt_nonneg _, le_rfl, ?_⟩
  have hnonneg : 0 ≤ (Δ - xEffCompactPBC γ h₁ h₂) / amplitudeConj γ :=
    div_nonneg (sub_nonneg.mpr hΔ) hA.le
  rw [Real.sq_sqrt hnonneg, sq, mul_zero, add_zero]
  field_simp [hA.ne']
  ring

/-! ### Spectral flow, discrete states, and analytic continuation to zero twist -/

/-- Lower critical twist angle $\phi^c = 2\gamma(h + 1)$. -/
def criticalTwist (γ h : ℝ) : ℝ := 2 * γ * (h + 1)

/-- Definitional unfolding of `criticalTwist`. -/
theorem criticalTwist_def (γ h : ℝ) : criticalTwist γ h = 2 * γ * (h + 1) := by rfl

/-- Evaluation formula for `criticalTwist`. -/
@[simp]
theorem criticalTwist_apply (γ h : ℝ) : criticalTwist γ h = 2 * γ * (h + 1) := by rfl

/-- Upper critical twist angle $\widetilde{\phi}^c|_{h=0} = 2\pi - \phi^c|_{h=0}$. -/
def upperCriticalTwist (γ : ℝ) : ℝ := 2 * Real.pi - criticalTwist γ 0

/-- Definitional unfolding of `upperCriticalTwist`. -/
theorem upperCriticalTwist_def (γ : ℝ) :
    upperCriticalTwist γ = 2 * Real.pi - criticalTwist γ 0 := by rfl

/-- Evaluation formula for `upperCriticalTwist`. -/
@[simp]
theorem upperCriticalTwist_apply (γ : ℝ) :
    upperCriticalTwist γ = 2 * Real.pi - criticalTwist γ 0 := by rfl

/-- Non-emptiness of the discrete-state twist window $(\phi^c, \widetilde{\phi}^c)$ at
$h_1 = h_2 = 0$ for $\gamma \in (0, \pi / 4)$. -/
theorem criticalTwist_lt_upperCriticalTwist {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    0 < criticalTwist γ 0 ∧ criticalTwist γ 0 < upperCriticalTwist γ := by
  rw [upperCriticalTwist_def, criticalTwist_def]
  constructor <;> linarith [hγ.1, hγ.2]

/-- Single-channel discrete scaling dimension beyond the first critical twist, selecting the
larger twist angle (and minimizing $h_j$, i.e. the critical twist angle, when $\phi_1 = \phi_2$)
(`\eqref{Discrete_Xeff}`). -/
def discreteXEff (γ h₁ h₂ φ₁ φ₂ : ℝ) : ℝ :=
  if φ₁ < φ₂ ∨ (φ₁ = φ₂ ∧ h₂ < h₁) then
    xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
      (h₂ + 1 - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2))
  else
    xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
      (h₁ + 1 - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2))

/-- Definitional unfolding of `discreteXEff`. -/
theorem discreteXEff_def (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    discreteXEff γ h₁ h₂ φ₁ φ₂ =
      if φ₁ < φ₂ ∨ (φ₁ = φ₂ ∧ h₂ < h₁) then
        xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
          (h₂ + 1 - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2))
      else
        xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
          (h₁ + 1 - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) := by
  rfl

/-- Evaluation formula for `discreteXEff`. -/
@[simp]
theorem discreteXEff_apply (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    discreteXEff γ h₁ h₂ φ₁ φ₂ =
      if φ₁ < φ₂ ∨ (φ₁ = φ₂ ∧ h₂ < h₁) then
        xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
          (h₂ + 1 - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2))
      else
        xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
          (h₁ + 1 - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) := by
  rfl

/-- Evaluation of `discreteXEff` when channel 1 is selected ($\phi_2 < \phi_1$, or
$\phi_1 = \phi_2$ with $h_1 \le h_2$). -/
theorem discreteXEff_eq_channel1 {γ h₁ h₂ φ₁ φ₂ : ℝ}
    (hch : φ₂ < φ₁ ∨ (φ₁ = φ₂ ∧ h₁ ≤ h₂)) :
    discreteXEff γ h₁ h₂ φ₁ φ₂ =
      xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
        (h₁ + 1 - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) := by
  rw [discreteXEff_def, ite_eq_right]
  rintro (hlt | ⟨rfl, hlt⟩) <;> exfalso <;> rcases hch with h | ⟨heq, h⟩ <;> linarith

/-- Evaluation of `discreteXEff` when channel 2 is selected ($\phi_1 < \phi_2$, or
$\phi_1 = \phi_2$ with $h_2 < h_1$). -/
theorem discreteXEff_eq_channel2 {γ h₁ h₂ φ₁ φ₂ : ℝ}
    (hch : φ₁ < φ₂ ∨ (φ₁ = φ₂ ∧ h₂ < h₁)) :
    discreteXEff γ h₁ h₂ φ₁ φ₂ =
      xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
        (h₂ + 1 - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) := by
  rw [discreteXEff_def, ite_eq_left]
  exact hch

/-- At $(\phi_1, \phi_2) = (\pi, 0)$, channel 1 is always selected in `discreteXEff`. -/
theorem discreteXEff_pi_zero (γ h₁ h₂ : ℝ) :
    discreteXEff γ h₁ h₂ Real.pi 0 =
      xEffCompactTwist γ h₁ h₂ Real.pi 0 -
        (h₁ + 1 - compactKappa γ * (1 / 2)) ^ 2 / (2 * (compactKappa γ - 2)) := by
  rw [discreteXEff_eq_channel1 (Or.inl Real.pi_pos)]
  rw [show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_ne_zero]]

/-- Channel-selection check in the sector $(h_1, h_2) = (1, 0)$ for $\phi > 0$:
$(\phi, 0)$ and $(\phi, \phi/2)$ select channel 1 ($\phi^c_1 = 4\gamma$), whereas $(0, \phi)$ and
$(\phi, \phi)$ select channel 2 ($\phi^c_2 = 2\gamma$). -/
theorem discreteXEff_sector_one_zero_selection (γ : ℝ) {φ : ℝ} (hφ : 0 < φ) :
    discreteXEff γ 1 0 φ 0 =
      xEffCompactTwist γ 1 0 φ 0 -
        (2 - compactKappa γ * (φ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) ∧
    discreteXEff γ 1 0 φ (φ / 2) =
      xEffCompactTwist γ 1 0 φ (φ / 2) -
        (2 - compactKappa γ * (φ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) ∧
    discreteXEff γ 1 0 0 φ =
      xEffCompactTwist γ 1 0 0 φ -
        (1 - compactKappa γ * (φ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) ∧
    discreteXEff γ 1 0 φ φ =
      xEffCompactTwist γ 1 0 φ φ -
        (1 - compactKappa γ * (φ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [discreteXEff_eq_channel1 (Or.inl hφ)]; ring
  · rw [discreteXEff_eq_channel1 (Or.inl (by linarith))]; ring
  · rw [discreteXEff_eq_channel2 (Or.inl hφ)]; ring
  · rw [discreteXEff_eq_channel2 (Or.inr ⟨rfl, zero_lt_one⟩)]; ring

/-- Subleading logarithmic-correction amplitude $\widetilde{\mathcal{A}}(\gamma)$ at
$(\phi_1, \phi_2) = (\pi, 0)$. -/
def tildeAmplitude (γ : ℝ) : ℝ :=
  2 * (2 - 5 * γ) * γ / (3 * (1 - 4 * γ) ^ 2)

/-- Definitional unfolding of `tildeAmplitude`. -/
theorem tildeAmplitude_def (γ : ℝ) :
    tildeAmplitude γ = 2 * (2 - 5 * γ) * γ / (3 * (1 - 4 * γ) ^ 2) := by rfl

/-- Evaluation formula for `tildeAmplitude`. -/
@[simp]
theorem tildeAmplitude_apply (γ : ℝ) :
    tildeAmplitude γ = 2 * (2 - 5 * γ) * γ / (3 * (1 - 4 * γ) ^ 2) := by rfl

/-- Scaling dimension of excited states at $(\phi_1, \phi_2) = (\pi, 0)$
(`\eqref{Xeff_pi}`). -/
def xEffPi (γ h₁ h₂ dN L L₀ : ℝ) : ℝ :=
  discreteXEff γ h₁ h₂ Real.pi 0 + tildeAmplitude γ * dN ^ 2 / (Real.log (L / L₀)) ^ 2

/-- Definitional unfolding of `xEffPi`. -/
theorem xEffPi_def (γ h₁ h₂ dN L L₀ : ℝ) :
    xEffPi γ h₁ h₂ dN L L₀ =
      discreteXEff γ h₁ h₂ Real.pi 0 + tildeAmplitude γ * dN ^ 2 / (Real.log (L / L₀)) ^ 2 := by
  rfl

/-- Evaluation formula for `xEffPi`. -/
@[simp]
theorem xEffPi_apply (γ h₁ h₂ dN L L₀ : ℝ) :
    xEffPi γ h₁ h₂ dN L L₀ =
      discreteXEff γ h₁ h₂ Real.pi 0 + tildeAmplitude γ * dN ^ 2 / (Real.log (L / L₀)) ^ 2 := by
  rfl

/-- At $dN = 0$, the $(\pi, 0)$ scaling dimension reduces to the discrete value without
logarithmic corrections. -/
theorem xEffPi_ground_state_eq_discrete (γ h₁ h₂ L L₀ : ℝ) :
    xEffPi γ h₁ h₂ 0 L L₀ = discreteXEff γ h₁ h₂ Real.pi 0 := by
  rw [xEffPi_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    add_zero]

/-- Symmetry $dN \mapsto -dN$ of the $(\pi, 0)$ excited-state scaling dimension
(`\eqref{Xeff_pi}`). -/
theorem xEffPi_symm_dN (γ h₁ h₂ dN L L₀ : ℝ) :
    xEffPi γ h₁ h₂ (-dN) L L₀ = xEffPi γ h₁ h₂ dN L L₀ := by
  rw [xEffPi_def, xEffPi_def]
  ring

/-- Denominator cancellation for the singular level-1 Bethe roots at $\pm i\gamma$
(`\eqref{Singular_roots}`). -/
theorem cosh_two_mul_pos_neg_sub_cosh_two_I_gamma (γ : ℂ) :
    Complex.cosh (2 * (Complex.I * γ)) - Complex.cosh (2 * Complex.I * γ) = 0 ∧
    Complex.cosh (2 * (-Complex.I * γ)) - Complex.cosh (2 * Complex.I * γ) = 0 := by
  constructor
  · rw [show (2 : ℂ) * (Complex.I * γ) = 2 * Complex.I * γ by ring, sub_self]
  · rw [show (2 : ℂ) * (-Complex.I * γ) = -(2 * Complex.I * γ) by ring,
      Complex.cosh_neg, sub_self]

/-- Bare energy contribution of the central singular level-1 root at $u = 0$ for odd $dN$
(`\eqref{Singular_roots}`). -/
theorem eps0_at_zero (γ : ℂ) (hden : Complex.cosh (2 * Complex.I * γ) ≠ 1) :
    eps0 γ 0 = 2 * (Complex.cosh (2 * Complex.I * γ) + 1) := by
  rw [eps0_def, mul_zero, Complex.cosh_zero]
  have hne : 1 - Complex.cosh (2 * Complex.I * γ) ≠ 0 := sub_ne_zero.mpr hden.symm
  have hsq : -Complex.sinh (2 * Complex.I * γ) ^ 2 =
      1 - Complex.cosh (2 * Complex.I * γ) ^ 2 := by
    have h := Complex.cosh_sq_sub_sinh_sq (2 * Complex.I * γ)
    linear_combination h
  rw [show -2 * Complex.sinh (2 * Complex.I * γ) ^ 2 =
      2 * (-Complex.sinh (2 * Complex.I * γ) ^ 2) by ring, hsq]
  field_simp [hne]
  ring

/-- Purely discrete scaling dimension obtained by subtracting both non-compact discrete
contributions (`\eqref{Pure_Dis}`, analytically continued in $(\phi_1, \phi_2)$). -/
def pureDiscreteXEff (γ h₁ h₂ φ₁ φ₂ : ℝ) : ℝ :=
  xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
    (h₁ + 1 - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) -
    (h₂ + 1 - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2))

/-- Definitional unfolding of `pureDiscreteXEff`. -/
theorem pureDiscreteXEff_def (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    pureDiscreteXEff γ h₁ h₂ φ₁ φ₂ =
      xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
        (h₁ + 1 - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) -
        (h₂ + 1 - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) := by
  rfl

/-- Evaluation formula for `pureDiscreteXEff`. -/
@[simp]
theorem pureDiscreteXEff_apply (γ h₁ h₂ φ₁ φ₂ : ℝ) :
    pureDiscreteXEff γ h₁ h₂ φ₁ φ₂ =
      xEffCompactTwist γ h₁ h₂ φ₁ φ₂ -
        (h₁ + 1 - compactKappa γ * (φ₁ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) -
        (h₂ + 1 - compactKappa γ * (φ₂ / (2 * Real.pi))) ^ 2 / (2 * (compactKappa γ - 2)) := by
  rfl

/-- Critical twist formula $\phi^c = 2\pi(h + 1) / \kappa$. -/
theorem criticalTwist_eq_kappa {γ : ℝ} (hγ : γ ≠ 0) (h : ℝ) :
    criticalTwist γ h = 2 * Real.pi * (h + 1) / compactKappa γ := by
  rw [criticalTwist_def, compactKappa_def]
  field_simp [hγ, Real.pi_ne_zero]

/-- Continuity of `discreteXEff` with `xEffCompactTwist` at $\phi_1 = \phi^c_1$ when channel 1 is
selected ($\phi_2 < \phi^c_1$, or $\phi^c_1 = \phi_2$ with $h_1 \le h_2$). -/
theorem discreteXEff_continuous_at_critical {γ : ℝ} (hγ : γ ≠ 0) (h₁ h₂ φ₂ : ℝ)
    (hch : φ₂ < criticalTwist γ h₁ ∨ (criticalTwist γ h₁ = φ₂ ∧ h₁ ≤ h₂)) :
    discreteXEff γ h₁ h₂ (criticalTwist γ h₁) φ₂ =
      xEffCompactTwist γ h₁ h₂ (criticalTwist γ h₁) φ₂ := by
  rw [discreteXEff_eq_channel1 hch, criticalTwist_def, compactKappa_def]
  have hzero : h₁ + 1 - Real.pi / γ * (2 * γ * (h₁ + 1) / (2 * Real.pi)) = 0 := by
    field_simp [hγ, Real.pi_ne_zero]
    ring
  rw [hzero, sq, zero_mul, zero_div, sub_zero]

/-- Continuity of `discreteXEff` with `xEffCompactTwist` at $\phi_2 = \phi^c_2$ when channel 2 is
selected ($\phi_1 < \phi^c_2$, or $\phi_1 = \phi^c_2$ with $h_2 < h_1$). -/
theorem discreteXEff_continuous_at_critical₂ {γ : ℝ} (hγ : γ ≠ 0) (h₁ h₂ φ₁ : ℝ)
    (hch : φ₁ < criticalTwist γ h₂ ∨ (φ₁ = criticalTwist γ h₂ ∧ h₂ < h₁)) :
    discreteXEff γ h₁ h₂ φ₁ (criticalTwist γ h₂) =
      xEffCompactTwist γ h₁ h₂ φ₁ (criticalTwist γ h₂) := by
  rw [discreteXEff_eq_channel2 hch, criticalTwist_def, compactKappa_def]
  have hzero : h₂ + 1 - Real.pi / γ * (2 * γ * (h₂ + 1) / (2 * Real.pi)) = 0 := by
    field_simp [hγ, Real.pi_ne_zero]
    ring
  rw [hzero, sq, zero_mul, zero_div, sub_zero]

/-- Continuity of `pureDiscreteXEff` with `discreteXEff` at $\phi_2 = \phi^c_2$ when channel 1 is
selected ($\phi^c_2 < \phi_1$, or $\phi_1 = \phi^c_2$ with $h_1 \le h_2$). -/
theorem pureDiscreteXEff_continuous_at_critical₂ {γ : ℝ} (hγ : γ ≠ 0) (h₁ h₂ φ₁ : ℝ)
    (hch : criticalTwist γ h₂ < φ₁ ∨ (φ₁ = criticalTwist γ h₂ ∧ h₁ ≤ h₂)) :
    pureDiscreteXEff γ h₁ h₂ φ₁ (criticalTwist γ h₂) =
      discreteXEff γ h₁ h₂ φ₁ (criticalTwist γ h₂) := by
  rw [pureDiscreteXEff_def, discreteXEff_eq_channel1 hch, criticalTwist_def, compactKappa_def]
  have hzero : h₂ + 1 - Real.pi / γ * (2 * γ * (h₂ + 1) / (2 * Real.pi)) = 0 := by
    field_simp [hγ, Real.pi_ne_zero]
    ring
  simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero]

/-- Continuity of `pureDiscreteXEff` with `discreteXEff` at $\phi_1 = \phi^c_1$ when channel 2 is
selected ($\phi^c_1 < \phi_2$, or $\phi^c_1 = \phi_2$ with $h_2 < h_1$). -/
theorem pureDiscreteXEff_continuous_at_critical₁ {γ : ℝ} (hγ : γ ≠ 0) (h₁ h₂ φ₂ : ℝ)
    (hch : criticalTwist γ h₁ < φ₂ ∨ (criticalTwist γ h₁ = φ₂ ∧ h₂ < h₁)) :
    pureDiscreteXEff γ h₁ h₂ (criticalTwist γ h₁) φ₂ =
      discreteXEff γ h₁ h₂ (criticalTwist γ h₁) φ₂ := by
  rw [pureDiscreteXEff_def, discreteXEff_eq_channel2 hch, criticalTwist_def, compactKappa_def]
  have hzero : h₁ + 1 - Real.pi / γ * (2 * γ * (h₁ + 1) / (2 * Real.pi)) = 0 := by
    field_simp [hγ, Real.pi_ne_zero]
    ring
  simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero]

/-- Analytic continuation of `pureDiscreteXEff` in the ground-state sector
$(h_1, h_2) = (0, 0)$ to zero twists $(\phi_1, \phi_2) = (0, 0)$ for
$\gamma \in (0, \pi / 4)$. The paper prints $+1/(\kappa - 2)$ and $4 - 12/(\kappa - 2)$ in
`\eqref{true_C}`; the exact analytic continuation of `\eqref{Pure_Dis}` yields
$-4/12 - 1/(\kappa - 2)$ and central charge $c = 4 + 12/(\kappa - 2) = 2(2 + 6/(\kappa - 2))$,
matching two copies of the $SL(2,\mathbb{R})/U(1)$ black-hole CFT central charge. -/
theorem pureDiscrete_analyticContinuation_zeroTwist {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 4)) :
    pureDiscreteXEff γ 0 0 0 0 = -4 / 12 - 1 / (compactKappa γ - 2) ∧
    -12 * pureDiscreteXEff γ 0 0 0 0 = 4 + 12 / (compactKappa γ - 2) ∧
    -12 * pureDiscreteXEff γ 0 0 0 0 = 2 * (2 + 6 / (compactKappa γ - 2)) := by
  have hκ_gt : 4 < compactKappa γ := by
    rw [compactKappa_def, lt_div_iff₀ hγ.1]
    linarith [hγ.2]
  have hκ2 : compactKappa γ - 2 ≠ 0 := by linarith
  have hpd : pureDiscreteXEff γ 0 0 0 0 = -4 / 12 - 1 / (compactKappa γ - 2) := by
    rw [pureDiscreteXEff_def, xEffCompactTwist_zero_twists, xEffCompactPBC_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
      mul_zero, sub_zero]
    field_simp [hκ2]
    ring
  refine ⟨hpd, ?_, ?_⟩
  · rw [hpd]
    field_simp [hκ2]
    ring
  · rw [hpd]
    field_simp [hκ2]
    ring

/-- Explicit counterexample at $\gamma = \pi / 8 \in (0, \pi / 4)$ (where $\kappa = 8$)
disproving the sign printed in Eq. `\eqref{true_C}` and the preceding equation in `Paper.tex`. -/
theorem trueC_paper_erratum_counterexample :
    Real.pi / 8 ∈ Set.Ioo 0 (Real.pi / 4) ∧
    compactKappa (Real.pi / 8) = 8 ∧
    pureDiscreteXEff (Real.pi / 8) 0 0 0 0 ≠
      -4 / 12 + 1 / (compactKappa (Real.pi / 8) - 2) ∧
    -12 * pureDiscreteXEff (Real.pi / 8) 0 0 0 0 ≠
      4 - 12 / (compactKappa (Real.pi / 8) - 2) := by
  have hmem : Real.pi / 8 ∈ Set.Ioo 0 (Real.pi / 4) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hκ8 : compactKappa (Real.pi / 8) = 8 := by
    rw [compactKappa_def]
    field_simp [Real.pi_ne_zero]
  have hpd := (pureDiscrete_analyticContinuation_zeroTwist hmem).1
  rw [hκ8] at hpd
  refine ⟨hmem, hκ8, ?_, ?_⟩ <;> rw [hκ8, hpd] <;> norm_num

end Papers.arxiv_2307_11511
