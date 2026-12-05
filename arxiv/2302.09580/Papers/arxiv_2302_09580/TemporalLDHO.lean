module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, "Non-Separable
   Covariance Kernels for Spatiotemporal Gaussian Processes Based on a Hybrid Spectral Method
   and the Harmonic Oscillator", arXiv:2302.09580, https://arxiv.org/abs/2302.09580, DOI:
   https://doi.org/10.1109/tit.2023.3321215. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09580.Defs
public import PaperLib.Probability.StochasticProcess.MeanSquareCalculus
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Temporal Linear Damped Harmonic Oscillator: Generative ODE and Spectral Density

Formalization of the temporal stochastic linear damped harmonic oscillator (LDHO) equation of
motion, covariance differential equation, and spectral density under standard Lean axioms:
hyperparameter equivalences across underdamped, critically damped, and overdamped regimes,
electrical RLC parameter correspondence, expectation differential equation and Lyapunov uniqueness
of zero initial data, derivative covariance identities for mean-square differentiable weakly
stationary processes, the nine-term bilinear sample-path LDHO covariance expansion, the
fourth-order characteristic polynomial, classical and distributional Fourier-ODE derivations of
the rational spectral density, and Bochner spectral admissibility.

## Main declarations

* **Hyperparameters and damping regimes**:
  `Papers.arxiv_2302_09580.ldhoOmega0_pos`, `Papers.arxiv_2302_09580.ldhoTauC_pos`,
  `Papers.arxiv_2302_09580.ldhoOmega0_sq`, `Papers.arxiv_2302_09580.ldho_underdamped_iff`,
  `Papers.arxiv_2302_09580.ldho_critDamped_iff`, `Papers.arxiv_2302_09580.ldho_overdamped_iff`,
  `Papers.arxiv_2302_09580.ldhoOmegaD_pos_of_underdamped`,
  `Papers.arxiv_2302_09580.ldhoOmegaD_sq_of_underdamped`,
  `Papers.arxiv_2302_09580.ldhoOmegaD_eq_zero_of_crit`,
  `Papers.arxiv_2302_09580.ldhoOmegaD_sq_of_overdamped`,
  `Papers.arxiv_2302_09580.two_mul_tauC_mul_ldhoOmegaD_eq_sqrt`,
  `Papers.arxiv_2302_09580.two_mul_tauC_mul_ldhoOmegaD_pos`,
  `Papers.arxiv_2302_09580.two_mul_tauC_mul_ldhoOmegaD_lt_one`,
  `Papers.arxiv_2302_09580.ldhoTauFast_pos`, `Papers.arxiv_2302_09580.ldhoTauSlow_pos`,
  `Papers.arxiv_2302_09580.ldhoTauFast_lt_ldhoTauSlow`,
  `Papers.arxiv_2302_09580.inv_ldhoTauFast_add_inv_ldhoTauSlow`,
  `Papers.arxiv_2302_09580.inv_ldhoTauFast_mul_ldhoTauSlow`,
  `Papers.arxiv_2302_09580.ldhoOmega0_rlc`, `Papers.arxiv_2302_09580.ldhoTauC_rlc`.
* **Mean-square derivative covariance and generative ODE**:
  `Papers.arxiv_2302_09580.ldhoSampleOp`, `Papers.arxiv_2302_09580.memLp_ldhoSampleOp`,
  `Papers.arxiv_2302_09580.contDiff_ldhoMean`, `Papers.arxiv_2302_09580.ldhoMean_ode`,
  `Papers.arxiv_2302_09580.ldhoMean_ode_eq_zero`, `Papers.arxiv_2302_09580.ldhoHomogeneousSol`,
  `Papers.arxiv_2302_09580.ldhoHomogeneousSol_ode`,
  `Papers.arxiv_2302_09580.eq_zero_of_ldhoMean_ode`,
  `Papers.arxiv_2302_09580.ldho_msDeriv_covariance`,
  `Papers.arxiv_2302_09580.ldho_msDeriv_mul_expectation`,
  `Papers.arxiv_2302_09580.ldhoSampleOp_mul_ldhoSampleOp`,
  `Papers.arxiv_2302_09580.expectation_mul_ldhoSampleOp_eq_reduced`,
  `Papers.arxiv_2302_09580.covariance_ldhoSampleOp`,
  `Papers.arxiv_2302_09580.expectation_mul_ldhoSampleOp`.
* **Fourth-order generative operator, spectral density, and Bochner admissibility**:
  `Papers.arxiv_2302_09580.ldhoODECoeffs`,
  `Papers.arxiv_2302_09580.evenGenerativeODEOp_ldhoODECoeffs`,
  `Papers.arxiv_2302_09580.covariance_ldhoSampleOp_eq_evenGenerativeODEOp`,
  `Papers.arxiv_2302_09580.evenCharPoly_ldhoODECoeffs`,
  `Papers.arxiv_2302_09580.tauC_sq_mul_evenCharPoly_ldhoODECoeffs`,
  `Papers.arxiv_2302_09580.ldhoSpectralDenom_pos`,
  `Papers.arxiv_2302_09580.evenCharPoly_ldhoODECoeffs_pos`,
  `Papers.arxiv_2302_09580.ldhoSpectralEta_eq_div_evenCharPoly`,
  `Papers.arxiv_2302_09580.ldhoSpectralEta_eq_ldhoSpectral`,
  `Papers.arxiv_2302_09580.fourierPhys_iteratedDeriv_ofReal`,
  `Papers.arxiv_2302_09580.fourierPhys_evenGenerativeODEOp_ldhoODECoeffs`,
  `Papers.arxiv_2302_09580.fourierPhys_eq_ldhoSpectralEta_of_distributional_ode`,
  `Papers.arxiv_2302_09580.ldhoSpectral_nonneg`, `Papers.arxiv_2302_09580.ldhoSpectral_pos`,
  `Papers.arxiv_2302_09580.ldhoSpectral_neg`, `Papers.arxiv_2302_09580.continuous_ldhoSpectral`,
  `Papers.arxiv_2302_09580.integrable_ldhoSpectral`.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  - Section III-A, Remark 1 (RLC
    oscillator), and Section III-C Remark 3: hyperparameter identities
    and damping regime equivalences.
  - Section III-B, Appendix A, and Lemma 1: expectation ODE, homogeneous solution and
    zero-initial-data uniqueness, derivative covariance, and 9-term bilinear LDHO covariance
    operator expansion.
  - Section III-B Corollary 2 and Remark 2: fourth-order characteristic polynomial
    factorization, classical and distributional Fourier-ODE derivations of the spectral density,
    strict spectral denominator positivity, evenness, continuity, and `L¹(ℝ)` Bochner
    admissibility.

## Formalization Notes

In Appendix A, the
stiffness coefficient `κ / m = ω₀²` is printed as `1 / ω₀²` before reverting to `ω₀²` and `ω₀⁴`
in `\label{eq:ldho-cov-ode}`; this module uses the consistent `ω₀²` coefficient matching
`\label{eq:ldho-sode}` and `\label{eq:ldho-cov-ode}` (see `Papers/arxiv_2302_09580/README.md`,
`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped FourierTransform InnerProductSpace Real SchwartzMap

/-! ### 1. LDHO Hyperparameters, Damping Regimes, and RLC Correspondence -/

/-- Strict positivity of the undamped natural frequency `ω₀ = √(κ / m)` for `κ, m > 0`. -/
theorem ldhoOmega0_pos {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) : 0 < ldhoOmega0 κ m := by
  rw [ldhoOmega0_apply]
  positivity

/-- Strict positivity of the characteristic damping time `τ_c = m / γ` for `m, γ > 0`. -/
theorem ldhoTauC_pos {m γ : ℝ} (hm : 0 < m) (hγ : 0 < γ) : 0 < ldhoTauC m γ := by
  rw [ldhoTauC_apply]
  positivity

/-- Squaring `ldhoOmega0 κ m` recovers the stiffness-to-mass ratio `κ / m` for `κ, m ≥ 0`. -/
theorem ldhoOmega0_sq {κ m : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m) : ldhoOmega0 κ m ^ 2 = κ / m := by
  rw [ldhoOmega0_apply, Real.sq_sqrt (div_nonneg hκ hm)]

private lemma two_mul_ldhoOmega0_mul_mass {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    2 * (ldhoOmega0 κ m * m) = ldhoCritFriction m κ := by
  rw [ldhoOmega0_apply, ldhoCritFriction_apply]
  conv_lhs => arg 2; arg 2; rw [← Real.sqrt_sq hm.le]
  rw [← Real.sqrt_mul (div_nonneg hκ.le hm.le)]
  congr 2
  field_simp [hm.ne']

/-- Underdamping criterion equivalence: `γ < γ_crit` holds if and only if `1 / 2 < ω₀ τ_c`. -/
theorem ldho_underdamped_iff {m κ γ : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hγ : 0 < γ) :
    γ < ldhoCritFriction m κ ↔ 1 / 2 < ldhoOmega0 κ m * ldhoTauC m γ := by
  rw [← two_mul_ldhoOmega0_mul_mass hm hκ, ldhoTauC_apply,
    show ldhoOmega0 κ m * (m / γ) = (ldhoOmega0 κ m * m) / γ by ring,
    div_lt_div_iff₀ zero_lt_two hγ]
  constructor <;> intro h <;> linarith

/-- Critical-damping criterion equivalence: `γ = γ_crit` holds if and only if `ω₀ τ_c = 1 / 2`. -/
theorem ldho_critDamped_iff {m κ γ : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hγ : 0 < γ) :
    γ = ldhoCritFriction m κ ↔ ldhoOmega0 κ m * ldhoTauC m γ = 1 / 2 := by
  rw [← two_mul_ldhoOmega0_mul_mass hm hκ, ldhoTauC_apply,
    show ldhoOmega0 κ m * (m / γ) = (ldhoOmega0 κ m * m) / γ by ring,
    div_eq_div_iff hγ.ne' two_ne_zero]
  constructor <;> intro h <;> linarith

/-- Overdamping criterion equivalence: `γ_crit < γ` holds if and only if `ω₀ τ_c < 1 / 2`. -/
theorem ldho_overdamped_iff {m κ γ : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hγ : 0 < γ) :
    ldhoCritFriction m κ < γ ↔ ldhoOmega0 κ m * ldhoTauC m γ < 1 / 2 := by
  rw [← two_mul_ldhoOmega0_mul_mass hm hκ, ldhoTauC_apply,
    show ldhoOmega0 κ m * (m / γ) = (ldhoOmega0 κ m * m) / γ by ring,
    div_lt_div_iff₀ hγ zero_lt_two]
  constructor <;> intro h <;> linarith

/-- In the underdamped regime `1 / 2 < ω₀ τ_c` with `τ_c > 0`, the damped frequency `ω_d` is
strictly positive. -/
theorem ldhoOmegaD_pos_of_underdamped {ω₀ τc : ℝ} (hτc : 0 < τc) (h : 1 / 2 < ω₀ * τc) :
    0 < ldhoOmegaD ω₀ τc := by
  have hsq : 1 / 4 < ω₀ ^ 2 * τc ^ 2 := by nlinarith
  have hsub : 0 < ω₀ ^ 2 - 1 / (4 * τc ^ 2) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  rw [ldhoOmegaD_def, abs_of_pos hsub]
  exact Real.sqrt_pos.mpr hsub

/-- Squared damped natural frequency `ω_d² = ω₀² - 1 / (4 τ_c²)` in the underdamped regime. -/
theorem ldhoOmegaD_sq_of_underdamped {ω₀ τc : ℝ} (hτc : 0 < τc) (h : 1 / 2 < ω₀ * τc) :
    ldhoOmegaD ω₀ τc ^ 2 = ω₀ ^ 2 - 1 / (4 * τc ^ 2) := by
  have hsq : 1 / 4 < ω₀ ^ 2 * τc ^ 2 := by nlinarith
  have hsub : 0 ≤ ω₀ ^ 2 - 1 / (4 * τc ^ 2) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  rw [ldhoOmegaD_def, abs_of_nonneg hsub, Real.sq_sqrt hsub]

/-- At critical damping `ω₀ τ_c = 1 / 2`, the damped frequency `ω_d` vanishes. -/
theorem ldhoOmegaD_eq_zero_of_crit {ω₀ τc : ℝ} (h : ω₀ * τc = 1 / 2) :
    ldhoOmegaD ω₀ τc = 0 := by
  have hτc : τc ≠ 0 := right_ne_zero_of_mul (by rw [h]; norm_num)
  have hsub : ω₀ ^ 2 - 1 / (4 * τc ^ 2) = 0 := by
    field_simp [hτc]
    nlinarith [h]
  rw [ldhoOmegaD_def, hsub, abs_zero, Real.sqrt_zero]

/-- Squared imaginary-frequency modulus `|ω_d|² = 1 / (4 τ_c²) - ω₀²` in the overdamped regime. -/
theorem ldhoOmegaD_sq_of_overdamped {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) : ldhoOmegaD ω₀ τc ^ 2 = 1 / (4 * τc ^ 2) - ω₀ ^ 2 := by
  have hprod_nn : 0 < ω₀ * τc := mul_pos hω₀ hτc
  have hsq : ω₀ ^ 2 * τc ^ 2 < 1 / 4 := by nlinarith
  have hsub : ω₀ ^ 2 - 1 / (4 * τc ^ 2) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    linarith
  rw [ldhoOmegaD_def, abs_of_nonpos hsub, Real.sq_sqrt (by linarith)]
  ring

/-- Dimensionless overdamped identity `2 τ_c |ω_d| = √(1 - (2 ω₀ τ_c)²)` for `0 < ω₀`, `0 < τ_c`,
and `ω₀ τ_c < 1 / 2`. -/
theorem two_mul_tauC_mul_ldhoOmegaD_eq_sqrt {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) :
    2 * τc * ldhoOmegaD ω₀ τc = √(1 - (2 * ω₀ * τc) ^ 2) := by
  have hsq := ldhoOmegaD_sq_of_overdamped hω₀ hτc h
  have hnn : 0 ≤ 2 * τc * ldhoOmegaD ω₀ τc := by
    rw [ldhoOmegaD_def]
    positivity
  rw [← Real.sqrt_sq hnn]
  congr 1
  calc (2 * τc * ldhoOmegaD ω₀ τc) ^ 2
      = 4 * τc ^ 2 * ldhoOmegaD ω₀ τc ^ 2 := by ring
    _ = 4 * τc ^ 2 * (1 / (4 * τc ^ 2) - ω₀ ^ 2) := by rw [hsq]
    _ = 1 - (2 * ω₀ * τc) ^ 2 := by field_simp [hτc.ne']; ring

/-- Strict positivity `0 < 2 τ_c |ω_d|` in the overdamped regime. -/
theorem two_mul_tauC_mul_ldhoOmegaD_pos {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) : 0 < 2 * τc * ldhoOmegaD ω₀ τc := by
  rw [two_mul_tauC_mul_ldhoOmegaD_eq_sqrt hω₀ hτc h, Real.sqrt_pos]
  have hprod : 0 < ω₀ * τc := mul_pos hω₀ hτc
  nlinarith

/-- Strict upper bound `2 τ_c |ω_d| < 1` in the overdamped regime. -/
theorem two_mul_tauC_mul_ldhoOmegaD_lt_one {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) : 2 * τc * ldhoOmegaD ω₀ τc < 1 := by
  rw [two_mul_tauC_mul_ldhoOmegaD_eq_sqrt hω₀ hτc h]
  have hprod : 0 < 2 * ω₀ * τc := by positivity
  have hsub_nn : 0 ≤ 1 - (2 * ω₀ * τc) ^ 2 := by nlinarith
  conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt hsub_nn (by nlinarith)

/-- Strict positivity of the fast relaxation time `τ_f` in the overdamped regime. -/
theorem ldhoTauFast_pos {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) :
    0 < ldhoTauFast ω₀ τc := by
  have hd := two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h
  rw [ldhoTauFast_apply]
  exact div_pos (by positivity) (by linarith)

/-- Strict positivity of the slow relaxation time `τ_s` in the overdamped regime. -/
theorem ldhoTauSlow_pos {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) :
    0 < ldhoTauSlow ω₀ τc := by
  have hd := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  rw [ldhoTauSlow_apply]
  exact div_pos (by positivity) (by linarith)

/-- Ordering `τ_f < τ_s` between fast and slow overdamped relaxation times. -/
theorem ldhoTauFast_lt_ldhoTauSlow {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) : ldhoTauFast ω₀ τc < ldhoTauSlow ω₀ τc := by
  have hp := two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  rw [ldhoTauFast_apply, ldhoTauSlow_apply]
  exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- Sum of inverse fast and slow relaxation rates: `1 / τ_f + 1 / τ_s = 1 / τ_c`. -/
theorem inv_ldhoTauFast_add_inv_ldhoTauSlow (ω₀ τc : ℝ) :
    1 / ldhoTauFast ω₀ τc + 1 / ldhoTauSlow ω₀ τc = 1 / τc := by
  rw [ldhoTauFast_apply, ldhoTauSlow_apply, one_div_div, one_div_div, ← add_div]
  ring_nf

/-- Product of inverse fast and slow relaxation rates in the overdamped regime:
`1 / (τ_f τ_s) = ω₀²`. -/
theorem inv_ldhoTauFast_mul_ldhoTauSlow {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) :
    1 / (ldhoTauFast ω₀ τc * ldhoTauSlow ω₀ τc) = ω₀ ^ 2 := by
  have hsq := ldhoOmegaD_sq_of_overdamped hω₀ hτc h
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  have hp := two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h
  have h1 : 1 + 2 * τc * ldhoOmegaD ω₀ τc ≠ 0 := by linarith
  have h2 : 1 - 2 * τc * ldhoOmegaD ω₀ τc ≠ 0 := by linarith
  rw [ldhoTauFast_apply, ldhoTauSlow_apply]
  calc 1 / ((2 * τc / (1 + 2 * τc * ldhoOmegaD ω₀ τc)) *
          (2 * τc / (1 - 2 * τc * ldhoOmegaD ω₀ τc)))
      = (1 - 4 * τc ^ 2 * ldhoOmegaD ω₀ τc ^ 2) / (4 * τc ^ 2) := by
          field_simp [hτc.ne', h1, h2]; ring
    _ = (1 - 4 * τc ^ 2 * (1 / (4 * τc ^ 2) - ω₀ ^ 2)) / (4 * τc ^ 2) := by rw [hsq]
    _ = ω₀ ^ 2 := by field_simp [hτc.ne']; ring

/-- Electrical RLC circuit substitution `m ↦ L`, `κ ↦ 1 / C_cap` for the natural frequency:
`ω₀ = 1 / √(L C_cap)`. -/
theorem ldhoOmega0_rlc (L C_cap : ℝ) : ldhoOmega0 (1 / C_cap) L = 1 / √(L * C_cap) := by
  rw [ldhoOmega0_apply, div_div, mul_comm C_cap L, one_div, one_div, Real.sqrt_inv]

/-- Electrical RLC circuit substitution `m ↦ L`, `γ ↦ R` for the damping time: `τ_c = L / R`. -/
theorem ldhoTauC_rlc (L R : ℝ) : ldhoTauC L R = L / R := by
  rw [ldhoTauC_apply]

/-! ### 2. Mean ODE, Derivative Covariance, and Bilinear Sample-Path LDHO Operator -/

/-- Sample-path second-order linear damped harmonic oscillator differential operator
`(d² / dt² + (1 / τ_c) d / dt + ω₀²) Z(t)` evaluated via mean-square derivatives in `L²(P)`. -/
def ldhoSampleOp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ω₀ τc : ℝ)
    (Z : ℝ → Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  msDeriv P Z 2 t + (1 / τc) • msDeriv P Z 1 t + (ω₀ ^ 2) • msDeriv P Z 0 t

theorem ldhoSampleOp_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ω₀ τc : ℝ)
    (Z : ℝ → Ω → ℝ) :
    ldhoSampleOp P ω₀ τc Z =
      fun t ↦ msDeriv P Z 2 t + (1 / τc) • msDeriv P Z 1 t + (ω₀ ^ 2) • msDeriv P Z 0 t := by
  rfl

@[simp]
theorem ldhoSampleOp_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ω₀ τc : ℝ)
    (Z : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ldhoSampleOp P ω₀ τc Z t ω =
      msDeriv P Z 2 t ω + (1 / τc) * msDeriv P Z 1 t ω + ω₀ ^ 2 * msDeriv P Z 0 t ω := by
  rfl

/-- Square-integrability `MemLp (ldhoSampleOp P ω₀ τc Z t) 2 P` at every time `t : ℝ`. -/
theorem memLp_ldhoSampleOp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ω₀ τc : ℝ)
    (Z : ℝ → Ω → ℝ) (t : ℝ) : MemLp (ldhoSampleOp P ω₀ τc Z t) 2 P :=
  ((memLp_msDeriv P Z 2 t).add ((memLp_msDeriv P Z 1 t).const_smul (1 / τc))).add
    ((memLp_msDeriv P Z 0 t).const_smul (ω₀ ^ 2))

/-- Mean-square `C²` regularity implies classical `C²` regularity of the expectation trajectory
`t ↦ ∫ ω, Z t ω ∂P` on any finite measure space. -/
theorem contDiff_ldhoMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℝ → Ω → ℝ} (hZ : IsMSContDiff P 2 Z) :
    ContDiff ℝ 2 (fun t : ℝ ↦ ∫ ω, Z t ω ∂P) :=
  hZ.contDiff_integral

/-- Commutation of expectation with `ldhoSampleOp` for any `C²` mean-square differentiable
process `Z` on a finite measure space. -/
theorem ldhoMean_ode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℝ → Ω → ℝ} (hZ : IsMSContDiff P 2 Z) (ω₀ τc t : ℝ) :
    ∫ ω, ldhoSampleOp P ω₀ τc Z t ω ∂P =
      iteratedDeriv 2 (fun s ↦ ∫ ω, Z s ω ∂P) t +
        (1 / τc) * deriv (fun s ↦ ∫ ω, Z s ω ∂P) t +
        ω₀ ^ 2 * ∫ ω, Z t ω ∂P := by
  have h2 : Integrable (msDeriv P Z 2 t) P := (memLp_msDeriv P Z 2 t).integrable one_le_two
  have h1s : Integrable (fun ω ↦ (1 / τc) * msDeriv P Z 1 t ω) P :=
    ((memLp_msDeriv P Z 1 t).integrable one_le_two).const_mul (1 / τc)
  have h0s : Integrable (fun ω ↦ ω₀ ^ 2 * msDeriv P Z 0 t ω) P :=
    ((memLp_msDeriv P Z 0 t).integrable one_le_two).const_mul (ω₀ ^ 2)
  have h21 : Integrable (fun ω ↦ msDeriv P Z 2 t ω + (1 / τc) * msDeriv P Z 1 t ω) P :=
    h2.add h1s
  simp only [ldhoSampleOp_apply]
  rw [integral_add h21 h0s, integral_add h2 h1s, integral_const_mul, integral_const_mul,
    ← hZ.iteratedDeriv_integral (k := 2) le_rfl t,
    ← hZ.iteratedDeriv_integral (k := 1) (by norm_num) t, iteratedDeriv_one,
    integral_congr_ae (hZ.msDeriv_zero_ae_eq t)]

/-- Homogeneous expectation ODE: if `ldhoSampleOp P ω₀ τc Z t` has zero expectation at time `t`,
then `z̄(s) = ∫ ω, Z s ω ∂P` satisfies `z̄''(t) + (1 / τ_c) z̄'(t) + ω₀² z̄(t) = 0`. -/
theorem ldhoMean_ode_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : ℝ → Ω → ℝ} (hZ : IsMSContDiff P 2 Z) {ω₀ τc t : ℝ}
    (hmean : ∫ ω, ldhoSampleOp P ω₀ τc Z t ω ∂P = 0) :
    iteratedDeriv 2 (fun s ↦ ∫ ω, Z s ω ∂P) t +
      (1 / τc) * deriv (fun s ↦ ∫ ω, Z s ω ∂P) t +
      ω₀ ^ 2 * ∫ ω, Z t ω ∂P = 0 := by
  rw [← ldhoMean_ode hZ ω₀ τc t, hmean]

/-- Underdamped homogeneous mean displacement trajectory
`z̄(t) = A exp(-t / (2 τ_c)) sin(ω_d t + φ₀)`. -/
def ldhoHomogeneousSol (A τc ωd φ₀ t : ℝ) : ℝ :=
  A * Real.exp (-t / (2 * τc)) * Real.sin (ωd * t + φ₀)

theorem ldhoHomogeneousSol_def (A τc ωd φ₀ : ℝ) :
    ldhoHomogeneousSol A τc ωd φ₀ =
      fun t ↦ A * Real.exp (-t / (2 * τc)) * Real.sin (ωd * t + φ₀) := by rfl

@[simp]
theorem ldhoHomogeneousSol_apply (A τc ωd φ₀ t : ℝ) :
    ldhoHomogeneousSol A τc ωd φ₀ t =
      A * Real.exp (-t / (2 * τc)) * Real.sin (ωd * t + φ₀) := by rfl

/-- In the underdamped regime `0 < τ_c` and `1 / 2 < ω₀ τ_c`, the damped harmonic function
`z̄(t) = A exp(-t / (2 τ_c)) sin(ω_d t + φ₀)` solves the homogeneous mean ODE
`z̄''(t) + (1 / τ_c) z̄'(t) + ω₀² z̄(t) = 0` for all `t : ℝ`. -/
theorem ldhoHomogeneousSol_ode {ω₀ τc : ℝ} (hτc : 0 < τc) (h : 1 / 2 < ω₀ * τc)
    (A φ₀ t : ℝ) :
    iteratedDeriv 2 (ldhoHomogeneousSol A τc (ldhoOmegaD ω₀ τc) φ₀) t +
      (1 / τc) * deriv (ldhoHomogeneousSol A τc (ldhoOmegaD ω₀ τc) φ₀) t +
      ω₀ ^ 2 * ldhoHomogeneousSol A τc (ldhoOmegaD ω₀ τc) φ₀ t = 0 := by
  set ωd := ldhoOmegaD ω₀ τc
  have hexp (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / (2 * τc)))
      (Real.exp (-s / (2 * τc)) * (-1 / (2 * τc))) s := by
    simpa [neg_div] using (((hasDerivAt_id s).neg).div_const (2 * τc)).exp
  have hsin (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.sin (ωd * u + φ₀))
      (Real.cos (ωd * s + φ₀) * ωd) s := by
    simpa using (((hasDerivAt_id s).const_mul ωd).add_const φ₀).sin
  have hcos (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.cos (ωd * u + φ₀))
      (-Real.sin (ωd * s + φ₀) * ωd) s := by
    simpa [neg_mul] using (((hasDerivAt_id s).const_mul ωd).add_const φ₀).cos
  have hd1 (s : ℝ) : HasDerivAt (ldhoHomogeneousSol A τc ωd φ₀)
      (A * (Real.exp (-s / (2 * τc)) * (-1 / (2 * τc)) * Real.sin (ωd * s + φ₀) +
        Real.exp (-s / (2 * τc)) * (Real.cos (ωd * s + φ₀) * ωd))) s := by
    rw [ldhoHomogeneousSol_def]
    simpa [mul_assoc, mul_add] using ((hexp s).mul (hsin s)).const_mul A
  have hderiv1 : deriv (ldhoHomogeneousSol A τc ωd φ₀) = fun s ↦
      A * (Real.exp (-s / (2 * τc)) * (-1 / (2 * τc)) * Real.sin (ωd * s + φ₀) +
        Real.exp (-s / (2 * τc)) * (Real.cos (ωd * s + φ₀) * ωd)) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv (ldhoHomogeneousSol A τc ωd φ₀))
      (A * (((Real.exp (-t / (2 * τc)) * (-1 / (2 * τc))) * (-1 / (2 * τc)) *
            Real.sin (ωd * t + φ₀) +
          Real.exp (-t / (2 * τc)) * (-1 / (2 * τc)) * (Real.cos (ωd * t + φ₀) * ωd)) +
        ((Real.exp (-t / (2 * τc)) * (-1 / (2 * τc))) * (Real.cos (ωd * t + φ₀) * ωd) +
          Real.exp (-t / (2 * τc)) * (-Real.sin (ωd * t + φ₀) * ωd * ωd)))) t := by
    rw [hderiv1]
    exact ((((hexp t).mul_const (-1 / (2 * τc))).mul (hsin t)).add
      ((hexp t).mul ((hcos t).mul_const ωd))).const_mul A
  have hsq : ωd ^ 2 = ω₀ ^ 2 - 1 / (4 * τc ^ 2) := ldhoOmegaD_sq_of_underdamped hτc h
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv,
    (hd1 t).deriv, ldhoHomogeneousSol_apply]
  have hω₀2 : ω₀ ^ 2 = ωd ^ 2 + 1 / (4 * τc ^ 2) := by linarith
  rw [hω₀2]; field_simp [hτc.ne']; ring

/-- Lyapunov uniqueness of zero initial conditions for the homogeneous LDHO mean equation across
all damping regimes: if `m : ℝ → ℝ` is `C²`, `0 < ω₀`, `0 < τ_c`,
`m''(s) + (1 / τ_c) m'(s) + ω₀² m(s) = 0` for all `s`, and `m(0) = m'(0) = 0`, then `m(t) = 0`
for all `t ≥ 0`. -/
theorem eq_zero_of_ldhoMean_ode {m : ℝ → ℝ} {ω₀ τc : ℝ} (hm : ContDiff ℝ 2 m)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (hode : ∀ s : ℝ, iteratedDeriv 2 m s + (1 / τc) * deriv m s + ω₀ ^ 2 * m s = 0)
    (hm0 : m 0 = 0) (hdm0 : deriv m 0 = 0) {t : ℝ} (ht : 0 ≤ t) : m t = 0 := by
  have hm_diff : Differentiable ℝ m := by
    simpa only [iteratedDeriv_zero] using hm.differentiable_iteratedDeriv 0 (by norm_num)
  have hdm_diff : Differentiable ℝ (deriv m) := by
    simpa only [iteratedDeriv_one] using hm.differentiable_iteratedDeriv 1 (by norm_num)
  let E : ℝ → ℝ := fun s ↦ deriv m s * deriv m s + ω₀ ^ 2 * (m s * m s)
  have hE_hasDeriv (s : ℝ) : HasDerivAt E (-(2 / τc) * deriv m s ^ 2) s := by
    have hd2 : HasDerivAt (deriv m) (iteratedDeriv 2 m s) s := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdm_diff s).hasDerivAt
    have hd1 : HasDerivAt m (deriv m s) s := (hm_diff s).hasDerivAt
    convert (hd2.mul hd2).add ((hd1.mul hd1).const_mul (ω₀ ^ 2)) using 1
    have hdd : iteratedDeriv 2 m s = -(1 / τc) * deriv m s - ω₀ ^ 2 * m s := by
      linarith [hode s]
    rw [hdd]; ring
  have hanti : Antitone E := antitone_of_deriv_nonpos (fun s ↦ (hE_hasDeriv s).differentiableAt)
    fun s ↦ by
      rw [(hE_hasDeriv s).deriv]
      nlinarith [sq_nonneg (deriv m s), div_pos zero_lt_two hτc]
  have hEt : E t ≤ 0 := (hanti ht).trans_eq (by simp [E, hm0, hdm0])
  have hm_le : ω₀ ^ 2 * (m t * m t) ≤ 0 := by
    dsimp [E] at hEt; linarith [mul_self_nonneg (deriv m t)]
  exact mul_self_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hm_le (sq_pos_of_pos hω₀)) (mul_self_nonneg _))

/-- Covariance of mean-square derivatives of orders `k` and `l` for a weakly stationary real
stochastic process `Z` of mean-square smoothness `n ≥ max k l`:
`cov[Z^{(k)}(t), Z^{(l)}(t')] = (-1)^l C^{(k + l)}(t - t')`. -/
theorem ldho_msDeriv_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} {μ : ℝ} {C : ℝ → ℝ}
    (hZ : IsWeaklyStationaryReal P Z μ C) {n : ℕ∞} (hDiff : IsMSContDiff P n Z)
    {k l : ℕ} (hkl : (max k l : ℕ∞) ≤ n) (t t' : ℝ) :
    cov[msDeriv P Z k t, msDeriv P Z l t'; P] =
      (-1 : ℝ) ^ l * iteratedDeriv (k + l) C (t - t') :=
  hZ.covariance_msDeriv_eq hDiff hkl t t'

/-- Cross-moment of mean-square derivatives of orders `k` and `l` for a centered (`μ = 0`) weakly
stationary real stochastic process `Z` of mean-square smoothness `n ≥ max k l`:
`∫ ω, Z^{(k)}(t, ω) Z^{(l)}(t', ω) ∂P = (-1)^l C^{(k + l)}(t - t')`. -/
theorem ldho_msDeriv_mul_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} {C : ℝ → ℝ}
    (hZ : IsWeaklyStationaryReal P Z 0 C) {n : ℕ∞} (hDiff : IsMSContDiff P n Z)
    {k l : ℕ} (hkl : (max k l : ℕ∞) ≤ n) (t t' : ℝ) :
    ∫ ω, msDeriv P Z k t ω * msDeriv P Z l t' ω ∂P =
      (-1 : ℝ) ^ l * iteratedDeriv (k + l) C (t - t') :=
  hZ.integral_msDeriv_mul_msDeriv_eq hDiff hkl (Or.inl rfl) t t'

/-- Nine-term pointwise product expansion of `ldhoSampleOp P ω₀ τc Z t ω` and
`ldhoSampleOp P ω₀ τc Z t' ω` across derivative orders `(k, l) ∈ {0, 1, 2}²`. -/
theorem ldhoSampleOp_mul_ldhoSampleOp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ω₀ τc : ℝ) (Z : ℝ → Ω → ℝ) (t t' : ℝ) (ω : Ω) :
    ldhoSampleOp P ω₀ τc Z t ω * ldhoSampleOp P ω₀ τc Z t' ω =
      msDeriv P Z 2 t ω * msDeriv P Z 2 t' ω +
        (1 / τc) * (msDeriv P Z 2 t ω * msDeriv P Z 1 t' ω) +
        ω₀ ^ 2 * (msDeriv P Z 2 t ω * msDeriv P Z 0 t' ω) +
        (1 / τc) * (msDeriv P Z 1 t ω * msDeriv P Z 2 t' ω) +
        (1 / τc ^ 2) * (msDeriv P Z 1 t ω * msDeriv P Z 1 t' ω) +
        (ω₀ ^ 2 / τc) * (msDeriv P Z 1 t ω * msDeriv P Z 0 t' ω) +
        ω₀ ^ 2 * (msDeriv P Z 0 t ω * msDeriv P Z 2 t' ω) +
        (ω₀ ^ 2 / τc) * (msDeriv P Z 0 t ω * msDeriv P Z 1 t' ω) +
        ω₀ ^ 4 * (msDeriv P Z 0 t ω * msDeriv P Z 0 t' ω) := by
  simp only [ldhoSampleOp_apply]; ring

private lemma integrable_fun_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω + g ω) P := hf.add hg

/-- Cancellation of the `(2, 1) + (1, 2)` and `(1, 0) + (0, 1)` cross-derivative terms in the
9-term expectation of `ldhoSampleOp P ω₀ τc Z t * ldhoSampleOp P ω₀ τc Z t'` for a centered
weakly stationary `C²` process. -/
theorem expectation_mul_ldhoSampleOp_eq_reduced {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} {C : ℝ → ℝ}
    (hZ : IsWeaklyStationaryReal P Z 0 C) (hDiff : IsMSContDiff P 2 Z)
    (ω₀ τc t t' : ℝ) :
    ∫ ω, ldhoSampleOp P ω₀ τc Z t ω * ldhoSampleOp P ω₀ τc Z t' ω ∂P =
      (∫ ω, msDeriv P Z 2 t ω * msDeriv P Z 2 t' ω ∂P) +
        ω₀ ^ 2 * ((∫ ω, msDeriv P Z 2 t ω * msDeriv P Z 0 t' ω ∂P) +
          ∫ ω, msDeriv P Z 0 t ω * msDeriv P Z 2 t' ω ∂P) +
        (1 / τc ^ 2) * (∫ ω, msDeriv P Z 1 t ω * msDeriv P Z 1 t' ω ∂P) +
        ω₀ ^ 4 * (∫ ω, msDeriv P Z 0 t ω * msDeriv P Z 0 t' ω ∂P) := by
  let p (k l : ℕ) : Ω → ℝ := fun ω ↦ msDeriv P Z k t ω * msDeriv P Z l t' ω
  have hi (k l : ℕ) : Integrable (p k l) P :=
    (memLp_msDeriv P Z k t).integrable_mul (memLp_msDeriv P Z l t')
  have h1 := integrable_fun_add (hi 2 0) (hi 0 2)
  have h2 := integrable_fun_add (hi 2 1) (hi 1 2)
  have h3 := integrable_fun_add (hi 1 0) (hi 0 1)
  have h4 := integrable_fun_add (hi 2 2) (h1.const_mul (ω₀ ^ 2))
  have h5 := integrable_fun_add ((hi 1 1).const_mul (1 / τc ^ 2)) ((hi 0 0).const_mul (ω₀ ^ 4))
  have h6 := integrable_fun_add (h2.const_mul (1 / τc)) (h3.const_mul (ω₀ ^ 2 / τc))
  have hpt : (fun ω ↦ ldhoSampleOp P ω₀ τc Z t ω * ldhoSampleOp P ω₀ τc Z t' ω) =
      fun ω ↦ (p 2 2 ω + ω₀ ^ 2 * (p 2 0 ω + p 0 2 ω)) +
        ((1 / τc ^ 2) * p 1 1 ω + ω₀ ^ 4 * p 0 0 ω) +
        ((1 / τc) * (p 2 1 ω + p 1 2 ω) + (ω₀ ^ 2 / τc) * (p 1 0 ω + p 0 1 ω)) := by
    ext ω; dsimp [p]; rw [ldhoSampleOp_mul_ldhoSampleOp]; ring
  rw [hpt, integral_add (integrable_fun_add h4 h5) h6, integral_add h4 h5,
    integral_add (hi 2 2) (h1.const_mul _),
    integral_add ((hi 1 1).const_mul _) ((hi 0 0).const_mul _),
    integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add (hi 2 0) (hi 0 2),
    integral_add (hi 2 1) (hi 1 2), integral_add (hi 1 0) (hi 0 1)]
  dsimp only [p]
  have h21 : (∫ ω, msDeriv P Z 2 t ω * msDeriv P Z 1 t' ω ∂P) +
      (∫ ω, msDeriv P Z 1 t ω * msDeriv P Z 2 t' ω ∂P) = 0 := by
    rw [ldho_msDeriv_mul_expectation hZ hDiff (by norm_num),
      ldho_msDeriv_mul_expectation hZ hDiff (by norm_num)]; ring
  have h10 : (∫ ω, msDeriv P Z 1 t ω * msDeriv P Z 0 t' ω ∂P) +
      (∫ ω, msDeriv P Z 0 t ω * msDeriv P Z 1 t' ω ∂P) = 0 := by
    rw [ldho_msDeriv_mul_expectation hZ hDiff (by norm_num),
      ldho_msDeriv_mul_expectation hZ hDiff (by norm_num)]; ring
  linear_combination (1 / τc) * h21 + (ω₀ ^ 2 / τc) * h10

/-- Bilinear covariance expansion of `ldhoSampleOp` at times `t` and `t'` for any weakly
stationary `C²` mean-square differentiable process `Z`:
`cov[ℒ Z(t), ℒ Z(t')] = C''''(t - t') + (2 ω₀² - 1 / τ_c²) C''(t - t') + ω₀⁴ C(t - t')`. -/
theorem covariance_ldhoSampleOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} {μ : ℝ} {C : ℝ → ℝ}
    (hZ : IsWeaklyStationaryReal P Z μ C) (hDiff : IsMSContDiff P 2 Z)
    (ω₀ τc t t' : ℝ) :
    cov[ldhoSampleOp P ω₀ τc Z t, ldhoSampleOp P ω₀ τc Z t'; P] =
      iteratedDeriv 4 C (t - t') + (2 * ω₀ ^ 2 - 1 / τc ^ 2) * iteratedDeriv 2 C (t - t') +
        ω₀ ^ 4 * C (t - t') := by
  have hm (k : ℕ) (s : ℝ) : MemLp (msDeriv P Z k s) 2 P := memLp_msDeriv P Z k s
  have hm1 (s : ℝ) : MemLp ((1 / τc) • msDeriv P Z 1 s) 2 P := (hm 1 s).const_smul _
  have hm0 (s : ℝ) : MemLp ((ω₀ ^ 2) • msDeriv P Z 0 s) 2 P := (hm 0 s).const_smul _
  have hmr : MemLp (ldhoSampleOp P ω₀ τc Z t') 2 P := memLp_ldhoSampleOp P ω₀ τc Z t'
  have hexp (u : Ω → ℝ) (hu : MemLp u 2 P) :
      cov[u, ldhoSampleOp P ω₀ τc Z t'; P] =
        cov[u, msDeriv P Z 2 t'; P] + (1 / τc) * cov[u, msDeriv P Z 1 t'; P] +
          ω₀ ^ 2 * cov[u, msDeriv P Z 0 t'; P] := by
    rw [ldhoSampleOp_def, covariance_add_right hu ((hm 2 t').add (hm1 t')) (hm0 t'),
      covariance_add_right hu (hm 2 t') (hm1 t'), covariance_smul_right, covariance_smul_right]
  rw [congrFun (ldhoSampleOp_def P ω₀ τc Z) t,
    covariance_add_left ((hm 2 t).add (hm1 t)) (hm0 t) hmr,
    covariance_add_left (hm 2 t) (hm1 t) hmr, covariance_smul_left, covariance_smul_left,
    hexp _ (hm 2 t), hexp _ (hm 1 t), hexp _ (hm 0 t)]
  repeat rw [ldho_msDeriv_covariance hZ hDiff (by norm_num) t t']
  simp only [Nat.reduceAdd, iteratedDeriv_zero]
  ring

/-- Second-moment expansion of `ldhoSampleOp P ω₀ τc Z t * ldhoSampleOp P ω₀ τc Z t'` for a
centered (`μ = 0`) weakly stationary `C²` mean-square differentiable process `Z`. -/
theorem expectation_mul_ldhoSampleOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} {C : ℝ → ℝ}
    (hZ : IsWeaklyStationaryReal P Z 0 C) (hDiff : IsMSContDiff P 2 Z)
    (ω₀ τc t t' : ℝ) :
    ∫ ω, ldhoSampleOp P ω₀ τc Z t ω * ldhoSampleOp P ω₀ τc Z t' ω ∂P =
      iteratedDeriv 4 C (t - t') + (2 * ω₀ ^ 2 - 1 / τc ^ 2) * iteratedDeriv 2 C (t - t') +
        ω₀ ^ 4 * C (t - t') := by
  rw [expectation_mul_ldhoSampleOp_eq_reduced hZ hDiff ω₀ τc t t']
  repeat rw [ldho_msDeriv_mul_expectation hZ hDiff (by norm_num) t t']
  simp only [Nat.reduceAdd, iteratedDeriv_zero]
  ring

/-! ### 3. Fourth-Order Generative Operator, Spectral Density, and Bochner Admissibility -/

/-- Even-order generative ODE coefficients `c₀ = ω₀⁴`, `c₁ = 2 ω₀² - 1 / τ_c²`, `c₂ = 1`
for the fourth-order temporal LDHO covariance differential equation. -/
def ldhoODECoeffs (ω₀ τc : ℝ) : ℕ → ℝ
  | 0 => ω₀ ^ 4
  | 1 => 2 * ω₀ ^ 2 - 1 / τc ^ 2
  | 2 => 1
  | _ + 3 => 0

@[simp] theorem ldhoODECoeffs_zero (ω₀ τc : ℝ) : ldhoODECoeffs ω₀ τc 0 = ω₀ ^ 4 := by rfl

@[simp]
theorem ldhoODECoeffs_one (ω₀ τc : ℝ) : ldhoODECoeffs ω₀ τc 1 = 2 * ω₀ ^ 2 - 1 / τc ^ 2 := by rfl

@[simp] theorem ldhoODECoeffs_two (ω₀ τc : ℝ) : ldhoODECoeffs ω₀ τc 2 = 1 := by rfl

@[simp] theorem ldhoODECoeffs_add_three (ω₀ τc : ℝ) (n : ℕ) :
    ldhoODECoeffs ω₀ τc (n + 3) = 0 := by rfl

/-- Evaluation of `evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc)` as the fourth-order biharmonic
temporal LDHO covariance differential operator. -/
theorem evenGenerativeODEOp_ldhoODECoeffs (ω₀ τc : ℝ) (C : ℝ → ℝ) (τ : ℝ) :
    evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) C τ =
      iteratedDeriv 4 C τ + (2 * ω₀ ^ 2 - 1 / τc ^ 2) * iteratedDeriv 2 C τ + ω₀ ^ 4 * C τ := by
  rw [evenGenerativeODEOp_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, mul_zero,
    iteratedDeriv_zero, ldhoODECoeffs_zero, zero_add, Nat.reduceMul, ldhoODECoeffs_one,
    ldhoODECoeffs_two, one_mul]
  ring

/-- Identification of the sample-path LDHO operator covariance with `evenGenerativeODEOp 2`
applied to the lag covariance `C` at `t - t'`. -/
theorem covariance_ldhoSampleOp_eq_evenGenerativeODEOp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} {μ : ℝ} {C : ℝ → ℝ}
    (hZ : IsWeaklyStationaryReal P Z μ C) (hDiff : IsMSContDiff P 2 Z)
    (ω₀ τc t t' : ℝ) :
    cov[ldhoSampleOp P ω₀ τc Z t, ldhoSampleOp P ω₀ τc Z t'; P] =
      evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) C (t - t') := by
  rw [covariance_ldhoSampleOp hZ hDiff, evenGenerativeODEOp_ldhoODECoeffs]

/-- Expansion of the fourth-order characteristic polynomial `evenCharPoly 2 (ldhoODECoeffs ω₀ τc)`.
-/
theorem evenCharPoly_ldhoODECoeffs (ω₀ τc ω : ℝ) :
    evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω =
      ω ^ 4 - (2 * ω₀ ^ 2 - 1 / τc ^ 2) * ω ^ 2 + ω₀ ^ 4 := by
  rw [evenCharPoly_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
    ldhoODECoeffs_zero, mul_zero, mul_one, zero_add, pow_one, ldhoODECoeffs_one, Nat.reduceMul,
    even_two, Even.neg_pow, ldhoODECoeffs_two]
  ring

/-- Factorization of `τ_c² Π(ω)` into the sum of squares `τ_c² (ω² - ω₀²)² + ω²` for `τ_c ≠ 0`. -/
theorem tauC_sq_mul_evenCharPoly_ldhoODECoeffs {τc : ℝ} (hτc : τc ≠ 0) (ω₀ ω : ℝ) :
    τc ^ 2 * evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω =
      τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2 := by
  rw [evenCharPoly_ldhoODECoeffs]
  field_simp [hτc]
  ring

/-- Strict positivity of the LDHO spectral denominator `τ_c² (ω² - ω₀²)² + ω²` across all `ω : ℝ`
for `0 < ω₀` and `0 < τ_c`. -/
theorem ldhoSpectralDenom_pos {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (ω : ℝ) :
    0 < τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2 := by
  rcases eq_or_ne ω 0 with rfl | hω
  · have : 0 < τc ^ 2 * ω₀ ^ 4 := by positivity
    nlinarith
  · have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    have hnn : 0 ≤ τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 := by positivity
    linarith

/-- Strict positivity of `evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω` across all `ω : ℝ` for `0 < ω₀`
and `0 < τ_c`. -/
theorem evenCharPoly_ldhoODECoeffs_pos {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (ω : ℝ) :
    0 < evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω := by
  have hmul := ldhoSpectralDenom_pos hω₀ hτc ω
  rw [← tauC_sq_mul_evenCharPoly_ldhoODECoeffs hτc.ne'] at hmul
  have hτ2 : 0 < τc ^ 2 := sq_pos_of_pos hτc
  nlinarith

/-- Rational spectral density formula `σ_η² / Π(ω) = ldhoSpectralEta σ_η ω₀ τ_c ω` for `τ_c ≠ 0`.
-/
theorem ldhoSpectralEta_eq_div_evenCharPoly {τc : ℝ} (hτc : τc ≠ 0) (ση ω₀ ω : ℝ) :
    ση ^ 2 / evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω = ldhoSpectralEta ση ω₀ τc ω := by
  rw [ldhoSpectralEta_apply, ← tauC_sq_mul_evenCharPoly_ldhoODECoeffs hτc,
    mul_comm (ση ^ 2) (τc ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hτc)]

/-- Reparameterization identity `ldhoSpectralEta σ_η ω₀ τ_c ω = ldhoSpectral (σ_η * τ_c) ω₀ τ_c ω`.
-/
theorem ldhoSpectralEta_eq_ldhoSpectral (ση ω₀ τc ω : ℝ) :
    ldhoSpectralEta ση ω₀ τc ω = ldhoSpectral (ση * τc) ω₀ τc ω := by
  rw [ldhoSpectralEta_apply, ldhoSpectral_apply, mul_pow]

private lemma clm_comp_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {N : ℕ∞} {f : ℝ → E}
    (hf : ContDiff ℝ N f) :
    ∀ k : ℕ, (k : ℕ∞) ≤ N → iteratedDeriv k (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv k f t)
  | 0, _ => by ext t; simp [iteratedDeriv_zero]
  | k + 1, hk => by
    have hk' : (k : ℕ∞) ≤ N := le_trans (Nat.cast_le.mpr (Nat.le_succ k)) hk
    have hlt : (k : WithTop ℕ∞) < (N : WithTop ℕ∞) := by
      exact_mod_cast lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hk
    have hdiff : Differentiable ℝ (iteratedDeriv k f) := hf.differentiable_iteratedDeriv k hlt
    ext t
    rw [iteratedDeriv_succ, clm_comp_iteratedDeriv L hf k hk', iteratedDeriv_succ,
      ← Function.comp_def ⇑L, (L.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt).deriv]

/-- Physics-normalized Fourier transform of an `n`-th derivative on `ℝ`:
`𝓕_phys[C^{(n)}](ω) = (i ω)^n 𝓕_phys[C](ω)` for `C^N` real functions with integrable derivatives
up to order `N`. -/
theorem fourierPhys_iteratedDeriv_ofReal {C : ℝ → ℝ} {N : ℕ∞} {n : ℕ}
    (hC : ContDiff ℝ N C) (hint : ∀ k : ℕ, (k : ℕ∞) ≤ N → Integrable (iteratedDeriv k C))
    (hn : (n : ℕ∞) ≤ N) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ Complex.ofReal (iteratedDeriv n C τ)) ω =
      (Complex.I * (ω : ℂ)) ^ n * MeasureTheory.fourierPhys (fun τ : ℝ ↦ (C τ : ℂ)) ω := by
  let f : ℝ → ℂ := fun τ ↦ Complex.ofRealCLM (C τ)
  have hf : ContDiff ℝ N f := Complex.ofRealCLM.contDiff.comp hC
  have hiter (k : ℕ) (hk : (k : ℕ∞) ≤ N) :
      iteratedDeriv k f = fun τ ↦ Complex.ofReal (iteratedDeriv k C τ) :=
    clm_comp_iteratedDeriv Complex.ofRealCLM hC k hk
  have hint_f (k : ℕ) (hk : (k : ℕ∞) ≤ N) : Integrable (iteratedDeriv k f) := by
    rw [hiter k hk]; exact (hint k hk).ofReal
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [show (fun τ : ℝ ↦ Complex.ofReal (iteratedDeriv n C τ)) = iteratedDeriv n f from
      (hiter n hn).symm,
    show (fun τ : ℝ ↦ (C τ : ℂ)) = f from rfl, MeasureTheory.fourierPhys_eq_fourier,
    MeasureTheory.fourierPhys_eq_fourier,
    congrFun (Real.fourier_iteratedDeriv hf hint_f hn) ((2 * Real.pi)⁻¹ • ω), smul_eq_mul]
  congr 1
  rw [smul_eq_mul]
  push_cast
  field_simp [h2pi]

/-- Physics-normalized Fourier transform of the fourth-order LDHO generative operator on `C⁴`
functions with integrable derivatives up to order `4`: `𝓕_phys[ℒ_τ C](ω) = Π(ω) 𝓕_phys[C](ω)`. -/
theorem fourierPhys_evenGenerativeODEOp_ldhoODECoeffs {C : ℝ → ℝ}
    (hC : ContDiff ℝ 4 C)
    (hint : ∀ k : ℕ, (k : ℕ∞) ≤ 4 → Integrable (iteratedDeriv k C))
    (ω₀ τc ω : ℝ) :
    MeasureTheory.fourierPhys
        (fun τ : ℝ ↦ Complex.ofReal (evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) C τ)) ω =
      (evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω : ℂ) *
        MeasureTheory.fourierPhys (fun τ : ℝ ↦ (C τ : ℂ)) ω := by
  let d4 : ℝ → ℂ := fun τ ↦ Complex.ofReal (iteratedDeriv 4 C τ)
  let d2 : ℝ → ℂ := fun τ ↦ Complex.ofReal (iteratedDeriv 2 C τ)
  let d0 : ℝ → ℂ := fun τ ↦ (C τ : ℂ)
  have hi4 : Integrable d4 := (hint 4 le_rfl).ofReal
  have hi2 : Integrable d2 := (hint 2 (by norm_num)).ofReal
  have hi0 : Integrable d0 :=
    (hint 0 (by norm_num)).ofReal.congr (.of_forall fun τ ↦ by dsimp [d0]; rw [iteratedDeriv_zero])
  have heq : (fun τ : ℝ ↦ Complex.ofReal (evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) C τ)) =
      (d4 + ((2 * ω₀ ^ 2 - 1 / τc ^ 2 : ℝ) : ℂ) • d2) + ((ω₀ ^ 4 : ℝ) : ℂ) • d0 := by
    ext τ
    change _ = d4 τ + ((2 * ω₀ ^ 2 - 1 / τc ^ 2 : ℝ) : ℂ) * d2 τ + ((ω₀ ^ 4 : ℝ) : ℂ) * d0 τ
    dsimp only [d4, d2, d0]
    rw [evenGenerativeODEOp_ldhoODECoeffs]; push_cast; ring
  rw [heq, MeasureTheory.fourierPhys_add (hi4.add (hi2.smul _)) (hi0.smul _),
    MeasureTheory.fourierPhys_add hi4 (hi2.smul _), MeasureTheory.fourierPhys_smul,
    MeasureTheory.fourierPhys_smul]
  dsimp only [d4, d2, d0]
  rw [fourierPhys_iteratedDeriv_ofReal hC hint (n := 4) le_rfl ω,
    fourierPhys_iteratedDeriv_ofReal hC hint (n := 2) (by norm_num) ω, evenCharPoly_ldhoODECoeffs]
  have hI4 : (Complex.I * (ω : ℂ)) ^ 4 = (ω : ℂ) ^ 4 := by
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring
  have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI4, hI2]; push_cast; ring

/-- Distributional Fourier-ODE derivation of the temporal LDHO spectral density: if `C ∈ L¹(ℝ)`
satisfies the fourth-order distributional Green's function equation
`∫ τ, C τ * ℒ_τ φ(τ) dτ = σ_η² φ(0)` against all Schwartz test functions `φ : 𝓢(ℝ, ℝ)` with
`0 < ω₀` and `0 < τ_c`, then `𝓕_phys[C](ω) = ldhoSpectralEta σ_η ω₀ τ_c ω` for all `ω : ℝ`. -/
theorem fourierPhys_eq_ldhoSpectralEta_of_distributional_ode {C : ℝ → ℝ}
    (hC : Integrable C) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (ση : ℝ)
    (hODE : ∀ φ : 𝓢(ℝ, ℝ),
      ∫ τ : ℝ, C τ * evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) φ τ = ση ^ 2 * φ 0)
    (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (C τ : ℂ)) ω =
      (ldhoSpectralEta ση ω₀ τc ω : ℂ) := by
  let c := ldhoODECoeffs ω₀ τc
  let C_ℂ : ℝ → ℂ := fun τ ↦ (C τ : ℂ)
  let F : ℝ → ℂ := fun ξ ↦
    (evenCharPoly 2 c ξ : ℂ) * MeasureTheory.fourierPhys C_ℂ ξ - (ση ^ 2 : ℂ)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hFC_raw : Continuous (𝓕 C_ℂ) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hC.ofReal
  have hFC : Continuous (MeasureTheory.fourierPhys C_ℂ) := by
    rw [funext (MeasureTheory.fourierPhys_eq_fourier C_ℂ)]
    exact hFC_raw.comp (by fun_prop)
  have hpoly_cont : Continuous (evenCharPoly 2 c) := by
    rw [funext (evenCharPoly_ldhoODECoeffs ω₀ τc)]; fun_prop
  have hF_cont : Continuous F :=
    ((Complex.continuous_ofReal.comp hpoly_cont).mul hFC).sub continuous_const
  have hae : F =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_cont.locallyIntegrable
      fun g hg hsupp ↦ ?_
    let g_sc : ℝ → ℂ := fun ξ ↦ (g (2 * Real.pi * ξ) : ℂ)
    have hg_sc_smooth : ContDiff ℝ (⊤ : ℕ∞) g_sc :=
      Complex.ofRealCLM.contDiff.comp (hg.comp (contDiff_const.mul contDiff_id))
    have hg_sc_supp : HasCompactSupport g_sc :=
      (hsupp.comp_homeomorph (Homeomorph.mulLeft₀ (2 * Real.pi) h2pi_pos.ne')).comp_left
        Complex.ofReal_zero
    let G : 𝓢(ℝ, ℂ) := hg_sc_supp.toSchwartzMap hg_sc_smooth
    let Ψ : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ G
    let Ψ_re : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM Ψ
    let Ψ_im : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM Ψ
    have hG_pow (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) :
        Integrable (fun ξ : ℝ ↦ ξ ^ k • (G : ℝ → ℂ) ξ) :=
      (G.integrable_pow_mul volume k).mono'
        ((continuous_pow k).aestronglyMeasurable.smul G.continuous.aestronglyMeasurable)
        (.of_forall fun ξ ↦ by simp)
    have hΨ_iter (p : ℕ) : iteratedDeriv (2 * p) (Ψ : ℝ → ℂ) =
        𝓕 (fun ξ : ℝ ↦ (((-1 : ℝ) ^ p * (2 * Real.pi * ξ) ^ (2 * p) : ℝ) : ℂ) •
          (G : ℝ → ℂ) ξ) := by
      change iteratedDeriv (2 * p) (𝓕 (G : ℝ → ℂ)) = _
      rw [Real.iteratedDeriv_fourier hG_pow le_top]; congr 1; ext ξ; congr 1
      rw [pow_mul, show (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 =
        -((2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2) by rw [mul_pow, mul_pow, Complex.I_sq]; ring,
        neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      push_cast; ring
    let H_p (p : ℕ) : ℝ → ℂ := fun ξ ↦
      (((-1 : ℝ) ^ p * c p * (2 * Real.pi * ξ) ^ (2 * p) : ℝ) : ℂ) * (G : ℝ → ℂ) ξ
    have hHp_int (p : ℕ) : Integrable (H_p p) :=
      (Continuous.mul (by fun_prop) G.continuous).integrable_of_hasCompactSupport
        hg_sc_supp.mul_left
    let H : ℝ → ℂ := fun ξ ↦ (evenCharPoly 2 c (2 * Real.pi * ξ) : ℂ) * (G : ℝ → ℂ) ξ
    have hH_eq : H = (H_p 0 + H_p 1) + H_p 2 := by
      ext ξ; simp only [H, H_p, evenCharPoly_apply, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Pi.add_apply]; push_cast; ring
    have hH_int : Integrable H := hH_eq ▸ ((hHp_int 0).add (hHp_int 1)).add (hHp_int 2)
    have hLΨ (τ : ℝ) :
        Complex.ofReal (evenGenerativeODEOp 2 c Ψ_re τ) +
          Complex.I * Complex.ofReal (evenGenerativeODEOp 2 c Ψ_im τ) = 𝓕 H τ := by
      have hre_fn : (Ψ_re : ℝ → ℝ) = fun t ↦ Complex.reCLM (Ψ t) :=
        funext (SchwartzMap.postcompCLM_apply Complex.reCLM Ψ)
      have him_fn : (Ψ_im : ℝ → ℝ) = fun t ↦ Complex.imCLM (Ψ t) :=
        funext (SchwartzMap.postcompCLM_apply Complex.imCLM Ψ)
      have hcomb (k : ℕ) : Complex.ofReal (iteratedDeriv k (Ψ_re : ℝ → ℝ) τ) +
          Complex.I * Complex.ofReal (iteratedDeriv k (Ψ_im : ℝ → ℝ) τ) =
            iteratedDeriv k (Ψ : ℝ → ℂ) τ := by
        rw [hre_fn, him_fn,
          congrFun (clm_comp_iteratedDeriv Complex.reCLM (Ψ.smooth ⊤) k le_top) τ,
          congrFun (clm_comp_iteratedDeriv Complex.imCLM (Ψ.smooth ⊤) k le_top) τ,
          Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im]
      have hfour_p (p : ℕ) :
          (c p : ℂ) * iteratedDeriv (2 * p) (Ψ : ℝ → ℂ) τ = 𝓕 (H_p p) τ := by
        rw [hΨ_iter p, show H_p p = (c p : ℂ) • fun ξ : ℝ ↦
          (((-1 : ℝ) ^ p * (2 * Real.pi * ξ) ^ (2 * p) : ℝ) : ℂ) • (G : ℝ → ℂ) ξ by
            ext ξ; change _ = (c p : ℂ) * (_ * _); dsimp [H_p]; push_cast; ring,
          MeasureTheory.fourier_eq_fourierPhys, MeasureTheory.fourier_eq_fourierPhys,
          MeasureTheory.fourierPhys_smul]
      have hadd (f₁ f₂ : ℝ → ℂ) (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) :
          𝓕 (f₁ + f₂) τ = 𝓕 f₁ τ + 𝓕 f₂ τ := by
        rw [MeasureTheory.fourier_eq_fourierPhys, MeasureTheory.fourier_eq_fourierPhys,
          MeasureTheory.fourier_eq_fourierPhys, MeasureTheory.fourierPhys_add hf₁ hf₂]
      simp only [evenGenerativeODEOp_apply, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]
      calc Complex.ofReal (c 0 * iteratedDeriv (2 * 0) (Ψ_re : ℝ → ℝ) τ +
              c 1 * iteratedDeriv (2 * 1) (Ψ_re : ℝ → ℝ) τ +
              c 2 * iteratedDeriv (2 * 2) (Ψ_re : ℝ → ℝ) τ) +
            Complex.I * Complex.ofReal (c 0 * iteratedDeriv (2 * 0) (Ψ_im : ℝ → ℝ) τ +
              c 1 * iteratedDeriv (2 * 1) (Ψ_im : ℝ → ℝ) τ +
              c 2 * iteratedDeriv (2 * 2) (Ψ_im : ℝ → ℝ) τ)
          = (c 0 : ℂ) * iteratedDeriv (2 * 0) (Ψ : ℝ → ℂ) τ +
              (c 1 : ℂ) * iteratedDeriv (2 * 1) (Ψ : ℝ → ℂ) τ +
              (c 2 : ℂ) * iteratedDeriv (2 * 2) (Ψ : ℝ → ℂ) τ := by
                push_cast; simp only [← hcomb]; ring
        _ = 𝓕 H τ := by
              rw [hfour_p 0, hfour_p 1, hfour_p 2, hH_eq,
                hadd _ _ ((hHp_int 0).add (hHp_int 1)) (hHp_int 2),
                hadd _ _ (hHp_int 0) (hHp_int 1)]
    have hint_op (φ : 𝓢(ℝ, ℝ)) :
        Integrable (fun τ : ℝ ↦ C τ * evenGenerativeODEOp 2 c φ τ) := by
      let D := SchwartzMap.derivCLM ℝ ℝ
      have hD (ψ : 𝓢(ℝ, ℝ)) : (D ψ : ℝ → ℝ) = deriv ψ := funext (SchwartzMap.derivCLM_apply ℝ ψ)
      let Lφ : 𝓢(ℝ, ℝ) := D (D (D (D φ))) + (2 * ω₀ ^ 2 - 1 / τc ^ 2) • D (D φ) + (ω₀ ^ 4) • φ
      have hLφ_eq : (Lφ : ℝ → ℝ) = evenGenerativeODEOp 2 c φ := by
        ext τ; rw [evenGenerativeODEOp_ldhoODECoeffs]
        simp only [Lφ, add_apply, smul_apply, smul_eq_mul, hD]
        simp only [show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
          show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
      obtain ⟨M, _, hM⟩ := Lφ.decay 0 0
      have hInt : Integrable (fun τ : ℝ ↦ Lφ τ * C τ) :=
        MeasureTheory.Integrable.bdd_mul (c := M) hC Lφ.continuous.aestronglyMeasurable
          (.of_forall fun τ ↦ by simpa using hM τ)
      have hcomm : (fun τ : ℝ ↦ C τ * evenGenerativeODEOp 2 c φ τ) =
          fun τ ↦ Lφ τ * C τ := by ext τ; rw [← congrFun hLφ_eq τ, mul_comm]
      rwa [hcomm]
    have hlhs_int : ∫ τ : ℝ, C_ℂ τ * 𝓕 H τ = (ση ^ 2 : ℂ) * ∫ ξ : ℝ, (G : ℝ → ℂ) ξ := by
      have hsplit : (fun τ : ℝ ↦ C_ℂ τ * 𝓕 H τ) =
          fun τ ↦ Complex.ofRealCLM (C τ * evenGenerativeODEOp 2 c Ψ_re τ) +
            Complex.I * Complex.ofRealCLM (C τ * evenGenerativeODEOp 2 c Ψ_im τ) := by
        ext τ; simp only [Complex.ofRealCLM_apply]; rw [← hLΨ τ]; dsimp [C_ℂ]; push_cast; ring
      rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp (hint_op Ψ_re))
          ((Complex.ofRealCLM.integrable_comp (hint_op Ψ_im)).const_mul _),
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm (hint_op Ψ_re),
        Complex.ofRealCLM.integral_comp_comm (hint_op Ψ_im), Complex.ofRealCLM_apply,
        Complex.ofRealCLM_apply, hODE Ψ_re, hODE Ψ_im]
      have hΨ0 : ((Ψ_re 0 : ℂ) + Complex.I * (Ψ_im 0 : ℂ)) = ∫ ξ : ℝ, (G : ℝ → ℂ) ξ := by
        change ((Ψ 0).re : ℂ) + Complex.I * ((Ψ 0).im : ℂ) = _
        rw [mul_comm Complex.I, Complex.re_add_im]
        change 𝓕 (G : ℝ → ℂ) 0 = _; rw [Real.fourier_eq]; simp
      push_cast; linear_combination (ση ^ 2 : ℂ) * hΨ0
    have hrhs_int : ∫ τ : ℝ, C_ℂ τ * 𝓕 H τ = ∫ ξ : ℝ, 𝓕 C_ℂ ξ * H ξ := by
      have hflip : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext₂ fun _ _ ↦ by simp
      have h := (VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
        (hC.ofReal : Integrable C_ℂ) hH_int).symm
      rw [hflip] at h
      simp_rw [Real.fourier_eq', smul_eq_mul]
      simpa only [Real.vector_fourierIntegral_eq_integral_exp_smul, innerₗ_apply_apply,
        smul_eq_mul] using h
    have hcomb_int : ∫ ξ : ℝ, g (2 * Real.pi * ξ) • F (2 * Real.pi * ξ) = 0 := by
      have heq_int : (fun ξ : ℝ ↦ g (2 * Real.pi * ξ) • F (2 * Real.pi * ξ)) =
          fun ξ ↦ 𝓕 C_ℂ ξ * H ξ - (ση ^ 2 : ℂ) * (G : ℝ → ℂ) ξ := by
        ext ξ
        change (g (2 * Real.pi * ξ) : ℂ) * F (2 * Real.pi * ξ) = _
        have hGξ : (G : ℝ → ℂ) ξ = g_sc ξ := rfl
        dsimp only [F, H]
        rw [hGξ, MeasureTheory.fourier_eq_fourierPhys C_ℂ ξ, smul_eq_mul]
        dsimp only [g_sc]; ring
      have hfH_int : Integrable (fun ξ : ℝ ↦ 𝓕 C_ℂ ξ * H ξ) :=
        (hFC_raw.mul ((Complex.continuous_ofReal.comp
          (hpoly_cont.comp (continuous_const.mul continuous_id))).mul
          G.continuous)).integrable_of_hasCompactSupport hg_sc_supp.mul_left.mul_left
      rw [heq_int, integral_sub hfH_int (G.integrable.const_mul _), integral_const_mul,
        ← hrhs_int, hlhs_int, sub_self]
    have hchg := Measure.integral_comp_mul_left (fun ξ : ℝ ↦ g ξ • F ξ) (a := 2 * Real.pi)
    rw [hcomb_int, abs_inv, abs_of_pos h2pi_pos] at hchg
    exact (smul_eq_zero.mp hchg.symm).resolve_left (inv_ne_zero h2pi_pos.ne')
  have hF_zero : F = 0 := (hF_cont.ae_eq_iff_eq volume continuous_zero).mp hae
  have hprod : (evenCharPoly 2 c ω : ℂ) * MeasureTheory.fourierPhys C_ℂ ω = (ση ^ 2 : ℂ) :=
    sub_eq_zero.mp (congrFun hF_zero ω)
  have hpos : (evenCharPoly 2 c ω : ℂ) ≠ 0 := by
    exact_mod_cast (evenCharPoly_ldhoODECoeffs_pos hω₀ hτc ω).ne'
  rw [← ldhoSpectralEta_eq_div_evenCharPoly hτc.ne', Complex.ofReal_div, Complex.ofReal_pow]
  exact eq_div_of_mul_eq hpos (by rw [mul_comm]; exact hprod)

/-- Non-negativity `0 ≤ ldhoSpectral σ ω₀ τc ω` of the temporal LDHO spectral density. -/
theorem ldhoSpectral_nonneg (σ ω₀ τc ω : ℝ) : 0 ≤ ldhoSpectral σ ω₀ τc ω := by
  rw [ldhoSpectral_apply]; positivity

/-- Strict positivity `0 < ldhoSpectral σ ω₀ τc ω` across all frequencies `ω : ℝ` whenever
`σ ≠ 0`, `0 < ω₀`, and `0 < τ_c`. -/
theorem ldhoSpectral_pos {σ ω₀ τc : ℝ} (hσ : σ ≠ 0) (hω₀ : 0 < ω₀) (hτc : 0 < τc) (ω : ℝ) :
    0 < ldhoSpectral σ ω₀ τc ω := by
  rw [ldhoSpectral_apply]
  exact div_pos (sq_pos_of_ne_zero hσ) (ldhoSpectralDenom_pos hω₀ hτc ω)

/-- Even frequency symmetry `ldhoSpectral σ ω₀ τc (-ω) = ldhoSpectral σ ω₀ τc ω`. -/
theorem ldhoSpectral_neg (σ ω₀ τc ω : ℝ) :
    ldhoSpectral σ ω₀ τc (-ω) = ldhoSpectral σ ω₀ τc ω := by
  simp [ldhoSpectral_apply]

/-- Continuity of the temporal LDHO spectral density `ω ↦ ldhoSpectral σ ω₀ τc ω` for `0 < ω₀`
and `0 < τ_c`. -/
theorem continuous_ldhoSpectral {ω₀ τc : ℝ} (σ : ℝ) (hω₀ : 0 < ω₀) (hτc : 0 < τc) :
    Continuous (ldhoSpectral σ ω₀ τc) := by
  rw [ldhoSpectral_def]
  exact continuous_const.div (by fun_prop) fun ω ↦ (ldhoSpectralDenom_pos hω₀ hτc ω).ne'

/-- Lebesgue integrability of the temporal LDHO spectral density `ldhoSpectral σ ω₀ τc` over `ℝ`
for `0 < ω₀` and `0 < τ_c`, establishing Bochner admissibility. -/
theorem integrable_ldhoSpectral {ω₀ τc : ℝ} (σ : ℝ) (hω₀ : 0 < ω₀) (hτc : 0 < τc) :
    Integrable (ldhoSpectral σ ω₀ τc) := by
  let c₁ : ℝ := (τc ^ 2 * ω₀ ^ 4 / 4) / (1 + ω₀ ^ 2 / 2)
  let c₂ : ℝ := 1 / (2 / ω₀ ^ 2 + 1)
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine (integrable_inv_one_add_sq.const_mul (σ ^ 2 / c)).mono'
    (continuous_ldhoSpectral σ hω₀ hτc).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (ldhoSpectral_nonneg σ ω₀ τc ω), ldhoSpectral_apply]
  have h1_pos : 0 < 1 + ω ^ 2 := by positivity
  have hc_le : c * (1 + ω ^ 2) ≤ τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2 := by
    rcases le_or_gt (ω ^ 2) (ω₀ ^ 2 / 2) with hlow | hhigh
    · have hsub : ω₀ ^ 2 / 2 ≤ ω₀ ^ 2 - ω ^ 2 := by linarith
      have hsq : (ω₀ ^ 2 / 2) ^ 2 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 := by nlinarith [sq_nonneg ω]
      have hc_le₁ : c ≤ c₁ := min_le_left _ _
      calc c * (1 + ω ^ 2) ≤ c₁ * (1 + ω₀ ^ 2 / 2) := by gcongr
        _ = τc ^ 2 * ω₀ ^ 4 / 4 := div_mul_cancel₀ _ (by positivity)
        _ ≤ τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2 := by nlinarith [sq_nonneg ω, sq_nonneg τc]
    · have h1_le : 1 + ω ^ 2 ≤ (2 / ω₀ ^ 2 + 1) * ω ^ 2 := by
        have hω₀2 : 0 < ω₀ ^ 2 := sq_pos_of_pos hω₀
        have : 1 < (2 / ω₀ ^ 2) * ω ^ 2 := by rw [div_mul_eq_mul_div, one_lt_div hω₀2]; linarith
        linarith
      have hc_le₂ : c ≤ c₂ := min_le_right _ _
      calc c * (1 + ω ^ 2) ≤ c₂ * ((2 / ω₀ ^ 2 + 1) * ω ^ 2) := by gcongr
        _ = ω ^ 2 := by dsimp [c₂]; field_simp [(sq_pos_of_pos hω₀).ne']
        _ ≤ τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2 := by
            linarith [show 0 ≤ τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 by positivity]
  rw [← one_div (1 + ω ^ 2), div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left (sq_nonneg σ) (mul_pos hc_pos h1_pos) hc_le

end Papers.arxiv_2302_09580

end
