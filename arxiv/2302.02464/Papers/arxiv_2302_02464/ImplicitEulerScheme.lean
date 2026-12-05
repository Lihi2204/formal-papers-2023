module

/- Source paper attribution (adapted work):
   Adapted from: Ashutosh Bijalwan and José J Muñoz,
   "On the numerical stability of discretised Optimal Control Problems",
   arXiv:2302.02464 (v1), https://arxiv.org/abs/2302.02464v1,
   DOI: 10.1007/978-3-031-50000-8_13. Copyright (c) 2023 Ashutosh Bijalwan
   and José J Muñoz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2302_02464.IndirectMethod
public import Papers.arxiv_2302_02464.LinearContinuous

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Implicit Euler Time Discretisation for the Linear Optimal Control Problem

Lean 4 formalization (under standard Lean axioms) of Section 3.2 ("Implicit Euler (iE) scheme")
of Ashutosh Bijalwan and José J Muñoz, *On the numerical stability of discretised Optimal Control
Problems* (`arXiv:2302.02464v1`).

Applied to the linear-quadratic propelled-body optimal control problem from Section 3, setting the
two-level interpolation weight to `τ = 0` in the general `τ`-family Hamiltonian boundary-value
problem yields the implicit Euler (iE) discretisation. This module develops:

1. **Implicit Euler discrete HBVP and reduced state-costate recurrence**: the three-equation step
   relation (`Papers.arxiv_2302_02464.IsImplicitEulerStep`), the two-point discrete
   boundary-value problem (`Papers.arxiv_2302_02464.IsImplicitEulerHBVP`), equivalence with the
   `τ = 0` specialisation of `Papers.arxiv_2302_02464.IsTauDiscreteHBVP`
   (`Papers.arxiv_2302_02464.isTauDiscreteHBVP_zero_propelled_iff`), the auxiliary parameters
   `p*`, `q*`, `r`, `s` (`Papers.arxiv_2302_02464.ieParamP`,
   `Papers.arxiv_2302_02464.ieParamQ`, `Papers.arxiv_2302_02464.ieParamR`,
   `Papers.arxiv_2302_02464.ieParamS`), the discriminant identity `s + p* q* = γ² - 1 / Δt²`
   (`Papers.arxiv_2302_02464.ieParamS_add_ieParamP_mul_ieParamQ`), blow-out characterisation
   `s + p* q* = 0 ↔ γ = 1 / Δt`
   (`Papers.arxiv_2302_02464.ieParamS_add_ieParamP_mul_ieParamQ_eq_zero_iff`), elimination of the
   discrete control to the two-variable system
   (`Papers.arxiv_2302_02464.IsImplicitEulerReducedStep`,
   `Papers.arxiv_2302_02464.isImplicitEulerStep_iff_reduced`,
   `Papers.arxiv_2302_02464.exists_isImplicitEulerStep_iff_reduced`,
   `Papers.arxiv_2302_02464.isImplicitEulerHBVP_iff_reduced`), and a non-degenerate `N = 1`
   benchmark witness (`Papers.arxiv_2302_02464.exists_isImplicitEulerHBVP_benchmark_one`).
2. **Transition matrix, non-symplecticity, spectrum, spectral radius, and stability**: the affine
   one-step recurrence `z_n = B z_{n-1} + b` (`Papers.arxiv_2302_02464.ieMatrix`,
   `Papers.arxiv_2302_02464.ieForcingVec`,
   `Papers.arxiv_2302_02464.isImplicitEulerReducedStep_iff_mulVec`,
   `Papers.arxiv_2302_02464.isImplicitEulerHBVP_iff_mulVec`), equilibrium fixed-point preservation
   (`Papers.arxiv_2302_02464.ieMatrix_mulVec_particular_add_ieForcingVec`), trace and determinant
   formulas (`Papers.arxiv_2302_02464.trace_ieMatrix`, `Papers.arxiv_2302_02464.det_ieMatrix`),
   non-unit determinant and linear non-symplecticity of `B`
   (`Papers.arxiv_2302_02464.det_ieMatrix_ne_one`,
   `Papers.arxiv_2302_02464.not_isSymplecticLinear_ieMatrix`,
   `Papers.arxiv_2302_02464.not_stdSymplecticForm_ieMatrix`), closed-form eigenvalues `e₁, e₂`
   (`Papers.arxiv_2302_02464.ieEigFirst`, `Papers.arxiv_2302_02464.ieEigSecond`), exact real and
   complex spectra and spectral radii (`Papers.arxiv_2302_02464.spectrum_real_ieMatrix`,
   `Papers.arxiv_2302_02464.spectrum_complex_ieMatrix`,
   `Papers.arxiv_2302_02464.spectralRadius_real_ieMatrix`,
   `Papers.arxiv_2302_02464.spectralRadius_complex_ieMatrix`), and the forward-marching stability
   criteria `ρ(B) ≤ 1 ↔ 1 ≤ |γ Δt - 1| ↔ 2 / Δt ≤ γ`
   (`Papers.arxiv_2302_02464.spectralRadius_ieMatrix_le_one_iff_abs`,
   `Papers.arxiv_2302_02464.spectralRadius_ieMatrix_le_one_iff`).
3. **Numerical oscillation threshold and supercritical step-size analysis**: unconditional
   `γ`-criteria for the sign of `e₂ = 1 / (1 - γ Δt)`
   (`Papers.arxiv_2302_02464.ieEigSecond_neg_iff_gamma`,
   `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_gamma`), the regularization threshold
   `α_{th,iE} = Δt² / (m² - b² Δt²)` (`Papers.arxiv_2302_02464.ieAlphaThreshold`), sharp
   sub-critical (`b Δt < m`) sign characterisations
   (`Papers.arxiv_2302_02464.ieAlphaThreshold_pos`,
   `Papers.arxiv_2302_02464.propelledGamma_eq_one_div_dt_iff`,
   `Papers.arxiv_2302_02464.ieEigSecond_neg_iff_lt_ieAlphaThreshold`,
   `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_gt_ieAlphaThreshold`), benchmark evaluation
   (`Papers.arxiv_2302_02464.ieAlphaThreshold_benchmark`), unconditional negativity of `e₂` for
   supercritical time steps `m ≤ b Δt`
   (`Papers.arxiv_2302_02464.ieEigSecond_neg_of_m_le_b_mul_dt`), and a concrete strictly positive
   parameter witness (`Papers.arxiv_2302_02464.ieEigSecond_counterexample_supercritical_step`).
4. **Modal coordinate propagation and multi-step oscillation analysis**: equilibrium-centered modal
   coordinates (`Papers.arxiv_2302_02464.ieModalFirst`,
   `Papers.arxiv_2302_02464.ieModalSecond`), exact step propagation (`ieModalFirst_step`,
   `ieModalSecond_step`), perpetual sign preservation of the first mode
   (`Papers.arxiv_2302_02464.ieModalFirst_preserves_sign`), sharp subcritical sign-alternation
   vs sign-preservation equivalences for the second mode
   (`Papers.arxiv_2302_02464.ieModalSecond_alternates_iff_lt_ieAlphaThreshold`,
   `Papers.arxiv_2302_02464.ieModalSecond_preserves_sign_iff_gt_ieAlphaThreshold`), and a
   four-step oscillatory benchmark witness
   (`Papers.arxiv_2302_02464.exists_isImplicitEulerHBVP_benchmark_four_oscillatory`).

## Main declarations

* `Papers.arxiv_2302_02464.IsImplicitEulerStep`,
  `Papers.arxiv_2302_02464.IsImplicitEulerHBVP`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_zero_propelled_iff`
* `Papers.arxiv_2302_02464.ieParamP`, `Papers.arxiv_2302_02464.ieParamQ`,
  `Papers.arxiv_2302_02464.ieParamR`, `Papers.arxiv_2302_02464.ieParamS`,
  `Papers.arxiv_2302_02464.ieParamS_add_ieParamP_mul_ieParamQ`,
  `Papers.arxiv_2302_02464.ieParamS_add_ieParamP_mul_ieParamQ_eq_zero_iff`
* `Papers.arxiv_2302_02464.IsImplicitEulerReducedStep`,
  `Papers.arxiv_2302_02464.isImplicitEulerStep_iff_reduced`,
  `Papers.arxiv_2302_02464.exists_isImplicitEulerStep_iff_reduced`,
  `Papers.arxiv_2302_02464.isImplicitEulerHBVP_iff_reduced`,
  `Papers.arxiv_2302_02464.exists_isImplicitEulerHBVP_benchmark_one`,
  `Papers.arxiv_2302_02464.exists_isImplicitEulerHBVP_benchmark_two`
* `Papers.arxiv_2302_02464.ieMatrix`, `Papers.arxiv_2302_02464.ieForcingVec`,
  `Papers.arxiv_2302_02464.isImplicitEulerReducedStep_iff_mulVec`,
  `Papers.arxiv_2302_02464.isImplicitEulerHBVP_iff_mulVec`,
  `Papers.arxiv_2302_02464.ieMatrix_mulVec_particular_add_ieForcingVec`
* `Papers.arxiv_2302_02464.trace_ieMatrix`, `Papers.arxiv_2302_02464.det_ieMatrix`,
  `Papers.arxiv_2302_02464.det_ieMatrix_ne_one`,
  `Papers.arxiv_2302_02464.not_isSymplecticLinear_ieMatrix`,
  `Papers.arxiv_2302_02464.not_stdSymplecticForm_ieMatrix`,
  `Papers.arxiv_2302_02464.not_isSymplecticLinear_ieMatrix_benchmark`
* `Papers.arxiv_2302_02464.ieEigFirst`, `Papers.arxiv_2302_02464.ieEigSecond`,
  `Papers.arxiv_2302_02464.ieEigFirst_pos`, `Papers.arxiv_2302_02464.ieEigFirst_lt_one`,
  `Papers.arxiv_2302_02464.ieEigFirst_ne_ieEigSecond`,
  `Papers.arxiv_2302_02464.spectrum_real_ieMatrix`,
  `Papers.arxiv_2302_02464.spectrum_complex_ieMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_real_ieMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_complex_ieMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_ieMatrix_le_one_iff_abs`,
  `Papers.arxiv_2302_02464.spectralRadius_ieMatrix_le_one_iff`
* `Papers.arxiv_2302_02464.ieEigSecond_neg_iff_gamma`,
  `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_gamma`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold_pos`,
  `Papers.arxiv_2302_02464.propelledGamma_eq_one_div_dt_iff`,
  `Papers.arxiv_2302_02464.ieEigSecond_neg_iff_lt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_gt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold_benchmark`,
  `Papers.arxiv_2302_02464.ieEigSecond_neg_of_m_le_b_mul_dt`,
  `Papers.arxiv_2302_02464.ieEigSecond_counterexample_supercritical_step`,
  `Papers.arxiv_2302_02464.ieModalFirst`, `Papers.arxiv_2302_02464.ieModalSecond`,
  `Papers.arxiv_2302_02464.ieModalFirst_step`,
  `Papers.arxiv_2302_02464.ieModalFirst_preserves_sign`,
  `Papers.arxiv_2302_02464.ieModalSecond_step`,
  `Papers.arxiv_2302_02464.ieModalSecond_alternates_iff_lt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieModalSecond_preserves_sign_iff_gt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.exists_isImplicitEulerHBVP_benchmark_four_oscillatory`

## Source correspondence

Anchored to `BijalwanMunoz_IUTAM.tex` (`arXiv:2302.02464v1`,
Section 3.2, lines 274–368):

* Implicit Euler discrete HBVP (`\label{e:19}`, lines 276–286):
  `Papers.arxiv_2302_02464.IsImplicitEulerStep`,
  `Papers.arxiv_2302_02464.IsImplicitEulerHBVP`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_zero_propelled_iff`,
  `Papers.arxiv_2302_02464.exists_isImplicitEulerHBVP_benchmark_one`.
* Auxiliary parameters `p*`, `q*`, `r`, `s` (line 291) and reduced state-costate system
  (`\label{e:20}`, lines 288–299): `Papers.arxiv_2302_02464.ieParamP`,
  `Papers.arxiv_2302_02464.ieParamQ`, `Papers.arxiv_2302_02464.ieParamR`,
  `Papers.arxiv_2302_02464.ieParamS`,
  `Papers.arxiv_2302_02464.ieParamS_add_ieParamP_mul_ieParamQ`,
  `Papers.arxiv_2302_02464.IsImplicitEulerReducedStep`,
  `Papers.arxiv_2302_02464.isImplicitEulerStep_iff_reduced`,
  `Papers.arxiv_2302_02464.exists_isImplicitEulerStep_iff_reduced`,
  `Papers.arxiv_2302_02464.isImplicitEulerHBVP_iff_reduced`.
* Affine matrix recurrence `z_n = B z_{n-1} + b` (`\label{e:21}`, lines 301–317) and
  non-symplecticity (cf. `BijalwanMunoz_IUTAM.tex:84`):
  `Papers.arxiv_2302_02464.ieMatrix`, `Papers.arxiv_2302_02464.ieForcingVec`,
  `Papers.arxiv_2302_02464.isImplicitEulerReducedStep_iff_mulVec`,
  `Papers.arxiv_2302_02464.isImplicitEulerHBVP_iff_mulVec`,
  `Papers.arxiv_2302_02464.ieMatrix_mulVec_particular_add_ieForcingVec`,
  `Papers.arxiv_2302_02464.trace_ieMatrix`, `Papers.arxiv_2302_02464.det_ieMatrix`,
  `Papers.arxiv_2302_02464.det_ieMatrix_ne_one`,
  `Papers.arxiv_2302_02464.not_isSymplecticLinear_ieMatrix`,
  `Papers.arxiv_2302_02464.not_stdSymplecticForm_ieMatrix`.
* Eigenvalues and spectral radius (`\label{e:22}`, lines 319–323) and forward-marching stability
  restriction (line 325): `Papers.arxiv_2302_02464.ieEigFirst`,
  `Papers.arxiv_2302_02464.ieEigSecond`, `Papers.arxiv_2302_02464.ieEigFirst_pos`,
  `Papers.arxiv_2302_02464.ieEigFirst_lt_one`,
  `Papers.arxiv_2302_02464.ieEigFirst_ne_ieEigSecond`,
  `Papers.arxiv_2302_02464.spectrum_real_ieMatrix`,
  `Papers.arxiv_2302_02464.spectrum_complex_ieMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_real_ieMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_complex_ieMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_ieMatrix_le_one_iff_abs`,
  `Papers.arxiv_2302_02464.spectralRadius_ieMatrix_le_one_iff`.
* Blow-out condition `γ = 1 / Δt` (line 350), eigenvalue sign switching (`\label{e:24}`, lines
  352–357), threshold `α_{th,iE}` (`\label{e:aiE}`, lines 361–363), and benchmark value (line 365):
  `Papers.arxiv_2302_02464.ieParamS_add_ieParamP_mul_ieParamQ_eq_zero_iff`,
  `Papers.arxiv_2302_02464.ieEigSecond_neg_iff_gamma`,
  `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_gamma`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold_pos`,
  `Papers.arxiv_2302_02464.propelledGamma_eq_one_div_dt_iff`,
  `Papers.arxiv_2302_02464.ieEigSecond_neg_iff_lt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_gt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieAlphaThreshold_benchmark`.

## Formalization notes

* **Non-symplecticity of the implicit Euler step** (`BijalwanMunoz_IUTAM.tex:84`,
  `arXiv:2302.02464v1`): Section 1 remarks on implicit Euler alongside the mid-point rule as a
  symplectic integrator. On the linear propelled-body HBVP, however, the implicit Euler transition
  matrix `B` has determinant `det B = 1 / (1 - γ² Δt²) ≠ 1` whenever `0 < m`, `0 < α`, `0 < dt`,
  and `γ Δt ≠ 1` (`Papers.arxiv_2302_02464.det_ieMatrix`,
  `Papers.arxiv_2302_02464.det_ieMatrix_ne_one`), so its linear phase-space map is neither
  symplectic (`Papers.arxiv_2302_02464.not_isSymplecticLinear_ieMatrix`) nor preservative of
  `TauCeti.stdSymplecticForm` (`Papers.arxiv_2302_02464.not_stdSymplecticForm_ieMatrix`).
* **Sub-critical step-size hypothesis for `α_{th,iE}`** (`BijalwanMunoz_IUTAM.tex:352-363`,
  `\label{e:24}` and `\label{e:aiE}`, `arXiv:2302.02464v1`): rewriting the eigenvalue sign switch
  `1 / (1 - γ Δt) < 0` vs `1 / (1 - γ Δt) > 0` as `α < α_{th,iE}` vs `α > α_{th,iE}` with
  `α_{th,iE} := Δt² / (m² - b² Δt²)` requires the sub-critical step-size condition `b Δt < m`
  (ensuring `m² - b² Δt² > 0`, as on the benchmark `(m, b, Δt) = (1, 1, 0.1)` at line 365).
  From `γ² = b² / m² + 1 / (α m²) > 1 / Δt²`, equivalently `1 / α > (m² - b² Δt²) / Δt²`, when
  `m ≤ b Δt` the right-hand side is nonpositive while `1 / α > 0`, so `1 / (1 - γ Δt) < 0` holds
  for every `α > 0` (`Papers.arxiv_2302_02464.ieEigSecond_neg_of_m_le_b_mul_dt`) and dividing by
  `m² - b² Δt² < 0` reverses the inequality in `α`; for instance, at `(m, b, α, dt) = (1, 1, 1, 2)`
  (`Papers.arxiv_2302_02464.ieEigSecond_counterexample_supercritical_step`),
  `α_{th,iE} = -4 / 3 < 1 = α` while `e₂ = 1 / (1 - 2 √2) < 0`. Under `0 ≤ b` and `b Δt < m`,
  both branches of `\label{e:24}` are proved in full
  (`Papers.arxiv_2302_02464.ieEigSecond_neg_iff_lt_ieAlphaThreshold`,
  `Papers.arxiv_2302_02464.ieEigSecond_pos_iff_gt_ieAlphaThreshold`).
-/

public section

namespace Papers.arxiv_2302_02464

/-! ### 1. Implicit Euler Discrete HBVP and Reduced State-Costate System -/

section DiscreteHBVP

/-- Single-panel implicit Euler (`τ = 0`) step equations for the linear propelled-body Hamiltonian
boundary-value problem:
`(lam_curr - lam_prev) / dt - (b / m) * lam_curr + v_curr - v_t = 0`,
`(v_curr - v_prev) / dt + (b / m) * v_curr - (1 / m) * u_curr + a = 0`, and
`u_curr + (1 / (α * m)) * lam_curr = 0`. -/
def IsImplicitEulerStep (m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr : ℝ) : Prop :=
  (lam_curr - lam_prev) / dt - (b / m) * lam_curr + v_curr - v_t = 0 ∧
    (v_curr - v_prev) / dt + (b / m) * v_curr - (1 / m) * u_curr + a = 0 ∧
    u_curr + (1 / (α * m)) * lam_curr = 0

lemma isImplicitEulerStep_def (m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr : ℝ) :
    IsImplicitEulerStep m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr =
      ((lam_curr - lam_prev) / dt - (b / m) * lam_curr + v_curr - v_t = 0 ∧
        (v_curr - v_prev) / dt + (b / m) * v_curr - (1 / m) * u_curr + a = 0 ∧
        u_curr + (1 / (α * m)) * lam_curr = 0) := by
  rfl

@[simp, grind =]
lemma isImplicitEulerStep_iff {m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr : ℝ} :
    IsImplicitEulerStep m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr ↔
      (lam_curr - lam_prev) / dt - (b / m) * lam_curr + v_curr - v_t = 0 ∧
        (v_curr - v_prev) / dt + (b / m) * v_curr - (1 / m) * u_curr + a = 0 ∧
        u_curr + (1 / (α * m)) * lam_curr = 0 := by
  rfl

/-- `N`-step implicit Euler discrete Hamiltonian boundary-value problem on `Fin (N + 1)` with
initial velocity `v 0 = v_o`, terminal transversality condition `lam (Fin.last N) = 0`, and
`Papers.arxiv_2302_02464.IsImplicitEulerStep` on every time panel `k : Fin N`. -/
def IsImplicitEulerHBVP (m b a v_o v_t α dt : ℝ) (N : ℕ) (v lam u : Fin (N + 1) → ℝ) : Prop :=
  v 0 = v_o ∧
    lam (Fin.last N) = 0 ∧
    ∀ k : Fin N,
      IsImplicitEulerStep m b a v_t α dt
        (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u k.succ)

lemma isImplicitEulerHBVP_def (m b a v_o v_t α dt : ℝ) (N : ℕ) (v lam u : Fin (N + 1) → ℝ) :
    IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u =
      (v 0 = v_o ∧
        lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          IsImplicitEulerStep m b a v_t α dt
            (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u k.succ)) := by
  rfl

@[simp, grind =]
lemma isImplicitEulerHBVP_iff {m b a v_o v_t α dt : ℝ} {N : ℕ} {v lam u : Fin (N + 1) → ℝ} :
    IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u ↔
      v 0 = v_o ∧
        lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          IsImplicitEulerStep m b a v_t α dt
            (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u k.succ) := by
  rfl

/-- Initial state condition `v 0 = v_o` extracted from
`Papers.arxiv_2302_02464.IsImplicitEulerHBVP`. -/
lemma IsImplicitEulerHBVP.init_eq {m b a v_o v_t α dt : ℝ} {N : ℕ} {v lam u : Fin (N + 1) → ℝ}
    (h : IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u) : v 0 = v_o :=
  h.1

/-- Terminal costate condition `lam (Fin.last N) = 0` extracted from
`Papers.arxiv_2302_02464.IsImplicitEulerHBVP`. -/
lemma IsImplicitEulerHBVP.terminal_adjoint_eq_zero {m b a v_o v_t α dt : ℝ} {N : ℕ}
    {v lam u : Fin (N + 1) → ℝ} (h : IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u) :
    lam (Fin.last N) = 0 :=
  h.2.1

/-- Step relation on panel `k` extracted from `Papers.arxiv_2302_02464.IsImplicitEulerHBVP`. -/
lemma IsImplicitEulerHBVP.step {m b a v_o v_t α dt : ℝ} {N : ℕ} {v lam u : Fin (N + 1) → ℝ}
    (h : IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u) (k : Fin N) :
    IsImplicitEulerStep m b a v_t α dt
      (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u k.succ) :=
  h.2.2 k

private lemma coordJacobian_propelledDrift_state (m b a u₀ : ℝ) (x : Fin 1 → ℝ) :
    coordJacobian (fun y : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a (y 0) u₀) x 0 0 =
      -(b / m) := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (-(b / m)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hcomp : ∀ _ : Fin 1,
      HasFDerivAt (fun y : Fin 1 → ℝ ↦ propelledDrift m b a (y 0) u₀) L x := fun _ ↦ by
    have hfun : (fun y : Fin 1 → ℝ ↦ propelledDrift m b a (y 0) u₀) =
        fun y : Fin 1 → ℝ ↦ L y + u₀ / m - a := by
      funext y; simp [L, propelledDrift_apply]
    rw [hfun]
    exact (L.hasFDerivAt.add_const (u₀ / m)).sub_const a
  have hfd : HasFDerivAt
      (fun y : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a (y 0) u₀)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L) x :=
    hasFDerivAt_pi.mpr hcomp
  have hbridge :
      coordJacobian (fun y : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a (y 0) u₀) x 0 0 =
        AdjointSensitivity.coordJacobian
          (fun y : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a (y 0) u₀) x 0 0 :=
    congrFun (congrFun (coordJacobian_eq_adjointSensitivity _ _) 0) 0
  rw [hbridge, AdjointSensitivity.coordJacobian_apply_eq_fderiv hfd.differentiableAt 0 0,
    hfd.fderiv]
  simp [L]

private lemma coordJacobian_propelledDrift_control (m b a v₀ : ℝ) (w : Fin 1 → ℝ) :
    coordJacobian (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a v₀ (u 0)) w 0 0 =
      1 / m := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (1 / m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hcomp : ∀ _ : Fin 1,
      HasFDerivAt (fun u : Fin 1 → ℝ ↦ propelledDrift m b a v₀ (u 0)) L w := fun _ ↦ by
    have hfun : (fun u : Fin 1 → ℝ ↦ propelledDrift m b a v₀ (u 0)) =
        fun u : Fin 1 → ℝ ↦ -(b / m) * v₀ + L u - a := by
      funext u; simp [L, propelledDrift_apply, div_eq_inv_mul, mul_comm]
    rw [hfun]
    exact (L.hasFDerivAt.const_add (-(b / m) * v₀)).sub_const a
  have hfd : HasFDerivAt
      (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a v₀ (u 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L) w :=
    hasFDerivAt_pi.mpr hcomp
  have hbridge :
      coordJacobian (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a v₀ (u 0)) w 0 0 =
        AdjointSensitivity.coordJacobian
          (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ propelledDrift m b a v₀ (u 0)) w 0 0 :=
    congrFun (congrFun (coordJacobian_eq_adjointSensitivity _ _) 0) 0
  rw [hbridge, AdjointSensitivity.coordJacobian_apply_eq_fderiv hfd.differentiableAt 0 0,
    hfd.fderiv]
  simp [L]

private lemma fin_one_fun_eq_iff {f g : Fin 1 → ℝ} : f = g ↔ f 0 = g 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h⟩

/-- For nonzero mass `m ≠ 0`, nonzero control weight `α ≠ 0`, and nonzero step size `dt ≠ 0`, the
`τ = 0` specialisation of `Papers.arxiv_2302_02464.IsTauDiscreteHBVP` on the one-dimensional
propelled-body system is equivalent to `Papers.arxiv_2302_02464.IsImplicitEulerHBVP`. -/
theorem isTauDiscreteHBVP_zero_propelled_iff {m b a v_o v_t α dt : ℝ}
    (hm : m ≠ 0) (hα : α ≠ 0) (hdt : dt ≠ 0) {N : ℕ} {v lam u : Fin (N + 1) → ℝ} :
    IsTauDiscreteHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ v_t) α (fun x w _ ↦ propelledDrift m b a (x 0) (w 0)) (fun _ ↦ v_o)
      dt 0 N (fun k _ ↦ v k) (fun k _ ↦ lam k) (fun k _ ↦ u k) ↔
      IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u := by
  rw [isTauDiscreteHBVP_zero_iff, isImplicitEulerHBVP_iff, fin_one_fun_eq_iff, fin_one_fun_eq_iff]
  simp only [Pi.zero_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [fin_one_fun_eq_iff, fin_one_fun_eq_iff, fin_one_fun_eq_iff, isImplicitEulerStep_iff]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
    coordJacobian_propelledDrift_state, coordJacobian_propelledDrift_control]
  rw [propelledDrift_apply]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor <;> intro h <;> field_simp [hm, hdt] at h ⊢ <;> linarith
  · constructor <;> intro h <;> field_simp [hm, hdt] at h ⊢ <;> linarith
  · constructor <;> intro h <;> field_simp [hm, hα] at h ⊢ <;> linarith

/-- Auxiliary implicit Euler parameter `p* = b / m + 1 / dt`. -/
noncomputable def ieParamP (m b dt : ℝ) : ℝ := b / m + 1 / dt

lemma ieParamP_def (m b dt : ℝ) : ieParamP m b dt = b / m + 1 / dt := by rfl

/-- Auxiliary implicit Euler parameter `q* = b / m - 1 / dt`. -/
noncomputable def ieParamQ (m b dt : ℝ) : ℝ := b / m - 1 / dt

lemma ieParamQ_def (m b dt : ℝ) : ieParamQ m b dt = b / m - 1 / dt := by rfl

/-- Auxiliary implicit Euler reciprocal-step parameter `r = 1 / dt`. -/
noncomputable def ieParamR (dt : ℝ) : ℝ := 1 / dt

lemma ieParamR_def (dt : ℝ) : ieParamR dt = 1 / dt := by rfl

/-- Auxiliary control-coupling parameter `s = 1 / (α * m ^ 2)`. -/
noncomputable def ieParamS (m α : ℝ) : ℝ := 1 / (α * m ^ 2)

lemma ieParamS_def (m α : ℝ) : ieParamS m α = 1 / (α * m ^ 2) := by rfl

/-- For `0 < m` and `0 < α`, `s + p* q* = γ ^ 2 - 1 / dt ^ 2`, where `γ` is
`Papers.arxiv_2302_02464.propelledGamma m b α`. -/
theorem ieParamS_add_ieParamP_mul_ieParamQ {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ieParamS m α + ieParamP m b dt * ieParamQ m b dt =
      propelledGamma m b α ^ 2 - 1 / dt ^ 2 := by
  rw [ieParamS_def, ieParamP_def, ieParamQ_def, propelledGamma_sq hm hα]
  ring

/-- Blow-out threshold characterisation: for `0 < m`, `0 < α`, and `0 < dt`, the denominator
`s + p* q*` vanishes if and only if `Papers.arxiv_2302_02464.propelledGamma m b α = 1 / dt`. -/
theorem ieParamS_add_ieParamP_mul_ieParamQ_eq_zero_iff {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    ieParamS m α + ieParamP m b dt * ieParamQ m b dt = 0 ↔
      propelledGamma m b α = 1 / dt := by
  rw [ieParamS_add_ieParamP_mul_ieParamQ hm hα, sub_eq_zero]
  have hγ_nn : 0 ≤ propelledGamma m b α := (propelledGamma_pos hm hα).le
  have hdt_nn : 0 ≤ 1 / dt := (one_div_pos.mpr hdt).le
  rw [show (1 : ℝ) / dt ^ 2 = (1 / dt) ^ 2 by ring]
  exact sq_eq_sq₀ hγ_nn hdt_nn

/-- For `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 1`, the denominator
`s + p* q*` is nonzero. -/
theorem ieParamS_add_ieParamP_mul_ieParamQ_ne_zero {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    ieParamS m α + ieParamP m b dt * ieParamQ m b dt ≠ 0 := by
  rw [Ne, ieParamS_add_ieParamP_mul_ieParamQ_eq_zero_iff hm hα hdt]
  intro hEq
  exact hreg (by rw [hEq, one_div_mul_cancel hdt.ne'])

/-- Reduced two-variable implicit Euler step relation in `(v, λ)` after eliminating the control `u`:
`q* * lam_curr + r * lam_prev - v_curr + v_t = 0` and
`p* * v_curr - r * v_prev + s * lam_curr + a = 0`. -/
def IsImplicitEulerReducedStep (m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ) : Prop :=
  ieParamQ m b dt * lam_curr + ieParamR dt * lam_prev - v_curr + v_t = 0 ∧
    ieParamP m b dt * v_curr - ieParamR dt * v_prev + ieParamS m α * lam_curr + a = 0

lemma isImplicitEulerReducedStep_def (m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ) :
    IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr =
      (ieParamQ m b dt * lam_curr + ieParamR dt * lam_prev - v_curr + v_t = 0 ∧
        ieParamP m b dt * v_curr - ieParamR dt * v_prev + ieParamS m α * lam_curr + a = 0) := by
  rfl

@[simp, grind =]
lemma isImplicitEulerReducedStep_iff {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ} :
    IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr ↔
      ieParamQ m b dt * lam_curr + ieParamR dt * lam_prev - v_curr + v_t = 0 ∧
        ieParamP m b dt * v_curr - ieParamR dt * v_prev + ieParamS m α * lam_curr + a = 0 := by
  rfl

/-- For `m ≠ 0` and `α ≠ 0`, `Papers.arxiv_2302_02464.IsImplicitEulerStep` is equivalent to the
reduced state-costate step `Papers.arxiv_2302_02464.IsImplicitEulerReducedStep` paired with the
control law `u_curr + (1 / (α * m)) * lam_curr = 0`. -/
theorem isImplicitEulerStep_iff_reduced {m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr : ℝ}
    (hm : m ≠ 0) (hα : α ≠ 0) :
    IsImplicitEulerStep m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr ↔
      IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr ∧
        u_curr + (1 / (α * m)) * lam_curr = 0 := by
  rw [isImplicitEulerStep_iff, isImplicitEulerReducedStep_iff, ieParamP_def, ieParamQ_def,
    ieParamR_def, ieParamS_def]
  have h1 : (lam_curr - lam_prev) / dt - b / m * lam_curr + v_curr - v_t =
      -((b / m - 1 / dt) * lam_curr + 1 / dt * lam_prev - v_curr + v_t) := by ring
  have hlam : (1 / m) * (-(1 / (α * m)) * lam_curr) = -(1 / (α * m ^ 2) * lam_curr) := by
    field_simp [hm, hα]
  constructor
  · rintro ⟨heq1, heq2, hu⟩
    have hu' : u_curr = -(1 / (α * m)) * lam_curr := by linarith
    rw [hu', hlam] at heq2
    exact ⟨⟨by linarith, by linear_combination heq2⟩, hu⟩
  · rintro ⟨⟨hred1, hred2⟩, hu⟩
    have hu' : u_curr = -(1 / (α * m)) * lam_curr := by linarith
    refine ⟨by linarith, ?_, hu⟩
    rw [hu', hlam]
    linear_combination hred2

/-- For `m ≠ 0` and `α ≠ 0`, there exists a step control `u_curr` satisfying
`Papers.arxiv_2302_02464.IsImplicitEulerStep` if and only if
`(v_prev, v_curr, lam_prev, lam_curr)` satisfies
`Papers.arxiv_2302_02464.IsImplicitEulerReducedStep`. -/
theorem exists_isImplicitEulerStep_iff_reduced {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : m ≠ 0) (hα : α ≠ 0) :
    (∃ u_curr, IsImplicitEulerStep m b a v_t α dt v_prev v_curr lam_prev lam_curr u_curr) ↔
      IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr := by
  simp_rw [isImplicitEulerStep_iff_reduced hm hα]
  exact ⟨fun ⟨_, hred, _⟩ ↦ hred,
    fun hred ↦ ⟨-(1 / (α * m)) * lam_curr, hred, by ring⟩⟩

/-- Grid-level reduction: for `m ≠ 0` and `α ≠ 0`,
`Papers.arxiv_2302_02464.IsImplicitEulerHBVP` is equivalent to the boundary conditions,
`Papers.arxiv_2302_02464.IsImplicitEulerReducedStep` on each panel, and the pointwise control
relation `u k.succ = -(1 / (α * m)) * lam k.succ`. -/
theorem isImplicitEulerHBVP_iff_reduced {m b a v_o v_t α dt : ℝ} (hm : m ≠ 0) (hα : α ≠ 0)
    {N : ℕ} {v lam u : Fin (N + 1) → ℝ} :
    IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u ↔
      v 0 = v_o ∧
        lam (Fin.last N) = 0 ∧
        (∀ k : Fin N,
          IsImplicitEulerReducedStep m b a v_t α dt
            (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ)) ∧
        (∀ k : Fin N, u k.succ = -(1 / (α * m)) * lam k.succ) := by
  rw [isImplicitEulerHBVP_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [isImplicitEulerStep_iff_reduced hm hα, forall_and]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  constructor <;> intro h <;> linarith

/-- Non-degenerate `N = 1` benchmark solution for
`Papers.arxiv_2302_02464.IsImplicitEulerHBVP` on
`(m, b, a, v_o, v_t, α, dt) = (1, 1, 1, 0, 20, 1 / 50, 1 / 10)`: the state and costate
sequences `v = ![0, -1 / 11]`, `lam = ![-221 / 110, 0]`, `u = ![0, 0]` satisfy the boundary
conditions and step equations with `v 1 ≠ v 0` and `lam 0 ≠ 0`. -/
theorem exists_isImplicitEulerHBVP_benchmark_one :
    ∃ v lam u : Fin 2 → ℝ,
      IsImplicitEulerHBVP 1 1 1 0 20 (1 / 50) (1 / 10) 1 v lam u ∧
        v 1 ≠ v 0 ∧ lam 0 ≠ 0 := by
  refine ⟨![0, -1 / 11], ![-221 / 110, 0], ![0, 0], ?_, by norm_num, by norm_num⟩
  rw [isImplicitEulerHBVP_iff]
  refine ⟨rfl, rfl, Fin.forall_fin_one.mpr ?_⟩
  rw [isImplicitEulerStep_iff]
  norm_num

/-- Non-degenerate `N = 2` benchmark solution for
`Papers.arxiv_2302_02464.IsImplicitEulerHBVP` on
`(m, b, a, v_o, v_t, α, dt) = (1, 1, 1, 0, 20, 1 / 50, 1 / 10)` with non-vanishing interior
control `u 1 = 12205 / 171 ≠ 0`, `v 1 ≠ v 0`, `v 2 ≠ v 1`, `lam 0 ≠ 0`, and `lam 1 ≠ 0`. -/
theorem exists_isImplicitEulerHBVP_benchmark_two :
    ∃ v lam u : Fin 3 → ℝ,
      IsImplicitEulerHBVP 1 1 1 0 20 (1 / 50) (1 / 10) 2 v lam u ∧
        u 1 ≠ 0 ∧ v 1 ≠ v 0 ∧ v 2 ≠ v 1 ∧ lam 0 ≠ 0 ∧ lam 1 ≠ 0 := by
  refine ⟨![0, 1094 / 171, 979 / 171], ![-45229 / 17100, -2441 / 1710, 0],
      ![0, 12205 / 171, 0], ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [isImplicitEulerHBVP_iff]
  refine ⟨rfl, rfl, fun k ↦ ?_⟩
  fin_cases k <;>
    · rw [isImplicitEulerStep_iff]
      dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_mk, Fin.succ_mk]
      norm_num

end DiscreteHBVP

/-! ### 2. Matrix Recurrence, Non-Symplecticity, Spectrum, Spectral Radius, and Stability -/

section MatrixAndSpectrum

/-- One-step `2 × 2` implicit Euler transition matrix
`B = (-r / (s + p* q*)) • Matrix.of ![![-q*, -s], ![-1, p*]]` acting on `z = ![v, λ]`. -/
noncomputable def ieMatrix (m b α dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-ieParamR dt / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) •
    Matrix.of ![![-ieParamQ m b dt, -ieParamS m α], ![-1, ieParamP m b dt]]

lemma ieMatrix_def (m b α dt : ℝ) :
    ieMatrix m b α dt =
      (-ieParamR dt / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) •
        Matrix.of ![![-ieParamQ m b dt, -ieParamS m α], ![-1, ieParamP m b dt]] := by
  rfl

@[simp, grind =]
lemma ieMatrix_apply_zero_zero (m b α dt : ℝ) :
    ieMatrix m b α dt 0 0 =
      (-ieParamR dt / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) *
        (-ieParamQ m b dt) := by
  rfl

@[simp, grind =]
lemma ieMatrix_apply_zero_one (m b α dt : ℝ) :
    ieMatrix m b α dt 0 1 =
      (-ieParamR dt / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) *
        (-ieParamS m α) := by
  rfl

@[simp, grind =]
lemma ieMatrix_apply_one_zero (m b α dt : ℝ) :
    ieMatrix m b α dt 1 0 =
      (-ieParamR dt / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) * (-1) := by
  rfl

@[simp, grind =]
lemma ieMatrix_apply_one_one (m b α dt : ℝ) :
    ieMatrix m b α dt 1 1 =
      (-ieParamR dt / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) * ieParamP m b dt := by
  rfl

/-- Constant affine forcing vector
`b = (-1 / (s + p* q*)) • ![q* * a - s * v_t, a + p* * v_t]` in the implicit Euler recurrence
`z_n = B z_{n-1} + b`. -/
noncomputable def ieForcingVec (m b a v_t α dt : ℝ) : Fin 2 → ℝ :=
  (-1 / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) •
    ![ieParamQ m b dt * a - ieParamS m α * v_t, a + ieParamP m b dt * v_t]

lemma ieForcingVec_def (m b a v_t α dt : ℝ) :
    ieForcingVec m b a v_t α dt =
      (-1 / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) •
        ![ieParamQ m b dt * a - ieParamS m α * v_t, a + ieParamP m b dt * v_t] := by
  rfl

@[simp, grind =]
lemma ieForcingVec_apply_zero (m b a v_t α dt : ℝ) :
    ieForcingVec m b a v_t α dt 0 =
      (-1 / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) *
        (ieParamQ m b dt * a - ieParamS m α * v_t) := by
  rfl

@[simp, grind =]
lemma ieForcingVec_apply_one (m b a v_t α dt : ℝ) :
    ieForcingVec m b a v_t α dt 1 =
      (-1 / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt)) *
        (a + ieParamP m b dt * v_t) := by
  rfl

private lemma fin_two_fun_eq_iff {f g : Fin 2 → ℝ} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨h0, h1⟩ ↦ funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)⟩

/-- Away from the blow-out threshold (`propelledGamma m b α * dt ≠ 1`, with `0 < m`, `0 < α`,
`0 < dt`), the reduced implicit Euler step relation on `z_prev, z_curr : Fin 2 → ℝ` is equivalent
to the affine matrix recurrence `z_curr = (ieMatrix m b α dt).mulVec z_prev + ieForcingVec ...`. -/
theorem isImplicitEulerReducedStep_iff_mulVec {m b a v_t α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1)
    {z_prev z_curr : Fin 2 → ℝ} :
    IsImplicitEulerReducedStep m b a v_t α dt (z_prev 0) (z_curr 0) (z_prev 1) (z_curr 1) ↔
      z_curr = (ieMatrix m b α dt).mulVec z_prev + ieForcingVec m b a v_t α dt := by
  have hD : ieParamS m α + ieParamP m b dt * ieParamQ m b dt ≠ 0 :=
    ieParamS_add_ieParamP_mul_ieParamQ_ne_zero hm hα hdt hreg
  rw [isImplicitEulerReducedStep_iff, fin_two_fun_eq_iff]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    ieMatrix_apply_zero_zero, ieMatrix_apply_zero_one, ieMatrix_apply_one_zero,
    ieMatrix_apply_one_one, ieForcingVec_apply_zero, ieForcingVec_apply_one]
  set p := ieParamP m b dt
  set q := ieParamQ m b dt
  set r := ieParamR dt
  set s := ieParamS m α
  set D := s + p * q
  constructor
  · rintro ⟨heq1, heq2⟩
    have h0 : D * z_curr 0 = r * q * z_prev 0 + r * s * z_prev 1 - q * a + s * v_t := by
      dsimp only [D]
      linear_combination -s * heq1 + q * heq2
    have h1 : D * z_curr 1 = r * z_prev 0 - r * p * z_prev 1 - a - p * v_t := by
      dsimp only [D]
      linear_combination p * heq1 + heq2
    constructor <;> field_simp [hD] <;> linarith
  · rintro ⟨h0, h1⟩
    have h0' : D * z_curr 0 = r * q * z_prev 0 + r * s * z_prev 1 - q * a + s * v_t := by
      field_simp [hD] at h0; linarith
    have h1' : D * z_curr 1 = r * z_prev 0 - r * p * z_prev 1 - a - p * v_t := by
      field_simp [hD] at h1; linarith
    have hE1 : D * (q * z_curr 1 + r * z_prev 1 - z_curr 0 + v_t) = 0 := by
      dsimp only [D] at h0' h1' ⊢
      linear_combination -h0' + q * h1'
    have hE2 : D * (p * z_curr 0 - r * z_prev 0 + s * z_curr 1 + a) = 0 := by
      dsimp only [D] at h0' h1' ⊢
      linear_combination p * h0' + s * h1'
    exact ⟨(mul_eq_zero.mp hE1).resolve_left hD, (mul_eq_zero.mp hE2).resolve_left hD⟩

/-- Away from the blow-out threshold (`propelledGamma m b α * dt ≠ 1`, with `0 < m`, `0 < α`,
`0 < dt`), the full `N`-step `Papers.arxiv_2302_02464.IsImplicitEulerHBVP` is equivalent to the
boundary conditions, the affine recurrence
`![v k.succ, lam k.succ] = B *ᵥ ![v k.castSucc, lam k.castSucc] + b` on every panel, and
`u k.succ = -(1 / (α * m)) * lam k.succ`. -/
theorem isImplicitEulerHBVP_iff_mulVec {m b a v_o v_t α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1)
    {N : ℕ} {v lam u : Fin (N + 1) → ℝ} :
    IsImplicitEulerHBVP m b a v_o v_t α dt N v lam u ↔
      v 0 = v_o ∧
        lam (Fin.last N) = 0 ∧
        (∀ k : Fin N,
          ![v k.succ, lam k.succ] =
            (ieMatrix m b α dt).mulVec ![v k.castSucc, lam k.castSucc] +
              ieForcingVec m b a v_t α dt) ∧
        (∀ k : Fin N, u k.succ = -(1 / (α * m)) * lam k.succ) := by
  rw [isImplicitEulerHBVP_iff_reduced hm.ne' hα.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun k ↦ ?_
  simpa using isImplicitEulerReducedStep_iff_mulVec (a := a) (v_t := v_t) hm hα hdt hreg
    (z_prev := ![v k.castSucc, lam k.castSucc]) (z_curr := ![v k.succ, lam k.succ])

/-- The continuous-time particular equilibrium `![v_p, λ_p]` is a fixed point of the implicit Euler
affine recurrence for every non-singular step size `dt > 0`. -/
theorem ieMatrix_mulVec_particular_add_ieForcingVec {m b a v_t α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    (ieMatrix m b α dt).mulVec
        ![propelledParticularState m b a v_t α, propelledParticularAdjoint m b a v_t α] +
      ieForcingVec m b a v_t α dt =
      ![propelledParticularState m b a v_t α, propelledParticularAdjoint m b a v_t α] := by
  symm
  rw [← isImplicitEulerReducedStep_iff_mulVec hm hα hdt hreg]
  simp only [isImplicitEulerReducedStep_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    ieParamP_def, ieParamQ_def, ieParamR_def, ieParamS_def]
  have hp1 := propelledParticularState_sub_b_div_m_mul_particularAdjoint
    (b := b) (a := a) (v_t := v_t) hm hα
  have hp2 := b_div_m_mul_particularState_add_particularAdjoint_div_eq_neg
    (b := b) (a := a) (v_t := v_t) hm hα
  exact ⟨by linear_combination -hp1, by linear_combination hp2⟩

/-- Trace formula for the implicit Euler transition matrix:
`(ieMatrix m b α dt).trace = 2 / (1 - propelledGamma m b α ^ 2 * dt ^ 2)`. -/
theorem trace_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    (ieMatrix m b α dt).trace = 2 / (1 - propelledGamma m b α ^ 2 * dt ^ 2) := by
  have hD : ieParamS m α + ieParamP m b dt * ieParamQ m b dt ≠ 0 :=
    ieParamS_add_ieParamP_mul_ieParamQ_ne_zero hm hα hdt hreg
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have h1 : 1 - propelledGamma m b α ^ 2 * dt ^ 2 ≠ 0 := by
    intro h0; apply hD
    rw [ieParamS_add_ieParamP_mul_ieParamQ hm hα]; field_simp [hdt_ne]; linarith
  rw [Matrix.trace_fin_two, ieMatrix_apply_zero_zero, ieMatrix_apply_one_one]
  set D := ieParamS m α + ieParamP m b dt * ieParamQ m b dt
  have hsum : (-ieParamR dt / D) * (-ieParamQ m b dt) + (-ieParamR dt / D) * ieParamP m b dt =
      (-ieParamR dt * (-ieParamQ m b dt + ieParamP m b dt)) / D := by ring
  have hsub : -ieParamQ m b dt + ieParamP m b dt = 2 / dt := by
    rw [ieParamP_def, ieParamQ_def]; ring
  rw [hsum, hsub, ieParamR_def, div_eq_div_iff hD h1]
  dsimp only [D]
  rw [ieParamS_add_ieParamP_mul_ieParamQ hm hα]
  field_simp [hdt_ne]
  ring

/-- Determinant formula for the implicit Euler transition matrix:
`(ieMatrix m b α dt).det = 1 / (1 - propelledGamma m b α ^ 2 * dt ^ 2)`. -/
theorem det_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    (ieMatrix m b α dt).det = 1 / (1 - propelledGamma m b α ^ 2 * dt ^ 2) := by
  have hD : ieParamS m α + ieParamP m b dt * ieParamQ m b dt ≠ 0 :=
    ieParamS_add_ieParamP_mul_ieParamQ_ne_zero hm hα hdt hreg
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have h1 : 1 - propelledGamma m b α ^ 2 * dt ^ 2 ≠ 0 := by
    intro h0; apply hD
    rw [ieParamS_add_ieParamP_mul_ieParamQ hm hα]; field_simp [hdt_ne]; linarith
  rw [Matrix.det_fin_two]
  have hdet1 : ieMatrix m b α dt 0 0 * ieMatrix m b α dt 1 1 -
      ieMatrix m b α dt 0 1 * ieMatrix m b α dt 1 0 =
      -ieParamR dt ^ 2 / (ieParamS m α + ieParamP m b dt * ieParamQ m b dt) := by
    rw [ieMatrix_apply_zero_zero, ieMatrix_apply_zero_one, ieMatrix_apply_one_zero,
      ieMatrix_apply_one_one]
    field_simp [hD]
    ring
  rw [hdet1, ieParamR_def, div_eq_div_iff hD h1, ieParamS_add_ieParamP_mul_ieParamQ hm hα]
  field_simp [hdt_ne]
  ring

/-- For `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 1`, the implicit Euler
transition matrix has non-unit determinant `(ieMatrix m b α dt).det ≠ 1`. -/
theorem det_ieMatrix_ne_one {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    (ieMatrix m b α dt).det ≠ 1 := by
  rw [det_ieMatrix hm hα hdt hreg]
  have hγ_pos : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have hprod_pos : 0 < propelledGamma m b α ^ 2 * dt ^ 2 := by positivity
  intro heq
  have hden_ne : 1 - propelledGamma m b α ^ 2 * dt ^ 2 ≠ 0 := by
    intro h0; rw [h0, div_zero] at heq; norm_num at heq
  rw [div_eq_one_iff_eq hden_ne] at heq
  linarith

/-- Non-symplecticity of the implicit Euler scheme on the linear propelled-body HBVP: for `0 < m`,
`0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 1`, the linear transition map
`VariationalIntegrator.matrixToProdCLM (ieMatrix m b α dt)` is **not** symplectic. -/
theorem not_isSymplecticLinear_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    ¬ SeparableSplitting.IsSymplecticLinear
        (VariationalIntegrator.matrixToProdCLM (ieMatrix m b α dt)) := by
  rw [VariationalIntegrator.isSymplecticLinear_matrixToProdCLM_iff]
  exact det_ieMatrix_ne_one hm hα hdt hreg

/-- For `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 1`, there exist phase-space
vectors `u, v : ℝ × ℝ` on which `VariationalIntegrator.matrixToProdCLM (ieMatrix m b α dt)` fails
to preserve `TauCeti.stdSymplecticForm`. -/
theorem not_stdSymplecticForm_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    ∃ u v : ℝ × ℝ,
      TauCeti.stdSymplecticForm
          (VariationalIntegrator.matrixToProdCLM (ieMatrix m b α dt) u)
          (VariationalIntegrator.matrixToProdCLM (ieMatrix m b α dt) v) ≠
        TauCeti.stdSymplecticForm u v := by
  have hnot := (VariationalIntegrator.stdSymplecticForm_matrixToProdCLM_iff
    (ieMatrix m b α dt)).not.mpr (det_ieMatrix_ne_one hm hα hdt hreg)
  push Not at hnot
  exact hnot

/-- Non-vacuity benchmark witness for `Papers.arxiv_2302_02464.not_isSymplecticLinear_ieMatrix`
and `Papers.arxiv_2302_02464.not_stdSymplecticForm_ieMatrix` on
`(m, b, α, dt) = (1, 1, 1 / 50, 1 / 10)`: `γ * dt ≠ 1`, `det (ieMatrix 1 1 (1 / 50) (1 / 10)) ≠ 1`,
`ieMatrix 1 1 (1 / 50) (1 / 10)` is not symplectic, and `TauCeti.stdSymplecticForm` fails to be
preserved on a phase-space pair. -/
theorem not_isSymplecticLinear_ieMatrix_benchmark :
    propelledGamma 1 1 (1 / 50 : ℝ) * (1 / 10 : ℝ) ≠ 1 ∧
      (ieMatrix 1 1 (1 / 50 : ℝ) (1 / 10 : ℝ)).det ≠ 1 ∧
      ¬ SeparableSplitting.IsSymplecticLinear
          (VariationalIntegrator.matrixToProdCLM (ieMatrix 1 1 (1 / 50 : ℝ) (1 / 10 : ℝ))) ∧
      ∃ u v : ℝ × ℝ,
        TauCeti.stdSymplecticForm
            (VariationalIntegrator.matrixToProdCLM (ieMatrix 1 1 (1 / 50 : ℝ) (1 / 10 : ℝ)) u)
            (VariationalIntegrator.matrixToProdCLM (ieMatrix 1 1 (1 / 50 : ℝ) (1 / 10 : ℝ)) v) ≠
          TauCeti.stdSymplecticForm u v := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hα : (0 : ℝ) < 1 / 50 := by norm_num
  have hdt : (0 : ℝ) < 1 / 10 := by norm_num
  have hγ_sq : propelledGamma 1 1 (1 / 50 : ℝ) ^ 2 = 51 := by
    rw [propelledGamma_sq hm hα]; norm_num
  have hreg : propelledGamma 1 1 (1 / 50 : ℝ) * (1 / 10 : ℝ) ≠ 1 := by
    intro h
    have hsq : (propelledGamma 1 1 (1 / 50 : ℝ) * (1 / 10 : ℝ)) ^ 2 = 1 ^ 2 := by rw [h]
    rw [mul_pow, hγ_sq] at hsq
    norm_num at hsq
  exact ⟨hreg, det_ieMatrix_ne_one hm hα hdt hreg, not_isSymplecticLinear_ieMatrix hm hα hdt hreg,
    not_stdSymplecticForm_ieMatrix hm hα hdt hreg⟩

/-- First closed-form eigenvalue `e₁ = 1 / (1 + γ * dt)` of
`Papers.arxiv_2302_02464.ieMatrix`. -/
noncomputable def ieEigFirst (m b α dt : ℝ) : ℝ :=
  1 / (1 + propelledGamma m b α * dt)

lemma ieEigFirst_def (m b α dt : ℝ) :
    ieEigFirst m b α dt = 1 / (1 + propelledGamma m b α * dt) := by
  rfl

/-- Second closed-form eigenvalue `e₂ = 1 / (1 - γ * dt)` of
`Papers.arxiv_2302_02464.ieMatrix`. -/
noncomputable def ieEigSecond (m b α dt : ℝ) : ℝ :=
  1 / (1 - propelledGamma m b α * dt)

lemma ieEigSecond_def (m b α dt : ℝ) :
    ieEigSecond m b α dt = 1 / (1 - propelledGamma m b α * dt) := by
  rfl

/-- For `0 < m`, `0 < α`, and `0 < dt`, the first eigenvalue
`Papers.arxiv_2302_02464.ieEigFirst m b α dt` is strictly positive. -/
theorem ieEigFirst_pos {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    0 < ieEigFirst m b α dt := by
  rw [ieEigFirst_def]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  positivity

/-- For `0 < m`, `0 < α`, and `0 < dt`, the first eigenvalue satisfies
`Papers.arxiv_2302_02464.ieEigFirst m b α dt < 1`. -/
theorem ieEigFirst_lt_one {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    ieEigFirst m b α dt < 1 := by
  rw [ieEigFirst_def]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have hden : 1 < 1 + propelledGamma m b α * dt := by linarith [mul_pos hγ hdt]
  exact (div_lt_one (by linarith)).mpr hden

/-- Away from the blow-out threshold (`propelledGamma m b α * dt ≠ 1`, with `0 < m`, `0 < α`,
`0 < dt`), the two eigenvalues `ieEigFirst` and `ieEigSecond` are distinct. -/
theorem ieEigFirst_ne_ieEigSecond {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    ieEigFirst m b α dt ≠ ieEigSecond m b α dt := by
  rw [ieEigFirst_def, ieEigSecond_def]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have h1 : 1 + propelledGamma m b α * dt ≠ 0 := by positivity
  have h2 : 1 - propelledGamma m b α * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  intro heq
  rw [div_eq_div_iff h1 h2] at heq
  linarith [mul_pos hγ hdt]

/-- Sum of `ieEigFirst` and `ieEigSecond` equals `(ieMatrix m b α dt).trace`. -/
theorem ieEigFirst_add_ieEigSecond {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    ieEigFirst m b α dt + ieEigSecond m b α dt = (ieMatrix m b α dt).trace := by
  rw [trace_ieMatrix hm hα hdt hreg, ieEigFirst_def, ieEigSecond_def]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have h1 : 1 + propelledGamma m b α * dt ≠ 0 := by positivity
  have h2 : 1 - propelledGamma m b α * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  have hprod : 1 - propelledGamma m b α ^ 2 * dt ^ 2 =
      (1 + propelledGamma m b α * dt) * (1 - propelledGamma m b α * dt) := by ring
  rw [hprod]
  field_simp [h1, h2]
  ring

/-- Product of `ieEigFirst` and `ieEigSecond` equals `(ieMatrix m b α dt).det`. -/
theorem ieEigFirst_mul_ieEigSecond {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    ieEigFirst m b α dt * ieEigSecond m b α dt = (ieMatrix m b α dt).det := by
  rw [det_ieMatrix hm hα hdt hreg, ieEigFirst_def, ieEigSecond_def]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have h1 : 1 + propelledGamma m b α * dt ≠ 0 := by positivity
  have h2 : 1 - propelledGamma m b α * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  have hprod : 1 - propelledGamma m b α ^ 2 * dt ^ 2 =
      (1 + propelledGamma m b α * dt) * (1 - propelledGamma m b α * dt) := by ring
  rw [hprod]
  field_simp [h1, h2]

private lemma mem_spectrum_matrix_fin_two_iff {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    μ ∈ spectrum K M ↔
      μ ^ 2 - (M 0 0 + M 1 1) * μ + (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, zero_sub]
  constructor <;> intro h <;> linear_combination h

/-- Exact real spectrum of `Papers.arxiv_2302_02464.ieMatrix`:
`spectrum ℝ (ieMatrix m b α dt) = {ieEigFirst m b α dt, ieEigSecond m b α dt}`. -/
theorem spectrum_real_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    spectrum ℝ (ieMatrix m b α dt) = {ieEigFirst m b α dt, ieEigSecond m b α dt} := by
  have htr : ieMatrix m b α dt 0 0 + ieMatrix m b α dt 1 1 =
      ieEigFirst m b α dt + ieEigSecond m b α dt := by
    rw [← Matrix.trace_fin_two, ieEigFirst_add_ieEigSecond hm hα hdt hreg]
  have hdet : ieMatrix m b α dt 0 0 * ieMatrix m b α dt 1 1 -
        ieMatrix m b α dt 0 1 * ieMatrix m b α dt 1 0 =
      ieEigFirst m b α dt * ieEigSecond m b α dt := by
    rw [← Matrix.det_fin_two, ieEigFirst_mul_ieEigSecond hm hα hdt hreg]
  ext μ
  rw [mem_spectrum_matrix_fin_two_iff, htr, hdet, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hfac : μ ^ 2 - (ieEigFirst m b α dt + ieEigSecond m b α dt) * μ +
        ieEigFirst m b α dt * ieEigSecond m b α dt =
      (μ - ieEigFirst m b α dt) * (μ - ieEigSecond m b α dt) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exact complex spectrum of `(ieMatrix m b α dt).map Complex.ofReal`:
`{(ieEigFirst m b α dt : ℂ), (ieEigSecond m b α dt : ℂ)}`. -/
theorem spectrum_complex_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    spectrum ℂ ((ieMatrix m b α dt).map Complex.ofReal) =
      {(ieEigFirst m b α dt : ℂ), (ieEigSecond m b α dt : ℂ)} := by
  have htr_real : ieMatrix m b α dt 0 0 + ieMatrix m b α dt 1 1 =
      ieEigFirst m b α dt + ieEigSecond m b α dt := by
    rw [← Matrix.trace_fin_two, ieEigFirst_add_ieEigSecond hm hα hdt hreg]
  have hdet_real : ieMatrix m b α dt 0 0 * ieMatrix m b α dt 1 1 -
        ieMatrix m b α dt 0 1 * ieMatrix m b α dt 1 0 =
      ieEigFirst m b α dt * ieEigSecond m b α dt := by
    rw [← Matrix.det_fin_two, ieEigFirst_mul_ieEigSecond hm hα hdt hreg]
  have htr : ((ieMatrix m b α dt).map Complex.ofReal) 0 0 +
        ((ieMatrix m b α dt).map Complex.ofReal) 1 1 =
      (ieEigFirst m b α dt : ℂ) + (ieEigSecond m b α dt : ℂ) := by
    simp only [Matrix.map_apply]
    exact_mod_cast htr_real
  have hdet : ((ieMatrix m b α dt).map Complex.ofReal) 0 0 *
        ((ieMatrix m b α dt).map Complex.ofReal) 1 1 -
      ((ieMatrix m b α dt).map Complex.ofReal) 0 1 *
        ((ieMatrix m b α dt).map Complex.ofReal) 1 0 =
      (ieEigFirst m b α dt : ℂ) * (ieEigSecond m b α dt : ℂ) := by
    simp only [Matrix.map_apply]
    exact_mod_cast hdet_real
  ext z
  rw [mem_spectrum_matrix_fin_two_iff, htr, hdet, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hfac : z ^ 2 - ((ieEigFirst m b α dt : ℂ) + (ieEigSecond m b α dt : ℂ)) * z +
        (ieEigFirst m b α dt : ℂ) * (ieEigSecond m b α dt : ℂ) =
      (z - (ieEigFirst m b α dt : ℂ)) * (z - (ieEigSecond m b α dt : ℂ)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma abs_ieEigFirst_le_abs_ieEigSecond {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    |ieEigFirst m b α dt| ≤ 1 / |1 - propelledGamma m b α * dt| := by
  have hpos1 : 0 < ieEigFirst m b α dt := ieEigFirst_pos hm hα hdt
  rw [abs_of_pos hpos1, ieEigFirst_def]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have hx_pos : 0 < propelledGamma m b α * dt := mul_pos hγ hdt
  have habs_pos : 0 < |1 - propelledGamma m b α * dt| := abs_pos.mpr (sub_ne_zero.mpr hreg.symm)
  have habs_le : |1 - propelledGamma m b α * dt| ≤ 1 + propelledGamma m b α * dt := by
    rw [abs_le]
    constructor <;> linarith
  exact one_div_le_one_div_of_le habs_pos habs_le

private lemma ennreal_coe_nnnorm_eq_ofReal_norm {𝕜 : Type*} [SeminormedRing 𝕜] (x : 𝕜) :
    (‖x‖₊ : ENNReal) = ENNReal.ofReal ‖x‖ := by
  rw [ENNReal.coe_nnreal_eq, coe_nnNorm]

/-- Exact real spectral radius of `Papers.arxiv_2302_02464.ieMatrix`, equal to
`ENNReal.ofReal (1 / |1 - propelledGamma m b α * dt|)`. -/
theorem spectralRadius_real_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    spectralRadius ℝ (ieMatrix m b α dt) =
      ENNReal.ofReal (1 / |1 - propelledGamma m b α * dt|) := by
  rw [spectralRadius_eq_of_unital, spectrum_real_ieMatrix hm hα hdt hreg, iSup_insert,
    iSup_singleton, ennreal_coe_nnnorm_eq_ofReal_norm, ennreal_coe_nnnorm_eq_ofReal_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, ieEigSecond_def, abs_one_div]
  exact sup_eq_right.mpr
    (ENNReal.ofReal_le_ofReal (abs_ieEigFirst_le_abs_ieEigSecond hm hα hdt hreg))

/-- Exact complex spectral radius of `(ieMatrix m b α dt).map Complex.ofReal`:
`ENNReal.ofReal (1 / |1 - propelledGamma m b α * dt|)`. -/
theorem spectralRadius_complex_ieMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    spectralRadius ℂ ((ieMatrix m b α dt).map Complex.ofReal) =
      ENNReal.ofReal (1 / |1 - propelledGamma m b α * dt|) := by
  rw [spectralRadius_eq_of_unital, spectrum_complex_ieMatrix hm hα hdt hreg, iSup_insert,
    iSup_singleton, ennreal_coe_nnnorm_eq_ofReal_norm, ennreal_coe_nnnorm_eq_ofReal_norm,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ieEigSecond_def,
    abs_one_div]
  exact sup_eq_right.mpr
    (ENNReal.ofReal_le_ofReal (abs_ieEigFirst_le_abs_ieEigSecond hm hα hdt hreg))

/-- Forward-marching stability criterion in absolute-value form: away from the blow-out threshold,
`spectralRadius ℝ (ieMatrix m b α dt) ≤ 1 ↔ 1 ≤ |propelledGamma m b α * dt - 1|`. -/
theorem spectralRadius_ieMatrix_le_one_iff_abs {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    spectralRadius ℝ (ieMatrix m b α dt) ≤ 1 ↔
      1 ≤ |propelledGamma m b α * dt - 1| := by
  rw [spectralRadius_real_ieMatrix hm hα hdt hreg, abs_sub_comm 1 (propelledGamma m b α * dt)]
  have habs_pos : 0 < |propelledGamma m b α * dt - 1| :=
    abs_pos.mpr (sub_ne_zero.mpr hreg)
  rw [ENNReal.ofReal_le_one, div_le_one habs_pos]

/-- Forward-marching stability criterion in terms of `γ`: since `propelledGamma m b α * dt > 0`,
`spectralRadius ℝ (ieMatrix m b α dt) ≤ 1 ↔ 2 / dt ≤ propelledGamma m b α`. -/
theorem spectralRadius_ieMatrix_le_one_iff {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1) :
    spectralRadius ℝ (ieMatrix m b α dt) ≤ 1 ↔
      2 / dt ≤ propelledGamma m b α := by
  rw [spectralRadius_ieMatrix_le_one_iff_abs hm hα hdt hreg, le_abs, div_le_iff₀ hdt]
  have hx_pos : 0 < propelledGamma m b α * dt := mul_pos (propelledGamma_pos hm hα) hdt
  constructor
  · rintro (h1 | h2) <;> linarith
  · intro h; left; linarith

end MatrixAndSpectrum

/-! ### 3. Oscillation Threshold `α_{th,iE}` and Supercritical Step-Size Analysis -/

section OscillationThreshold

/-- Unconditional `γ`-criterion for negativity of `e₂ = 1 / (1 - γ * dt)` when `0 < dt`:
`ieEigSecond m b α dt < 0 ↔ 1 / dt < propelledGamma m b α`. -/
theorem ieEigSecond_neg_iff_gamma {m b α dt : ℝ} (hdt : 0 < dt) :
    ieEigSecond m b α dt < 0 ↔ 1 / dt < propelledGamma m b α := by
  rw [ieEigSecond_def, one_div_neg, sub_neg, div_lt_iff₀ hdt]

/-- Unconditional `γ`-criterion for positivity of `e₂ = 1 / (1 - γ * dt)` when `0 < dt`:
`0 < ieEigSecond m b α dt ↔ propelledGamma m b α < 1 / dt`. -/
theorem ieEigSecond_pos_iff_gamma {m b α dt : ℝ} (hdt : 0 < dt) :
    0 < ieEigSecond m b α dt ↔ propelledGamma m b α < 1 / dt := by
  rw [ieEigSecond_def, one_div_pos, sub_pos, lt_div_iff₀ hdt]

/-- Regularization oscillation threshold `α_{th,iE} = dt ^ 2 / (m ^ 2 - b ^ 2 * dt ^ 2)` of the
implicit Euler scheme for the linear propelled-body optimal control problem. -/
noncomputable def ieAlphaThreshold (m b dt : ℝ) : ℝ :=
  dt ^ 2 / (m ^ 2 - b ^ 2 * dt ^ 2)

lemma ieAlphaThreshold_def (m b dt : ℝ) :
    ieAlphaThreshold m b dt = dt ^ 2 / (m ^ 2 - b ^ 2 * dt ^ 2) := by
  rfl

private lemma sub_sq_mul_sq_pos_of_lt {m b dt : ℝ} (hb : 0 ≤ b) (hdt : 0 < dt)
    (hstep : b * dt < m) : 0 < m ^ 2 - b ^ 2 * dt ^ 2 := by
  have hbd_nn : 0 ≤ b * dt := mul_nonneg hb hdt.le
  have hm_pos : 0 < m := lt_of_le_of_lt hbd_nn hstep
  nlinarith

/-- Under a nonnegative drag coefficient `0 ≤ b`, positive time step `0 < dt`, and sub-critical
step size `b * dt < m`, the threshold `Papers.arxiv_2302_02464.ieAlphaThreshold m b dt` is
strictly positive. -/
theorem ieAlphaThreshold_pos {m b dt : ℝ} (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < m) :
    0 < ieAlphaThreshold m b dt := by
  rw [ieAlphaThreshold_def]
  exact div_pos (sq_pos_of_pos hdt) (sub_sq_mul_sq_pos_of_lt hb hdt hstep)

/-- Under `0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`, and sub-critical step size `b * dt < m`, the
blow-out condition `propelledGamma m b α = 1 / dt` holds if and only if
`α = ieAlphaThreshold m b dt`. -/
theorem propelledGamma_eq_one_div_dt_iff {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m) :
    propelledGamma m b α = 1 / dt ↔ α = ieAlphaThreshold m b dt := by
  have hγ_pos : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have hdt_inv_pos : 0 < 1 / dt := one_div_pos.mpr hdt
  have hden_pos : 0 < m ^ 2 - b ^ 2 * dt ^ 2 := sub_sq_mul_sq_pos_of_lt hb hdt hstep
  rw [← sq_eq_sq₀ hγ_pos.le hdt_inv_pos.le, propelledGamma_sq hm hα, ieAlphaThreshold_def,
    eq_div_iff hden_pos.ne']
  have hm_ne : m ≠ 0 := hm.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  constructor <;> intro h <;> field_simp [hm_ne, hα_ne, hdt_ne] at h ⊢ <;> linarith

private lemma scale_gamma_sq_identities {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    α * m ^ 2 * dt ^ 2 * (1 / dt) ^ 2 = α * m ^ 2 ∧
      α * m ^ 2 * dt ^ 2 * (b ^ 2 / m ^ 2 + 1 / (α * m ^ 2)) = α * b ^ 2 * dt ^ 2 + dt ^ 2 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  exact ⟨by field_simp, by field_simp⟩

/-- Oscillatory branch (`e₂ < 0`) under sub-critical step size `b * dt < m`: for `0 < m`, `0 ≤ b`,
`0 < α`, and `0 < dt`, `ieEigSecond m b α dt < 0 ↔ α < ieAlphaThreshold m b dt`. -/
theorem ieEigSecond_neg_iff_lt_ieAlphaThreshold {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m) :
    ieEigSecond m b α dt < 0 ↔ α < ieAlphaThreshold m b dt := by
  rw [ieEigSecond_neg_iff_gamma hdt,
    ← sq_lt_sq₀ (one_div_pos.mpr hdt).le (propelledGamma_pos hm hα).le,
    propelledGamma_sq hm hα, ieAlphaThreshold_def,
    lt_div_iff₀ (sub_sq_mul_sq_pos_of_lt hb hdt hstep)]
  have hpos : 0 < α * m ^ 2 * dt ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := scale_gamma_sq_identities (b := b) hm hα hdt
  constructor <;> intro h
  · linarith [mul_lt_mul_of_pos_left h hpos]
  · exact lt_of_mul_lt_mul_left (a := α * m ^ 2 * dt ^ 2) (by linarith) hpos.le

/-- Non-oscillatory branch (`0 < e₂`) under sub-critical step size `b * dt < m`: for `0 < m`,
`0 ≤ b`, `0 < α`, and `0 < dt`, `0 < ieEigSecond m b α dt ↔ ieAlphaThreshold m b dt < α`. -/
theorem ieEigSecond_pos_iff_gt_ieAlphaThreshold {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m) :
    0 < ieEigSecond m b α dt ↔ ieAlphaThreshold m b dt < α := by
  rw [ieEigSecond_pos_iff_gamma hdt,
    ← sq_lt_sq₀ (propelledGamma_pos hm hα).le (one_div_pos.mpr hdt).le,
    propelledGamma_sq hm hα, ieAlphaThreshold_def,
    div_lt_iff₀ (sub_sq_mul_sq_pos_of_lt hb hdt hstep)]
  have hpos : 0 < α * m ^ 2 * dt ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := scale_gamma_sq_identities (b := b) hm hα hdt
  constructor <;> intro h
  · linarith [mul_lt_mul_of_pos_left h hpos]
  · exact lt_of_mul_lt_mul_left (a := α * m ^ 2 * dt ^ 2) (by linarith) hpos.le

/-- Exact evaluation on the benchmark parameters `(m, b, dt) = (1, 1, 1 / 10)`:
`ieAlphaThreshold 1 1 (1 / 10) = 1 / 99` (`≈ 1.01 × 10⁻²`). -/
theorem ieAlphaThreshold_benchmark :
    ieAlphaThreshold 1 1 (1 / 10 : ℝ) = 1 / 99 := by
  rw [ieAlphaThreshold_def]
  norm_num

/-- Supercritical step-size negativity: when `0 < m`, `0 < α`, `0 < dt`, and `m ≤ b * dt`, the
second eigenvalue `Papers.arxiv_2302_02464.ieEigSecond m b α dt` is strictly negative for
**every** `α > 0`. -/
theorem ieEigSecond_neg_of_m_le_b_mul_dt (m b α dt : ℝ)
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hstep : m ≤ b * dt) :
    ieEigSecond m b α dt < 0 := by
  rw [ieEigSecond_neg_iff_gamma hdt]
  have hle : 1 / dt ≤ b / m := (div_le_div_iff₀ hdt hm).mpr (by linarith)
  exact hle.trans_lt (b_div_m_lt_propelledGamma hm hα)

/-- Concrete supercritical-step witness at the strictly positive parameters
`(m, b, α, dt) = (1, 1, 1, 2)`: the threshold denominator `1 ^ 2 - 1 ^ 2 * 2 ^ 2` and eigenvalue
denominator `1 - γ * 2` are nonzero, `α = 1 > ieAlphaThreshold 1 1 2 = -4 / 3`, yet
`ieEigSecond 1 1 1 2 < 0` and `ieEigSecond 1 1 1 2 ∈ spectrum ℝ (ieMatrix 1 1 1 2)`. -/
theorem ieEigSecond_counterexample_supercritical_step :
    (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 ≠ 0 ∧
      propelledGamma 1 1 1 * 2 ≠ 1 ∧
      ieAlphaThreshold 1 1 2 < 1 ∧
      ieEigSecond 1 1 1 2 < 0 ∧
      ieEigSecond 1 1 1 2 ∈ spectrum ℝ (ieMatrix 1 1 1 2) := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hdt : (0 : ℝ) < 2 := by norm_num
  have hneg : ieEigSecond 1 1 1 2 < 0 :=
    ieEigSecond_neg_of_m_le_b_mul_dt 1 1 1 2 hm hm hdt (by norm_num)
  have hreg : propelledGamma 1 1 1 * 2 ≠ 1 := by
    have hgt : 1 / (2 : ℝ) < propelledGamma 1 1 1 :=
      (ieEigSecond_neg_iff_gamma hdt).mp hneg
    linarith
  refine ⟨by norm_num, hreg, ?_, hneg, ?_⟩
  · rw [ieAlphaThreshold_def]
    norm_num
  · rw [spectrum_real_ieMatrix hm hm hdt hreg]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

end OscillationThreshold

/-! ### 4. Modal Coordinate Propagation and Multi-Step Oscillation Analysis -/

section ModalOscillation

/-- First equilibrium-centered modal coordinate along the `ieEigFirst` eigendirection:
`(v - v_p) - (b / m - γ) * (lam - λ_p)`. -/
noncomputable def ieModalFirst (m b a v_t α v lam : ℝ) : ℝ :=
  (v - propelledParticularState m b a v_t α) -
    (b / m - propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α)

lemma ieModalFirst_def (m b a v_t α v lam : ℝ) :
    ieModalFirst m b a v_t α v lam =
      (v - propelledParticularState m b a v_t α) -
        (b / m - propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α) := by
  rfl

/-- Second equilibrium-centered modal coordinate along the `ieEigSecond` eigendirection:
`(b / m + γ) * (lam - λ_p) - (v - v_p)`. -/
noncomputable def ieModalSecond (m b a v_t α v lam : ℝ) : ℝ :=
  (b / m + propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α) -
    (v - propelledParticularState m b a v_t α)

lemma ieModalSecond_def (m b a v_t α v lam : ℝ) :
    ieModalSecond m b a v_t α v lam =
      (b / m + propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α) -
        (v - propelledParticularState m b a v_t α) := by
  rfl

private lemma isImplicitEulerReducedStep_centered
    {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hα : 0 < α)
    (hstep : IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    ieParamQ m b dt * (lam_curr - propelledParticularAdjoint m b a v_t α) +
        ieParamR dt * (lam_prev - propelledParticularAdjoint m b a v_t α) -
        (v_curr - propelledParticularState m b a v_t α) = 0 ∧
      ieParamP m b dt * (v_curr - propelledParticularState m b a v_t α) -
        ieParamR dt * (v_prev - propelledParticularState m b a v_t α) +
        ieParamS m α * (lam_curr - propelledParticularAdjoint m b a v_t α) = 0 := by
  rw [isImplicitEulerReducedStep_iff] at hstep
  have hp1 := propelledParticularState_sub_b_div_m_mul_particularAdjoint
    (b := b) (a := a) (v_t := v_t) hm hα
  have hp2 := b_div_m_mul_particularState_add_particularAdjoint_div_eq_neg
    (b := b) (a := a) (v_t := v_t) hm hα
  have hqr : ieParamQ m b dt + ieParamR dt = b / m := by
    rw [ieParamQ_def, ieParamR_def]; ring
  have hpr : ieParamP m b dt - ieParamR dt = b / m := by
    rw [ieParamP_def, ieParamR_def]; ring
  refine ⟨?_, ?_⟩
  · linear_combination hstep.1 + hp1 - propelledParticularAdjoint m b a v_t α * hqr
  · rw [ieParamS_def] at hstep ⊢
    linear_combination hstep.2 - hp2 - propelledParticularState m b a v_t α * hpr

/-- Exact modal propagation for `Papers.arxiv_2302_02464.ieModalFirst` across any reduced
implicit Euler step: `ieModalFirst(..., v_curr, lam_curr) = ieEigFirst m b α dt *
ieModalFirst(..., v_prev, lam_prev)` for `0 < m`, `0 < α`, and `0 < dt` (even without avoiding the
`ieEigSecond` blow-out). -/
theorem ieModalFirst_step {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt)
    (hstep : IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    ieModalFirst m b a v_t α v_curr lam_curr =
      ieEigFirst m b α dt * ieModalFirst m b a v_t α v_prev lam_prev := by
  obtain ⟨hc1, hc2⟩ := isImplicitEulerReducedStep_centered hm hα hstep
  set γ := propelledGamma m b α
  set dv0 := v_prev - propelledParticularState m b a v_t α
  set dv1 := v_curr - propelledParticularState m b a v_t α
  set dl0 := lam_prev - propelledParticularAdjoint m b a v_t α
  set dl1 := lam_curr - propelledParticularAdjoint m b a v_t α
  have hden_ne : 1 + γ * dt ≠ 0 := by
    linarith [mul_pos (propelledGamma_pos (b := b) hm hα) hdt]
  have hm_ne : m ≠ 0 := hm.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hγ_sq : γ ^ 2 = b ^ 2 / m ^ 2 + 1 / (α * m ^ 2) := propelledGamma_sq hm hα
  have hrel : (1 + γ * dt) * (dv1 - (b / m - γ) * dl1) - (dv0 - (b / m - γ) * dl0) =
      ((b / m - γ) * dt) * (ieParamQ m b dt * dl1 + ieParamR dt * dl0 - dv1) +
      dt * (ieParamP m b dt * dv1 - ieParamR dt * dv0 + ieParamS m α * dl1) := by
    rw [ieParamP_def, ieParamQ_def, ieParamR_def, ieParamS_def]
    have hs : 1 / (α * m ^ 2) = γ ^ 2 - (b / m) ^ 2 := by rw [hγ_sq]; ring
    rw [hs]
    field_simp [hm_ne, hdt_ne]
    ring
  rw [hc1, hc2, mul_zero, mul_zero, add_zero, sub_eq_zero] at hrel
  rw [ieModalFirst_def, ieModalFirst_def, ieEigFirst_def, one_div, inv_mul_eq_div,
    eq_div_iff hden_ne]
  change (dv1 - (b / m - γ) * dl1) * (1 + γ * dt) = dv0 - (b / m - γ) * dl0
  linear_combination hrel

/-- The first implicit Euler modal coordinate `ieModalFirst` always strictly preserves sign across a
reduced step (`0 < curr * prev` whenever `prev ≠ 0`), because `0 < ieEigFirst m b α dt`. -/
theorem ieModalFirst_preserves_sign {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt)
    (hstep : IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr)
    (hne : ieModalFirst m b a v_t α v_prev lam_prev ≠ 0) :
    0 < ieModalFirst m b a v_t α v_curr lam_curr *
      ieModalFirst m b a v_t α v_prev lam_prev := by
  rw [ieModalFirst_step hm hα hdt hstep, mul_assoc, ← sq]
  exact mul_pos (ieEigFirst_pos hm hα hdt) (sq_pos_iff.mpr hne)

/-- Exact modal propagation for `Papers.arxiv_2302_02464.ieModalSecond` across a reduced
implicit Euler step: `ieModalSecond(..., v_curr, lam_curr) = ieEigSecond m b α dt *
ieModalSecond(..., v_prev, lam_prev)` whenever `0 < m`, `0 < α`, `0 < dt`, and
`propelledGamma m b α * dt ≠ 1`. -/
theorem ieModalSecond_step {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 1)
    (hstep : IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    ieModalSecond m b a v_t α v_curr lam_curr =
      ieEigSecond m b α dt * ieModalSecond m b a v_t α v_prev lam_prev := by
  obtain ⟨hc1, hc2⟩ := isImplicitEulerReducedStep_centered hm hα hstep
  set γ := propelledGamma m b α
  set dv0 := v_prev - propelledParticularState m b a v_t α
  set dv1 := v_curr - propelledParticularState m b a v_t α
  set dl0 := lam_prev - propelledParticularAdjoint m b a v_t α
  set dl1 := lam_curr - propelledParticularAdjoint m b a v_t α
  have hden_ne : 1 - γ * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  have hm_ne : m ≠ 0 := hm.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hγ_sq : γ ^ 2 = b ^ 2 / m ^ 2 + 1 / (α * m ^ 2) := propelledGamma_sq hm hα
  have hrel : (1 - γ * dt) * ((b / m + γ) * dl1 - dv1) - ((b / m + γ) * dl0 - dv0) =
      (-(b / m + γ) * dt) * (ieParamQ m b dt * dl1 + ieParamR dt * dl0 - dv1) -
      dt * (ieParamP m b dt * dv1 - ieParamR dt * dv0 + ieParamS m α * dl1) := by
    rw [ieParamP_def, ieParamQ_def, ieParamR_def, ieParamS_def]
    have hs : 1 / (α * m ^ 2) = γ ^ 2 - (b / m) ^ 2 := by rw [hγ_sq]; ring
    rw [hs]
    field_simp [hm_ne, hdt_ne]
    ring
  rw [hc1, hc2, mul_zero, mul_zero, sub_zero, sub_eq_zero] at hrel
  rw [ieModalSecond_def, ieModalSecond_def, ieEigSecond_def, one_div, inv_mul_eq_div,
    eq_div_iff hden_ne]
  change ((b / m + γ) * dl1 - dv1) * (1 - γ * dt) = (b / m + γ) * dl0 - dv0
  linear_combination hrel

/-- Sharp equivalence between step-by-step sign alternation of `ieModalSecond` and the oscillatory
regularization threshold `α < ieAlphaThreshold m b dt` in the subcritical step-size regime
(`0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`, `b * dt < m`, away from blow-out `γ * dt ≠ 1`) when
`ieModalSecond(..., v_prev, lam_prev) ≠ 0`. -/
theorem ieModalSecond_alternates_iff_lt_ieAlphaThreshold
    {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m)
    (hreg : propelledGamma m b α * dt ≠ 1)
    (hred : IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr)
    (hne : ieModalSecond m b a v_t α v_prev lam_prev ≠ 0) :
    ieModalSecond m b a v_t α v_curr lam_curr * ieModalSecond m b a v_t α v_prev lam_prev < 0 ↔
      α < ieAlphaThreshold m b dt := by
  have hsq : 0 < ieModalSecond m b a v_t α v_prev lam_prev ^ 2 := sq_pos_iff.mpr hne
  rw [ieModalSecond_step hm hα hdt hreg hred, mul_assoc, ← sq, mul_neg_iff,
    ← ieEigSecond_neg_iff_lt_ieAlphaThreshold hm hb hα hdt hstep]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.2 hsq.not_gt) (fun h2 ↦ h2.1),
    fun h ↦ Or.inr ⟨h, hsq⟩⟩

/-- Sharp equivalence between step-by-step sign preservation of `ieModalSecond` and the
non-oscillatory regularization threshold `ieAlphaThreshold m b dt < α` in the subcritical step-size
regime (`0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`, `b * dt < m`, away from blow-out `γ * dt ≠ 1`) when
`ieModalSecond(..., v_prev, lam_prev) ≠ 0`. -/
theorem ieModalSecond_preserves_sign_iff_gt_ieAlphaThreshold
    {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < m)
    (hreg : propelledGamma m b α * dt ≠ 1)
    (hred : IsImplicitEulerReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr)
    (hne : ieModalSecond m b a v_t α v_prev lam_prev ≠ 0) :
    0 < ieModalSecond m b a v_t α v_curr lam_curr *
        ieModalSecond m b a v_t α v_prev lam_prev ↔
      ieAlphaThreshold m b dt < α := by
  have hsq : 0 < ieModalSecond m b a v_t α v_prev lam_prev ^ 2 := sq_pos_iff.mpr hne
  rw [ieModalSecond_step hm hα hdt hreg hred, mul_assoc, ← sq, mul_pos_iff,
    ← ieEigSecond_pos_iff_gt_ieAlphaThreshold hm hb hα hdt hstep]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.2 hsq.not_gt),
    fun h ↦ Or.inl ⟨h, hsq⟩⟩

/-- Concrete four-step (`N = 4`) oscillatory benchmark witness for
`Papers.arxiv_2302_02464.IsImplicitEulerHBVP` on
`(m, b, a, v_o, v_t, α, dt) = (1, 1, 1, 0, 20, 1 / 1000, 1 / 10)` (`α = 1 / 1000 < 1 / 99 =
α_{th,iE}`): exhibits alternating adjoint signs (`0 < lam 0`, `lam 1 < 0`, `0 < lam 2`,
`lam 3 < 0`) and alternating velocity increments (`v 0 < v 1`, `v 2 < v 1`, `v 2 < v 3`,
`v 4 < v 3`). -/
theorem exists_isImplicitEulerHBVP_benchmark_four_oscillatory :
    ∃ v lam u : Fin 5 → ℝ,
      IsImplicitEulerHBVP 1 1 1 0 20 (1 / 1000) (1 / 10) 4 v lam u ∧
        (0 < lam 0 ∧ lam 1 < 0 ∧ 0 < lam 2 ∧ lam 3 < 0) ∧
        (v 0 < v 1 ∧ v 2 < v 1 ∧ v 2 < v 3 ∧ v 4 < v 3) := by
  refine ⟨![0, 41983390 / 1656641, 27452259 / 1656641, 35337459 / 1656641, 31974359 / 1656641],
      ![4679304621 / 16566410000, -463473931 / 1656641000, 11620241 / 165664100,
        -1158461 / 16566410, 0],
      ![0, 463473931 / 1656641, -116202410 / 1656641, 115846100 / 1656641, 0],
      ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  rw [isImplicitEulerHBVP_iff]
  refine ⟨rfl, rfl, fun k ↦ ?_⟩
  fin_cases k <;>
    · rw [isImplicitEulerStep_iff]
      dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_mk, Fin.succ_mk]
      norm_num

end ModalOscillation

end Papers.arxiv_2302_02464

end
