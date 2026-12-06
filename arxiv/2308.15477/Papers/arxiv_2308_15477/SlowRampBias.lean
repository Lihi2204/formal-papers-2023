module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Amakhin, Anton Chizhov, Guillaume
   Girier, Mathieu Desroches, Jan Sieber, Serafim Rodrigues, "Observing hidden neuronal states
   in experiments", arXiv:2308.15477 (v3), https://arxiv.org/abs/2308.15477. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15477.Models
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Slow-Ramp Systematic Bias and Dominant-Mode Spectral Projection

This module formalizes the first-order slow-ramp bias formulas for voltage-clamp (VC) and
current-clamp (CC) electrophysiology protocols, the numerical bounds for experimental ramp speeds
and half-decay times, the 1D and multi-dimensional implicit-differentiation derivations along
differential trajectories, the dominant-eigenmode rank-1 spectral projection under complex
spectral-gap and observability conditions, the conductance-based membrane instantiation, and the
electrode-current capacitive decomposition.

## Main declarations

- `Papers.arxiv_2308_15477.halfDecayTime`,
  `Papers.arxiv_2308_15477.decayRateOfHalfTime`: conversion between exponential decay rate
  `\alpha` and half-decay time `\tau_{1/2} = \ln 2 / \alpha`.
- `Papers.arxiv_2308_15477.vcRampBias_voltage_shift_lt`,
  `Papers.arxiv_2308_15477.vcRecastSpeed_bound`,
  `Papers.arxiv_2308_15477.ccSpikingMinBias_lt`: numerical bias and speed bounds for slow VC and
  CC ramps wired to `decayRateOfHalfTime` and `HasDerivAt`.
- `Papers.arxiv_2308_15477.implicit_deriv_eq_curve`,
  `Papers.arxiv_2308_15477.scalar_ramp_bias_exact`,
  `Papers.arxiv_2308_15477.estimated_ramp_bias_second_order`,
  `Papers.arxiv_2308_15477.estimated_scalar_ramp_bias_second_order`: scalar implicit
  differentiation along the equilibrium `(I, V)` curve, ODE-derived first-order ramp bias
  identity, and second-order accuracy of empirical slope/decay-rate estimates.
- `Papers.arxiv_2308_15477.multidim_implicit_deriv`,
  `Papers.arxiv_2308_15477.multidim_implicit_deriv_solve`,
  `Papers.arxiv_2308_15477.dominant_mode_normalization`,
  `Papers.arxiv_2308_15477.rankOneSpectralInverse`,
  `Papers.arxiv_2308_15477.rankOneSpectralInverseComplex`,
  `Papers.arxiv_2308_15477.toComplexVec`,
  `Papers.arxiv_2308_15477.toRealVec`,
  `Papers.arxiv_2308_15477.biorthogonal_spectral_inverse_left_inv`,
  `Papers.arxiv_2308_15477.biorthogonal_spectral_inverse_right_inv`,
  `Papers.arxiv_2308_15477.spectral_gap_inverse_remainder_bound`,
  `Papers.arxiv_2308_15477.real_spectral_gap_inverse_bound`,
  `Papers.arxiv_2308_15477.eqCurve_deriv_aligned_with_dominant`,
  `Papers.arxiv_2308_15477.multidim_ramp_output_bias`,
  `Papers.arxiv_2308_15477.multidim_ramp_output_bias_spectral_bound`,
  `Papers.arxiv_2308_15477.multidim_ramp_output_bias_rankOne`,
  `Papers.arxiv_2308_15477.conductanceMembrane_ramp_bias`: multi-dimensional slow-fast
  equilibrium tangent, dominant left/right eigenvector normalization, complex-eigenvalue
  biorthogonal spectral inverse and `O(\beta^{-1})` remainder bound, ODE-wired output bias
  decomposition, and instantiation on `ConductanceMembrane`.
- `Papers.arxiv_2308_15477.electrode_current_eq_ionic_plus_capacitive`,
  `Papers.arxiv_2308_15477.electrode_current_bias_correction`,
  `Papers.arxiv_2308_15477.electrode_capacitive_correction_first_order_counterexample`:
  differential relation between feedback electrode current `g_{\mathrm{c}}(V_{\mathrm{h}} - V)`,
  total ionic current `\sum_j I_j(x_j, V)`, and capacitive current `C \dot{V}`.

## Source correspondence

- `ACGDSR_main_and_SI.tex`:
  - Eq. `\eqref{eq:close}` (lines 232–240), Eq. `\eqref{eq:VCSRI}` (lines 247–253), &
    Eq. `\eqref{eq:286}` / spiking bias estimate (lines 285–290): `halfDecayTime`,
    `decayRateOfHalfTime`, `exp_neg_mul_halfDecayTime`, `vcRampBias_voltage_shift_lt`,
    `vcRecastSpeed_bound`, `ccSpikingMinBias_lt`.
  - SI Section S6 `\label{sec:projection}`, Eq. `\eqref{eq:SM:close}` &
    Eq. `\eqref{proj:SM:ieqalpha:est}` (lines 609–617): `inv_decayRateOfHalfTime`,
    `halfDecayTime_decayRateOfHalfTime`, `implicit_deriv_eq_curve`, `scalar_ramp_bias_exact`,
    `estimated_ramp_bias_second_order`, `estimated_scalar_ramp_bias_second_order`.
  - SI Section S6, Eqs. `\eqref{gen:SM:slowfast}`–`\eqref{SM:outputapprox}` (lines 625–656):
    `multidim_implicit_deriv`, `multidim_implicit_deriv_solve`, `dominant_mode_normalization`,
    `rankOneSpectralInverse`, `rankOneSpectralInverse_apply_J_apply_self`,
    `rankOneSpectralInverse_uninverted_alpha_counterexample`,
    `eqCurve_deriv_uninverted_alpha_counterexample`, `rankOneSpectralInverseComplex`,
    `toComplexVec`, `inner_toComplexVec`, `toRealVec`, `norm_toRealVec_le`,
    `biorthogonal_spectral_inverse_left_inv`, `biorthogonal_spectral_inverse_right_inv`,
    `spectral_gap_inverse_remainder_bound`, `real_spectral_gap_inverse_bound`,
    `eqCurve_deriv_aligned_with_dominant`, `multidim_ramp_output_bias`,
    `multidim_ramp_output_bias_spectral_bound`, `multidim_ramp_output_bias_rankOne`,
    `conductanceMembrane_ramp_bias`.
  - SI Section S6 (line 657): `electrode_current_eq_ionic_plus_capacitive`,
    `electrode_current_bias_correction`,
    `electrode_capacitive_correction_first_order_counterexample`.
-/

public section

namespace Papers.arxiv_2308_15477

noncomputable section

/-! ### Half-Decay Time and Exponential Decay Rate -/

/-- Half-decay time `\tau_{1/2} = \ln 2 / \alpha` associated to an exponential decay rate
`\alpha`. -/
def halfDecayTime (α : ℝ) : ℝ :=
  Real.log 2 / α

/-- Definitional expansion of `halfDecayTime`. -/
theorem halfDecayTime_def (α : ℝ) : halfDecayTime α = Real.log 2 / α := by
  unfold halfDecayTime
  rfl

/-- Exponential decay rate `\alpha = \ln 2 / \tau_{1/2}` associated to a half-decay time
`\tau_{1/2}`. -/
def decayRateOfHalfTime (τ_half : ℝ) : ℝ :=
  Real.log 2 / τ_half

/-- Definitional expansion of `decayRateOfHalfTime`. -/
theorem decayRateOfHalfTime_def (τ_half : ℝ) :
    decayRateOfHalfTime τ_half = Real.log 2 / τ_half := by
  unfold decayRateOfHalfTime
  rfl

/-- An exponential transient `t \mapsto e^{-\alpha t}` decays by a factor of `1 / 2` at
`t = \tau_{1/2} = \ln 2 / \alpha` when `0 < \alpha`. -/
theorem exp_neg_mul_halfDecayTime {α : ℝ} (hα : 0 < α) :
    Real.exp (-α * halfDecayTime α) = 1 / 2 := by
  unfold halfDecayTime
  have hexp : -α * (Real.log 2 / α) = -Real.log 2 := by
    field_simp [hα.ne']
  rw [hexp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Inverse decay rate `\alpha^{-1} = \tau_{1/2} / \ln 2` in Eq. `\eqref{proj:SM:ieqalpha:est}`. -/
theorem inv_decayRateOfHalfTime (τ_half : ℝ) :
    (decayRateOfHalfTime τ_half)⁻¹ = τ_half / Real.log 2 := by
  unfold decayRateOfHalfTime
  rw [inv_div]

/-- `halfDecayTime` and `decayRateOfHalfTime` are mutual inverses for `0 < \tau_{1/2}`. -/
theorem halfDecayTime_decayRateOfHalfTime {τ_half : ℝ} (hτ : 0 < τ_half) :
    halfDecayTime (decayRateOfHalfTime τ_half) = τ_half := by
  unfold halfDecayTime decayRateOfHalfTime
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hτ_ne : τ_half ≠ 0 := hτ.ne'
  field_simp

/-! ### Numerical Slow-Ramp Bias and Speed Estimates -/

/-- Effective voltage shift `|\dot{V}_{\mathrm{h}}(t) \alpha^{-1}| = |\dot{V}_{\mathrm{h}}(t)
\tau_{1/2} / \ln 2| < 0.2\,\mathrm{mV}` in Eq. `\eqref{eq:close}` for
`\dot{V}_{\mathrm{h}}(t) = 1.83\,\mathrm{mV/s}` and `0 < \tau_{1/2} \le 0.075\,\mathrm{s}`. -/
theorem vcRampBias_voltage_shift_lt {V_h : ℝ → ℝ} {t dV_h τ_half : ℝ}
    (hVh : HasDerivAt V_h dV_h t) (hdV : dV_h = 183 / 100)
    (hτ0 : 0 < τ_half) (hτ1 : τ_half ≤ 75 / 1000) :
    0 < decayRateOfHalfTime τ_half ∧
      |deriv V_h t * (decayRateOfHalfTime τ_half)⁻¹| < 2 / 10 := by
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log 2 := by linarith
  refine ⟨by rw [decayRateOfHalfTime_def]; exact div_pos hlog_pos hτ0, ?_⟩
  rw [hVh.deriv, hdV, inv_decayRateOfHalfTime]
  have hnum : (183 / 100 : ℝ) * τ_half < (2 / 10 : ℝ) * Real.log 2 := by linarith
  calc
    |(183 / 100 : ℝ) * (τ_half / Real.log 2)|
        = ((183 / 100 : ℝ) * τ_half) / Real.log 2 := by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (div_nonneg hτ0.le hlog_pos.le))]
          ring
    _ < ((2 / 10 : ℝ) * Real.log 2) / Real.log 2 := div_lt_div_of_pos_right hnum hlog_pos
    _ = 2 / 10 := mul_div_cancel_right₀ (2 / 10 : ℝ) hlog_pos.ne'

/-- Chain-rule time derivative `\dot{I}_{\mathrm{vc,sm}}(V_{\mathrm{h}}(t)) =
\varepsilon \Delta_{I,\mathrm{vc}}(t)` and upper bound `|\Delta_{I,\mathrm{vc}}(t)| =
|I_{\mathrm{vc,sm}}'(V_{\mathrm{h}}(t)) \Delta_V| < 3.7\,\mathrm{pA/ms}` in Eq. `\eqref{eq:VCSRI}`
when `|I_{\mathrm{vc,sm}}'(V_{\mathrm{h}}(t))| \le 20` and `\Delta_V = 0.183\,\mathrm{mV/ms}`. -/
theorem vcRecastSpeed_bound {I_vc_sm V_h : ℝ → ℝ} {t ε Δ_V dI_sm : ℝ}
    (hI : HasDerivAt I_vc_sm dI_sm (V_h t)) (hV : HasDerivAt V_h (ε * Δ_V) t)
    (hdI : |dI_sm| ≤ 20) (hΔ : Δ_V = 183 / 1000) :
    deriv (fun s ↦ I_vc_sm (V_h s)) t = ε * (dI_sm * Δ_V) ∧ |dI_sm * Δ_V| < 37 / 10 := by
  refine ⟨(hasDerivAt_smoothedVC_comp hI hV).deriv, ?_⟩
  rw [abs_mul, hΔ]
  norm_num
  linarith

/-- First-order current-clamp spiking-minimum bias bound
`|(V_{\min} \circ I_{\mathrm{h}})'(t) \tau_{1/2} / \ln 2| < 0.14\,\mathrm{mV}` when
`|V_{\min}'(I_{\mathrm{h}}(t))| \le 8 / 120\,\mathrm{mV/pA}`,
`|\dot{I}_{\mathrm{h}}(t)| \le 7\,\mathrm{pA/s}`, and `0 < \tau_{1/2} \le 0.2\,\mathrm{s}`. -/
theorem ccSpikingMinBias_lt {V_min I_h : ℝ → ℝ} {t dV_min dI_h τ_half : ℝ}
    (hV : HasDerivAt V_min dV_min (I_h t)) (hI : HasDerivAt I_h dI_h t)
    (hdV : |dV_min| ≤ 8 / 120) (hdI : |dI_h| ≤ 7)
    (hτ0 : 0 < τ_half) (hτ1 : τ_half ≤ 2 / 10) :
    0 < decayRateOfHalfTime τ_half ∧
      |deriv (fun s ↦ V_min (I_h s)) t * (decayRateOfHalfTime τ_half)⁻¹| < 14 / 100 := by
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log 2 := by linarith
  refine ⟨by rw [decayRateOfHalfTime_def]; exact div_pos hlog_pos hτ0, ?_⟩
  have hcomp : HasDerivAt (fun s ↦ V_min (I_h s)) (dV_min * dI_h) t := hV.comp t hI
  rw [hcomp.deriv, inv_decayRateOfHalfTime, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hτ0.le hlog_pos.le)]
  have hprod : |dV_min| * |dI_h| ≤ (8 / 120 : ℝ) * 7 := by gcongr
  have hnum : (8 / 120 : ℝ) * 7 * τ_half < (14 / 100 : ℝ) * Real.log 2 := by linarith
  calc
    |dV_min| * |dI_h| * (τ_half / Real.log 2)
        ≤ (8 / 120 : ℝ) * 7 * (τ_half / Real.log 2) := by gcongr
    _ = ((8 / 120 : ℝ) * 7 * τ_half) / Real.log 2 := by ring
    _ < ((14 / 100 : ℝ) * Real.log 2) / Real.log 2 := div_lt_div_of_pos_right hnum hlog_pos
    _ = 14 / 100 := mul_div_cancel_right₀ (14 / 100 : ℝ) hlog_pos.ne'

/-! ### Scalar Implicit Differentiation and First-Order Ramp Bias -/

/-- Implicit differentiation along the scalar equilibrium curve
`f_{IV}(I_{\mathrm{eq}}(V_{\mathrm{h}}), V_{\mathrm{h}}) = 0`: with `\alpha = -\partial_1 f_{IV}`,
we have `\partial_2 f_{IV} = \alpha I_{\mathrm{eq}}'(V_{\mathrm{h}})`. -/
theorem implicit_deriv_eq_curve {f_IV : ℝ × ℝ → ℝ} {I_eq : ℝ → ℝ} {df : ℝ × ℝ →L[ℝ] ℝ}
    {V_h₀ dI_eq α : ℝ} (heq : ∀ V_h, f_IV (I_eq V_h, V_h) = 0)
    (hf : HasFDerivAt f_IV df (I_eq V_h₀, V_h₀)) (hI : HasDerivAt I_eq dI_eq V_h₀)
    (hα : α = -df (1, 0)) :
    df (0, 1) = α * dI_eq := by
  have hprod : HasFDerivAt (fun V_h : ℝ ↦ (I_eq V_h, V_h))
      ((ContinuousLinearMap.toSpanSingleton ℝ dI_eq).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) V_h₀ :=
    hI.hasFDerivAt.prodMk (hasDerivAt_id V_h₀).hasFDerivAt
  have hcomp : HasDerivAt (fun V_h ↦ f_IV (I_eq V_h, V_h)) (df (dI_eq, 1)) V_h₀ := by
    simpa [Function.comp_def] using
      (HasFDerivAt.comp (f := fun V_h : ℝ ↦ (I_eq V_h, V_h)) V_h₀ hf hprod).hasDerivAt
  have hzero : HasDerivAt (fun V_h ↦ f_IV (I_eq V_h, V_h)) 0 V_h₀ := by
    simpa [heq] using hasDerivAt_const V_h₀ (0 : ℝ)
  have hderiv : df (dI_eq, 1) = 0 := hcomp.unique hzero
  have hsplit : (dI_eq, (1 : ℝ)) = dI_eq • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hderiv
  rw [hα]
  linarith

/-- Exact ODE-derived algebraic decomposition for Eq. `\eqref{eq:SM:close}`: along a trajectory
`\dot{I}_{\mathrm{vc}}(t) = f_{IV}(I_{\mathrm{vc}}(t), V_{\mathrm{h}}(t))` near an equilibrium
curve `f_{IV}(I_{\mathrm{eq}}(v), v) = 0` with `\alpha = -\partial_1 f_{IV} > 0`, implicit
differentiation gives `\partial_2 f_{IV} = \alpha I_{\mathrm{eq}}'` and
`I_{\mathrm{eq}}(V_{\mathrm{h}}(t)) - I_{\mathrm{vc}}(t) = I_{\mathrm{eq}}'(V_{\mathrm{h}}(t))
\dot{V}_{\mathrm{h}}(t) / \alpha + (r_{\mathrm{dyn}} - r_{\mathrm{lin}}) / \alpha`, where
`r_{\mathrm{dyn}} = \dot{I}_{\mathrm{vc}}(t) - (I_{\mathrm{eq}} \circ V_{\mathrm{h}})'(t)` is the
tracking-rate remainder and `r_{\mathrm{lin}}` is the first-order Taylor remainder of `f_{IV}` at
`(I_{\mathrm{eq}}(V_{\mathrm{h}}(t)), V_{\mathrm{h}}(t))`. -/
theorem scalar_ramp_bias_exact {f_IV : ℝ × ℝ → ℝ} {I_eq I_vc V_h : ℝ → ℝ}
    {df : ℝ × ℝ →L[ℝ] ℝ} {t dV_h dI_eq α : ℝ}
    (hα_pos : 0 < α) (hα : α = -df (1, 0))
    (heq : ∀ v, f_IV (I_eq v, v) = 0)
    (hf : HasFDerivAt f_IV df (I_eq (V_h t), V_h t))
    (hI_eq : HasDerivAt I_eq dI_eq (V_h t))
    (hV_h : HasDerivAt V_h dV_h t)
    (hode : HasDerivAt I_vc (f_IV (I_vc t, V_h t)) t) :
    let rem_dyn := deriv I_vc t - deriv (fun s ↦ I_eq (V_h s)) t
    let rem_lin :=
      f_IV (I_vc t, V_h t) - f_IV (I_eq (V_h t), V_h t) - df (I_vc t - I_eq (V_h t), 0)
    df (0, 1) = α * dI_eq ∧
      I_eq (V_h t) - I_vc t = dI_eq * dV_h / α + (rem_dyn - rem_lin) / α := by
  refine ⟨implicit_deriv_eq_curve heq hf hI_eq hα, ?_⟩
  have hcomp_deriv : deriv (fun s ↦ I_eq (V_h s)) t = dI_eq * dV_h := (hI_eq.comp t hV_h).deriv
  have hsmul : df (I_vc t - I_eq (V_h t), 0) = -α * (I_vc t - I_eq (V_h t)) := by
    have hvec : (I_vc t - I_eq (V_h t), (0 : ℝ)) =
        (I_vc t - I_eq (V_h t)) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_smul, smul_eq_mul, hα]
    ring
  rw [hode.deriv, hcomp_deriv, heq (V_h t), hsmul, ← add_div, eq_div_iff hα_pos.ne']
  ring

/-- Second-order accuracy of substituting first-order empirical estimates
`I_{\mathrm{vc,curve}}'(V_{\mathrm{h}}(t))` and `(\ln 2 / \tau_{1/2})^{-1}` (`\tau_{1/2} > 0`)
for `I_{\mathrm{eq}}'(V_{\mathrm{h}}(t))` and `\alpha^{-1}` (`\alpha > 0`) in
Eq. `\eqref{proj:SM:ieqalpha:est}` when `|\dot{V}_{\mathrm{h}}(t)| \le C_V \varepsilon` and
`0 \le \varepsilon`. -/
theorem estimated_ramp_bias_second_order
    {I_eq I_vc_curve V_h : ℝ → ℝ} {t dI_eq_est dI_eq dV_h τ_half α C_V C_I C_α ε : ℝ}
    (hα : 0 < α) (hτ : 0 < τ_half) (hε : 0 ≤ ε)
    (hI_eq : HasDerivAt I_eq dI_eq (V_h t))
    (hI_est : HasDerivAt I_vc_curve dI_eq_est (V_h t))
    (hV_h : HasDerivAt V_h dV_h t)
    (hV : |deriv V_h t| ≤ C_V * ε)
    (hI : |deriv I_vc_curve (V_h t) - deriv I_eq (V_h t)| ≤ C_I * ε)
    (hinv : |(decayRateOfHalfTime τ_half)⁻¹ - α⁻¹| ≤ C_α * ε) :
    0 < decayRateOfHalfTime τ_half ∧
    |deriv I_vc_curve (V_h t) * (decayRateOfHalfTime τ_half)⁻¹ * deriv V_h t -
        deriv I_eq (V_h t) * deriv V_h t / α| ≤
      (C_I * α⁻¹ + |deriv I_eq (V_h t)| * C_α + C_I * C_α * ε) * C_V * ε ^ 2 := by
  have hrate_pos : 0 < decayRateOfHalfTime τ_half := by
    rw [decayRateOfHalfTime_def]
    exact div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hτ
  refine ⟨hrate_pos, ?_⟩
  rw [hI_eq.deriv] at hI ⊢
  rw [hI_est.deriv] at hI ⊢
  rw [hV_h.deriv] at hV ⊢
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
  have hdiff : dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ - dI_eq * α⁻¹ =
      (dI_eq_est - dI_eq) * α⁻¹ + dI_eq * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹) +
        (dI_eq_est - dI_eq) * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹) := by ring
  have hprod_bound : |dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ - dI_eq * α⁻¹| ≤
      (C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * ε := by
    calc
      |dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ - dI_eq * α⁻¹|
          = |(dI_eq_est - dI_eq) * α⁻¹ + dI_eq * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹) +
              (dI_eq_est - dI_eq) * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹)| := by rw [hdiff]
      _ ≤ |(dI_eq_est - dI_eq) * α⁻¹ + dI_eq * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹)| +
            |(dI_eq_est - dI_eq) * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹)| := abs_add_le _ _
      _ ≤ |(dI_eq_est - dI_eq) * α⁻¹| + |dI_eq * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹)| +
            |(dI_eq_est - dI_eq) * ((decayRateOfHalfTime τ_half)⁻¹ - α⁻¹)| := by
          gcongr
          exact abs_add_le _ _
      _ = |dI_eq_est - dI_eq| * α⁻¹ + |dI_eq| * |(decayRateOfHalfTime τ_half)⁻¹ - α⁻¹| +
            |dI_eq_est - dI_eq| * |(decayRateOfHalfTime τ_half)⁻¹ - α⁻¹| := by
          simp [abs_mul, abs_of_pos hinv_pos]
      _ ≤ (C_I * ε) * α⁻¹ + |dI_eq| * (C_α * ε) + (C_I * ε) * (C_α * ε) := by
          have hI_nonneg : 0 ≤ C_I * ε := (abs_nonneg _).trans hI
          gcongr
      _ = (C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * ε := by ring
  have hcoef_nonneg : 0 ≤ (C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * ε :=
    (abs_nonneg _).trans hprod_bound
  have hV_nonneg : 0 ≤ C_V * ε := (abs_nonneg _).trans hV
  calc
    |dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ * dV_h - dI_eq * dV_h / α|
        = |(dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ - dI_eq * α⁻¹) * dV_h| := by ring_nf
    _ = |dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ - dI_eq * α⁻¹| * |dV_h| := abs_mul _ _
    _ ≤ ((C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * ε) * (C_V * ε) := by gcongr
    _ = (C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * C_V * |ε| ^ 2 := by
          rw [sq_abs]
          ring
    _ = (C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * C_V * ε ^ 2 := by
          rw [abs_of_nonneg hε]

/-- End-to-end `O(\varepsilon^2)` accuracy of the empirical bias estimator
`I_{\mathrm{vc,curve}}'(V_{\mathrm{h}}(t)) (\ln 2 / \tau_{1/2})^{-1} \dot{V}_{\mathrm{h}}(t)`
relative to the true dynamic bias `I_{\mathrm{eq}}(V_{\mathrm{h}}(t)) - I_{\mathrm{vc}}(t)` along
an ODE trajectory when the tracking and linearization remainders are `O(\varepsilon^2)`. -/
theorem estimated_scalar_ramp_bias_second_order
    {f_IV : ℝ × ℝ → ℝ} {I_eq I_vc I_vc_curve V_h : ℝ → ℝ} {df : ℝ × ℝ →L[ℝ] ℝ}
    {t dV_h dI_eq dI_eq_est τ_half α C_V C_I C_α C_dyn C_lin ε : ℝ}
    (hα_pos : 0 < α) (hτ : 0 < τ_half) (hε : 0 ≤ ε) (hα : α = -df (1, 0))
    (heq : ∀ v, f_IV (I_eq v, v) = 0)
    (hf : HasFDerivAt f_IV df (I_eq (V_h t), V_h t))
    (hI_eq : HasDerivAt I_eq dI_eq (V_h t))
    (hI_est : HasDerivAt I_vc_curve dI_eq_est (V_h t))
    (hV_h : HasDerivAt V_h dV_h t)
    (hode : HasDerivAt I_vc (f_IV (I_vc t, V_h t)) t)
    (hV : |deriv V_h t| ≤ C_V * ε)
    (hI : |deriv I_vc_curve (V_h t) - deriv I_eq (V_h t)| ≤ C_I * ε)
    (hinv : |(decayRateOfHalfTime τ_half)⁻¹ - α⁻¹| ≤ C_α * ε)
    (hdyn : |deriv I_vc t - deriv (fun s ↦ I_eq (V_h s)) t| ≤ C_dyn * ε ^ 2)
    (hlin :
      |f_IV (I_vc t, V_h t) - f_IV (I_eq (V_h t), V_h t) - df (I_vc t - I_eq (V_h t), 0)| ≤
        C_lin * ε ^ 2) :
    0 < decayRateOfHalfTime τ_half ∧
    |deriv I_vc_curve (V_h t) * (decayRateOfHalfTime τ_half)⁻¹ * deriv V_h t -
        (I_eq (V_h t) - I_vc t)| ≤
      ((C_I * α⁻¹ + |deriv I_eq (V_h t)| * C_α + C_I * C_α * ε) * C_V +
        (C_dyn + C_lin) * α⁻¹) * ε ^ 2 := by
  have hexact := (scalar_ramp_bias_exact hα_pos hα heq hf hI_eq hV_h hode).2
  obtain ⟨hrate_pos, hest⟩ :=
    estimated_ramp_bias_second_order hα_pos hτ hε hI_eq hI_est hV_h hV hI hinv
  refine ⟨hrate_pos, ?_⟩
  rw [hI_eq.deriv] at hest ⊢
  rw [hI_est.deriv] at hest ⊢
  rw [hV_h.deriv] at hest ⊢
  set rem_dyn := deriv I_vc t - deriv (fun s ↦ I_eq (V_h s)) t
  set rem_lin :=
    f_IV (I_vc t, V_h t) - f_IV (I_eq (V_h t), V_h t) - df (I_vc t - I_eq (V_h t), 0)
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  have hrem_bound : |(rem_dyn - rem_lin) / α| ≤ (C_dyn + C_lin) * α⁻¹ * ε ^ 2 := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos hinv_pos]
    calc
      |rem_dyn - rem_lin| * α⁻¹
          ≤ (|rem_dyn| + |rem_lin|) * α⁻¹ := by gcongr; exact abs_sub _ _
      _ ≤ (C_dyn * ε ^ 2 + C_lin * ε ^ 2) * α⁻¹ := by gcongr
      _ = (C_dyn + C_lin) * α⁻¹ * ε ^ 2 := by ring
  calc
    |dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ * dV_h - (I_eq (V_h t) - I_vc t)|
        = |(dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ * dV_h - dI_eq * dV_h / α) -
            (rem_dyn - rem_lin) / α| := by rw [hexact]; ring_nf
    _ ≤ |dI_eq_est * (decayRateOfHalfTime τ_half)⁻¹ * dV_h - dI_eq * dV_h / α| +
          |(rem_dyn - rem_lin) / α| := abs_sub _ _
    _ ≤ (C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * C_V * ε ^ 2 +
          (C_dyn + C_lin) * α⁻¹ * ε ^ 2 := add_le_add hest hrem_bound
    _ = ((C_I * α⁻¹ + |dI_eq| * C_α + C_I * C_α * ε) * C_V +
          (C_dyn + C_lin) * α⁻¹) * ε ^ 2 := by ring

/-! ### Multi-Dimensional Implicit Differentiation and Dominant-Mode Spectral Projection -/

section ImplicitDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multi-dimensional implicit differentiation along the equilibrium curve
`f(y_{\mathrm{eq}}(V_{\mathrm{h}}), V_{\mathrm{h}}) = 0`:
`J y_{\mathrm{eq}}'(V_{\mathrm{h}}) + \partial_2 f(y_{\mathrm{eq}}(V_{\mathrm{h}}), V_{\mathrm{h}})
= 0`. -/
theorem multidim_implicit_deriv {f : E × ℝ → E} {y_eq : ℝ → E} {df : E × ℝ →L[ℝ] E}
    {V_h₀ : ℝ} {dy_eq : E} (heq : ∀ V_h, f (y_eq V_h, V_h) = 0)
    (hf : HasFDerivAt f df (y_eq V_h₀, V_h₀)) (hy : HasDerivAt y_eq dy_eq V_h₀) :
    df.comp (ContinuousLinearMap.inl ℝ E ℝ) dy_eq + df (0, 1) = 0 := by
  have hprod : HasFDerivAt (fun V_h : ℝ ↦ (y_eq V_h, V_h))
      ((ContinuousLinearMap.toSpanSingleton ℝ dy_eq).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) V_h₀ :=
    hy.hasFDerivAt.prodMk (hasDerivAt_id V_h₀).hasFDerivAt
  have hcomp : HasDerivAt (fun V_h ↦ f (y_eq V_h, V_h)) (df (dy_eq, 1)) V_h₀ := by
    simpa [Function.comp_def] using
      (HasFDerivAt.comp (f := fun V_h : ℝ ↦ (y_eq V_h, V_h)) V_h₀ hf hprod).hasDerivAt
  have hzero : HasDerivAt (fun V_h ↦ f (y_eq V_h, V_h)) 0 V_h₀ := by
    simpa [heq] using hasDerivAt_const V_h₀ (0 : E)
  have hderiv : df (dy_eq, 1) = 0 := hcomp.unique hzero
  have hsplit : (dy_eq, (1 : ℝ)) =
      ContinuousLinearMap.inl ℝ E ℝ dy_eq + ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add] at hderiv
  exact hderiv

/-- Explicit equilibrium tangent `y_{\mathrm{eq}}'(V_{\mathrm{h}}) = -J^{-1} \partial_2 f` when the
state Jacobian `J = \partial_1 f` is invertible via `e : E ≃L[ℝ] E`. -/
theorem multidim_implicit_deriv_solve {f : E × ℝ → E} {y_eq : ℝ → E} {df : E × ℝ →L[ℝ] E}
    {V_h₀ : ℝ} {dy_eq : E} (e : E ≃L[ℝ] E)
    (heq : ∀ V_h, f (y_eq V_h, V_h) = 0)
    (hf : HasFDerivAt f df (y_eq V_h₀, V_h₀)) (hy : HasDerivAt y_eq dy_eq V_h₀)
    (he : (e : E →L[ℝ] E) = df.comp (ContinuousLinearMap.inl ℝ E ℝ)) :
    dy_eq = -(e.symm (df (0, 1))) := by
  have hJ : (e : E →L[ℝ] E) dy_eq + df (0, 1) = 0 := by
    rw [he]
    exact multidim_implicit_deriv heq hf hy
  have hedy : e dy_eq = -(df (0, 1)) := eq_neg_of_add_eq_zero_left hJ
  rw [← map_neg]
  exact (e.symm_apply_eq.mpr hedy.symm).symm

end ImplicitDiff

section MultiDim

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- Biorthogonal and output-observable normalization of dominant right (`y_{\mathrm{ev}}`) and left
(`y_{\mathrm{ad}}`) eigenvectors of `J` for eigenvalue `-\alpha`, achieving
`\langle c, y_{\mathrm{ev}}' \rangle = 1` and
`\langle y_{\mathrm{ad}}', y_{\mathrm{ev}}' \rangle = 1` (Eq. `\eqref{SM:outputproj}`). -/
theorem dominant_mode_normalization {J : E →L[ℝ] E} {α : ℝ} {y_ev y_ad c : E}
    (hev : J y_ev = -α • y_ev) (had : J.adjoint y_ad = -α • y_ad)
    (hbiorth : inner ℝ y_ad y_ev ≠ 0) (hobs : inner ℝ c y_ev ≠ 0) :
    let y_ev' : E := (inner ℝ c y_ev)⁻¹ • y_ev
    let y_ad' : E := (inner ℝ c y_ev / inner ℝ y_ad y_ev) • y_ad
    J y_ev' = -α • y_ev' ∧
      J.adjoint y_ad' = -α • y_ad' ∧
      inner ℝ c y_ev' = 1 ∧
      inner ℝ y_ad' y_ev' = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_smul, hev, smul_comm]
  · rw [map_smul, had, smul_comm]
  · rw [inner_smul_right, inv_mul_cancel₀ hobs]
  · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp

/-- Dominant-mode rank-1 spectral approximation `-\alpha^{-1} y_{\mathrm{ev}}
y_{\mathrm{ad}}^{\mathsf{T}}` to `J^{-1}` on `EuclideanSpace ℝ ι`. -/
def rankOneSpectralInverse (α : ℝ) (y_ev y_ad : E) : E →L[ℝ] E :=
  ContinuousLinearMap.smulRight
    ((-α⁻¹) • InnerProductSpace.toDual ℝ E y_ad) y_ev

/-- Action of `rankOneSpectralInverse α y_ev y_ad` on a vector `v`. -/
@[simp] theorem rankOneSpectralInverse_apply (α : ℝ) (y_ev y_ad v : E) :
    rankOneSpectralInverse α y_ev y_ad v = (-α⁻¹ * inner ℝ y_ad v) • y_ev := by
  unfold rankOneSpectralInverse
  simp

/-- `rankOneSpectralInverse α y_ev y_ad` inverts `J` on the dominant eigenvector `y_{\mathrm{ev}}`
when `J y_{\mathrm{ev}} = -\alpha y_{\mathrm{ev}}`, `\alpha \ne 0`, and
`\langle y_{\mathrm{ad}}, y_{\mathrm{ev}} \rangle = 1`. -/
theorem rankOneSpectralInverse_apply_J_apply_self {J : E →L[ℝ] E} {α : ℝ} {y_ev y_ad : E}
    (hα : α ≠ 0) (hev : J y_ev = -α • y_ev) (hbiorth : inner ℝ y_ad y_ev = 1) :
    rankOneSpectralInverse α y_ev y_ad (J y_ev) = y_ev := by
  rw [rankOneSpectralInverse_apply, hev, inner_smul_right, hbiorth]
  have hcoef : -α⁻¹ * (-α * 1) = 1 := by field_simp
  rw [hcoef, one_smul]

end MultiDim

/-- Concrete two-mode operator `J = -10 I + 8 e_{\mathrm{true}} e_{\mathrm{true}}^{\mathsf{T}}` on
`EuclideanSpace ℝ Bool` (with eigenvalues `-\alpha = -2` on `e_{\mathrm{true}}` and `-\beta = -10`
on `e_{\mathrm{false}}`) confirming that the uninverted operator `v \mapsto (-\alpha \langle
y_{\mathrm{ad}}, v \rangle) y_{\mathrm{ev}}` printed at line 643 maps `J y_{\mathrm{ev}}` to
`\alpha^2 y_{\mathrm{ev}} = 4 y_{\mathrm{ev}} \ne y_{\mathrm{ev}}`, whereas
`rankOneSpectralInverse` maps `J y_{\mathrm{ev}}` to `y_{\mathrm{ev}}`. -/
theorem rankOneSpectralInverse_uninverted_alpha_counterexample :
    let E₂ := EuclideanSpace ℝ Bool
    let y_ev : E₂ := EuclideanSpace.single true 1
    let J : E₂ →L[ℝ] E₂ :=
      (-10 : ℝ) • ContinuousLinearMap.id ℝ E₂ +
        ContinuousLinearMap.smulRight ((8 : ℝ) • InnerProductSpace.toDual ℝ E₂ y_ev) y_ev
    let α : ℝ := 2
    0 < α ∧ J y_ev = -α • y_ev ∧ inner ℝ y_ev y_ev = 1 ∧
      rankOneSpectralInverse α y_ev y_ev (J y_ev) = y_ev ∧
      (-α * inner ℝ y_ev (J y_ev)) • y_ev ≠ y_ev := by
  dsimp only
  set y_ev : EuclideanSpace ℝ Bool := EuclideanSpace.single true 1
  have hnorm : inner ℝ y_ev y_ev = 1 := by simp [y_ev]
  have heig : ((-10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ Bool) +
      ContinuousLinearMap.smulRight ((8 : ℝ) • InnerProductSpace.toDual ℝ _ y_ev) y_ev) y_ev =
      -(2 : ℝ) • y_ev := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, hnorm]
    module
  refine ⟨by norm_num, heig, hnorm, ?_, ?_⟩
  · exact rankOneSpectralInverse_apply_J_apply_self (by norm_num) heig hnorm
  · rw [heig, inner_smul_right, hnorm]
    intro h
    have hinner := congr_arg (fun v ↦ inner ℝ y_ev v) h
    rw [inner_smul_right, hnorm] at hinner
    norm_num at hinner

/-- Concrete two-mode counterexample refuting the uninverted `\alpha` factor in the equilibrium
tangent (`y_{\mathrm{eq}}' \approx -\alpha y_{\mathrm{ev}} y_{\mathrm{ad}}^{\mathsf{T}}
\partial_2 f_{\mathrm{eq}}`, line 645), equilibrium current slope (`I_{\mathrm{eq}}' \approx
-\alpha y_{\mathrm{ad}}^{\mathsf{T}} \partial_2 f_{\mathrm{eq}}`, line 646), and output bias
(`I_{\mathrm{vc}} - I_{\mathrm{eq}} \approx -\alpha I_{\mathrm{eq}}' \dot{V}_{\mathrm{h}}`,
Eq. `\eqref{SM:outputapprox}` line 655) on `EuclideanSpace ℝ Bool` (`\alpha = 2`,
`\partial_2 f_{\mathrm{eq}} = y_{\mathrm{ev}}`, `\dot{V}_{\mathrm{h}} = 1`). -/
theorem eqCurve_deriv_uninverted_alpha_counterexample :
    let E₂ := EuclideanSpace ℝ Bool
    let y_ev : E₂ := EuclideanSpace.single true 1
    let α : ℝ := 2
    let df2 : E₂ := y_ev
    let dy_eq : E₂ := -(rankOneSpectralInverse α y_ev y_ev df2)
    let dI_eq : ℝ := inner ℝ y_ev dy_eq
    let dV_h : ℝ := 1
    dy_eq = (1 / 2 : ℝ) • y_ev ∧
      (-α * inner ℝ y_ev df2) • y_ev ≠ dy_eq ∧
      -α * inner ℝ y_ev df2 ≠ dI_eq ∧
      -α * dI_eq * dV_h ≠ dI_eq * dV_h / α := by
  dsimp only
  set y_ev : EuclideanSpace ℝ Bool := EuclideanSpace.single true 1
  have hnorm : inner ℝ y_ev y_ev = 1 := by simp [y_ev]
  have hdy : -(rankOneSpectralInverse 2 y_ev y_ev y_ev) = (1 / 2 : ℝ) • y_ev := by
    rw [rankOneSpectralInverse_apply, hnorm, ← neg_smul]
    congr 1
    norm_num
  have hdI : inner ℝ y_ev (-(rankOneSpectralInverse 2 y_ev y_ev y_ev)) = 1 / 2 := by
    rw [hdy, inner_smul_right, hnorm]
    norm_num
  refine ⟨hdy, ?_, ?_, ?_⟩
  · intro h
    have hinner := congr_arg (fun v ↦ inner ℝ y_ev v) h
    rw [hdy, inner_smul_right, inner_smul_right, hnorm] at hinner
    norm_num at hinner
  · rw [hdI, hnorm]
    norm_num
  · rw [hdI]
    norm_num

/-! ### Complex Biorthogonal Spectral Expansion and Real Spectral-Gap Bridge -/

section ComplexSpectral

variable {ι : Type*} [Fintype ι]

local notation "Eℝ" => EuclideanSpace ℝ ι
local notation "Eℂ" => EuclideanSpace ℂ ι

/-- Complex rank-1 dominant-mode spectral inverse
`-\alpha^{-1} v_0 \langle w_0, \cdot \rangle` on `EuclideanSpace ℂ ι`. -/
def rankOneSpectralInverseComplex (α : ℝ) (v₀ w₀ : Eℂ) : Eℂ →L[ℂ] Eℂ :=
  ContinuousLinearMap.smulRight
    ((-(α : ℂ)⁻¹) • InnerProductSpace.toDual ℂ Eℂ w₀) v₀

/-- Action of `rankOneSpectralInverseComplex α v₀ w₀` on a complex vector `z`. -/
@[simp] theorem rankOneSpectralInverseComplex_apply (α : ℝ) (v₀ w₀ z : Eℂ) :
    rankOneSpectralInverseComplex α v₀ w₀ z = (-(α : ℂ)⁻¹ * inner ℂ w₀ z) • v₀ := by
  unfold rankOneSpectralInverseComplex
  simp

/-- Left-inverse property of a complex biorthogonal spectral expansion
`z \mapsto \sum_k \lambda_k^{-1} \langle w_k, z \rangle v_k` composed with `Jℂ` when
`Jℂ† w_k = \overline{\lambda_k} w_k` and `\lambda_k \ne 0`. -/
theorem biorthogonal_spectral_inverse_left_inv {Jℂ : Eℂ →L[ℂ] Eℂ}
    {v w : ι → Eℂ} {lam_eig : ι → ℂ}
    (hJad_eig : ∀ k, Jℂ.adjoint (w k) = star (lam_eig k) • w k)
    (hbasis : ∀ z : Eℂ, z = ∑ k, inner ℂ (w k) z • v k)
    (hne : ∀ k, lam_eig k ≠ 0) (z : Eℂ) :
    (∑ k, (lam_eig k)⁻¹ • (inner ℂ (w k) (Jℂ z) • v k)) = z := by
  conv_rhs => rw [hbasis z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, hJad_eig k, inner_smul_left,
    starRingEnd_apply, star_star, smul_smul, inv_mul_cancel_left₀ (hne k)]

/-- Right-inverse property of `Jℂ` composed with a complex biorthogonal spectral expansion
`z \mapsto \sum_k \lambda_k^{-1} \langle w_k, z \rangle v_k`. -/
theorem biorthogonal_spectral_inverse_right_inv {Jℂ : Eℂ →L[ℂ] Eℂ}
    {v w : ι → Eℂ} {lam_eig : ι → ℂ}
    (hJ_eig : ∀ k, Jℂ (v k) = lam_eig k • v k)
    (hbasis : ∀ z : Eℂ, z = ∑ k, inner ℂ (w k) z • v k)
    (hne : ∀ k, lam_eig k ≠ 0) (z : Eℂ) :
    Jℂ (∑ k, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)) = z := by
  conv_rhs => rw [hbasis z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, hJ_eig k, smul_comm (inner ℂ (w k) z), ← smul_assoc,
    smul_eq_mul, inv_mul_cancel₀ (hne k), one_smul]

/-- Complex spectral-gap remainder bound (Eq. `\eqref{SM:specgap}`): isolating the dominant mode
`k_0` with eigenvalue `\lambda_{k_0} = -\alpha` from a complex biorthogonal spectral expansion
leaves a non-dominant sum bounded in operator norm by `(\sum_{k \ne k_0} \|v_k\| \|w_k\|)
\beta^{-1}` whenever all non-dominant eigenvalues satisfy `\mathrm{Re}(\lambda_k) \le
-\beta < 0`. -/
theorem spectral_gap_inverse_remainder_bound [DecidableEq ι] {v w : ι → Eℂ} {lam_eig : ι → ℂ}
    {k₀ : ι} {α β : ℝ} {v₀ w₀ : Eℂ}
    (hk₀_eig : lam_eig k₀ = -(α : ℂ)) (hk₀_v : v k₀ = v₀) (hk₀_w : w k₀ = w₀)
    (hβ : 0 < β) (hgap : ∀ k ≠ k₀, β ≤ -(lam_eig k).re) (z : Eℂ) :
    ‖(∑ k, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)) -
        rankOneSpectralInverseComplex α v₀ w₀ z‖ ≤
      (∑ k ∈ Finset.univ.erase k₀, ‖v k‖ * ‖w k‖) * β⁻¹ * ‖z‖ := by
  have hsplit : (∑ k, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)) =
      (lam_eig k₀)⁻¹ • (inner ℂ (w k₀) z • v k₀) +
        ∑ k ∈ Finset.univ.erase k₀, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
  have hdom : (lam_eig k₀)⁻¹ • (inner ℂ (w k₀) z • v k₀) =
      rankOneSpectralInverseComplex α v₀ w₀ z := by
    rw [hk₀_eig, hk₀_v, hk₀_w, rankOneSpectralInverseComplex_apply, smul_smul, inv_neg]
  have hrem : (∑ k, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)) -
      rankOneSpectralInverseComplex α v₀ w₀ z =
      ∑ k ∈ Finset.univ.erase k₀, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k) := by
    rw [hsplit, hdom, add_sub_cancel_left]
  rw [hrem]
  calc
    ‖∑ k ∈ Finset.univ.erase k₀, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)‖
        ≤ ∑ k ∈ Finset.univ.erase k₀, ‖(lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.univ.erase k₀, (‖v k‖ * ‖w k‖) * β⁻¹ * ‖z‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
          have hnorm_ge : β ≤ ‖lam_eig k‖ :=
            (hgap k hne).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm (lam_eig k)))
          have hinv_le : ‖(lam_eig k)⁻¹‖ ≤ β⁻¹ := by
            rw [norm_inv]
            exact inv_anti₀ hβ hnorm_ge
          have hinner : ‖inner ℂ (w k) z‖ ≤ ‖w k‖ * ‖z‖ := norm_inner_le_norm (w k) z
          calc
            ‖(lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)‖
                = ‖(lam_eig k)⁻¹‖ * (‖inner ℂ (w k) z‖ * ‖v k‖) := by
                  rw [norm_smul, norm_smul]
            _ ≤ β⁻¹ * ((‖w k‖ * ‖z‖) * ‖v k‖) := by gcongr
            _ = (‖v k‖ * ‖w k‖) * β⁻¹ * ‖z‖ := by ring
    _ = (∑ k ∈ Finset.univ.erase k₀, ‖v k‖ * ‖w k‖) * β⁻¹ * ‖z‖ := by
          simp_rw [← Finset.sum_mul]

/-- Canonical `ℝ`-linear isometric embedding of `EuclideanSpace ℝ ι` into `EuclideanSpace ℂ ι`.
-/
def toComplexVec : Eℝ →ₗᵢ[ℝ] Eℂ where
  toFun x := (WithLp.toLp 2 (fun i ↦ (x i : ℂ)) : Eℂ)
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp [Complex.real_smul]
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 (fun i ↦ (x i : ℂ)) : Eℂ)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinatewise evaluation of `toComplexVec`. -/
@[simp] theorem toComplexVec_apply (x : Eℝ) (i : ι) :
    toComplexVec x i = (x i : ℂ) := by
  unfold toComplexVec
  rfl

/-- `toComplexVec` preserves inner products up to `ℝ → ℂ` coercion. -/
theorem inner_toComplexVec (x y : Eℝ) :
    inner ℂ (toComplexVec x) (toComplexVec y) = (inner ℝ x y : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- Coordinatewise real-part projection `EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι`. -/
def toRealVec : Eℂ →L[ℝ] Eℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (WithLp.toLp 2 (fun i ↦ (z i).re) : Eℝ)
      map_add' := fun z w ↦ by ext i; simp
      map_smul' := fun r z ↦ by ext i; simp }
    1
    (fun z ↦ by
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 (fun i ↦ (z i).re) : Eℝ)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (z i))
      exact le_of_sq_le_sq hsq (norm_nonneg z))

/-- Coordinatewise evaluation of `toRealVec`. -/
@[simp] theorem toRealVec_apply (z : Eℂ) (i : ι) :
    toRealVec z i = (z i).re := by
  unfold toRealVec
  rfl

/-- Left inverse of `toComplexVec` under `toRealVec`. -/
@[simp] theorem toRealVec_toComplexVec (x : Eℝ) :
    toRealVec (toComplexVec x) = x := by
  ext i
  simp

/-- Contraction bound `‖toRealVec z‖ ≤ ‖z‖`. -/
theorem norm_toRealVec_le (z : Eℂ) : ‖toRealVec z‖ ≤ ‖z‖ := by
  have hsq : ‖toRealVec z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, toRealVec_apply, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (z i))
  exact le_of_sq_le_sq hsq (norm_nonneg z)

private def toImagVec (z : Eℂ) : Eℝ :=
  (WithLp.toLp 2 (fun i ↦ (z i).im) : Eℝ)

private lemma complexVec_decomp (z : Eℂ) :
    z = toComplexVec (toRealVec z) + Complex.I • toComplexVec (toImagVec z) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, toComplexVec_apply, toRealVec_apply, toImagVec,
    smul_eq_mul]
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (z.ofLp i)).symm

private lemma toRealVec_I_smul_toComplexVec (x : Eℝ) :
    toRealVec (Complex.I • toComplexVec x) = 0 := by
  ext i
  simp

/-- Real spectral-gap inverse theorem: if a real operator `J : Eℝ →L[ℝ] Eℝ` extends to a complex
operator `Jℂ : Eℂ →L[ℂ] Eℂ` with a complex biorthogonal eigenbasis `(v, w)` whose dominant real
mode `k_0` has eigenvalue `-\alpha < 0` and all non-dominant eigenvalues satisfy
`\mathrm{Re}(\lambda_k) \le -\beta < 0`, then `J` admits an exact two-sided linear
inverse `J_{\mathrm{inv}} : Eℝ →L[ℝ] Eℝ` whose deviation from `-\alpha^{-1} y_{\mathrm{ev}}
y_{\mathrm{ad}}^{\mathsf{T}}` is bounded in operator norm by
`(\sum_{k \ne k_0} \|v_k\| \|w_k\|) \beta^{-1}`. -/
theorem real_spectral_gap_inverse_bound [DecidableEq ι]
    {J : Eℝ →L[ℝ] Eℝ} {Jℂ : Eℂ →L[ℂ] Eℂ}
    (hJℂ : ∀ x : Eℝ, Jℂ (toComplexVec x) = toComplexVec (J x))
    {v w : ι → Eℂ} {lam_eig : ι → ℂ} {k₀ : ι} {α β : ℝ} {y_ev y_ad : Eℝ}
    (hJ_eig : ∀ k, Jℂ (v k) = lam_eig k • v k)
    (hJad_eig : ∀ k, Jℂ.adjoint (w k) = star (lam_eig k) • w k)
    (hbasis : ∀ z : Eℂ, z = ∑ k, inner ℂ (w k) z • v k)
    (hk₀_eig : lam_eig k₀ = -(α : ℂ))
    (hk₀_v : v k₀ = toComplexVec y_ev)
    (hk₀_w : w k₀ = toComplexVec y_ad)
    (hα : 0 < α) (hβ : 0 < β)
    (hgap : ∀ k ≠ k₀, β ≤ -(lam_eig k).re) :
    ∃ J_inv : Eℝ →L[ℝ] Eℝ,
      (∀ x, J_inv (J x) = x) ∧
      (∀ x, J (J_inv x) = x) ∧
      ∀ x, ‖J_inv x - rankOneSpectralInverse α y_ev y_ad x‖ ≤
        (∑ k ∈ Finset.univ.erase k₀, ‖v k‖ * ‖w k‖) * β⁻¹ * ‖x‖ := by
  have hne : ∀ k, lam_eig k ≠ 0 := by
    intro k
    by_cases hk : k = k₀
    · rw [hk, hk₀_eig, neg_ne_zero, Complex.ofReal_ne_zero]
      exact hα.ne'
    · have hnorm_ge : β ≤ ‖lam_eig k‖ :=
        (hgap k hk).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm (lam_eig k)))
      exact norm_pos_iff.mp (hβ.trans_le hnorm_ge)
  let Sℂ : Eℂ →ₗ[ℂ] Eℂ :=
    { toFun := fun z ↦ ∑ k, (lam_eig k)⁻¹ • (inner ℂ (w k) z • v k)
      map_add' := fun z₁ z₂ ↦ by
        simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, inner_smul_right, smul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        ring }
  let J_inv : Eℝ →L[ℝ] Eℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ toRealVec (Sℂ (toComplexVec x))
        map_add' := fun x₁ x₂ ↦ by simp [map_add]
        map_smul' := fun r x ↦ by simp }
  have hJ_inv_apply : ∀ x, J_inv x = toRealVec (Sℂ (toComplexVec x)) := fun _ ↦ rfl
  refine ⟨J_inv, ?_, ?_, ?_⟩
  · intro x
    rw [hJ_inv_apply, ← hJℂ x]
    have hleft : Sℂ (Jℂ (toComplexVec x)) = toComplexVec x :=
      biorthogonal_spectral_inverse_left_inv hJad_eig hbasis hne (toComplexVec x)
    rw [hleft, toRealVec_toComplexVec]
  · intro x
    set s : Eℂ := Sℂ (toComplexVec x)
    have hright : Jℂ s = toComplexVec x :=
      biorthogonal_spectral_inverse_right_inv hJ_eig hbasis hne (toComplexVec x)
    have hcomm : toRealVec (Jℂ s) = J (toRealVec s) := by
      conv_lhs => rw [complexVec_decomp s]
      rw [map_add, map_smul, hJℂ (toRealVec s), hJℂ (toImagVec s), map_add,
        toRealVec_toComplexVec, toRealVec_I_smul_toComplexVec, add_zero]
    rw [hJ_inv_apply, ← hcomm, hright, toRealVec_toComplexVec]
  · intro x
    have hrank_real :
        toRealVec (rankOneSpectralInverseComplex α (toComplexVec y_ev) (toComplexVec y_ad)
          (toComplexVec x)) = rankOneSpectralInverse α y_ev y_ad x := by
      rw [rankOneSpectralInverseComplex_apply, inner_toComplexVec, rankOneSpectralInverse_apply]
      ext i
      simp
    rw [hJ_inv_apply, ← hrank_real, ← map_sub]
    calc
      ‖toRealVec (Sℂ (toComplexVec x) -
          rankOneSpectralInverseComplex α (toComplexVec y_ev) (toComplexVec y_ad)
            (toComplexVec x))‖
          ≤ ‖Sℂ (toComplexVec x) -
              rankOneSpectralInverseComplex α (toComplexVec y_ev) (toComplexVec y_ad)
                (toComplexVec x)‖ := norm_toRealVec_le _
      _ ≤ (∑ k ∈ Finset.univ.erase k₀, ‖v k‖ * ‖w k‖) * β⁻¹ * ‖toComplexVec x‖ :=
          spectral_gap_inverse_remainder_bound hk₀_eig hk₀_v hk₀_w hβ hgap (toComplexVec x)
      _ = (∑ k ∈ Finset.univ.erase k₀, ‖v k‖ * ‖w k‖) * β⁻¹ * ‖x‖ := by
          rw [toComplexVec.norm_map]

end ComplexSpectral

/-! ### Multi-Dimensional Slow-Ramp Output Bias and Conductance-Membrane Instantiation -/

section MultiDimBias

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- Exact tangent alignment decomposition: when `y_{\mathrm{eq}}'(V_{\mathrm{h}}) =
-(-\alpha^{-1} y_{\mathrm{ev}} y_{\mathrm{ad}}^{\mathsf{T}} + R)\partial_2 f_{\mathrm{eq}}`,
`I_{\mathrm{eq}}'(V_{\mathrm{h}}) = \langle c, y_{\mathrm{eq}}'(V_{\mathrm{h}}) \rangle`, and
`\langle c, y_{\mathrm{ev}} \rangle = 1`, the equilibrium tangent equals
`I_{\mathrm{eq}}'(V_{\mathrm{h}}) y_{\mathrm{ev}}` up to the spectral remainder
`\langle c, R\,\partial_2 f_{\mathrm{eq}} \rangle y_{\mathrm{ev}} - R\,\partial_2 f_{\mathrm{eq}}`.
-/
theorem eqCurve_deriv_aligned_with_dominant {R : E →L[ℝ] E} {α : ℝ}
    {y_ev y_ad c df2 dy_eq : E} {dI_eq : ℝ}
    (hdy : dy_eq = -((rankOneSpectralInverse α y_ev y_ad + R) df2))
    (hdI : dI_eq = inner ℝ c dy_eq) (hobs : inner ℝ c y_ev = 1) :
    dy_eq = dI_eq • y_ev + (inner ℝ c (R df2) • y_ev - R df2) := by
  have hdy' : dy_eq = (α⁻¹ * inner ℝ y_ad df2) • y_ev - R df2 := by
    rw [hdy, add_apply, rankOneSpectralInverse_apply, neg_add, sub_eq_add_neg]
    congr 1
    rw [← neg_smul, neg_mul, neg_neg]
  have hdI' : dI_eq = α⁻¹ * inner ℝ y_ad df2 - inner ℝ c (R df2) := by
    rw [hdI, hdy', inner_sub_right, inner_smul_right, hobs, mul_one]
  rw [hdI', sub_smul, hdy']
  module

private def linearEquivOfLeftRightInv {J J_inv : E →L[ℝ] E}
    (hleft : ∀ x, J_inv (J x) = x) (hright : ∀ x, J (J_inv x) = x) :
    E ≃L[ℝ] E where
  toLinearEquiv :=
    { toFun := J
      map_add' := J.map_add
      map_smul' := J.map_smul
      invFun := J_inv
      left_inv := hleft
      right_inv := hright }
  continuous_toFun := J.continuous
  continuous_invFun := J_inv.continuous

/-- Exact ODE-wired multi-dimensional ramp output bias identity (Eqs. `\eqref{eq:SM:close}` and
`\eqref{SM:outputapprox}`): along a trajectory `\dot{y}(t) = f(y(t), V_{\mathrm{h}}(t))` near
an equilibrium curve `f(y_{\mathrm{eq}}(v), v) = 0` whose invertible state Jacobian
`J = \partial_1 f` has an observable dominant eigenmode `(y_{\mathrm{ev,raw}}, y_{\mathrm{ad,raw}})`
at eigenvalue `-\alpha < 0`, normalizing `(y_{\mathrm{ev}}, y_{\mathrm{ad}})` via
`dominant_mode_normalization` and decomposing `J^{-1} = -\alpha^{-1} y_{\mathrm{ev}}
y_{\mathrm{ad}}^{\mathsf{T}} + R` yields
`I_{\mathrm{out}}(y_{\mathrm{eq}}(V_{\mathrm{h}}(t))) - I_{\mathrm{out}}(y(t)) =
I_{\mathrm{eq}}'(V_{\mathrm{h}}(t)) \dot{V}_{\mathrm{h}}(t) / \alpha` plus explicit spectral
(`R`) and ODE tracking/Taylor remainders. -/
theorem multidim_ramp_output_bias {f : E × ℝ → E} {y_eq : ℝ → E} {I_out : E → ℝ}
    {y : ℝ → E} {V_h : ℝ → ℝ} {df : E × ℝ →L[ℝ] E} {J J_inv : E →L[ℝ] E} {c : E}
    {t dV_h α : ℝ} {dy_eq y_ev_raw y_ad_raw : E}
    (hα : 0 < α)
    (heq : ∀ v, f (y_eq v, v) = 0)
    (hf : HasFDerivAt f df (y_eq (V_h t), V_h t))
    (hJ : J = df.comp (ContinuousLinearMap.inl ℝ E ℝ))
    (hJ_left : ∀ x, J_inv (J x) = x)
    (hJ_right : ∀ x, J (J_inv x) = x)
    (hy_eq : HasDerivAt y_eq dy_eq (V_h t))
    (hI_out : HasFDerivAt I_out (InnerProductSpace.toDual ℝ E c) (y_eq (V_h t)))
    (hode : HasDerivAt y (f (y t, V_h t)) t)
    (hVh : HasDerivAt V_h dV_h t)
    (hev : J y_ev_raw = -α • y_ev_raw)
    (had : J.adjoint y_ad_raw = -α • y_ad_raw)
    (hbiorth : inner ℝ y_ad_raw y_ev_raw ≠ 0)
    (hobs : inner ℝ c y_ev_raw ≠ 0) :
    let y_ev : E := (inner ℝ c y_ev_raw)⁻¹ • y_ev_raw
    let y_ad : E := (inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw
    let R : E →L[ℝ] E := J_inv - rankOneSpectralInverse α y_ev y_ad
    let r_dy : E := inner ℝ c (R (df (0, 1))) • y_ev - R (df (0, 1))
    let rem_f : E := f (y t, V_h t) - f (y_eq (V_h t), V_h t) - J (y t - y_eq (V_h t))
    let rem_dyn : E := deriv y t - deriv (fun s ↦ y_eq (V_h s)) t
    let rem_traj : E := J_inv (rem_dyn - rem_f)
    let rem_out : ℝ := I_out (y t) - I_out (y_eq (V_h t)) - inner ℝ c (y t - y_eq (V_h t))
    I_out (y_eq (V_h t)) - I_out (y t) =
      deriv (fun v ↦ I_out (y_eq v)) (V_h t) * deriv V_h t / α +
        inner ℝ y_ad r_dy * deriv V_h t / α -
        inner ℝ c (R (deriv V_h t • dy_eq)) - inner ℝ c rem_traj - rem_out := by
  dsimp only
  set y_ev : E := (inner ℝ c y_ev_raw)⁻¹ • y_ev_raw
  set y_ad : E := (inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw
  set R : E →L[ℝ] E := J_inv - rankOneSpectralInverse α y_ev y_ad
  set r_dy : E := inner ℝ c (R (df (0, 1))) • y_ev - R (df (0, 1))
  set rem_f : E := f (y t, V_h t) - f (y_eq (V_h t), V_h t) - J (y t - y_eq (V_h t))
  set rem_dyn : E := deriv y t - deriv (fun s ↦ y_eq (V_h s)) t
  set rem_traj : E := J_inv (rem_dyn - rem_f)
  set rem_out : ℝ := I_out (y t) - I_out (y_eq (V_h t)) - inner ℝ c (y t - y_eq (V_h t))
  obtain ⟨_, _, hobs_norm, hbiorth_norm⟩ := dominant_mode_normalization hev had hbiorth hobs
  let eJ : E ≃L[ℝ] E := linearEquivOfLeftRightInv hJ_left hJ_right
  have hdy_solve : dy_eq = -(J_inv (df (0, 1))) :=
    multidim_implicit_deriv_solve eJ heq hf hy_eq hJ
  have hJ_inv_decomp : J_inv = rankOneSpectralInverse α y_ev y_ad + R := by
    simp [R]
  have hdy_decomp : dy_eq = -((rankOneSpectralInverse α y_ev y_ad + R) (df (0, 1))) := by
    rw [← hJ_inv_decomp]
    exact hdy_solve
  have hI_eq_deriv : deriv (fun v ↦ I_out (y_eq v)) (V_h t) = inner ℝ c dy_eq := by
    have hc : HasDerivAt (fun v ↦ I_out (y_eq v)) (InnerProductSpace.toDual ℝ E c dy_eq) (V_h t) :=
      hI_out.comp_hasDerivAt (f := y_eq) (V_h t) hy_eq
    simpa [Function.comp_def] using hc.deriv
  have halign : dy_eq = deriv (fun v ↦ I_out (y_eq v)) (V_h t) • y_ev + r_dy :=
    eqCurve_deriv_aligned_with_dominant hdy_decomp hI_eq_deriv hobs_norm
  have hy_comp_deriv : deriv (fun s ↦ y_eq (V_h s)) t = deriv V_h t • dy_eq := by
    have hc : HasDerivAt (fun s ↦ y_eq (V_h s)) (dV_h • dy_eq) t := by
      simpa [Function.comp_def] using hy_eq.hasFDerivAt.comp_hasDerivAt (f := V_h) t hVh
    rw [hc.deriv, hVh.deriv]
  have hJ_diff : J (y t - y_eq (V_h t)) = deriv V_h t • dy_eq + (rem_dyn - rem_f) := by
    dsimp only [rem_dyn, rem_f]
    rw [hode.deriv, hy_comp_deriv, heq (V_h t)]
    abel
  have hy_diff : y t - y_eq (V_h t) =
      (rankOneSpectralInverse α y_ev y_ad + R) (deriv V_h t • dy_eq) + rem_traj := by
    rw [← hJ_inv_decomp]
    calc
      y t - y_eq (V_h t) = J_inv (J (y t - y_eq (V_h t))) := (hJ_left _).symm
      _ = J_inv (deriv V_h t • dy_eq + (rem_dyn - rem_f)) := by rw [hJ_diff]
      _ = J_inv (deriv V_h t • dy_eq) + rem_traj := map_add J_inv _ _
  have hrank : inner ℝ c (rankOneSpectralInverse α y_ev y_ad (deriv V_h t • dy_eq)) =
      -(deriv (fun v ↦ I_out (y_eq v)) (V_h t) * deriv V_h t / α +
        inner ℝ y_ad r_dy * deriv V_h t / α) := by
    rw [rankOneSpectralInverse_apply, inner_smul_right, hobs_norm, mul_one]
    conv_lhs => rw [halign]
    rw [smul_add, inner_add_right, inner_smul_right, inner_smul_right, hbiorth_norm]
    field_simp [hα.ne']
    rw [inner_smul_right]
    ring
  have hI_diff : I_out (y t) - I_out (y_eq (V_h t)) =
      inner ℝ c (y t - y_eq (V_h t)) + rem_out := by
    dsimp only [rem_out]
    ring
  have hsub : I_out (y_eq (V_h t)) - I_out (y t) = -(I_out (y t) - I_out (y_eq (V_h t))) := by
    ring
  rw [hsub, hI_diff, hy_diff, add_apply, inner_add_right, inner_add_right, hrank]
  ring

private lemma spectral_bias_remainder_bound
    {R : E →L[ℝ] E} {y_ev y_ad c df2 dy_eq : E} {α K dVh : ℝ}
    (hα : 0 < α) (hR : ∀ x, ‖R x‖ ≤ K * ‖x‖) :
    let r_dy : E := inner ℝ c (R df2) • y_ev - R df2
    |inner ℝ y_ad r_dy * dVh / α - inner ℝ c (R (dVh • dy_eq))| ≤
      (‖y_ad‖ * (‖c‖ * ‖y_ev‖ + 1) * ‖df2‖ * α⁻¹ + ‖c‖ * ‖dy_eq‖) * K * |dVh| := by
  dsimp only
  set r_dy : E := inner ℝ c (R df2) • y_ev - R df2
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα
  have hr_dy_norm : ‖r_dy‖ ≤ (‖c‖ * ‖y_ev‖ + 1) * (K * ‖df2‖) := by
    calc
      ‖r_dy‖ ≤ ‖inner ℝ c (R df2) • y_ev‖ + ‖R df2‖ := norm_sub_le _ _
      _ = |inner ℝ c (R df2)| * ‖y_ev‖ + ‖R df2‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖c‖ * ‖R df2‖) * ‖y_ev‖ + ‖R df2‖ := by
          gcongr
          exact abs_real_inner_le_norm c _
      _ = (‖c‖ * ‖y_ev‖ + 1) * ‖R df2‖ := by ring
      _ ≤ (‖c‖ * ‖y_ev‖ + 1) * (K * ‖df2‖) := by
          gcongr
          exact hR df2
  have ht1 : |inner ℝ y_ad r_dy * dVh / α| ≤
      ‖y_ad‖ * (‖c‖ * ‖y_ev‖ + 1) * ‖df2‖ * α⁻¹ * K * |dVh| := by
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_pos hα_inv_pos]
    calc
      |inner ℝ y_ad r_dy| * |dVh| * α⁻¹
          ≤ (‖y_ad‖ * ‖r_dy‖) * |dVh| * α⁻¹ := by
            gcongr
            exact abs_real_inner_le_norm y_ad r_dy
      _ ≤ (‖y_ad‖ * ((‖c‖ * ‖y_ev‖ + 1) * (K * ‖df2‖))) * |dVh| * α⁻¹ := by gcongr
      _ = ‖y_ad‖ * (‖c‖ * ‖y_ev‖ + 1) * ‖df2‖ * α⁻¹ * K * |dVh| := by ring
  have ht2 : |inner ℝ c (R (dVh • dy_eq))| ≤ ‖c‖ * ‖dy_eq‖ * K * |dVh| := by
    calc
      |inner ℝ c (R (dVh • dy_eq))|
          ≤ ‖c‖ * ‖R (dVh • dy_eq)‖ := abs_real_inner_le_norm c _
      _ ≤ ‖c‖ * (K * ‖dVh • dy_eq‖) := by
          gcongr
          exact hR _
      _ = ‖c‖ * ‖dy_eq‖ * K * |dVh| := by
          rw [norm_smul, Real.norm_eq_abs]
          ring
  calc
    |inner ℝ y_ad r_dy * dVh / α - inner ℝ c (R (dVh • dy_eq))|
        ≤ |inner ℝ y_ad r_dy * dVh / α| + |inner ℝ c (R (dVh • dy_eq))| := abs_sub _ _
    _ ≤ ‖y_ad‖ * (‖c‖ * ‖y_ev‖ + 1) * ‖df2‖ * α⁻¹ * K * |dVh| +
          ‖c‖ * ‖dy_eq‖ * K * |dVh| := add_le_add ht1 ht2
    _ = (‖y_ad‖ * (‖c‖ * ‖y_ev‖ + 1) * ‖df2‖ * α⁻¹ + ‖c‖ * ‖dy_eq‖) * K * |dVh| := by ring

/-- Spectral-gap remainder bound for `multidim_ramp_output_bias` (Eq. `\eqref{SM:specgap}`):
combining `multidim_ramp_output_bias` with `real_spectral_gap_inverse_bound` establishes both
the exact ODE output-bias decomposition and the `O(\beta^{-1} |\dot{V}_{\mathrm{h}}(t)|)`
bound on the non-dominant spectral correction terms. -/
theorem multidim_ramp_output_bias_spectral_bound [DecidableEq ι]
    {f : E × ℝ → E} {y_eq : ℝ → E} {I_out : E → ℝ} {y : ℝ → E} {V_h : ℝ → ℝ}
    {df : E × ℝ →L[ℝ] E} {J : E →L[ℝ] E} {Jℂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    {c : E} {t dV_h α β : ℝ} {dy_eq y_ev_raw y_ad_raw : E}
    {v w : ι → EuclideanSpace ℂ ι} {lam_eig : ι → ℂ} {k₀ : ι}
    (hα : 0 < α) (hβ : 0 < β)
    (heq : ∀ v, f (y_eq v, v) = 0)
    (hf : HasFDerivAt f df (y_eq (V_h t), V_h t))
    (hJ : J = df.comp (ContinuousLinearMap.inl ℝ E ℝ))
    (hy_eq : HasDerivAt y_eq dy_eq (V_h t))
    (hI_out : HasFDerivAt I_out (InnerProductSpace.toDual ℝ E c) (y_eq (V_h t)))
    (hode : HasDerivAt y (f (y t, V_h t)) t)
    (hVh : HasDerivAt V_h dV_h t)
    (hev : J y_ev_raw = -α • y_ev_raw)
    (had : J.adjoint y_ad_raw = -α • y_ad_raw)
    (hbiorth : inner ℝ y_ad_raw y_ev_raw ≠ 0)
    (hobs : inner ℝ c y_ev_raw ≠ 0)
    (hJℂ : ∀ x : E, Jℂ (toComplexVec x) = toComplexVec (J x))
    (hJ_eig : ∀ k, Jℂ (v k) = lam_eig k • v k)
    (hJad_eig : ∀ k, Jℂ.adjoint (w k) = star (lam_eig k) • w k)
    (hbasis : ∀ z, z = ∑ k, inner ℂ (w k) z • v k)
    (hk₀_eig : lam_eig k₀ = -(α : ℂ))
    (hk₀_v : v k₀ = toComplexVec ((inner ℝ c y_ev_raw)⁻¹ • y_ev_raw))
    (hk₀_w : w k₀ = toComplexVec ((inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw))
    (hgap : ∀ k ≠ k₀, β ≤ -(lam_eig k).re) :
    let y_ev : E := (inner ℝ c y_ev_raw)⁻¹ • y_ev_raw
    let y_ad : E := (inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw
    let C_spec : ℝ := ∑ k ∈ Finset.univ.erase k₀, ‖v k‖ * ‖w k‖
    ∃ (J_inv : E →L[ℝ] E),
      (∀ x, J_inv (J x) = x) ∧
      (∀ x, J (J_inv x) = x) ∧
      let R : E →L[ℝ] E := J_inv - rankOneSpectralInverse α y_ev y_ad
      let r_dy : E := inner ℝ c (R (df (0, 1))) • y_ev - R (df (0, 1))
      let rem_traj : E := J_inv ((deriv y t - deriv (fun s ↦ y_eq (V_h s)) t) -
        (f (y t, V_h t) - f (y_eq (V_h t), V_h t) - J (y t - y_eq (V_h t))))
      let rem_out : ℝ := I_out (y t) - I_out (y_eq (V_h t)) - inner ℝ c (y t - y_eq (V_h t))
      I_out (y_eq (V_h t)) - I_out (y t) =
        deriv (fun v ↦ I_out (y_eq v)) (V_h t) * deriv V_h t / α +
          inner ℝ y_ad r_dy * deriv V_h t / α -
          inner ℝ c (R (deriv V_h t • dy_eq)) - inner ℝ c rem_traj - rem_out ∧
      |inner ℝ y_ad r_dy * deriv V_h t / α - inner ℝ c (R (deriv V_h t • dy_eq))| ≤
        (‖y_ad‖ * (‖c‖ * ‖y_ev‖ + 1) * ‖df (0, 1)‖ * α⁻¹ + ‖c‖ * ‖dy_eq‖) *
          C_spec * β⁻¹ * |deriv V_h t| := by
  set y_ev : E := (inner ℝ c y_ev_raw)⁻¹ • y_ev_raw
  set y_ad : E := (inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw
  obtain ⟨J_inv, hJ_left, hJ_right, hR_bound⟩ :=
    real_spectral_gap_inverse_bound hJℂ hJ_eig hJad_eig hbasis hk₀_eig hk₀_v hk₀_w hα hβ hgap
  refine ⟨J_inv, hJ_left, hJ_right,
    multidim_ramp_output_bias hα heq hf hJ hJ_left hJ_right hy_eq hI_out
      hode hVh hev had hbiorth hobs, ?_⟩
  simpa only [mul_assoc] using
    spectral_bias_remainder_bound (R := J_inv - rankOneSpectralInverse α y_ev y_ad)
      (y_ev := y_ev) (y_ad := y_ad) (c := c) (df2 := df (0, 1)) (dy_eq := dy_eq)
      (dVh := deriv V_h t) hα hR_bound

/-- Approximate rank-1 dominant-mode limit (`J^{-1} = -\alpha^{-1} y_{\mathrm{ev}}
y_{\mathrm{ad}}^{\mathsf{T}} + R` with `‖R x‖ ≤ δ ‖x‖`) of `multidim_ramp_output_bias`,
recovering `I_{\mathrm{eq}} - I_{\mathrm{vc}} = I_{\mathrm{eq}}' \dot{V}_{\mathrm{h}} / \alpha`
plus `O(δ |\dot{V}_{\mathrm{h}}|)` spectral-remainder and trajectory/Taylor remainders
(Eq. `\eqref{SM:outputapprox}`). -/
theorem multidim_ramp_output_bias_rankOne {f : E × ℝ → E} {y_eq : ℝ → E} {I_out : E → ℝ}
    {y : ℝ → E} {V_h : ℝ → ℝ} {df : E × ℝ →L[ℝ] E} {J J_inv : E →L[ℝ] E} {c : E}
    {t dV_h α δ : ℝ} {dy_eq y_ev_raw y_ad_raw : E}
    (hα : 0 < α)
    (heq : ∀ v, f (y_eq v, v) = 0)
    (hf : HasFDerivAt f df (y_eq (V_h t), V_h t))
    (hJ : J = df.comp (ContinuousLinearMap.inl ℝ E ℝ))
    (hJ_left : ∀ x, J_inv (J x) = x)
    (hJ_right : ∀ x, J (J_inv x) = x)
    (hy_eq : HasDerivAt y_eq dy_eq (V_h t))
    (hI_out : HasFDerivAt I_out (InnerProductSpace.toDual ℝ E c) (y_eq (V_h t)))
    (hode : HasDerivAt y (f (y t, V_h t)) t)
    (hVh : HasDerivAt V_h dV_h t)
    (hev : J y_ev_raw = -α • y_ev_raw)
    (had : J.adjoint y_ad_raw = -α • y_ad_raw)
    (hbiorth : inner ℝ y_ad_raw y_ev_raw ≠ 0)
    (hobs : inner ℝ c y_ev_raw ≠ 0)
    (hR : ∀ x, ‖(J_inv - rankOneSpectralInverse α ((inner ℝ c y_ev_raw)⁻¹ • y_ev_raw)
      ((inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw)) x‖ ≤ δ * ‖x‖) :
    let y_ev : E := (inner ℝ c y_ev_raw)⁻¹ • y_ev_raw
    let y_ad : E := (inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw
    let R : E →L[ℝ] E := J_inv - rankOneSpectralInverse α y_ev y_ad
    let r_dy : E := inner ℝ c (R (df (0, 1))) • y_ev - R (df (0, 1))
    I_out (y_eq (V_h t)) - I_out (y t) =
      deriv (fun v ↦ I_out (y_eq v)) (V_h t) * deriv V_h t / α +
        inner ℝ y_ad r_dy * deriv V_h t / α -
        inner ℝ c (R (deriv V_h t • dy_eq)) -
        inner ℝ c (J_inv ((deriv y t - deriv (fun s ↦ y_eq (V_h s)) t) -
          (f (y t, V_h t) - f (y_eq (V_h t), V_h t) - J (y t - y_eq (V_h t))))) -
        (I_out (y t) - I_out (y_eq (V_h t)) - inner ℝ c (y t - y_eq (V_h t))) ∧
    |inner ℝ y_ad r_dy * deriv V_h t / α - inner ℝ c (R (deriv V_h t • dy_eq))| ≤
      (‖y_ad‖ * (‖c‖ * ‖y_ev‖ + 1) * ‖df (0, 1)‖ * α⁻¹ + ‖c‖ * ‖dy_eq‖) *
        δ * |deriv V_h t| := by
  dsimp only
  refine ⟨multidim_ramp_output_bias hα heq hf hJ hJ_left hJ_right hy_eq hI_out
    hode hVh hev had hbiorth hobs, ?_⟩
  exact spectral_bias_remainder_bound hα hR

end MultiDimBias

/-! ### Electrode Current vs. Total Ionic Current Decomposition -/

section ElectrodeCurrent

variable {ι : Type*} [Fintype ι]

/-- Along any differentiable trajectory satisfying the membrane voltage equation
`C \dot{V}(t) = -\sum_j I_j(x_j(t), V(t)) + g_{\mathrm{c}}(V_{\mathrm{h}}(t) - V(t))`, the
measured electrode current equals total ionic current plus capacitive current:
`I_{\mathrm{vc}}(t) = \sum_j I_j(x_j(t), V(t)) + C \dot{V}(t)` (SI Section S6, line 657). -/
theorem electrode_current_eq_ionic_plus_capacitive (M : ConductanceMembrane ι)
    {V V_h : ℝ → ℝ} {x : ι → ℝ → ℝ} {g_c t dV : ℝ}
    (hV : HasDerivAt V dV t)
    (hC : M.capacitance * dV =
      -∑ j : ι, M.channelCurrent j (x j t) (V t) + g_c * (V_h t - V t)) :
    vcCurrent g_c (V_h t) (V t) =
      ∑ j : ι, M.channelCurrent j (x j t) (V t) + M.capacitance * deriv V t := by
  rw [hV.deriv, vcCurrent_def]
  linarith

/-- Exact decomposition of the electrode-current bias `I_{\mathrm{eq}} - I_{\mathrm{vc}}` into the
ionic-current bias `I_{\mathrm{eq}} - \sum_j I_j(x_j, V)` minus the capacitive current
`C \dot{V} = C V_{\mathrm{eq}}'(V_{\mathrm{h}}) \dot{V}_{\mathrm{h}} + C r_{\mathrm{cap}}`
(SI Section S6, line 657). Because `C \dot{V} \approx C V_{\mathrm{eq}}'(V_{\mathrm{h}})
\dot{V}_{\mathrm{h}}` is proportional to `\dot{V}_{\mathrm{h}} = \varepsilon \Delta_V`, the
capacitive correction enters at first order `\Theta(\varepsilon)` in the current bias
(equivalently shifting the effective slope by the `O(1)` term
`-\alpha C V_{\mathrm{eq}}'(V_{\mathrm{h}})`), rather than at second order `O(\varepsilon^2)`. -/
theorem electrode_current_bias_correction (M : ConductanceMembrane ι)
    {V V_eq V_h : ℝ → ℝ} {x : ι → ℝ → ℝ} {g_c t dV dV_eq dV_h I_eq α : ℝ}
    (hα : α ≠ 0)
    (hV : HasDerivAt V dV t)
    (hV_eq : HasDerivAt V_eq dV_eq (V_h t))
    (hV_h : HasDerivAt V_h dV_h t)
    (hC : M.capacitance * dV =
      -∑ j : ι, M.channelCurrent j (x j t) (V t) + g_c * (V_h t - V t)) :
    let r_cap := deriv V t - deriv (fun s ↦ V_eq (V_h s)) t
    I_eq - vcCurrent g_c (V_h t) (V t) =
      (I_eq - ∑ j : ι, M.channelCurrent j (x j t) (V t)) -
        (α * M.capacitance * deriv V_eq (V_h t)) * deriv V_h t / α -
        M.capacitance * r_cap := by
  dsimp only
  have hcomp : deriv (fun s ↦ V_eq (V_h s)) t = dV_eq * dV_h := (hV_eq.comp t hV_h).deriv
  rw [electrode_current_eq_ionic_plus_capacitive M hV hC, hV_eq.deriv, hV_h.deriv, hcomp]
  have hmul : (α * M.capacitance * dV_eq) * dV_h / α =
      M.capacitance * (dV_eq * dV_h) := by
    field_simp
  rw [hmul]
  ring

/-- Concrete linear leak `ConductanceMembrane Unit` (`C = 1`, `g_{\mathrm{L}} = 1`,
`V_{\mathrm{L}} = 0`, `g_{\mathrm{c}} = 1`) driven by `V_{\mathrm{h}}(t) = \varepsilon t`
(`\varepsilon \ne 0`) along the exact ramp ODE solution `V(t) = \varepsilon t / 2 - \varepsilon / 4`
(with static equilibrium curve `V_{\mathrm{eq}}(v) = v / 2`, `V_{\mathrm{eq}}' = 1 / 2`,
`\alpha = 2`), showing that the capacitive difference `C \dot{V}(t) = \varepsilon / 2 \ne 0`
between electrode and ionic current has constant nonzero `\varepsilon`-normalized ratio
`(C \dot{V}(t)) / \varepsilon = 1 / 2` (and `O(1)` effective-slope shift
`\alpha C V_{\mathrm{eq}}'(V_{\mathrm{h}}) = 1 \ne 0`), refuting line 657's statement that it is
`O(\varepsilon^2)` ("a second-order effect overall"). -/
theorem electrode_capacitive_correction_first_order_counterexample (ε : ℝ) (hε : ε ≠ 0) (t : ℝ) :
    let M : ConductanceMembrane Unit :=
      { capacitance := 1
        channelCurrent := fun _ _ V ↦ V
        steadyStateGate := fun _ _ ↦ 0
        relaxationRate := fun _ _ ↦ 1
        capacitance_pos := by norm_num
        relaxationRate_pos := fun _ _ ↦ by norm_num }
    let g_c : ℝ := 1
    let α : ℝ := 2
    let V_h : ℝ → ℝ := fun s ↦ ε * s
    let V_eq : ℝ → ℝ := fun v ↦ v / 2
    let V : ℝ → ℝ := fun s ↦ (ε * s) / 2 - ε / 4
    let x : Unit → ℝ → ℝ := fun _ _ ↦ 0
    (∀ v, M.eqCurrent (V_eq v) = vcCurrent g_c v (V_eq v)) ∧
      M.capacitance * deriv V t =
        -∑ j : Unit, M.channelCurrent j (x j t) (V t) + g_c * (V_h t - V t) ∧
      vcCurrent g_c (V_h t) (V t) - ∑ j : Unit, M.channelCurrent j (x j t) (V t) = ε / 2 ∧
      (vcCurrent g_c (V_h t) (V t) - ∑ j : Unit, M.channelCurrent j (x j t) (V t)) / ε = 1 / 2 ∧
      α * M.capacitance * deriv V_eq (V_h t) = 1 := by
  dsimp only
  have hVh : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  have hVeq : ∀ v : ℝ, HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) v := fun v ↦ by
    simpa using (hasDerivAt_id v).div_const (2 : ℝ)
  have hV : HasDerivAt (fun s : ℝ ↦ (ε * s) / 2 - ε / 4) (ε / 2) t := by
    have hc := ((hVeq (ε * t)).comp t hVh).sub_const (ε / 4)
    refine hc.congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [ConductanceMembrane.eqCurrent_def, vcCurrent_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · rw [hV.deriv]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · rw [vcCurrent_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · rw [vcCurrent_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hdiff : 1 * (ε * t - ((ε * t) / 2 - ε / 4)) - ((ε * t) / 2 - ε / 4) = ε / 2 := by ring
    rw [hdiff]
    field_simp
  · rw [(hVeq (ε * t)).deriv]
    norm_num

/-- Conductance-based membrane slow-ramp bias theorem: instantiating `multidim_ramp_output_bias`
on `ConductanceMembrane.vcVectorField` and ionic current `I_{\mathrm{ionic}}(y) = \sum_j
I_j(y(\mathrm{some}\, j), y\,\mathrm{none})` along an equilibrium curve `V_{\mathrm{eq}}(v)`
(`I_{\mathrm{eq}}(V_{\mathrm{eq}}(v)) = g_{\mathrm{c}}(v - V_{\mathrm{eq}}(v))`) decomposes both
the ionic-current bias and (via `electrode_current_eq_ionic_plus_capacitive`) the measured
electrode-current bias `I_{\mathrm{eq}}(V_{\mathrm{eq}}(V_{\mathrm{h}}(t))) -
g_{\mathrm{c}}(V_{\mathrm{h}}(t) - V(t))` in terms of the dominant eigenmode at `-\alpha < 0`
and the capacitive current `C \dot{V}(t)`. -/
theorem conductanceMembrane_ramp_bias (M : ConductanceMembrane ι) {g_c t dV_h α : ℝ}
    {V_eq : ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (Option ι)} {V_h : ℝ → ℝ}
    {df : EuclideanSpace ℝ (Option ι) × ℝ →L[ℝ] EuclideanSpace ℝ (Option ι)}
    {J J_inv : EuclideanSpace ℝ (Option ι) →L[ℝ] EuclideanSpace ℝ (Option ι)}
    {dy_eq y_ev_raw y_ad_raw : EuclideanSpace ℝ (Option ι)} {I_x I_V : ι → ℝ}
    (hα : 0 < α)
    (heq_V : ∀ v, M.eqCurrent (V_eq v) = vcCurrent g_c v (V_eq v))
    (hf : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Option ι) × ℝ ↦
        (EuclideanSpace.equiv (Option ι) ℝ).symm
          (M.vcVectorField g_c z.2 (EuclideanSpace.equiv (Option ι) ℝ z.1)))
      df ((EuclideanSpace.equiv (Option ι) ℝ).symm (M.eqState (V_eq (V_h t))), V_h t))
    (hJ : J = df.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Option ι)) ℝ))
    (hJ_left : ∀ x, J_inv (J x) = x)
    (hJ_right : ∀ x, J (J_inv x) = x)
    (hy_eq : HasDerivAt
      (fun v ↦ (EuclideanSpace.equiv (Option ι) ℝ).symm (M.eqState (V_eq v)))
      dy_eq (V_h t))
    (hI_chan : ∀ j, HasFDerivAt (fun p : ℝ × ℝ ↦ M.channelCurrent j p.1 p.2)
      (I_x j • ContinuousLinearMap.fst ℝ ℝ ℝ + I_V j • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (M.steadyStateGate j (V_eq (V_h t)), V_eq (V_h t)))
    (hode : HasDerivAt y
      ((EuclideanSpace.equiv (Option ι) ℝ).symm
        (M.vcVectorField g_c (V_h t) (EuclideanSpace.equiv (Option ι) ℝ (y t)))) t)
    (hVh : HasDerivAt V_h dV_h t)
    (hev : J y_ev_raw = -α • y_ev_raw)
    (had : J.adjoint y_ad_raw = -α • y_ad_raw)
    (hbiorth : inner ℝ y_ad_raw y_ev_raw ≠ 0)
    (hobs : inner ℝ
      ((EuclideanSpace.equiv (Option ι) ℝ).symm
        (fun u : Option ι ↦ Option.rec (∑ j, I_V j) I_x u)) y_ev_raw ≠ 0) :
    let E := EuclideanSpace ℝ (Option ι)
    let f_vc : E × ℝ → E := fun z ↦
      (EuclideanSpace.equiv (Option ι) ℝ).symm
        (M.vcVectorField g_c z.2 (EuclideanSpace.equiv (Option ι) ℝ z.1))
    let y_eq_vc : ℝ → E := fun v ↦
      (EuclideanSpace.equiv (Option ι) ℝ).symm (M.eqState (V_eq v))
    let I_ionic : E → ℝ := fun z ↦ ∑ j : ι, M.channelCurrent j (z (some j)) (z none)
    let c : E := (EuclideanSpace.equiv (Option ι) ℝ).symm
      (fun u : Option ι ↦ Option.rec (∑ j, I_V j) I_x u)
    let y_ev : E := (inner ℝ c y_ev_raw)⁻¹ • y_ev_raw
    let y_ad : E := (inner ℝ c y_ev_raw / inner ℝ y_ad_raw y_ev_raw) • y_ad_raw
    let R : E →L[ℝ] E := J_inv - rankOneSpectralInverse α y_ev y_ad
    let r_dy : E := inner ℝ c (R (df (0, 1))) • y_ev - R (df (0, 1))
    let rem_f : E := f_vc (y t, V_h t) - f_vc (y_eq_vc (V_h t), V_h t) - J (y t - y_eq_vc (V_h t))
    let rem_dyn : E := deriv y t - deriv (fun s ↦ y_eq_vc (V_h s)) t
    let rem_traj : E := J_inv (rem_dyn - rem_f)
    let rem_out : ℝ := I_ionic (y t) - I_ionic (y_eq_vc (V_h t)) - inner ℝ c (y t - y_eq_vc (V_h t))
    M.eqCurrent (V_eq (V_h t)) - I_ionic (y t) =
      deriv (fun v ↦ M.eqCurrent (V_eq v)) (V_h t) * deriv V_h t / α +
        inner ℝ y_ad r_dy * deriv V_h t / α -
        inner ℝ c (R (deriv V_h t • dy_eq)) - inner ℝ c rem_traj - rem_out ∧
    M.eqCurrent (V_eq (V_h t)) - vcCurrent g_c (V_h t) (y t none) =
      (M.eqCurrent (V_eq (V_h t)) - I_ionic (y t)) -
        M.capacitance * deriv (fun s ↦ y s none) t := by
  dsimp only
  let f_vc : EuclideanSpace ℝ (Option ι) × ℝ → EuclideanSpace ℝ (Option ι) := fun z ↦
    (EuclideanSpace.equiv (Option ι) ℝ).symm
      (M.vcVectorField g_c z.2 (EuclideanSpace.equiv (Option ι) ℝ z.1))
  let y_eq_vc : ℝ → EuclideanSpace ℝ (Option ι) := fun v ↦
    (EuclideanSpace.equiv (Option ι) ℝ).symm (M.eqState (V_eq v))
  let I_ionic : EuclideanSpace ℝ (Option ι) → ℝ := fun z ↦
    ∑ j : ι, M.channelCurrent j (z (some j)) (z none)
  let c : EuclideanSpace ℝ (Option ι) := (EuclideanSpace.equiv (Option ι) ℝ).symm
    (fun u : Option ι ↦ Option.rec (∑ j, I_V j) I_x u)
  have heq_f : ∀ v, f_vc (y_eq_vc v, v) = 0 := by
    intro v
    have hvc0 : M.vcVectorField g_c v (M.eqState (V_eq v)) = 0 := by
      rw [M.isVCEquilibrium_iff]
      simp [heq_V v]
    dsimp only [f_vc, y_eq_vc]
    rw [ContinuousLinearEquiv.apply_symm_apply, hvc0, map_zero]
  have hI_out : HasFDerivAt I_ionic (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Option ι)) c)
      (y_eq_vc (V_h t)) := by
    have hchan : ∀ j ∈ (Finset.univ : Finset ι),
        HasFDerivAt (fun z : EuclideanSpace ℝ (Option ι) ↦ M.channelCurrent j (z (some j)) (z none))
          (I_x j • EuclideanSpace.proj (𝕜 := ℝ) (some j) +
            I_V j • EuclideanSpace.proj (𝕜 := ℝ) none)
          (y_eq_vc (V_h t)) := by
      intro j _
      have hpair : HasFDerivAt (fun z : EuclideanSpace ℝ (Option ι) ↦ (z (some j), z none))
          ((EuclideanSpace.proj (𝕜 := ℝ) (some j)).prod (EuclideanSpace.proj (𝕜 := ℝ) none))
          (y_eq_vc (V_h t)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (some j)).hasFDerivAt.prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) none).hasFDerivAt
      have hpt : (y_eq_vc (V_h t) (some j), y_eq_vc (V_h t) none) =
          (M.steadyStateGate j (V_eq (V_h t)), V_eq (V_h t)) := by
        simp [y_eq_vc]
      have hIj := hI_chan j
      rw [← hpt] at hIj
      refine (hIj.comp (y_eq_vc (V_h t)) hpair).congr_fderiv ?_
      ext dz
      simp [smul_eq_mul]
    have hsum := HasFDerivAt.sum hchan
    have hfn : (∑ j : ι, fun z : EuclideanSpace ℝ (Option ι) ↦
        M.channelCurrent j (z (some j)) (z none)) = I_ionic := by
      ext z
      simp [I_ionic]
    rw [hfn] at hsum
    refine hsum.congr_fderiv ?_
    ext dz
    simp only [sum_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fintype.sum_option, star_trivial, c, PiLp.continuousLinearEquiv_symm_apply]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hcomm : ∑ x : ι, dz.ofLp (some x) * I_x x = ∑ x : ι, I_x x * dz.ofLp (some x) :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  have hI_eq_fn : (fun v ↦ I_ionic (y_eq_vc v)) = fun v ↦ M.eqCurrent (V_eq v) := by
    ext v
    simp [I_ionic, y_eq_vc, ConductanceMembrane.eqCurrent_def]
  have hmain := multidim_ramp_output_bias hα heq_f hf hJ hJ_left hJ_right hy_eq hI_out
    hode hVh hev had hbiorth hobs
  dsimp only at hmain
  rw [hI_eq_fn] at hmain
  have hV_deriv : HasDerivAt (fun s ↦ y s none)
      (M.vcVectorField g_c (V_h t) (EuclideanSpace.equiv (Option ι) ℝ (y t)) none) t := by
    simpa [Function.comp_def, f_vc] using
      (EuclideanSpace.proj (𝕜 := ℝ) none).hasFDerivAt.comp_hasDerivAt (f := y) t hode
  have hC_eq : M.capacitance *
      M.vcVectorField g_c (V_h t) (EuclideanSpace.equiv (Option ι) ℝ (y t)) none =
      -∑ j : ι, M.channelCurrent j (y t (some j)) (y t none) + g_c * (V_h t - y t none) := by
    rw [ConductanceMembrane.vcVectorField_none]
    exact mul_div_cancel₀ _ M.capacitance_pos.ne'
  have hel := electrode_current_eq_ionic_plus_capacitive M
    (V := fun s ↦ y s none) (V_h := V_h) (x := fun j s ↦ y s (some j)) hV_deriv hC_eq
  refine ⟨?_, ?_⟩
  · have hI_eq_val : I_ionic (y_eq_vc (V_h t)) = M.eqCurrent (V_eq (V_h t)) :=
      congr_fun hI_eq_fn (V_h t)
    dsimp only [f_vc, y_eq_vc, I_ionic, c] at hmain hI_eq_val
    rw [hI_eq_val] at hmain ⊢
    exact hmain
  · rw [hel]
    ring

end ElectrodeCurrent

end

end Papers.arxiv_2308_15477
