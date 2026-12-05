module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Janus, Bogumil Ulanicki, and
   Kegong Diao, "Optimal Scheduling of Variable Speed Pumps using Mixed Integer Linear
   Programming - Towards an Automated Approach", arXiv:2309.04715 (v1),
   https://arxiv.org/abs/2309.04715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IndicatorEq
public import PaperLib.Optimization.BigM.MultipleChoice
public import Papers.arxiv_2309_04715.NetworkHydraulics

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Linearized Pump Power Consumption and Piecewise-Linear Pipe Headloss Models

This module formalizes Subsection 2.2.1
together with Appendix Subsection 5.1 and
Subsection 2.2.2 of Janus, Ulanicki, and Diao
(`arXiv:2309.04715v1`).

## Main declarations

- **First-order pump power linearization and Appendix 5.1 identities**:
  - `linPumpPowerFlowCoeff`, `linPumpPowerSpeedCoeff`,
    `linPumpPowerIntercept`: analytical slope and intercept coefficients at `(q₀, s₀)`.
  - `euler_singlePumpPower`,
    `linPumpPowerIntercept_eq_neg_two_mul_singlePumpPower`,
    `singlePumpPower_sub_linCoeffs_eq_linPumpPowerIntercept`: degree-3 Euler
    homogeneity `q₀ m^q + s₀ m^s = 3 P(q₀, s₀)` and intercept identity `c_j = -2 P(q₀, s₀)`.
  - `hasDerivAt_singlePumpPower_flow_eq_linCoeff`,
    `hasDerivAt_singlePumpPower_speed_eq_linCoeff`,
    `hasFDerivAt_singlePumpPower`: partial-derivative and total Fréchet-derivative
    characterizations on `ℝ × ℝ`.
  - `linPumpPowerDiff`, `linPumpPowerTangent`,
    `linPumpPowerAffine`, `linPumpPowerTangent_eq_linPumpPowerAffine`,
    `linPumpPowerAffine_at_base`, `linPumpPowerAffine_zero_zero`,
    `linPumpPowerAffine_zero_zero_ne_zero`.
- **Big-`U_{power}` status-gated pump power system**:
  - `IsPumpPowerBigU`, `isPumpPowerBigU_iff_isGatedAffineBigM`,
    `isPumpPowerBigU_one_iff`, `isPumpPowerBigU_zero_iff_abs`,
    `isPumpPowerBigU_zero_zero_iff`,
    `isPumpPowerBigU_off_feasible_iff_two_mul_abs_le`,
    `isPumpPowerBigU_off_feasible_iff_two_mul_le`.
  - `not_exists_isPumpPowerBigU_off_of_gt_maxPower`: concrete positive Ulanicki cubic
    pump counterexample where `uPower` strictly exceeds both the maximum nonlinear power and the
    maximum linearized power on `[0, q_{max}] × [0, s_{max}]`, the active state `n = 1` at
    `(q₀, s₀)` is feasible, yet the switched-off state `(n, q, s) = (0, 0, 0)` is infeasible.
  - `isPumpPowerBigU_iff_ite_of_max_two_mul`,
    `existsUnique_isPumpPowerBigU_of_max_two_mul`: sharp repaired sufficiency and
    unique conditional evaluation under `2 * |P(q₀, s₀)| ≤ uPower`.
- **Symmetric 3-segment piecewise-linear pipe headloss model**:
  - `PipeBreakpoints`, `PipeBreakpoints.IsOrdered`,
    `pipeNodes`, `pipeSegLower`, `pipeSegUpper`,
    `pipeSegSlope`, `pipeSegIntercept`, `linPipeHeadloss`.
  - `pipeSegSlope_zero_eq_two`, `pipeSegIntercept_zero_eq_neg_two`,
    `pipeSegIntercept_one`, `pipeSegSlope_one`,
    `pipeSegSlope_two`, `pipeSegIntercept_two`,
    `pipeSegSlope_zero`, `pipeSegIntercept_zero`,
    `PipeBreakpoints.IsOrdered.pipeSeg_closed_forms`,
    `pipeSeg_exact_at_breakpoints`.
  - `abs_pipeHeadlossChar_sub_pipeSeg_one_le`,
    `abs_pipeHeadlossChar_sub_pipeSeg_two_le`,
    `abs_pipeHeadlossChar_sub_pipeSeg_zero_le`: sharp `1 / 4` uniform secant
    interpolation error bounds on all three flow segments.
  - `IsLinearizedPipeStep`,
    `isLinearizedPipeStep_iff_isMultipleChoiceBox`,
    `isLinearizedPipeStep_nodeHead_iff`,
    `exists_isLinearizedPipeStep_iff`,
    `exists_isLinearizedPipeStep_iff_eq_linPipeHeadloss`,
    `isLinearizedPipeStep_symm`,
    `pipeLinearization_threeSeg_witness`.

## Source correspondence

Corresponds to `milp_scheduling_manuscript.tex`:
- Subsection 2.2.1:
  `\label{linearized_pump_power_long}`,
  and `\label{eq:power_binary_linearization}`.
- Appendix Subsection 5.1: analytical slope and
  intercept formulas `m_j^q`, `m_j^s`, and `c_j = -2 P_j(q₀, s₀)`.
- Subsection 2.2.2: 3-segment secant slopes and
  intercepts and binary disaggregation equations `\label{eq:flow_single_pipe}`, and
  `\label{eq:pipe_headloss_linear}`.

## Formalization Notes

1. **Inactive-intercept scaling of `U_{power}` (`arXiv:2309.04715v1`, Subsection 2.2.1,
   lines 399–412)**: Line 399 states that `U_{power}`
   need only exceed the largest power consumption calculated by the model. However, when pump `j` is
   switched off (`n_j(k) = 0`), pump segment disaggregation forces `q_j(k) = 0` and `s_j(k) = 0`,
   while `\label{eq:power_binary_linearization}` forces `P_j(k) = 0`. Substituting these values into
   `\label{eq:linearized_pump_power_inequality}` yields `-U_{power} ≤ c_j ≤ U_{power}`, where
   `c_j = -2 P_j(q₀, s₀)`. Because `2 P_j(q₀, s₀)` can
   exceed the maximum power over the operating range (for instance when `q₀` is near the nominal
   operating flow), choosing `U_{power}` larger than maximum model power alone can leave the `OFF`
   state infeasible (`not_exists_isPumpPowerBigU_off_of_gt_maxPower`). Feasibility of both `ON` and
   `OFF` states requires `U_{power}` to bound both active linearized power and `2 |P_j(q₀, s₀)|`
   (`isPumpPowerBigU_off_feasible_iff_two_mul_le`, `isPumpPowerBigU_iff_ite_of_max_two_mul`).
2. **Directed incidence sign note (`arXiv:2309.04715v1`, Subsection 2.2.2, line 476)**: Consistent
   with `isPipeHeadlossSingle_incidence_iff` in `NetworkHydraulics`, under the node-element
   incidence convention (`+1` at downstream `toNode j`, `-1` at upstream `fromNode j`), the upstream
   minus downstream head drop across pipe `j` is `h_o^j - h_d^j = -((Λ_cᵀ *ᵥ h_c + Λ_fᵀ *ᵥ h_f) j)`
   (`isLinearizedPipeStep_nodeHead_iff`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2309_04715

/-! ### 1. Tangent-Plane Pump Power Linearization and Appendix 5.1 Identities -/

section PumpPowerLinearization

/-- Flow slope coefficient `m_j^q = 3 a₃ q₀² + 2 a₂ s₀ q₀ + a₁ s₀²` in the linearized pump power
equation. -/
def linPumpPowerFlowCoeff (a₃ a₂ a₁ q₀ s₀ : ℝ) : ℝ :=
  3 * a₃ * q₀ ^ 2 + 2 * a₂ * s₀ * q₀ + a₁ * s₀ ^ 2

/-- Definitional equality for `linPumpPowerFlowCoeff`. -/
lemma linPumpPowerFlowCoeff_def (a₃ a₂ a₁ q₀ s₀ : ℝ) :
    linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ =
      3 * a₃ * q₀ ^ 2 + 2 * a₂ * s₀ * q₀ + a₁ * s₀ ^ 2 :=
  rfl

@[simp, grind =]
lemma linPumpPowerFlowCoeff_apply (a₃ a₂ a₁ q₀ s₀ : ℝ) :
    linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ =
      3 * a₃ * q₀ ^ 2 + 2 * a₂ * s₀ * q₀ + a₁ * s₀ ^ 2 :=
  rfl

/-- Speed slope coefficient `m_j^s = a₂ q₀² + 2 a₁ q₀ s₀ + 3 a₀ s₀²` in the linearized pump power
equation. -/
def linPumpPowerSpeedCoeff (a₂ a₁ a₀ q₀ s₀ : ℝ) : ℝ :=
  a₂ * q₀ ^ 2 + 2 * a₁ * q₀ * s₀ + 3 * a₀ * s₀ ^ 2

/-- Definitional equality for `linPumpPowerSpeedCoeff`. -/
lemma linPumpPowerSpeedCoeff_def (a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ =
      a₂ * q₀ ^ 2 + 2 * a₁ * q₀ * s₀ + 3 * a₀ * s₀ ^ 2 :=
  rfl

@[simp, grind =]
lemma linPumpPowerSpeedCoeff_apply (a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ =
      a₂ * q₀ ^ 2 + 2 * a₁ * q₀ * s₀ + 3 * a₀ * s₀ ^ 2 :=
  rfl

/-- Affine intercept `c_j = -2 (a₀ s₀³ + a₁ q₀ s₀² + a₂ q₀² s₀ + a₃ q₀³)` in the linearized pump
power equation. -/
def linPumpPowerIntercept (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) : ℝ :=
  -2 * (a₀ * s₀ ^ 3 + a₁ * q₀ * s₀ ^ 2 + a₂ * q₀ ^ 2 * s₀ + a₃ * q₀ ^ 3)

/-- Definitional equality for `linPumpPowerIntercept`. -/
lemma linPumpPowerIntercept_def (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀ =
      -2 * (a₀ * s₀ ^ 3 + a₁ * q₀ * s₀ ^ 2 + a₂ * q₀ ^ 2 * s₀ + a₃ * q₀ ^ 3) :=
  rfl

@[simp, grind =]
lemma linPumpPowerIntercept_apply (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀ =
      -2 * (a₀ * s₀ ^ 3 + a₁ * q₀ * s₀ ^ 2 + a₂ * q₀ ^ 2 * s₀ + a₃ * q₀ ^ 3) :=
  rfl

/-- **Euler's degree-3 homogeneity identity for `singlePumpPower`.** At every linearization point
`(q₀, s₀)`, `q₀ * m^q + s₀ * m^s = 3 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀`. -/
theorem euler_singlePumpPower (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    q₀ * linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ +
        s₀ * linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ =
      3 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ := by
  rw [linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply, singlePumpPower_def]
  ring

/-- **Appendix 5.1 intercept identity.** The linearized
pump power intercept equals `-2 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀`. -/
theorem linPumpPowerIntercept_eq_neg_two_mul_singlePumpPower (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀ =
      -2 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ := by
  rw [linPumpPowerIntercept_apply, singlePumpPower_def]
  ring

/-- Collecting the constant terms `P(q₀, s₀) - m^q q₀ - m^s s₀` of the tangent-plane expansion via
`euler_singlePumpPower` yields `linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀`. -/
theorem singlePumpPower_sub_linCoeffs_eq_linPumpPowerIntercept (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ -
        linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ * q₀ -
        linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ * s₀ =
      linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀ := by
  have heuler := euler_singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀
  rw [linPumpPowerIntercept_eq_neg_two_mul_singlePumpPower]
  linarith

/-- Partial derivative of `singlePumpPower` with respect to flow `q` at `(q₀, s₀)` equals
`linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀`. -/
theorem hasDerivAt_singlePumpPower_flow_eq_linCoeff (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    HasDerivAt (fun q : ℝ ↦ singlePumpPower a₃ a₂ a₁ a₀ q s₀)
      (linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀) q₀ := by
  convert hasDerivAt_singlePumpPower_flow a₃ a₂ a₁ a₀ q₀ s₀ using 1
  rw [linPumpPowerFlowCoeff_apply]
  ring

/-- Partial derivative of `singlePumpPower` with respect to speed `s` at `(q₀, s₀)` equals
`linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀`. -/
theorem hasDerivAt_singlePumpPower_speed_eq_linCoeff (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ singlePumpPower a₃ a₂ a₁ a₀ q₀ s)
      (linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀) s₀ := by
  rw [linPumpPowerSpeedCoeff_apply]
  exact hasDerivAt_singlePumpPower_speed a₃ a₂ a₁ a₀ q₀ s₀

/-- **Total Fréchet derivative of `singlePumpPower` on `ℝ × ℝ` at `(q₀, s₀)`.** The bivariate cubic
power polynomial `p ↦ singlePumpPower a₃ a₂ a₁ a₀ p.1 p.2` is Fréchet-differentiable at `(q₀, s₀)`
with derivative `m^q • fst + m^s • snd`. -/
theorem hasFDerivAt_singlePumpPower (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ singlePumpPower a₃ a₂ a₁ a₀ p.1 p.2)
      (linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q₀, s₀) := by
  let fq : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fs : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hq : HasFDerivAt Prod.fst fq (q₀, s₀) := fq.hasFDerivAt
  have hs : HasFDerivAt Prod.snd fs (q₀, s₀) := fs.hasFDerivAt
  have h1 := (hq.pow 3).const_mul a₃
  have h2 := ((hq.pow 2).mul hs).const_mul a₂
  have h3 := (hq.mul (hs.pow 2)).const_mul a₁
  have h4 := (hs.pow 3).const_mul a₀
  have hsum := ((h1.add h2).add h3).add h4
  refine (hsum.congr_of_eventuallyEq ?_).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  · exact Filter.Eventually.of_forall fun ⟨q, s⟩ ↦ by
      dsimp
      rw [singlePumpPower_def]
      ring
  · simp only [fq, fs, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply,
      smul_eq_mul, nsmul_eq_mul]
    ring

/-- First-order power difference `P'(q, s) = m^q (q - q₀) + m^s (s - s₀)` relative to `(q₀, s₀)`. -/
def linPumpPowerDiff (a₃ a₂ a₁ a₀ q₀ s₀ q s : ℝ) : ℝ :=
  linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ * (q - q₀) +
    linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ * (s - s₀)

/-- Definitional equality for `linPumpPowerDiff`. -/
lemma linPumpPowerDiff_def (a₃ a₂ a₁ a₀ q₀ s₀ q s : ℝ) :
    linPumpPowerDiff a₃ a₂ a₁ a₀ q₀ s₀ q s =
      linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ * (q - q₀) +
        linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ * (s - s₀) :=
  rfl

@[simp, grind =]
lemma linPumpPowerDiff_self (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerDiff a₃ a₂ a₁ a₀ q₀ s₀ q₀ s₀ = 0 := by
  rw [linPumpPowerDiff_def]
  ring

/-- Tangent-plane linearized pump power `P(q₀, s₀) + P'(q, s)`. -/
def linPumpPowerTangent (a₃ a₂ a₁ a₀ q₀ s₀ q s : ℝ) : ℝ :=
  singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ + linPumpPowerDiff a₃ a₂ a₁ a₀ q₀ s₀ q s

/-- Definitional equality for `linPumpPowerTangent`. -/
lemma linPumpPowerTangent_def (a₃ a₂ a₁ a₀ q₀ s₀ q s : ℝ) :
    linPumpPowerTangent a₃ a₂ a₁ a₀ q₀ s₀ q s =
      singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ + linPumpPowerDiff a₃ a₂ a₁ a₀ q₀ s₀ q s :=
  rfl

@[simp, grind =]
lemma linPumpPowerTangent_self (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerTangent a₃ a₂ a₁ a₀ q₀ s₀ q₀ s₀ = singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ := by
  rw [linPumpPowerTangent_def, linPumpPowerDiff_self, add_zero]

/-- Collected affine pump power expression `m^q q + m^s s + c`. -/
def linPumpPowerAffine (a₃ a₂ a₁ a₀ q₀ s₀ q s : ℝ) : ℝ :=
  linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ * q +
    linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ * s +
    linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀

/-- Definitional equality for `linPumpPowerAffine`. -/
lemma linPumpPowerAffine_def (a₃ a₂ a₁ a₀ q₀ s₀ q s : ℝ) :
    linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s =
      linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀ * q +
        linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀ * s +
        linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀ :=
  rfl

/-- **Exact algebraic equivalence of tangent and affine pump power formulas
(`\label{eq:linearized_pump_power}` and `\label{eq:linearized_pump_power_simplified}`).** -/
theorem linPumpPowerTangent_eq_linPumpPowerAffine (a₃ a₂ a₁ a₀ q₀ s₀ q s : ℝ) :
    linPumpPowerTangent a₃ a₂ a₁ a₀ q₀ s₀ q s =
      linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s := by
  rw [linPumpPowerTangent_def, linPumpPowerDiff_def, linPumpPowerAffine_def,
    ← singlePumpPower_sub_linCoeffs_eq_linPumpPowerIntercept]
  ring

/-- At the linearization base point `(q₀, s₀)`, `linPumpPowerAffine` agrees with the exact cubic
power `singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀`. -/
@[simp, grind =]
theorem linPumpPowerAffine_at_base (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q₀ s₀ =
      singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ := by
  rw [← linPumpPowerTangent_eq_linPumpPowerAffine, linPumpPowerTangent_self]

/-- **Spurious nonzero residual at zero flow and zero speed.** Evaluating `linPumpPowerAffine` at
`(q, s) = (0, 0)` yields `-2 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀` rather than `0`. -/
@[simp, grind =]
theorem linPumpPowerAffine_zero_zero (a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ 0 0 =
      -2 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ := by
  rw [linPumpPowerAffine_def, mul_zero, mul_zero, add_zero, zero_add,
    linPumpPowerIntercept_eq_neg_two_mul_singlePumpPower]

/-- Whenever `singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ ≠ 0`, the affine approximation at `(0, 0)` is
strictly nonzero (`linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ 0 0 ≠ 0`). -/
theorem linPumpPowerAffine_zero_zero_ne_zero {a₃ a₂ a₁ a₀ q₀ s₀ : ℝ}
    (hP₀ : singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ ≠ 0) :
    linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ 0 0 ≠ 0 := by
  rw [linPumpPowerAffine_zero_zero]
  exact mul_ne_zero (by norm_num) hP₀

end PumpPowerLinearization

/-! ### 2. Big-`U_{power}` Status-Gated Pump Power System -/

section PumpPowerBigU

/-- Big-`U_{power}` status-gated linearized pump power system
(`\label{eq:linearized_pump_power_inequality}` and `\label{eq:power_binary_linearization}`):
binary status `n ∈ {0, 1}`, `(n - 1) * uPower ≤ m_q * q + m_s * s + c - p ≤ (1 - n) * uPower`,
and `0 ≤ p ≤ n * uPower`. -/
def IsPumpPowerBigU (uPower m_q m_s c n q s p : ℝ) : Prop :=
  Optimization.IsBinary n ∧
    (n - 1) * uPower ≤ m_q * q + m_s * s + c - p ∧
    m_q * q + m_s * s + c - p ≤ (1 - n) * uPower ∧
    0 ≤ p ∧ p ≤ n * uPower

/-- Definitional equality for `IsPumpPowerBigU`. -/
lemma isPumpPowerBigU_def (uPower m_q m_s c n q s p : ℝ) :
    IsPumpPowerBigU uPower m_q m_s c n q s p =
      (Optimization.IsBinary n ∧
        (n - 1) * uPower ≤ m_q * q + m_s * s + c - p ∧
        m_q * q + m_s * s + c - p ≤ (1 - n) * uPower ∧
        0 ≤ p ∧ p ≤ n * uPower) :=
  rfl

@[simp, grind =]
lemma isPumpPowerBigU_iff (uPower m_q m_s c n q s p : ℝ) :
    IsPumpPowerBigU uPower m_q m_s c n q s p ↔
      Optimization.IsBinary n ∧
        (n - 1) * uPower ≤ m_q * q + m_s * s + c - p ∧
        m_q * q + m_s * s + c - p ≤ (1 - n) * uPower ∧
        0 ≤ p ∧ p ≤ n * uPower :=
  Iff.rfl

/-- Exact equivalence between `IsPumpPowerBigU` and `Optimization.IsGatedAffineBigM` applied to the
affine power value `m_q * q + m_s * s + c`. -/
theorem isPumpPowerBigU_iff_isGatedAffineBigM (uPower m_q m_s c n q s p : ℝ) :
    IsPumpPowerBigU uPower m_q m_s c n q s p ↔
      Optimization.IsGatedAffineBigM uPower (m_q * q + m_s * s + c) n p := by
  rw [isPumpPowerBigU_iff, Optimization.isGatedAffineBigM_iff]

/-- Every solution of `IsPumpPowerBigU` has binary status `n`. -/
theorem IsPumpPowerBigU.isBinary {uPower m_q m_s c n q s p : ℝ}
    (h : IsPumpPowerBigU uPower m_q m_s c n q s p) :
    Optimization.IsBinary n :=
  ((isPumpPowerBigU_iff_isGatedAffineBigM uPower m_q m_s c n q s p).mp h).isBinary

/-- Every solution of `IsPumpPowerBigU` has nonnegative power `0 ≤ p`. -/
theorem IsPumpPowerBigU.nonneg {uPower m_q m_s c n q s p : ℝ}
    (h : IsPumpPowerBigU uPower m_q m_s c n q s p) :
    0 ≤ p :=
  ((isPumpPowerBigU_iff_isGatedAffineBigM uPower m_q m_s c n q s p).mp h).nonneg

/-- Increasing `uPower` preserves `IsPumpPowerBigU`. -/
theorem IsPumpPowerBigU.mono {uPower uPower' m_q m_s c n q s p : ℝ}
    (h : IsPumpPowerBigU uPower m_q m_s c n q s p) (hle : uPower ≤ uPower') :
    IsPumpPowerBigU uPower' m_q m_s c n q s p :=
  (isPumpPowerBigU_iff_isGatedAffineBigM uPower' m_q m_s c n q s p).mpr
    (((isPumpPowerBigU_iff_isGatedAffineBigM uPower m_q m_s c n q s p).mp h).mono hle)

/-- **Active-state (`n = 1`) exactness of `IsPumpPowerBigU`.** When the pump is ON (`n = 1`),
`IsPumpPowerBigU` holds if and only if `p = m_q * q + m_s * s + c` and `0 ≤ p ≤ uPower`. -/
theorem isPumpPowerBigU_one_iff (uPower m_q m_s c q s p : ℝ) :
    IsPumpPowerBigU uPower m_q m_s c 1 q s p ↔
      p = m_q * q + m_s * s + c ∧ 0 ≤ p ∧ p ≤ uPower := by
  rw [isPumpPowerBigU_iff_isGatedAffineBigM, Optimization.isGatedAffineBigM_one_iff]
  exact ⟨fun ⟨hp, h0, hU⟩ ↦ ⟨hp, by linarith, by linarith⟩,
    fun ⟨hp, h0, hU⟩ ↦ ⟨hp, by linarith, by linarith⟩⟩

/-- **Switched-off (`n = 0`) characterization of `IsPumpPowerBigU`.** When `n = 0`,
`IsPumpPowerBigU` holds if and only if `p = 0` and `|m_q * q + m_s * s + c| ≤ uPower`. -/
theorem isPumpPowerBigU_zero_iff_abs (uPower m_q m_s c q s p : ℝ) :
    IsPumpPowerBigU uPower m_q m_s c 0 q s p ↔
      p = 0 ∧ |m_q * q + m_s * s + c| ≤ uPower := by
  rw [isPumpPowerBigU_iff_isGatedAffineBigM, Optimization.isGatedAffineBigM_zero_iff_abs]

/-- **Switched-off (`n = 0, q = 0, s = 0`) exactness and intercept bound.** At
`(n, q, s) = (0, 0, 0)`, `IsPumpPowerBigU` holds if and only if `p = 0` and `|c| ≤ uPower`. -/
theorem isPumpPowerBigU_zero_zero_iff (uPower m_q m_s c p : ℝ) :
    IsPumpPowerBigU uPower m_q m_s c 0 0 0 p ↔ p = 0 ∧ |c| ≤ uPower := by
  simpa using isPumpPowerBigU_zero_iff_abs uPower m_q m_s c 0 0 p

/-- **Exact OFF-state feasibility criterion at `(q, s) = (0, 0)`.** With
`c = linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀`, there exists `p : ℝ` satisfying `IsPumpPowerBigU`
at `(n, q, s) = (0, 0, 0)` if and only if `2 * |singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀| ≤ uPower`. -/
theorem isPumpPowerBigU_off_feasible_iff_two_mul_abs_le
    (uPower m_q m_s a₃ a₂ a₁ a₀ q₀ s₀ : ℝ) :
    (∃ p : ℝ, IsPumpPowerBigU uPower m_q m_s
        (linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀) 0 0 0 p) ↔
      2 * |singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀| ≤ uPower := by
  have habs :
      |linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀| =
        2 * |singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀| := by
    rw [linPumpPowerIntercept_eq_neg_two_mul_singlePumpPower, abs_mul]
    norm_num
  constructor
  · rintro ⟨p, hp⟩
    have hc := (isPumpPowerBigU_zero_zero_iff _ _ _ _ _).mp hp
    linarith [hc.2]
  · intro hle
    exact ⟨0, (isPumpPowerBigU_zero_zero_iff _ _ _ _ _).mpr ⟨rfl, habs ▸ hle⟩⟩

/-- For nonnegative base-point power `0 ≤ singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀`, OFF-state feasibility
at `(q, s) = (0, 0)` holds if and only if `2 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ ≤ uPower`. -/
theorem isPumpPowerBigU_off_feasible_iff_two_mul_le
    {uPower m_q m_s a₃ a₂ a₁ a₀ q₀ s₀ : ℝ}
    (hP₀ : 0 ≤ singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀) :
    (∃ p : ℝ, IsPumpPowerBigU uPower m_q m_s
        (linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀) 0 0 0 p) ↔
      2 * singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀ ≤ uPower := by
  rw [isPumpPowerBigU_off_feasible_iff_two_mul_abs_le, abs_of_nonneg hP₀]

/-- **Counterexample to bounding `U_{power}` solely by maximum model power.** For genuine
positive cubic Ulanicki pump
parameters `(a₃, a₂, a₁, a₀) = (1 / 10, 1 / 5, 1, 2)` on the operating box `[0, 3 / 2] × [0, 1]`
linearized at nominal speed `(q₀, s₀) = (1, 1)` with `uPower = 6`:
1. `singlePumpPower` is strictly positive and strictly increasing in flow on `[0, 3 / 2] × (0, 1]`,
   attaining its maximum `343 / 80 < uPower` on `[0, 3 / 2] × [0, 1]` at `(3 / 2, 1)`;
2. `linPumpPowerAffine` also attains its maximum `23 / 4 < uPower` on `[0, 3 / 2] × [0, 1]`;
3. at `(q₀, s₀) = (1, 1)`, the active state `n = 1` satisfies `IsPumpPowerBigU`;
4. yet at the switched-off state `(n, q, s) = (0, 0, 0)`, no `p : ℝ` satisfies `IsPumpPowerBigU`
   because `|c| = 2 P(q₀, s₀) = 33 / 5 > 6 = uPower`. -/
theorem not_exists_isPumpPowerBigU_off_of_gt_maxPower :
    let a₃ : ℝ := 1 / 10
    let a₂ : ℝ := 1 / 5
    let a₁ : ℝ := 1
    let a₀ : ℝ := 2
    let q₀ : ℝ := 1
    let s₀ : ℝ := 1
    let qMax : ℝ := 3 / 2
    let sMax : ℝ := 1
    let pMax : ℝ := singlePumpPower a₃ a₂ a₁ a₀ qMax sMax
    let uPower : ℝ := 6
    let m_q : ℝ := linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀
    let m_s : ℝ := linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀
    let c : ℝ := linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀
    (∀ q s : ℝ, 0 ≤ q → 0 < s → 0 < singlePumpPower a₃ a₂ a₁ a₀ q s) ∧
      (∀ q₁ q₂ s : ℝ, 0 ≤ q₁ → q₁ < q₂ → 0 < s →
        singlePumpPower a₃ a₂ a₁ a₀ q₁ s < singlePumpPower a₃ a₂ a₁ a₀ q₂ s) ∧
      (∀ q s : ℝ, 0 ≤ q → q ≤ qMax → 0 ≤ s → s ≤ sMax →
        singlePumpPower a₃ a₂ a₁ a₀ q s ≤ pMax) ∧
      (∀ q s : ℝ, 0 ≤ q → q ≤ qMax → 0 ≤ s → s ≤ sMax →
        linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s < uPower) ∧
      pMax < uPower ∧
      IsPumpPowerBigU uPower m_q m_s c 1 q₀ s₀ (singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀) ∧
      (∀ p : ℝ, ¬ IsPumpPowerBigU uPower m_q m_s c 0 0 0 p) := by
  intro a₃ a₂ a₁ a₀ q₀ s₀ qMax sMax pMax uPower m_q m_s c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q s hq hs
    rw [singlePumpPower_def]
    have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq 3
    have hq2s : 0 ≤ q ^ 2 * s := mul_nonneg (sq_nonneg q) hs.le
    have hqs2 : 0 ≤ q * s ^ 2 := mul_nonneg hq (sq_nonneg s)
    have hs3 : 0 < s ^ 3 := pow_pos hs 3
    dsimp only [a₃, a₂, a₁, a₀]
    linarith
  · intro q₁ q₂ s hq₁ hlt hs
    rw [singlePumpPower_def, singlePumpPower_def]
    have hq₂ : 0 < q₂ := lt_of_le_of_lt hq₁ hlt
    have h3 : q₁ ^ 3 < q₂ ^ 3 := pow_lt_pow_left₀ hlt hq₁ (by decide)
    have h2 : q₁ ^ 2 < q₂ ^ 2 := pow_lt_pow_left₀ hlt hq₁ (by decide)
    have h2s : q₁ ^ 2 * s < q₂ ^ 2 * s := mul_lt_mul_of_pos_right h2 hs
    have h1s : q₁ * s ^ 2 < q₂ * s ^ 2 := mul_lt_mul_of_pos_right hlt (pow_pos hs 2)
    dsimp only [a₃, a₂, a₁, a₀]
    linarith
  · intro q s hq0 hqM hs0 hsM
    dsimp only [pMax]
    rw [singlePumpPower_def, singlePumpPower_def]
    have h3 : q ^ 3 ≤ qMax ^ 3 := pow_le_pow_left₀ hq0 hqM 3
    have h2 : q ^ 2 * s ≤ qMax ^ 2 * sMax :=
      mul_le_mul (pow_le_pow_left₀ hq0 hqM 2) hsM hs0 (sq_nonneg qMax)
    have h1 : q * s ^ 2 ≤ qMax * sMax ^ 2 :=
      mul_le_mul hqM (pow_le_pow_left₀ hs0 hsM 2) (sq_nonneg s) (hq0.trans hqM)
    have h0 : s ^ 3 ≤ sMax ^ 3 := pow_le_pow_left₀ hs0 hsM 3
    dsimp only [a₃, a₂, a₁, a₀, qMax, sMax] at h3 h2 h1 h0 ⊢
    linarith
  · intro q s _ hqM _ hsM
    rw [linPumpPowerAffine_def, linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply,
      linPumpPowerIntercept_apply]
    dsimp only [a₃, a₂, a₁, a₀, q₀, s₀, qMax, sMax, uPower] at hqM hsM ⊢
    linarith
  · dsimp only [pMax, a₃, a₂, a₁, a₀, qMax, sMax, uPower]
    rw [singlePumpPower_def]
    norm_num
  · rw [isPumpPowerBigU_one_iff]
    dsimp only [m_q, m_s, c, a₃, a₂, a₁, a₀, q₀, s₀, uPower]
    rw [linPumpPowerFlowCoeff_apply, linPumpPowerSpeedCoeff_apply, linPumpPowerIntercept_apply,
      singlePumpPower_def]
    norm_num
  · intro p hp
    have hex : ∃ p' : ℝ, IsPumpPowerBigU uPower m_q m_s c 0 0 0 p' := ⟨p, hp⟩
    rw [isPumpPowerBigU_off_feasible_iff_two_mul_abs_le] at hex
    dsimp only [a₃, a₂, a₁, a₀, q₀, s₀, uPower] at hex
    rw [singlePumpPower_def] at hex
    norm_num at hex

/-- **Sharp repaired characterization of `IsPumpPowerBigU`.**
Suppose `n` is binary, `(q, s) = (0, 0)` when `n = 0`, the active linearized power satisfies
`0 ≤ linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s ≤ uPower` when `n = 1`, and
`2 * |singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀| ≤ uPower`. Then `IsPumpPowerBigU` holds if and only if
`p = if n = 1 then linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s else 0`. -/
theorem isPumpPowerBigU_iff_ite_of_max_two_mul
    {uPower a₃ a₂ a₁ a₀ q₀ s₀ n q s p : ℝ}
    (hn : Optimization.IsBinary n)
    (hoff_qs : n = 0 → q = 0 ∧ s = 0)
    (hon_lo : n = 1 → 0 ≤ linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s)
    (hon_hi : n = 1 → linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s ≤ uPower)
    (hc_bound : 2 * |singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀| ≤ uPower) :
    IsPumpPowerBigU uPower
        (linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀)
        (linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀)
        (linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀) n q s p ↔
      p = if n = 1 then linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s else 0 := by
  rcases (Optimization.isBinary_iff n).mp hn with rfl | rfl
  · rcases hoff_qs rfl with ⟨rfl, rfl⟩
    rw [isPumpPowerBigU_zero_zero_iff, linPumpPowerIntercept_eq_neg_two_mul_singlePumpPower,
      abs_mul]
    norm_num at hc_bound ⊢
    simp [hc_bound]
  · rw [isPumpPowerBigU_one_iff, ← linPumpPowerAffine_def]
    have hlo := hon_lo rfl
    have hhi := hon_hi rfl
    simp only [↓reduceIte]
    exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hp ▸ hlo, hp ▸ hhi⟩⟩

/-- Existence and uniqueness of the gated pump power variable `p` across both ON and OFF states
whenever `2 * |singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀| ≤ uPower` and active linearized power lies in
`[0, uPower]`. -/
theorem existsUnique_isPumpPowerBigU_of_max_two_mul
    {uPower a₃ a₂ a₁ a₀ q₀ s₀ n q s : ℝ}
    (hn : Optimization.IsBinary n)
    (hoff_qs : n = 0 → q = 0 ∧ s = 0)
    (hon_lo : n = 1 → 0 ≤ linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s)
    (hon_hi : n = 1 → linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s ≤ uPower)
    (hc_bound : 2 * |singlePumpPower a₃ a₂ a₁ a₀ q₀ s₀| ≤ uPower) :
    ∃! p : ℝ, IsPumpPowerBigU uPower
      (linPumpPowerFlowCoeff a₃ a₂ a₁ q₀ s₀)
      (linPumpPowerSpeedCoeff a₂ a₁ a₀ q₀ s₀)
      (linPumpPowerIntercept a₃ a₂ a₁ a₀ q₀ s₀) n q s p := by
  refine ⟨if n = 1 then linPumpPowerAffine a₃ a₂ a₁ a₀ q₀ s₀ q s else 0,
    (isPumpPowerBigU_iff_ite_of_max_two_mul hn hoff_qs hon_lo hon_hi hc_bound).mpr rfl,
    fun p hp ↦ (isPumpPowerBigU_iff_ite_of_max_two_mul hn hoff_qs hon_lo hon_hi hc_bound).mp hp⟩

end PumpPowerBigU

/-! ### 3. Symmetric 3-Segment Piecewise-Linear Pipe Headloss Model -/

section PipeLinearization

/-- Positive flow breakpoint pair `(q1, q2)` defining the symmetric 3-segment piecewise-linear pipe
characteristic on `[-q2, -q1]`, `[-q1, q1]`, and `[q1, q2]`. -/
@[ext]
structure PipeBreakpoints where
  /-- Inner positive flow breakpoint `\tilde{q}_{j,1}`. -/
  q1 : ℝ
  /-- Outer positive flow breakpoint `\tilde{q}_{j,2}`. -/
  q2 : ℝ

/-- Strict positivity and ordering predicate `0 < bp.q1 ∧ bp.q1 < bp.q2` for symmetric 3-segment
pipe breakpoints. -/
def PipeBreakpoints.IsOrdered (bp : PipeBreakpoints) : Prop :=
  0 < bp.q1 ∧ bp.q1 < bp.q2

/-- Definitional equality for `PipeBreakpoints.IsOrdered`. -/
lemma PipeBreakpoints.isOrdered_def (bp : PipeBreakpoints) :
    bp.IsOrdered = (0 < bp.q1 ∧ bp.q1 < bp.q2) :=
  rfl

@[simp, grind =]
lemma PipeBreakpoints.isOrdered_iff (bp : PipeBreakpoints) :
    bp.IsOrdered ↔ 0 < bp.q1 ∧ bp.q1 < bp.q2 :=
  Iff.rfl

/-- Symmetric 4-breakpoint flow vector `![-q₂, -q₁, q₁, q₂]` on `Fin 4`. -/
def pipeNodes (q₁ q₂ : ℝ) : Fin 4 → ℝ :=
  ![-q₂, -q₁, q₁, q₂]

/-- Definitional equality for `pipeNodes`. -/
lemma pipeNodes_def (q₁ q₂ : ℝ) :
    pipeNodes q₁ q₂ = ![-q₂, -q₁, q₁, q₂] :=
  rfl

@[simp, grind =]
lemma pipeNodes_zero (q₁ q₂ : ℝ) : pipeNodes q₁ q₂ 0 = -q₂ := rfl

@[simp, grind =]
lemma pipeNodes_one (q₁ q₂ : ℝ) : pipeNodes q₁ q₂ 1 = -q₁ := rfl

@[simp, grind =]
lemma pipeNodes_two (q₁ q₂ : ℝ) : pipeNodes q₁ q₂ 2 = q₁ := rfl

@[simp, grind =]
lemma pipeNodes_three (q₁ q₂ : ℝ) : pipeNodes q₁ q₂ 3 = q₂ := rfl

/-- When `0 < q₁` and `q₁ < q₂`, the 4 symmetric pipe breakpoints `pipeNodes q₁ q₂` are strictly
increasing (`-q₂ < -q₁ < q₁ < q₂`). -/
theorem strictMono_pipeNodes {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : q₁ < q₂) :
    StrictMono (pipeNodes q₁ q₂) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- Every ordered `PipeBreakpoints` structure induces strictly increasing symmetric breakpoints. -/
theorem PipeBreakpoints.IsOrdered.strictMono_pipeNodes {bp : PipeBreakpoints}
    (hbp : bp.IsOrdered) :
    StrictMono (pipeNodes bp.q1 bp.q2) :=
  Papers.arxiv_2309_04715.strictMono_pipeNodes hbp.1 hbp.2

/-- Lower flow endpoints `![-q₂, -q₁, q₁]` of the 3 pipe segments
`[-q₂, -q₁]`, `[-q₁, q₁]`, `[q₁, q₂]`. -/
def pipeSegLower (q₁ q₂ : ℝ) : Fin 3 → ℝ :=
  ![-q₂, -q₁, q₁]

/-- Definitional equality for `pipeSegLower`. -/
lemma pipeSegLower_def (q₁ q₂ : ℝ) :
    pipeSegLower q₁ q₂ = ![-q₂, -q₁, q₁] :=
  rfl

@[simp, grind =]
lemma pipeSegLower_zero (q₁ q₂ : ℝ) : pipeSegLower q₁ q₂ 0 = -q₂ := rfl

@[simp, grind =]
lemma pipeSegLower_one (q₁ q₂ : ℝ) : pipeSegLower q₁ q₂ 1 = -q₁ := rfl

@[simp, grind =]
lemma pipeSegLower_two (q₁ q₂ : ℝ) : pipeSegLower q₁ q₂ 2 = q₁ := rfl

/-- `pipeSegLower q₁ q₂ i` coincides with `pipeNodes q₁ q₂ i.castSucc`. -/
lemma pipeSegLower_eq_pipeNodes_castSucc (q₁ q₂ : ℝ) (i : Fin 3) :
    pipeSegLower q₁ q₂ i = pipeNodes q₁ q₂ i.castSucc := by
  fin_cases i <;> rfl

/-- Upper flow endpoints `![-q₁, q₁, q₂]` of the 3 pipe segments
`[-q₂, -q₁]`, `[-q₁, q₁]`, `[q₁, q₂]`. -/
def pipeSegUpper (q₁ q₂ : ℝ) : Fin 3 → ℝ :=
  ![-q₁, q₁, q₂]

/-- Definitional equality for `pipeSegUpper`. -/
lemma pipeSegUpper_def (q₁ q₂ : ℝ) :
    pipeSegUpper q₁ q₂ = ![-q₁, q₁, q₂] :=
  rfl

@[simp, grind =]
lemma pipeSegUpper_zero (q₁ q₂ : ℝ) : pipeSegUpper q₁ q₂ 0 = -q₁ := rfl

@[simp, grind =]
lemma pipeSegUpper_one (q₁ q₂ : ℝ) : pipeSegUpper q₁ q₂ 1 = q₁ := rfl

@[simp, grind =]
lemma pipeSegUpper_two (q₁ q₂ : ℝ) : pipeSegUpper q₁ q₂ 2 = q₂ := rfl

/-- `pipeSegUpper q₁ q₂ i` coincides with `pipeNodes q₁ q₂ i.succ`. -/
lemma pipeSegUpper_eq_pipeNodes_succ (q₁ q₂ : ℝ) (i : Fin 3) :
    pipeSegUpper q₁ q₂ i = pipeNodes q₁ q₂ i.succ := by
  fin_cases i <;> rfl

/-- Secant slope `m_{j,i}` of segment `i : Fin 3` of the 3-segment piecewise-linear pipe headloss
characteristic. -/
noncomputable def pipeSegSlope (R q₁ q₂ : ℝ) (i : Fin 3) : ℝ :=
  Optimization.secantSlope
    (pipeSegLower q₁ q₂ i) (pipeHeadlossChar R (pipeSegLower q₁ q₂ i))
    (pipeSegUpper q₁ q₂ i) (pipeHeadlossChar R (pipeSegUpper q₁ q₂ i))

/-- Definitional equality for `pipeSegSlope`. -/
lemma pipeSegSlope_def (R q₁ q₂ : ℝ) (i : Fin 3) :
    pipeSegSlope R q₁ q₂ i =
      Optimization.secantSlope
        (pipeSegLower q₁ q₂ i) (pipeHeadlossChar R (pipeSegLower q₁ q₂ i))
        (pipeSegUpper q₁ q₂ i) (pipeHeadlossChar R (pipeSegUpper q₁ q₂ i)) :=
  rfl

/-- Secant intercept `c_{j,i}` of segment `i : Fin 3` of the 3-segment piecewise-linear pipe
headloss characteristic. -/
noncomputable def pipeSegIntercept (R q₁ q₂ : ℝ) (i : Fin 3) : ℝ :=
  Optimization.secantIntercept
    (pipeSegLower q₁ q₂ i) (pipeHeadlossChar R (pipeSegLower q₁ q₂ i))
    (pipeSegUpper q₁ q₂ i) (pipeHeadlossChar R (pipeSegUpper q₁ q₂ i))

/-- Definitional equality for `pipeSegIntercept`. -/
lemma pipeSegIntercept_def (R q₁ q₂ : ℝ) (i : Fin 3) :
    pipeSegIntercept R q₁ q₂ i =
      Optimization.secantIntercept
        (pipeSegLower q₁ q₂ i) (pipeHeadlossChar R (pipeSegLower q₁ q₂ i))
        (pipeSegUpper q₁ q₂ i) (pipeHeadlossChar R (pipeSegUpper q₁ q₂ i)) :=
  rfl

/-- **Outer-segment slope symmetry.** By oddness of `pipeHeadlossChar`, the outer segments
`[-q₂, -q₁]` (`i = 0`) and `[q₁, q₂]` (`i = 2`) have identical secant slopes. -/
theorem pipeSegSlope_zero_eq_two (R q₁ q₂ : ℝ) :
    pipeSegSlope R q₁ q₂ 0 = pipeSegSlope R q₁ q₂ 2 := by
  rw [pipeSegSlope_def, pipeSegSlope_def, pipeSegLower_zero, pipeSegUpper_zero, pipeSegLower_two,
    pipeSegUpper_two, pipeHeadlossChar_neg, pipeHeadlossChar_neg,
    Optimization.secantSlope_neg_endpoints]

/-- **Outer-segment opposite intercepts.** By oddness of `pipeHeadlossChar`, the secant intercepts
on `[-q₂, -q₁]` (`i = 0`) and `[q₁, q₂]` (`i = 2`) are negatives of each other. -/
theorem pipeSegIntercept_zero_eq_neg_two (R q₁ q₂ : ℝ) :
    pipeSegIntercept R q₁ q₂ 0 = -pipeSegIntercept R q₁ q₂ 2 := by
  rw [pipeSegIntercept_def, pipeSegIntercept_def, pipeSegLower_zero, pipeSegUpper_zero,
    pipeSegLower_two, pipeSegUpper_two, pipeHeadlossChar_neg, pipeHeadlossChar_neg,
    Optimization.secantIntercept_neg_endpoints]

/-- **Zero intercept on the middle origin-symmetric segment `[-q₁, q₁]`.** -/
@[simp, grind =]
theorem pipeSegIntercept_one (R q₁ q₂ : ℝ) :
    pipeSegIntercept R q₁ q₂ 1 = 0 := by
  rw [pipeSegIntercept_def, pipeSegLower_one, pipeSegUpper_one, pipeHeadlossChar_neg,
    Optimization.secantIntercept_apply]
  have hnum : -pipeHeadlossChar R q₁ * q₁ - pipeHeadlossChar R q₁ * -q₁ = 0 := by ring
  rw [hnum, zero_div]

/-- **Closed-form slope of the middle segment `[-q₁, q₁]`.** For `0 < q₁`,
`pipeSegSlope R q₁ q₂ 1 = R * q₁`. -/
theorem pipeSegSlope_one (R : ℝ) {q₁ : ℝ} (hq₁ : 0 < q₁) (q₂ : ℝ) :
    pipeSegSlope R q₁ q₂ 1 = R * q₁ := by
  rw [pipeSegSlope_def, pipeSegLower_one, pipeSegUpper_one, pipeHeadlossChar_neg,
    Optimization.secantSlope_symm_origin hq₁.ne', pipeHeadlossChar_of_nonneg R hq₁.le]
  have hne : q₁ ≠ 0 := hq₁.ne'
  field_simp [hne]

/-- **Closed-form slope of the forward outer segment `[q₁, q₂]`.** For `0 ≤ q₁` and `q₁ < q₂`,
`pipeSegSlope R q₁ q₂ 2 = R * (q₂ + q₁)`. -/
theorem pipeSegSlope_two (R : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : q₁ < q₂) :
    pipeSegSlope R q₁ q₂ 2 = R * (q₂ + q₁) := by
  have hq₂0 : 0 ≤ q₂ := hq₁.trans hq₂.le
  have hsub : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr hq₂.ne'
  rw [pipeSegSlope_def, pipeSegLower_two, pipeSegUpper_two,
    pipeHeadlossChar_of_nonneg R hq₁, pipeHeadlossChar_of_nonneg R hq₂0,
    Optimization.secantSlope_apply]
  field_simp [hsub]
  ring

/-- **Closed-form intercept of the forward outer segment `[q₁, q₂]`.** For `0 ≤ q₁` and `q₁ < q₂`,
`pipeSegIntercept R q₁ q₂ 2 = -R * q₁ * q₂`. -/
theorem pipeSegIntercept_two (R : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : q₁ < q₂) :
    pipeSegIntercept R q₁ q₂ 2 = -R * q₁ * q₂ := by
  have hq₂0 : 0 ≤ q₂ := hq₁.trans hq₂.le
  have hsub : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr hq₂.ne'
  rw [pipeSegIntercept_def, pipeSegLower_two, pipeSegUpper_two,
    pipeHeadlossChar_of_nonneg R hq₁, pipeHeadlossChar_of_nonneg R hq₂0,
    Optimization.secantIntercept_apply]
  field_simp [hsub]
  ring

/-- **Closed-form slope of the reverse outer segment `[-q₂, -q₁]`.** For `0 ≤ q₁` and `q₁ < q₂`,
`pipeSegSlope R q₁ q₂ 0 = R * (q₂ + q₁)`. -/
theorem pipeSegSlope_zero (R : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : q₁ < q₂) :
    pipeSegSlope R q₁ q₂ 0 = R * (q₂ + q₁) := by
  rw [pipeSegSlope_zero_eq_two, pipeSegSlope_two R hq₁ hq₂]

/-- **Closed-form intercept of the reverse outer segment `[-q₂, -q₁]`.** For `0 ≤ q₁` and
`q₁ < q₂`, `pipeSegIntercept R q₁ q₂ 0 = R * q₁ * q₂`. -/
theorem pipeSegIntercept_zero (R : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : q₁ < q₂) :
    pipeSegIntercept R q₁ q₂ 0 = R * q₁ * q₂ := by
  rw [pipeSegIntercept_zero_eq_neg_two, pipeSegIntercept_two R hq₁ hq₂]
  ring

/-- Complete closed-form secant slopes and intercepts for an ordered `PipeBreakpoints` pair. -/
theorem PipeBreakpoints.IsOrdered.pipeSeg_closed_forms {bp : PipeBreakpoints}
    (hbp : bp.IsOrdered) (R : ℝ) :
    pipeSegSlope R bp.q1 bp.q2 0 = R * (bp.q2 + bp.q1) ∧
      pipeSegSlope R bp.q1 bp.q2 1 = R * bp.q1 ∧
      pipeSegSlope R bp.q1 bp.q2 2 = R * (bp.q2 + bp.q1) ∧
      pipeSegIntercept R bp.q1 bp.q2 0 = R * bp.q1 * bp.q2 ∧
      pipeSegIntercept R bp.q1 bp.q2 1 = 0 ∧
      pipeSegIntercept R bp.q1 bp.q2 2 = -R * bp.q1 * bp.q2 :=
  ⟨pipeSegSlope_zero R hbp.1.le hbp.2,
    pipeSegSlope_one R hbp.1 bp.q2,
    pipeSegSlope_two R hbp.1.le hbp.2,
    pipeSegIntercept_zero R hbp.1.le hbp.2,
    pipeSegIntercept_one R bp.q1 bp.q2,
    pipeSegIntercept_two R hbp.1.le hbp.2⟩

/-- **Exact nodal agreement with `pipeHeadlossChar R q` at all five points `-q₂, -q₁, 0, q₁, q₂`.**
When `0 < q₁` and `q₁ < q₂`, each segment secant matches `pipeHeadlossChar R` at both of its
endpoints (ensuring `C⁰` continuity across `-q₁` and `q₁`), and the middle segment also agrees
with `pipeHeadlossChar R 0 = 0` at the origin. -/
theorem pipeSeg_exact_at_breakpoints (R : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : q₁ < q₂) :
    (pipeSegSlope R q₁ q₂ 0 * (-q₂) + pipeSegIntercept R q₁ q₂ 0 = pipeHeadlossChar R (-q₂)) ∧
      (pipeSegSlope R q₁ q₂ 0 * (-q₁) + pipeSegIntercept R q₁ q₂ 0 = pipeHeadlossChar R (-q₁)) ∧
      (pipeSegSlope R q₁ q₂ 1 * (-q₁) + pipeSegIntercept R q₁ q₂ 1 = pipeHeadlossChar R (-q₁)) ∧
      (pipeSegSlope R q₁ q₂ 1 * 0 + pipeSegIntercept R q₁ q₂ 1 = pipeHeadlossChar R 0) ∧
      (pipeSegSlope R q₁ q₂ 1 * q₁ + pipeSegIntercept R q₁ q₂ 1 = pipeHeadlossChar R q₁) ∧
      (pipeSegSlope R q₁ q₂ 2 * q₁ + pipeSegIntercept R q₁ q₂ 2 = pipeHeadlossChar R q₁) ∧
      (pipeSegSlope R q₁ q₂ 2 * q₂ + pipeSegIntercept R q₁ q₂ 2 = pipeHeadlossChar R q₂) := by
  have hne0 : -q₂ ≠ -q₁ := by linarith
  have hne1 : -q₁ ≠ q₁ := by linarith
  have hne2 : q₁ ≠ q₂ := hq₂.ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pipeSegSlope_def, pipeSegIntercept_def] using
      Optimization.secant_eval_left (y₀ := pipeHeadlossChar R (-q₂))
        (y₁ := pipeHeadlossChar R (-q₁)) hne0
  · simpa [pipeSegSlope_def, pipeSegIntercept_def] using
      Optimization.secant_eval_right (y₀ := pipeHeadlossChar R (-q₂))
        (y₁ := pipeHeadlossChar R (-q₁)) hne0
  · simpa [pipeSegSlope_def, pipeSegIntercept_def] using
      Optimization.secant_eval_left (y₀ := pipeHeadlossChar R (-q₁))
        (y₁ := pipeHeadlossChar R q₁) hne1
  · rw [mul_zero, zero_add, pipeSegIntercept_one, pipeHeadlossChar_zero]
  · simpa [pipeSegSlope_def, pipeSegIntercept_def] using
      Optimization.secant_eval_right (y₀ := pipeHeadlossChar R (-q₁))
        (y₁ := pipeHeadlossChar R q₁) hne1
  · simpa [pipeSegSlope_def, pipeSegIntercept_def] using
      Optimization.secant_eval_left (y₀ := pipeHeadlossChar R q₁)
        (y₁ := pipeHeadlossChar R q₂) hne2
  · simpa [pipeSegSlope_def, pipeSegIntercept_def] using
      Optimization.secant_eval_right (y₀ := pipeHeadlossChar R q₁)
        (y₁ := pipeHeadlossChar R q₂) hne2

/-- **Sharp uniform approximation error bound on the middle segment `[-q₁, q₁]`.** For `0 ≤ R`,
`0 < q₁`, and `q ∈ [-q₁, q₁]`, the secant approximation error satisfies
`|pipeHeadlossChar R q - (pipeSegSlope R q₁ q₂ 1 * q + pipeSegIntercept R q₁ q₂ 1)| ≤
R * q₁ ^ 2 / 4`. -/
theorem abs_pipeHeadlossChar_sub_pipeSeg_one_le {R q₁ q : ℝ} (q₂ : ℝ)
    (hR : 0 ≤ R) (hq₁ : 0 < q₁) (hq_lo : -q₁ ≤ q) (hq_hi : q ≤ q₁) :
    |pipeHeadlossChar R q - (pipeSegSlope R q₁ q₂ 1 * q + pipeSegIntercept R q₁ q₂ 1)| ≤
      R * q₁ ^ 2 / 4 := by
  rw [pipeSegSlope_one R hq₁ q₂, pipeSegIntercept_one, add_zero, pipeHeadlossChar_def]
  have habs_le : |q| ≤ q₁ := abs_le.mpr ⟨hq_lo, hq_hi⟩
  have hfac : R * |q| * q - R * q₁ * q = -(R * q * (q₁ - |q|)) := by ring
  rw [hfac, abs_neg, abs_mul, abs_mul, abs_of_nonneg hR,
    abs_of_nonneg (sub_nonneg.mpr habs_le)]
  have hsq : 0 ≤ (|q| - q₁ / 2) ^ 2 := sq_nonneg (|q| - q₁ / 2)
  have hquad : |q| * (q₁ - |q|) ≤ q₁ ^ 2 / 4 := by nlinarith
  calc
    R * |q| * (q₁ - |q|) = R * (|q| * (q₁ - |q|)) := by ring
    _ ≤ R * (q₁ ^ 2 / 4) := mul_le_mul_of_nonneg_left hquad hR
    _ = R * q₁ ^ 2 / 4 := by ring

/-- **Sharp uniform approximation error bound on the forward outer segment `[q₁, q₂]`.** For
`0 ≤ R`, `0 ≤ q₁`, `q₁ < q₂`, and `q ∈ [q₁, q₂]`, the secant approximation error satisfies
`|pipeHeadlossChar R q - (pipeSegSlope R q₁ q₂ 2 * q + pipeSegIntercept R q₁ q₂ 2)| ≤
R * (q₂ - q₁) ^ 2 / 4`. -/
theorem abs_pipeHeadlossChar_sub_pipeSeg_two_le {R q₁ q₂ q : ℝ}
    (hR : 0 ≤ R) (hq₁ : 0 ≤ q₁) (hq₂ : q₁ < q₂) (hq_lo : q₁ ≤ q) (hq_hi : q ≤ q₂) :
    |pipeHeadlossChar R q - (pipeSegSlope R q₁ q₂ 2 * q + pipeSegIntercept R q₁ q₂ 2)| ≤
      R * (q₂ - q₁) ^ 2 / 4 := by
  rw [pipeSegSlope_two R hq₁ hq₂, pipeSegIntercept_two R hq₁ hq₂,
    pipeHeadlossChar_of_nonneg R (hq₁.trans hq_lo)]
  have hfac : R * q ^ 2 - (R * (q₂ + q₁) * q + -R * q₁ * q₂) =
      -(R * ((q - q₁) * (q₂ - q))) := by ring
  have hprod_nonneg : 0 ≤ (q - q₁) * (q₂ - q) :=
    mul_nonneg (sub_nonneg.mpr hq_lo) (sub_nonneg.mpr hq_hi)
  rw [hfac, abs_neg, abs_mul, abs_of_nonneg hR, abs_of_nonneg hprod_nonneg]
  have hsq : 0 ≤ (q - (q₁ + q₂) / 2) ^ 2 := sq_nonneg (q - (q₁ + q₂) / 2)
  have hquad : (q - q₁) * (q₂ - q) ≤ (q₂ - q₁) ^ 2 / 4 := by nlinarith
  calc
    R * ((q - q₁) * (q₂ - q)) ≤ R * ((q₂ - q₁) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hquad hR
    _ = R * (q₂ - q₁) ^ 2 / 4 := by ring

/-- **Sharp uniform approximation error bound on the reverse outer segment `[-q₂, -q₁]`.** For
`0 ≤ R`, `0 ≤ q₁`, `q₁ < q₂`, and `q ∈ [-q₂, -q₁]`, the secant approximation error satisfies
`|pipeHeadlossChar R q - (pipeSegSlope R q₁ q₂ 0 * q + pipeSegIntercept R q₁ q₂ 0)| ≤
R * (q₂ - q₁) ^ 2 / 4`. -/
theorem abs_pipeHeadlossChar_sub_pipeSeg_zero_le {R q₁ q₂ q : ℝ}
    (hR : 0 ≤ R) (hq₁ : 0 ≤ q₁) (hq₂ : q₁ < q₂) (hq_lo : -q₂ ≤ q) (hq_hi : q ≤ -q₁) :
    |pipeHeadlossChar R q - (pipeSegSlope R q₁ q₂ 0 * q + pipeSegIntercept R q₁ q₂ 0)| ≤
      R * (q₂ - q₁) ^ 2 / 4 := by
  have hsym := abs_pipeHeadlossChar_sub_pipeSeg_two_le (q := -q) hR hq₁ hq₂
    (by linarith) (by linarith)
  rw [pipeHeadlossChar_neg] at hsym
  rw [pipeSegSlope_zero_eq_two, pipeSegIntercept_zero_eq_neg_two]
  have heq :
      |pipeHeadlossChar R q - (pipeSegSlope R q₁ q₂ 2 * q + -pipeSegIntercept R q₁ q₂ 2)| =
        |-pipeHeadlossChar R q -
          (pipeSegSlope R q₁ q₂ 2 * -q + pipeSegIntercept R q₁ q₂ 2)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [heq]
  exact hsym

/-- Continuous 3-segment piecewise-linear pipe headloss function on `[-q₂, q₂]`. -/
noncomputable def linPipeHeadloss (R q₁ q₂ q : ℝ) : ℝ :=
  if q < -q₁ then R * (q₂ + q₁) * q + R * q₁ * q₂
  else if q ≤ q₁ then R * q₁ * q
  else R * (q₂ + q₁) * q - R * q₁ * q₂

/-- Definitional equality for `linPipeHeadloss`. -/
lemma linPipeHeadloss_def (R q₁ q₂ q : ℝ) :
    linPipeHeadloss R q₁ q₂ q =
      if q < -q₁ then R * (q₂ + q₁) * q + R * q₁ * q₂
      else if q ≤ q₁ then R * q₁ * q
      else R * (q₂ + q₁) * q - R * q₁ * q₂ :=
  rfl

/-- At zero flow (`q = 0`) with `0 ≤ q₁`, `linPipeHeadloss` vanishes. -/
@[simp, grind =]
theorem linPipeHeadloss_zero (R : ℝ) {q₁ : ℝ} (hq₁ : 0 ≤ q₁) (q₂ : ℝ) :
    linPipeHeadloss R q₁ q₂ 0 = 0 := by
  rw [linPipeHeadloss_def]
  have hnot : ¬ (0 : ℝ) < -q₁ := by linarith
  simp [hnot, hq₁]

/-- Odd symmetry of `linPipeHeadloss` under flow reversal `q ↦ -q` whenever `0 ≤ q₁`. -/
theorem linPipeHeadloss_neg (R : ℝ) {q₁ : ℝ} (hq₁ : 0 ≤ q₁) (q₂ q : ℝ) :
    linPipeHeadloss R q₁ q₂ (-q) = -linPipeHeadloss R q₁ q₂ q := by
  rw [linPipeHeadloss_def, linPipeHeadloss_def]
  rcases lt_trichotomy q (-q₁) with hlt | heq | hgt
  · have h1 : ¬ -q < -q₁ := by linarith
    have h2 : ¬ -q ≤ q₁ := by linarith
    simp only [h1, h2, hlt, ↓reduceIte]
    ring
  · subst heq
    have h1 : ¬ - -q₁ < -q₁ := by linarith
    have h2 : - -q₁ ≤ q₁ := by linarith
    have h3 : ¬ (-q₁ : ℝ) < -q₁ := lt_irrefl _
    have h4 : (-q₁ : ℝ) ≤ q₁ := by linarith
    simp only [h1, h2, h3, h4, ↓reduceIte]
    ring
  · rcases lt_trichotomy q q₁ with hmid | heq | hhi
    · have h1 : ¬ -q < -q₁ := by linarith
      have h2 : -q ≤ q₁ := by linarith
      have h3 : ¬ q < -q₁ := by linarith
      have h4 : q ≤ q₁ := hmid.le
      simp only [h1, h2, h3, h4, ↓reduceIte]
      ring
    · rw [heq]
      have h1 : ¬ (-q₁ : ℝ) < -q₁ := lt_irrefl _
      have h2 : (-q₁ : ℝ) ≤ q₁ := by linarith
      have h3 : ¬ q₁ < -q₁ := by linarith
      simp only [h1, h2, h3, le_refl, ↓reduceIte]
      ring
    · have h1 : -q < -q₁ := by linarith
      have h2 : ¬ q < -q₁ := by linarith
      have h3 : ¬ q ≤ q₁ := by linarith
      simp only [h1, h2, h3, ↓reduceIte]
      ring

/-- Binary multiple-choice MILP pipe headloss system at a single time step:
`bb` is binary, `bb_i \tilde{q}_{i-1} ≤ ww_i ≤ bb_i \tilde{q}_i` for `i : Fin 3`,
`q - ∑ i, ww_i = 0`, `(∑ i, bb_i) - 1 = 0`, and
`h_o - h_d - ∑ i, (m_i ww_i + c_i bb_i) = 0`. -/
def IsLinearizedPipeStep (R q₁ q₂ q h_o h_d : ℝ) (ww bb : Fin 3 → ℝ) : Prop :=
  Optimization.IsBinaryVec bb ∧
    (∀ i : Fin 3,
      bb i * pipeSegLower q₁ q₂ i ≤ ww i ∧ ww i ≤ bb i * pipeSegUpper q₁ q₂ i) ∧
    q - ∑ i : Fin 3, ww i = 0 ∧
    (∑ i : Fin 3, bb i) - 1 = 0 ∧
    h_o - h_d -
      ∑ i : Fin 3, (pipeSegSlope R q₁ q₂ i * ww i + pipeSegIntercept R q₁ q₂ i * bb i) = 0

/-- Definitional equality for `IsLinearizedPipeStep`. -/
lemma isLinearizedPipeStep_def (R q₁ q₂ q h_o h_d : ℝ) (ww bb : Fin 3 → ℝ) :
    IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb =
      (Optimization.IsBinaryVec bb ∧
        (∀ i : Fin 3,
          bb i * pipeSegLower q₁ q₂ i ≤ ww i ∧ ww i ≤ bb i * pipeSegUpper q₁ q₂ i) ∧
        q - ∑ i : Fin 3, ww i = 0 ∧
        (∑ i : Fin 3, bb i) - 1 = 0 ∧
        h_o - h_d -
          ∑ i : Fin 3, (pipeSegSlope R q₁ q₂ i * ww i + pipeSegIntercept R q₁ q₂ i * bb i) =
            0) :=
  rfl

@[simp, grind =]
lemma isLinearizedPipeStep_iff (R q₁ q₂ q h_o h_d : ℝ) (ww bb : Fin 3 → ℝ) :
    IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb ↔
      Optimization.IsBinaryVec bb ∧
        (∀ i : Fin 3,
          bb i * pipeSegLower q₁ q₂ i ≤ ww i ∧ ww i ≤ bb i * pipeSegUpper q₁ q₂ i) ∧
        ∑ i : Fin 3, ww i = q ∧
        ∑ i : Fin 3, bb i = 1 ∧
        h_o - h_d =
          ∑ i : Fin 3, (pipeSegSlope R q₁ q₂ i * ww i + pipeSegIntercept R q₁ q₂ i * bb i) := by
  rw [isLinearizedPipeStep_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨hq, hb, hh⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨hq, hb, hh⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- **Equivalence with one-dimensional `Optimization.IsMultipleChoiceBox 1` and
`Optimization.disaggAffineEval`.** -/
theorem isLinearizedPipeStep_iff_isMultipleChoiceBox
    (R q₁ q₂ q h_o h_d : ℝ) (ww bb : Fin 3 → ℝ) :
    IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb ↔
      Optimization.IsMultipleChoiceBox 1
        (fun i (_ : Fin 1) ↦ pipeSegLower q₁ q₂ i)
        (fun i (_ : Fin 1) ↦ pipeSegUpper q₁ q₂ i)
        bb (fun i (_ : Fin 1) ↦ ww i) (fun (_ : Fin 1) ↦ q) ∧
      h_o - h_d = Optimization.disaggAffineEval
        (fun i (_ : Fin 1) ↦ pipeSegSlope R q₁ q₂ i)
        (pipeSegIntercept R q₁ q₂)
        bb (fun i (_ : Fin 1) ↦ ww i) := by
  rw [isLinearizedPipeStep_iff, Optimization.isMultipleChoiceBox_iff,
    Optimization.disaggAffineEval_def]
  constructor
  · rintro ⟨hbin, hbox, hsum_w, hsum_b, hh⟩
    refine ⟨⟨Optimization.isBinary_one, hbin, hsum_b, fun _ ↦ hsum_w, fun i _ ↦ hbox i⟩, ?_⟩
    simpa [dotProduct] using hh
  · rintro ⟨⟨_, hbin, hsum_b, hsum_w, hbox⟩, hh⟩
    refine ⟨hbin, fun i ↦ hbox i 0, hsum_w 0, hsum_b, ?_⟩
    simpa [dotProduct] using hh

/-- Connection between `IsLinearizedPipeStep` at upstream/downstream node heads
`nodeHead h_c h_f (fromNode j)` and `nodeHead h_c h_f (toNode j)` and the partitioned directed
incidence matrices `connIncidence` and `fixedIncidence`. -/
theorem isLinearizedPipeStep_nodeHead_iff
    {V_c V_f E : Type*} [DecidableEq V_c] [DecidableEq V_f] [Fintype V_c] [Fintype V_f]
    (fromNode toNode : E → V_c ⊕ V_f) (R q₁ q₂ q : E → ℝ)
    (h_c : V_c → ℝ) (h_f : V_f → ℝ) (j : E) (ww bb : Fin 3 → ℝ) :
    IsLinearizedPipeStep (R j) (q₁ j) (q₂ j) (q j)
        (nodeHead h_c h_f (fromNode j)) (nodeHead h_c h_f (toNode j)) ww bb ↔
      Optimization.IsBinaryVec bb ∧
        (∀ i : Fin 3,
          bb i * pipeSegLower (q₁ j) (q₂ j) i ≤ ww i ∧
            ww i ≤ bb i * pipeSegUpper (q₁ j) (q₂ j) i) ∧
        ∑ i : Fin 3, ww i = q j ∧
        ∑ i : Fin 3, bb i = 1 ∧
        ∑ i : Fin 3,
            (pipeSegSlope (R j) (q₁ j) (q₂ j) i * ww i +
              pipeSegIntercept (R j) (q₁ j) (q₂ j) i * bb i) +
          ((connIncidence fromNode toNode)ᵀ *ᵥ h_c +
            (fixedIncidence fromNode toNode)ᵀ *ᵥ h_f) j = 0 := by
  rw [isLinearizedPipeStep_iff,
    connIncidence_transpose_add_fixedIncidence_transpose_apply fromNode toNode h_c h_f j]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Projected 3-segment disjunctive characterization of `IsLinearizedPipeStep`.** Auxiliary
vectors `(ww, bb)` exist satisfying `IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb` if and only if
`q` belongs to one of the three segments `[pipeSegLower q₁ q₂ i, pipeSegUpper q₁ q₂ i]` and
`h_o - h_d` equals that segment's affine secant evaluation. -/
theorem exists_isLinearizedPipeStep_iff (R q₁ q₂ q h_o h_d : ℝ) :
    (∃ ww bb : Fin 3 → ℝ, IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb) ↔
      ∃ i : Fin 3,
        pipeSegLower q₁ q₂ i ≤ q ∧ q ≤ pipeSegUpper q₁ q₂ i ∧
        h_o - h_d = pipeSegSlope R q₁ q₂ i * q + pipeSegIntercept R q₁ q₂ i := by
  have hsec := Optimization.exists_isMultipleChoiceBox_secant_iff
    (pipeNodes q₁ q₂) (fun k : Fin 4 ↦ pipeHeadlossChar R (pipeNodes q₁ q₂ k)) q (h_o - h_d)
  simp only [← pipeSegLower_eq_pipeNodes_castSucc, ← pipeSegUpper_eq_pipeNodes_succ,
    ← pipeSegSlope_def, ← pipeSegIntercept_def] at hsec
  rw [← hsec]
  constructor
  · rintro ⟨ww, bb, hstep⟩
    rw [isLinearizedPipeStep_iff_isMultipleChoiceBox] at hstep
    exact ⟨bb, fun i _ ↦ ww i, hstep⟩
  · rintro ⟨bb, w, hMC, hh⟩
    refine ⟨fun i ↦ w i 0, bb, ?_⟩
    rw [isLinearizedPipeStep_iff_isMultipleChoiceBox]
    have hw : (fun i (_ : Fin 1) ↦ w i 0) = w := by
      ext i k
      fin_cases k
      rfl
    rw [hw]
    exact ⟨hMC, hh⟩

/-- **Exact functional equivalence on `[-q₂, q₂]`.**
When `0 < q₁` and `q₁ < q₂`, `(q, h_o, h_d)` lifts to a feasible binary disaggregation `(ww, bb)`
satisfying `IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb` if and only if `-q₂ ≤ q ≤ q₂` and
`h_o - h_d = linPipeHeadloss R q₁ q₂ q` (including unambiguous single-valuedness at the shared
breakpoints `±q₁`). -/
theorem exists_isLinearizedPipeStep_iff_eq_linPipeHeadloss
    (R : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : q₁ < q₂) (q h_o h_d : ℝ) :
    (∃ ww bb : Fin 3 → ℝ, IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb) ↔
      -q₂ ≤ q ∧ q ≤ q₂ ∧ h_o - h_d = linPipeHeadloss R q₁ q₂ q := by
  rw [exists_isLinearizedPipeStep_iff]
  have hs0 := pipeSegSlope_zero R hq₁.le hq₂
  have hc0 := pipeSegIntercept_zero R hq₁.le hq₂
  have hs1 := pipeSegSlope_one R hq₁ q₂
  have hc1 := pipeSegIntercept_one R q₁ q₂
  have hs2 := pipeSegSlope_two R hq₁.le hq₂
  have hc2 := pipeSegIntercept_two R hq₁.le hq₂
  constructor
  · rintro ⟨i, h⟩
    revert h
    fin_cases i
    · change pipeSegLower q₁ q₂ 0 ≤ q ∧ q ≤ pipeSegUpper q₁ q₂ 0 ∧
        h_o - h_d = pipeSegSlope R q₁ q₂ 0 * q + pipeSegIntercept R q₁ q₂ 0 → _
      rintro ⟨hlo, hhi, hh⟩
      rw [pipeSegLower_zero] at hlo
      rw [pipeSegUpper_zero] at hhi
      refine ⟨hlo, by linarith, ?_⟩
      rw [hh, hs0, hc0, linPipeHeadloss_def]
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · simp [hlt]
      · have hnot : ¬ (-q₁ : ℝ) < -q₁ := lt_irrefl _
        have hle : (-q₁ : ℝ) ≤ q₁ := by linarith
        simp only [hnot, ↓reduceIte, hle]
        ring
    · change pipeSegLower q₁ q₂ 1 ≤ q ∧ q ≤ pipeSegUpper q₁ q₂ 1 ∧
        h_o - h_d = pipeSegSlope R q₁ q₂ 1 * q + pipeSegIntercept R q₁ q₂ 1 → _
      rintro ⟨hlo, hhi, hh⟩
      rw [pipeSegLower_one] at hlo
      rw [pipeSegUpper_one] at hhi
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hh, hs1, hc1, add_zero, linPipeHeadloss_def]
      have hnot : ¬ q < -q₁ := not_lt.mpr hlo
      simp [hnot, hhi]
    · change pipeSegLower q₁ q₂ 2 ≤ q ∧ q ≤ pipeSegUpper q₁ q₂ 2 ∧
        h_o - h_d = pipeSegSlope R q₁ q₂ 2 * q + pipeSegIntercept R q₁ q₂ 2 → _
      rintro ⟨hlo, hhi, hh⟩
      rw [pipeSegLower_two] at hlo
      rw [pipeSegUpper_two] at hhi
      refine ⟨by linarith, hhi, ?_⟩
      rw [hh, hs2, hc2, linPipeHeadloss_def]
      have hnot : ¬ q < -q₁ := by linarith
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · simp only [hnot, ↓reduceIte, le_refl]
        ring
      · have hnot_le : ¬ q ≤ q₁ := not_le.mpr hgt
        simp only [hnot, ↓reduceIte, hnot_le]
        ring
  · rintro ⟨hlo, hhi, hh⟩
    rw [linPipeHeadloss_def] at hh
    split_ifs at hh with hlt hmid
    · refine ⟨0, by simpa using hlo, by simpa using hlt.le, ?_⟩
      rw [hs0, hc0, hh]
    · refine ⟨1, by simpa using not_lt.mp hlt, by simpa using hmid, ?_⟩
      rw [hs1, hc1, add_zero, hh]
    · refine ⟨2, by simpa using (not_le.mp hmid).le, by simpa using hhi, ?_⟩
      rw [hs2, hc2, hh]
      ring

/-- Helper lemma: reversing segment indices via `Fin.revPerm` swaps and negates `pipeSegLower` and
`pipeSegUpper`. -/
private lemma pipeSegLower_revPerm (q₁ q₂ : ℝ) (i : Fin 3) :
    pipeSegLower q₁ q₂ (Fin.revPerm i) = -pipeSegUpper q₁ q₂ i ∧
      pipeSegUpper q₁ q₂ (Fin.revPerm i) = -pipeSegLower q₁ q₂ i := by
  fin_cases i <;> simp [Fin.revPerm]

/-- Helper lemma: reversing segment indices via `Fin.revPerm` preserves `pipeSegSlope` and negates
`pipeSegIntercept`. -/
private lemma pipeSegSlope_and_intercept_revPerm (R q₁ q₂ : ℝ) (i : Fin 3) :
    pipeSegSlope R q₁ q₂ (Fin.revPerm i) = pipeSegSlope R q₁ q₂ i ∧
      pipeSegIntercept R q₁ q₂ (Fin.revPerm i) = -pipeSegIntercept R q₁ q₂ i := by
  fin_cases i
  · change pipeSegSlope R q₁ q₂ 2 = pipeSegSlope R q₁ q₂ 0 ∧
      pipeSegIntercept R q₁ q₂ 2 = -pipeSegIntercept R q₁ q₂ 0
    exact ⟨(pipeSegSlope_zero_eq_two R q₁ q₂).symm,
      by linarith [pipeSegIntercept_zero_eq_neg_two R q₁ q₂]⟩
  · exact ⟨rfl, by simp [Fin.revPerm]⟩
  · change pipeSegSlope R q₁ q₂ 0 = pipeSegSlope R q₁ q₂ 2 ∧
      pipeSegIntercept R q₁ q₂ 0 = -pipeSegIntercept R q₁ q₂ 2
    exact ⟨pipeSegSlope_zero_eq_two R q₁ q₂, pipeSegIntercept_zero_eq_neg_two R q₁ q₂⟩

/-- **Bidirectional flow-reversal symmetry of `IsLinearizedPipeStep`.** Reversing flow `q ↦ -q`,
swapping upstream and downstream heads `(h_o, h_d) ↦ (h_d, h_o)`, negating and reversing `ww` via
`Fin.revPerm`, and reversing `bb` via `Fin.revPerm` preserves and reflects
`IsLinearizedPipeStep`. -/
theorem isLinearizedPipeStep_symm (R q₁ q₂ q h_o h_d : ℝ) (ww bb : Fin 3 → ℝ) :
    IsLinearizedPipeStep R q₁ q₂ (-q) h_d h_o
        (fun i ↦ -ww (Fin.revPerm i)) (bb ∘ Fin.revPerm) ↔
      IsLinearizedPipeStep R q₁ q₂ q h_o h_d ww bb := by
  have aux : ∀ (q' h_o' h_d' : ℝ) (ww' bb' : Fin 3 → ℝ),
      IsLinearizedPipeStep R q₁ q₂ q' h_o' h_d' ww' bb' →
      IsLinearizedPipeStep R q₁ q₂ (-q') h_d' h_o'
        (fun i ↦ -ww' (Fin.revPerm i)) (bb' ∘ Fin.revPerm) := by
    intro q' h_o' h_d' ww' bb' hstep
    rcases (isLinearizedPipeStep_iff R q₁ q₂ q' h_o' h_d' ww' bb').mp hstep with
      ⟨hbin, hbox, hsum_w, hsum_b, hh⟩
    rw [isLinearizedPipeStep_iff]
    refine ⟨(Optimization.isBinaryVec_comp_equiv_iff Fin.revPerm).mpr hbin, ?_, ?_, ?_, ?_⟩
    · intro i
      have hrev := hbox (Fin.revPerm i)
      obtain ⟨hL, hU⟩ := pipeSegLower_revPerm q₁ q₂ i
      rw [hL, hU] at hrev
      simp only [Function.comp_apply]
      exact ⟨by linarith [hrev.2], by linarith [hrev.1]⟩
    · have hsum_rev : (∑ i : Fin 3, -ww' (Fin.revPerm i)) = -∑ i : Fin 3, ww' i := by
        rw [Finset.sum_neg_distrib, Equiv.sum_comp Fin.revPerm ww']
      rw [hsum_rev, hsum_w]
    · simpa [Function.comp_apply] using
        (Equiv.sum_comp Fin.revPerm bb').trans hsum_b
    · have hterm :
          (∑ i : Fin 3,
            (pipeSegSlope R q₁ q₂ i * -ww' (Fin.revPerm i) +
              pipeSegIntercept R q₁ q₂ i * bb' (Fin.revPerm i))) =
          -∑ j : Fin 3,
            (pipeSegSlope R q₁ q₂ j * ww' j + pipeSegIntercept R q₁ q₂ j * bb' j) := by
        rw [← Finset.sum_neg_distrib,
          ← Equiv.sum_comp Fin.revPerm
            (fun j ↦ -(pipeSegSlope R q₁ q₂ j * ww' j + pipeSegIntercept R q₁ q₂ j * bb' j))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨hS, hI⟩ := pipeSegSlope_and_intercept_revPerm R q₁ q₂ i
        rw [hS, hI]
        ring
      simp only [Function.comp_apply]
      rw [hterm]
      linarith
  refine ⟨fun h ↦ ?_, aux q h_o h_d ww bb⟩
  have h2 := aux (-q) h_d h_o (fun i ↦ -ww (Fin.revPerm i)) (bb ∘ Fin.revPerm) h
  have hww : (fun i ↦ - -ww (Fin.revPerm (Fin.revPerm i))) = ww := by
    ext i
    simp
  have hbb : (bb ∘ Fin.revPerm) ∘ Fin.revPerm = bb := by
    ext i
    simp [Function.comp_apply]
  rwa [neg_neg, hww, hbb] at h2

/-- Concrete intended-domain 3-segment pipe benchmark (`R = 2`, `bp = ⟨1, 3⟩`), instantiating
`PipeBreakpoints`, `PipeBreakpoints.IsOrdered`, closed-form slopes `![8, 2, 8]` and intercepts
`![6, 0, -6]`, feasible MILP disaggregations across all three flow regimes (`q = -2`, `q = 1 / 2`,
`q = 2`), and exact midpoint attainment of both `1 / 4` secant error bounds (`1 / 2` on `[-1, 1]`
and `2` on `[1, 3]`). -/
theorem pipeLinearization_threeSeg_witness :
    let bp : PipeBreakpoints := { q1 := 1, q2 := 3 }
    let R : ℝ := 2
    bp.IsOrdered ∧
      IsLinearizedPipeStep R bp.q1 bp.q2 (-2) 10 20 ![-2, 0, 0] ![1, 0, 0] ∧
      IsLinearizedPipeStep R bp.q1 bp.q2 (1 / 2) 21 20 ![0, 1 / 2, 0] ![0, 1, 0] ∧
      IsLinearizedPipeStep R bp.q1 bp.q2 2 30 20 ![0, 0, 2] ![0, 0, 1] ∧
      |pipeHeadlossChar R (1 / 2) -
          (pipeSegSlope R bp.q1 bp.q2 1 * (1 / 2) + pipeSegIntercept R bp.q1 bp.q2 1)| =
        R * bp.q1 ^ 2 / 4 ∧
      |pipeHeadlossChar R 2 -
          (pipeSegSlope R bp.q1 bp.q2 2 * 2 + pipeSegIntercept R bp.q1 bp.q2 2)| =
        R * (bp.q2 - bp.q1) ^ 2 / 4 := by
  intro bp R
  have hbp : bp.IsOrdered := by
    rw [PipeBreakpoints.isOrdered_iff]
    dsimp only [bp]
    norm_num
  obtain ⟨hs0, hs1, hs2, hc0, hc1, hc2⟩ := hbp.pipeSeg_closed_forms R
  have hstep_mk : ∀ {q h_o h_d : ℝ} {ww bb : Fin 3 → ℝ},
      Optimization.IsBinaryVec bb →
      (∀ i : Fin 3, bb i * pipeSegLower bp.q1 bp.q2 i ≤ ww i ∧
        ww i ≤ bb i * pipeSegUpper bp.q1 bp.q2 i) →
      ww 0 + ww 1 + ww 2 = q →
      bb 0 + bb 1 + bb 2 = 1 →
      h_o - h_d =
        (R * (bp.q2 + bp.q1) * ww 0 + R * bp.q1 * bp.q2 * bb 0) +
          (R * bp.q1 * ww 1 + 0 * bb 1) +
          (R * (bp.q2 + bp.q1) * ww 2 + -R * bp.q1 * bp.q2 * bb 2) →
      IsLinearizedPipeStep R bp.q1 bp.q2 q h_o h_d ww bb := by
    intro q h_o h_d ww bb hbin hbox hsw hsb hh
    rw [isLinearizedPipeStep_iff]
    refine ⟨hbin, hbox, ?_, ?_, ?_⟩
    · rwa [Fin.sum_univ_three]
    · rwa [Fin.sum_univ_three]
    · rwa [Fin.sum_univ_three, hs0, hc0, hs1, hc1, hs2, hc2]
  have hbin100 : Optimization.IsBinaryVec (![1, 0, 0] : Fin 3 → ℝ) := by
    rw [Optimization.isBinaryVec_iff]
    intro i; fin_cases i
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_zero
  have hbin010 : Optimization.IsBinaryVec (![0, 1, 0] : Fin 3 → ℝ) := by
    rw [Optimization.isBinaryVec_iff]
    intro i; fin_cases i
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
  have hbin001 : Optimization.IsBinaryVec (![0, 0, 1] : Fin 3 → ℝ) := by
    rw [Optimization.isBinaryVec_iff]
    intro i; fin_cases i
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one
  refine ⟨hbp, ?_, ?_, ?_, ?_, ?_⟩
  · refine hstep_mk hbin100 (fun i ↦ ?_) (by norm_num) (by norm_num) (by norm_num [bp, R])
    fin_cases i <;> norm_num [bp, pipeSegLower_zero, pipeSegUpper_zero]
  · refine hstep_mk hbin010 (fun i ↦ ?_) (by norm_num) (by norm_num) (by norm_num [bp, R])
    fin_cases i <;> norm_num [bp, pipeSegLower_one, pipeSegUpper_one]
  · refine hstep_mk hbin001 (fun i ↦ ?_) (by norm_num) (by norm_num) (by norm_num [bp, R])
    fin_cases i <;> norm_num [bp, pipeSegLower_two, pipeSegUpper_two]
  · rw [hs1, hc1, pipeHeadlossChar_def]
    dsimp only [bp, R]
    norm_num
  · rw [hs2, hc2, pipeHeadlossChar_def]
    dsimp only [bp, R]
    norm_num

end PipeLinearization

end Papers.arxiv_2309_04715
