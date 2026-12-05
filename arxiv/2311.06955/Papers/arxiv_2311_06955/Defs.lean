module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Rybalko, D. M. Semenov, A. L. Fradkov,
   "Synchronization of Morris-Lecar mathematical models of neural activity", arXiv:2311.06955 (v1),
   https://arxiv.org/abs/2311.06955. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Morris–Lecar Neuron Models, Shift Synchronization, and Speed-Gradient Adaptive Coupling

Core definitions, smoothness and calculus APIs, synchronization predicates, error-system and
speed-gradient derivations, and benchmark parameter configurations for *Synchronization of
Morris-Lecar mathematical models of neural activity* by A. V. Rybalko, D. M. Semenov, and
A. L. Fradkov (`arXiv:2311.06955v1`).

## Main declarations

* **Single-neuron Morris–Lecar model**:
  * `ODE.MorrisLecarParams`, `ODE.MorrisLecarParams.IsPhysical`
  * `ODE.MorrisLecarParams.mInf`, `ODE.MorrisLecarParams.nInf`, `ODE.MorrisLecarParams.tauN`
  * `ODE.MorrisLecarParams.voltageRate`, `ODE.MorrisLecarParams.gateRate`,
    `ODE.MorrisLecarParams.singleField`, `ODE.MorrisLecarParams.IsSingleNeuronSolOn`,
    `ODE.MorrisLecarParams.isSingleNeuronSolOn_Ici_iff_isGlobalForwardODESol`
* **Time-shifted and coordinate synchronization**:
  * `ODE.IsShiftSynchronized`, `ODE.IsCoordShiftSynchronized`,
    `ODE.isCoordShiftSynchronized_of_eqOn_Ici`
  * `ODE.IsAsymptoticallyCoordSynchronized`,
    `ODE.isAsymptoticallyCoordSynchronized_iff_tendsto_sub_zero`,
    `ODE.isAsymptoticallyCoordSynchronized_prod_iff`,
    `ODE.isAsymptoticallyCoordSynchronized_of_eqOn_Ici`
* **Diffusively coupled pair, error dynamics, and speed-gradient control**:
  * `ODE.MorrisLecarParams.IsCoupledSolOn`, `ODE.MorrisLecarParams.isCoupledSolOn_iff_ionic`
  * `ODE.MorrisLecarParams.voltageDiff`, `ODE.MorrisLecarParams.gateDiff`,
    `ODE.MorrisLecarParams.hasDerivWithinAt_error_of_isCoupledSolOn`
  * `ODE.morrisLecarGoal`, `ODE.morrisLecarOmega`,
    `ODE.hasDerivWithinAt_morrisLecarGoal_of_isCoupledSolOn`,
    `ODE.hasDerivAt_morrisLecarOmega_sigma`, `ODE.deriv_morrisLecarOmega_sigma`
  * `ODE.morrisLecarSigmaRate`, `ODE.neg_mul_deriv_morrisLecarOmega_sigma`
  * `ODE.MorrisLecarParams.adaptiveField`, `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn`,
    `ODE.MorrisLecarParams.isAdaptiveSyncSolOn_Ici_iff_isGlobalForwardODESol`,
    `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn.isCoupledSolOn`
* **Simulation benchmark configurations**:
  * `ODE.benchmarkMorrisLecarParams`, `ODE.benchmarkMorrisLecarParams_isPhysical`
  * `ODE.init1SingleState`, `ODE.init2AdaptiveState`, `ODE.init2Gamma`,
    `ODE.init2Gamma_pos`, `ODE.init2_voltage_ne`

## Source correspondence

* Single Morris–Lecar model (`main.tex`, lines 33–60,
  `\label{ML}`) -> `ODE.MorrisLecarParams`, `ODE.MorrisLecarParams.mInf`,
  `ODE.MorrisLecarParams.nInf`, `ODE.MorrisLecarParams.tauN`,
  `ODE.MorrisLecarParams.voltageRate`, `ODE.MorrisLecarParams.gateRate`,
  `ODE.MorrisLecarParams.singleField`, `ODE.MorrisLecarParams.IsSingleNeuronSolOn`.
* Synchronization definitions and asymptotic objective (`main.tex`, lines 64–67, 112–116) ->
  `ODE.IsShiftSynchronized`, `ODE.IsCoordShiftSynchronized`,
  `ODE.IsAsymptoticallyCoordSynchronized`.
* Coupled pair, error system, and speed-gradient synthesis (`main.tex`, lines 68–148,
  `\label{ML_simpl}`, `\label{ML_diff}`, `\label{fin_syst}`) ->
  `ODE.MorrisLecarParams.IsCoupledSolOn`,
  `ODE.MorrisLecarParams.hasDerivWithinAt_error_of_isCoupledSolOn`,
  `ODE.morrisLecarGoal`, `ODE.morrisLecarOmega`,
  `ODE.hasDerivWithinAt_morrisLecarGoal_of_isCoupledSolOn`,
  `ODE.hasDerivAt_morrisLecarOmega_sigma`, `ODE.morrisLecarSigmaRate`,
  `ODE.MorrisLecarParams.adaptiveField`, `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn`.
* Numerical benchmark parameters and initial states (`main.tex`, lines 154–166,
  `\label{init1}`, `\label{init2}`) -> `ODE.benchmarkMorrisLecarParams`,
  `ODE.init1SingleState`, `ODE.init2AdaptiveState`, `ODE.init2Gamma`.

-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped Topology

namespace Papers.arxiv_2311_06955

/-! ## 1. Morris–Lecar Parameters, Ionic Gating Functions, and Single-Neuron Dynamics -/

/-- Parameter vector of a Morris–Lecar neuron model, comprising membrane capacitance $C$, maximal
transmembrane conductances $g_{Ca}, g_K, g_L$, reversal potentials $V_{Ca}, V_K, V_L$, external
current $I$, steady-state gating tuning potentials $\widetilde{V_1}, \widetilde{V_2},
\widetilde{V_3}, \widetilde{V_4}$, and potassium relaxation rate scaling $\lambda$. -/
@[ext]
structure MorrisLecarParams where
  /-- Membrane capacitance $C$. -/
  cap : ℝ
  /-- Maximal conductance $g_{Ca}$ of transmembrane $\mathrm{Ca}^+$ current. -/
  gCa : ℝ
  /-- Maximal conductance $g_K$ of transmembrane $\mathrm{K}^+$ current. -/
  gK : ℝ
  /-- Maximal conductance $g_L$ of transmembrane leak current. -/
  gL : ℝ
  /-- Reversal potential $V_{Ca}$ for $\mathrm{Ca}^+$ channels. -/
  vCa : ℝ
  /-- Reversal potential $V_K$ for $\mathrm{K}^+$ channels. -/
  vK : ℝ
  /-- Reversal potential $V_L$ for leak current. -/
  vL : ℝ
  /-- External applied current $I$. -/
  extCurrent : ℝ
  /-- Midpoint tuning potential $\widetilde{V_1}$ for steady-state $\mathrm{Ca}^+$ activation. -/
  v1Tilde : ℝ
  /-- Slope tuning potential $\widetilde{V_2}$ for steady-state $\mathrm{Ca}^+$ activation. -/
  v2Tilde : ℝ
  /-- Midpoint tuning potential $\widetilde{V_3}$ for $\mathrm{K}^+$ activation and relaxation. -/
  v3Tilde : ℝ
  /-- Slope tuning potential $\widetilde{V_4}$ for $\mathrm{K}^+$ activation and relaxation. -/
  v4Tilde : ℝ
  /-- Relaxation rate scaling parameter $\lambda$. -/
  lam : ℝ

namespace MorrisLecarParams

/-- Biophysical admissibility conditions on Morris–Lecar parameters: strictly positive capacitance
$C > 0$, leak conductance $g_L > 0$, and relaxation rate $\lambda > 0$, nonnegative maximal ionic
conductances $g_{Ca}, g_K \ge 0$, and nonzero slope scales $\widetilde{V_2}, \widetilde{V_4}
\ne 0$. -/
def IsPhysical (p : MorrisLecarParams) : Prop :=
  0 < p.cap ∧ 0 < p.gL ∧ 0 ≤ p.gCa ∧ 0 ≤ p.gK ∧ p.v2Tilde ≠ 0 ∧ p.v4Tilde ≠ 0 ∧ 0 < p.lam

/-- Defining equality for `ODE.MorrisLecarParams.IsPhysical`. -/
theorem isPhysical_def (p : MorrisLecarParams) :
    p.IsPhysical = (0 < p.cap ∧ 0 < p.gL ∧ 0 ≤ p.gCa ∧ 0 ≤ p.gK ∧
      p.v2Tilde ≠ 0 ∧ p.v4Tilde ≠ 0 ∧ 0 < p.lam) := rfl

@[simp, grind =]
theorem isPhysical_iff {p : MorrisLecarParams} :
    p.IsPhysical ↔ 0 < p.cap ∧ 0 < p.gL ∧ 0 ≤ p.gCa ∧ 0 ≤ p.gK ∧
      p.v2Tilde ≠ 0 ∧ p.v4Tilde ≠ 0 ∧ 0 < p.lam := Iff.rfl

namespace IsPhysical

/-- Under `IsPhysical`, membrane capacitance $C$ is strictly positive. -/
theorem cap_pos {p : MorrisLecarParams} (hp : p.IsPhysical) : 0 < p.cap := hp.1

/-- Under `IsPhysical`, membrane capacitance $C$ is nonzero. -/
theorem cap_ne_zero {p : MorrisLecarParams} (hp : p.IsPhysical) : p.cap ≠ 0 := hp.cap_pos.ne'

/-- Under `IsPhysical`, leak conductance $g_L$ is strictly positive. -/
theorem gL_pos {p : MorrisLecarParams} (hp : p.IsPhysical) : 0 < p.gL := hp.2.1

/-- Under `IsPhysical`, calcium conductance $g_{Ca}$ is nonnegative. -/
theorem gCa_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical) : 0 ≤ p.gCa := hp.2.2.1

/-- Under `IsPhysical`, potassium conductance $g_K$ is nonnegative. -/
theorem gK_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical) : 0 ≤ p.gK := hp.2.2.2.1

/-- Under `IsPhysical`, tuning scale $\widetilde{V_2}$ is nonzero. -/
theorem v2Tilde_ne_zero {p : MorrisLecarParams} (hp : p.IsPhysical) : p.v2Tilde ≠ 0 :=
  hp.2.2.2.2.1

/-- Under `IsPhysical`, tuning scale $\widetilde{V_4}$ is nonzero. -/
theorem v4Tilde_ne_zero {p : MorrisLecarParams} (hp : p.IsPhysical) : p.v4Tilde ≠ 0 :=
  hp.2.2.2.2.2.1

/-- Under `IsPhysical`, scaling rate $\lambda$ is strictly positive. -/
theorem lam_pos {p : MorrisLecarParams} (hp : p.IsPhysical) : 0 < p.lam := hp.2.2.2.2.2.2

end IsPhysical

/-- Steady-state calcium channel activation
$m(V) = \frac{1}{2}\bigl(1 + \tanh\frac{V - \widetilde{V_1}}{\widetilde{V_2}}\bigr)$. -/
noncomputable def mInf (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.v1Tilde) / p.v2Tilde))

/-- Defining equality for `ODE.MorrisLecarParams.mInf`. -/
theorem mInf_def (p : MorrisLecarParams) (V : ℝ) :
    p.mInf V = (1 / 2) * (1 + Real.tanh ((V - p.v1Tilde) / p.v2Tilde)) := rfl

/-- Steady-state potassium channel activation
$n(V) = \frac{1}{2}\bigl(1 + \tanh\frac{V - \widetilde{V_3}}{\widetilde{V_4}}\bigr)$. -/
noncomputable def nInf (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.v3Tilde) / p.v4Tilde))

/-- Defining equality for `ODE.MorrisLecarParams.nInf`. -/
theorem nInf_def (p : MorrisLecarParams) (V : ℝ) :
    p.nInf V = (1 / 2) * (1 + Real.tanh ((V - p.v3Tilde) / p.v4Tilde)) := rfl

/-- Voltage-dependent potassium relaxation time scale
$\tau(V) = 1 / \cosh\bigl(\frac{V - \widetilde{V_3}}{2\widetilde{V_4}}\bigr)$. -/
noncomputable def tauN (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  1 / Real.cosh ((V - p.v3Tilde) / (2 * p.v4Tilde))

/-- Defining equality for `ODE.MorrisLecarParams.tauN`. -/
theorem tauN_def (p : MorrisLecarParams) (V : ℝ) :
    p.tauN V = 1 / Real.cosh ((V - p.v3Tilde) / (2 * p.v4Tilde)) := rfl

/-- Steady-state calcium activation `p.mInf V` is strictly positive for all `V`. -/
theorem mInf_pos (p : MorrisLecarParams) (V : ℝ) : 0 < p.mInf V := by
  have h := Real.neg_one_lt_tanh ((V - p.v1Tilde) / p.v2Tilde)
  rw [mInf_def]
  linarith

/-- Steady-state calcium activation `p.mInf V` is nonnegative for all `V`. -/
theorem mInf_nonneg (p : MorrisLecarParams) (V : ℝ) : 0 ≤ p.mInf V :=
  (p.mInf_pos V).le

/-- Steady-state calcium activation `p.mInf V` is strictly bounded above by `1`. -/
theorem mInf_lt_one (p : MorrisLecarParams) (V : ℝ) : p.mInf V < 1 := by
  have h := Real.tanh_lt_one ((V - p.v1Tilde) / p.v2Tilde)
  rw [mInf_def]
  linarith

/-- Steady-state calcium activation `p.mInf V` is bounded above by `1`. -/
theorem mInf_le_one (p : MorrisLecarParams) (V : ℝ) : p.mInf V ≤ 1 :=
  (p.mInf_lt_one V).le

/-- Steady-state potassium activation `p.nInf V` is strictly positive for all `V`. -/
theorem nInf_pos (p : MorrisLecarParams) (V : ℝ) : 0 < p.nInf V := by
  have h := Real.neg_one_lt_tanh ((V - p.v3Tilde) / p.v4Tilde)
  rw [nInf_def]
  linarith

/-- Steady-state potassium activation `p.nInf V` is nonnegative for all `V`. -/
theorem nInf_nonneg (p : MorrisLecarParams) (V : ℝ) : 0 ≤ p.nInf V :=
  (p.nInf_pos V).le

/-- Steady-state potassium activation `p.nInf V` is strictly bounded above by `1`. -/
theorem nInf_lt_one (p : MorrisLecarParams) (V : ℝ) : p.nInf V < 1 := by
  have h := Real.tanh_lt_one ((V - p.v3Tilde) / p.v4Tilde)
  rw [nInf_def]
  linarith

/-- Steady-state potassium activation `p.nInf V` is bounded above by `1`. -/
theorem nInf_le_one (p : MorrisLecarParams) (V : ℝ) : p.nInf V ≤ 1 :=
  (p.nInf_lt_one V).le

/-- Relaxation time `p.tauN V` is strictly positive for all `V`. -/
theorem tauN_pos (p : MorrisLecarParams) (V : ℝ) : 0 < p.tauN V := by
  rw [tauN_def]
  exact one_div_pos.mpr (Real.cosh_pos _)

/-- Relaxation time `p.tauN V` is nonzero for all `V`. -/
theorem tauN_ne_zero (p : MorrisLecarParams) (V : ℝ) : p.tauN V ≠ 0 :=
  (p.tauN_pos V).ne'

/-- Relaxation time `p.tauN V` is at most `1` for all `V`. -/
theorem tauN_le_one (p : MorrisLecarParams) (V : ℝ) : p.tauN V ≤ 1 := by
  rw [tauN_def, div_le_one (Real.cosh_pos _)]
  exact Real.one_le_cosh _

/-- Reciprocal of `p.tauN V` equals $\cosh\bigl(\frac{V - \widetilde{V_3}}{2\widetilde{V_4}}\bigr)$.
-/
@[simp, grind =]
theorem inv_tauN (p : MorrisLecarParams) (V : ℝ) :
    (p.tauN V)⁻¹ = Real.cosh ((V - p.v3Tilde) / (2 * p.v4Tilde)) := by
  rw [tauN_def, one_div, inv_inv]

/-- Exact derivative of steady-state calcium activation `p.mInf` with respect to `V`. -/
theorem hasDerivAt_mInf (p : MorrisLecarParams) (V : ℝ) :
    HasDerivAt p.mInf
      (1 / (2 * p.v2Tilde * Real.cosh ((V - p.v1Tilde) / p.v2Tilde) ^ 2)) V := by
  have hu : HasDerivAt (fun w : ℝ ↦ (w - p.v1Tilde) / p.v2Tilde) (1 / p.v2Tilde) V :=
    ((hasDerivAt_id' V).sub_const p.v1Tilde).div_const p.v2Tilde
  have ht := (Real.hasDerivAt_tanh ((V - p.v1Tilde) / p.v2Tilde)).comp V hu
  rw [Function.comp_def] at ht
  rw [funext p.mInf_def]
  refine ((ht.const_add 1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [div_mul_div_comm, div_mul_div_comm, mul_one, mul_one]
  exact congrArg (1 / ·) (by ring)

@[simp, grind =]
theorem deriv_mInf (p : MorrisLecarParams) (V : ℝ) :
    deriv p.mInf V = 1 / (2 * p.v2Tilde * Real.cosh ((V - p.v1Tilde) / p.v2Tilde) ^ 2) :=
  (p.hasDerivAt_mInf V).deriv

/-- Steady-state calcium activation `p.mInf` is $C^\infty$-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_mInf (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.mInf := by
  rw [funext p.mInf_def]
  exact contDiff_const.mul <| contDiff_const.add <|
    Real.contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div_const p.v2Tilde)

/-- Exact derivative of steady-state potassium activation `p.nInf` with respect to `V`. -/
theorem hasDerivAt_nInf (p : MorrisLecarParams) (V : ℝ) :
    HasDerivAt p.nInf
      (1 / (2 * p.v4Tilde * Real.cosh ((V - p.v3Tilde) / p.v4Tilde) ^ 2)) V := by
  have hu : HasDerivAt (fun w : ℝ ↦ (w - p.v3Tilde) / p.v4Tilde) (1 / p.v4Tilde) V :=
    ((hasDerivAt_id' V).sub_const p.v3Tilde).div_const p.v4Tilde
  have ht := (Real.hasDerivAt_tanh ((V - p.v3Tilde) / p.v4Tilde)).comp V hu
  rw [Function.comp_def] at ht
  rw [funext p.nInf_def]
  refine ((ht.const_add 1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [div_mul_div_comm, div_mul_div_comm, mul_one, mul_one]
  exact congrArg (1 / ·) (by ring)

@[simp, grind =]
theorem deriv_nInf (p : MorrisLecarParams) (V : ℝ) :
    deriv p.nInf V = 1 / (2 * p.v4Tilde * Real.cosh ((V - p.v3Tilde) / p.v4Tilde) ^ 2) :=
  (p.hasDerivAt_nInf V).deriv

/-- Steady-state potassium activation `p.nInf` is $C^\infty$-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_nInf (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.nInf := by
  rw [funext p.nInf_def]
  exact contDiff_const.mul <| contDiff_const.add <|
    Real.contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div_const p.v4Tilde)

/-- Exact derivative of potassium relaxation time `p.tauN` with respect to `V`. -/
theorem hasDerivAt_tauN (p : MorrisLecarParams) (V : ℝ) :
    HasDerivAt p.tauN
      (-Real.tanh ((V - p.v3Tilde) / (2 * p.v4Tilde)) * p.tauN V / (2 * p.v4Tilde)) V := by
  have hu : HasDerivAt (fun w : ℝ ↦ (w - p.v3Tilde) / (2 * p.v4Tilde))
      (1 / (2 * p.v4Tilde)) V :=
    ((hasDerivAt_id' V).sub_const p.v3Tilde).div_const (2 * p.v4Tilde)
  have hc := (Real.hasDerivAt_inv_cosh ((V - p.v3Tilde) / (2 * p.v4Tilde))).comp V hu
  rw [Function.comp_def] at hc
  have heq : p.tauN = fun w : ℝ ↦ (Real.cosh ((w - p.v3Tilde) / (2 * p.v4Tilde)))⁻¹ := by
    ext w
    exact one_div _
  rw [heq]
  refine hc.congr_deriv ?_
  dsimp only
  ring

@[simp, grind =]
theorem deriv_tauN (p : MorrisLecarParams) (V : ℝ) :
    deriv p.tauN V =
      -Real.tanh ((V - p.v3Tilde) / (2 * p.v4Tilde)) * p.tauN V / (2 * p.v4Tilde) :=
  (p.hasDerivAt_tauN V).deriv

/-- Potassium relaxation time `p.tauN` is $C^\infty$-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_tauN (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.tauN := by
  rw [funext p.tauN_def]
  exact contDiff_const.div
    (Real.contDiff_cosh.comp ((contDiff_id.sub contDiff_const).div_const (2 * p.v4Tilde)))
    fun _ ↦ (Real.cosh_pos _).ne'

/-- Single-neuron membrane voltage velocity
$f(V, N) = \frac{1}{C}\bigl(-g_L(V - V_L) - g_{Ca} m(V)(V - V_{Ca}) - g_K N(V - V_K) + I\bigr)$. -/
noncomputable def voltageRate (p : MorrisLecarParams) (V N : ℝ) : ℝ :=
  (1 / p.cap) * (-p.gL * (V - p.vL) - p.gCa * p.mInf V * (V - p.vCa) -
    p.gK * N * (V - p.vK) + p.extCurrent)

/-- Defining equality for `ODE.MorrisLecarParams.voltageRate`. -/
theorem voltageRate_def (p : MorrisLecarParams) (V N : ℝ) :
    p.voltageRate V N =
      (1 / p.cap) * (-p.gL * (V - p.vL) - p.gCa * p.mInf V * (V - p.vCa) -
        p.gK * N * (V - p.vK) + p.extCurrent) := rfl

/-- Single-neuron potassium channel gating velocity $g(V, N) = \lambda \frac{n(V) - N}{\tau(V)}$.
-/
noncomputable def gateRate (p : MorrisLecarParams) (V N : ℝ) : ℝ :=
  p.lam * ((p.nInf V - N) / p.tauN V)

/-- Defining equality for `ODE.MorrisLecarParams.gateRate`. -/
theorem gateRate_def (p : MorrisLecarParams) (V N : ℝ) :
    p.gateRate V N = p.lam * ((p.nInf V - N) / p.tauN V) := rfl

/-- Multiplicative form of `p.gateRate` avoiding division via $\tau(V)^{-1} = \cosh(\cdot)$. -/
theorem gateRate_eq_mul_cosh (p : MorrisLecarParams) (V N : ℝ) :
    p.gateRate V N =
      p.lam * (p.nInf V - N) * Real.cosh ((V - p.v3Tilde) / (2 * p.v4Tilde)) := by
  rw [gateRate_def, div_eq_mul_inv, inv_tauN]
  ring

/-- Planar autonomous vector field `(V, N) ↦ (p.voltageRate V N, p.gateRate V N)` of a single
Morris–Lecar neuron on `ℝ × ℝ`. -/
noncomputable def singleField (p : MorrisLecarParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.voltageRate x.1 x.2, p.gateRate x.1 x.2)

/-- Defining equality for `ODE.MorrisLecarParams.singleField`. -/
theorem singleField_def (p : MorrisLecarParams) (x : ℝ × ℝ) :
    p.singleField x = (p.voltageRate x.1 x.2, p.gateRate x.1 x.2) := rfl

@[simp, grind =]
theorem singleField_fst (p : MorrisLecarParams) (x : ℝ × ℝ) :
    (p.singleField x).1 = p.voltageRate x.1 x.2 := rfl

@[simp, grind =]
theorem singleField_snd (p : MorrisLecarParams) (x : ℝ × ℝ) :
    (p.singleField x).2 = p.gateRate x.1 x.2 := rfl

/-- The single-neuron Morris–Lecar vector field `p.singleField` is $C^\infty$-smooth on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_singleField (p : MorrisLecarParams) : ContDiff ℝ ⊤ p.singleField := by
  have hv : ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ p.voltageRate x.1 x.2) := by
    simp only [voltageRate_def]
    refine contDiff_const.mul ?_
    refine (((contDiff_const.mul (contDiff_fst.sub contDiff_const)).sub
      ((contDiff_const.mul (p.contDiff_mInf.comp contDiff_fst)).mul
        (contDiff_fst.sub contDiff_const))).sub
      ((contDiff_const.mul contDiff_snd).mul (contDiff_fst.sub contDiff_const))).add contDiff_const
  have hg : ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ p.gateRate x.1 x.2) := by
    simp only [gateRate_eq_mul_cosh]
    exact (contDiff_const.mul ((p.contDiff_nInf.comp contDiff_fst).sub contDiff_snd)).mul
      (Real.contDiff_cosh.comp
        ((contDiff_fst.sub contDiff_const).div_const (2 * p.v4Tilde)))
  exact hv.prodMk hg

/-- The single-neuron Morris–Lecar vector field `p.singleField` is locally Lipschitz on `ℝ × ℝ`. -/
theorem locallyLipschitz_singleField (p : MorrisLecarParams) :
    LocallyLipschitz p.singleField :=
  (p.contDiff_singleField.of_le le_top).locallyLipschitz

/-- `p.singleField` is locally Lipschitz on any subset `s ⊆ ℝ × ℝ`. -/
theorem locallyLipschitzOn_singleField (p : MorrisLecarParams) (s : Set (ℝ × ℝ)) :
    LocallyLipschitzOn s p.singleField :=
  p.locallyLipschitz_singleField.locallyLipschitzOn

/-- Solution predicate for a single Morris–Lecar neuron on a time set `s ⊆ ℝ`: at every `t ∈ s`,
`V` has derivative `p.voltageRate (V t) (N t)` within `s` and `N` has derivative
`p.gateRate (V t) (N t)` within `s`. -/
def IsSingleNeuronSolOn (p : MorrisLecarParams) (s : Set ℝ) (V N : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt V (p.voltageRate (V t) (N t)) s t ∧
    HasDerivWithinAt N (p.gateRate (V t) (N t)) s t

/-- Defining equality for `ODE.MorrisLecarParams.IsSingleNeuronSolOn`. -/
theorem isSingleNeuronSolOn_def (p : MorrisLecarParams) (s : Set ℝ) (V N : ℝ → ℝ) :
    p.IsSingleNeuronSolOn s V N =
      (∀ t ∈ s, HasDerivWithinAt V (p.voltageRate (V t) (N t)) s t ∧
        HasDerivWithinAt N (p.gateRate (V t) (N t)) s t) := rfl

@[simp, grind =]
theorem isSingleNeuronSolOn_iff {p : MorrisLecarParams} {s : Set ℝ} {V N : ℝ → ℝ} :
    p.IsSingleNeuronSolOn s V N ↔
      ∀ t ∈ s, HasDerivWithinAt V (p.voltageRate (V t) (N t)) s t ∧
        HasDerivWithinAt N (p.gateRate (V t) (N t)) s t := Iff.rfl

/-- Exact equivalence on `[0, ∞)` between `IsSingleNeuronSolOn` and `ODE.IsGlobalForwardODESol`
for `p.singleField` on `Set.univ` starting at `(V 0, N 0)`. -/
theorem isSingleNeuronSolOn_Ici_iff_isGlobalForwardODESol (p : MorrisLecarParams)
    (V N : ℝ → ℝ) :
    p.IsSingleNeuronSolOn (Ici 0) V N ↔
      IsGlobalForwardODESol p.singleField univ (V 0, N 0) (fun t ↦ (V t, N t)) := by
  rw [isSingleNeuronSolOn_iff, isGlobalForwardODESol_iff]
  refine ⟨fun h ↦ ⟨rfl, fun _ _ ↦ trivial, fun t ht ↦ (h t ht).1.prodMk (h t ht).2⟩,
    fun ⟨_, _, h⟩ t ht ↦ ?_⟩
  have hd := h t ht
  exact ⟨hd.fst, hd.snd⟩

/-- Characterization of `ODE.IsGlobalForwardODESol p.singleField Set.univ x₀ x` in component form.
-/
theorem isGlobalForwardODESol_singleField_iff (p : MorrisLecarParams)
    (x₀ : ℝ × ℝ) (x : ℝ → ℝ × ℝ) :
    IsGlobalForwardODESol p.singleField univ x₀ x ↔
      x 0 = x₀ ∧ p.IsSingleNeuronSolOn (Ici 0) (fun t ↦ (x t).1) (fun t ↦ (x t).2) := by
  rw [isGlobalForwardODESol_iff, isSingleNeuronSolOn_iff]
  refine ⟨fun ⟨h0, _, hd⟩ ↦ ⟨h0, fun t ht ↦ ⟨(hd t ht).fst, (hd t ht).snd⟩⟩,
    fun ⟨h0, hd⟩ ↦ ⟨h0, fun _ _ ↦ trivial, fun t ht ↦ (hd t ht).1.prodMk (hd t ht).2⟩⟩

end MorrisLecarParams

/-! ## 2. Time-Shifted Synchronization and Coordinate Synchronization -/

/-- General time-shifted synchronization of an `ι`-indexed family of trajectories `x : ι → ℝ → X`
with respect to a time-indexed characteristic functional `C : ℝ → (ℝ → X) → Y` and comparison maps
`F : ι → Y → Z`: there exist real time shifts `τ : ι → ℝ` such that
`F i (C (t + τ i) (x i)) = F j (C (t + τ j) (x j))` for all `t ≥ 0` and all `i, j : ι`. -/
def IsShiftSynchronized {ι X Y Z : Type*} (C : ℝ → (ℝ → X) → Y) (F : ι → Y → Z)
    (x : ι → ℝ → X) : Prop :=
  ∃ τ : ι → ℝ, ∀ t ≥ (0 : ℝ), ∀ i j : ι,
    F i (C (t + τ i) (x i)) = F j (C (t + τ j) (x j))

/-- Defining equality for `ODE.IsShiftSynchronized`. -/
theorem isShiftSynchronized_def {ι X Y Z : Type*} (C : ℝ → (ℝ → X) → Y) (F : ι → Y → Z)
    (x : ι → ℝ → X) :
    IsShiftSynchronized C F x =
      (∃ τ : ι → ℝ, ∀ t ≥ (0 : ℝ), ∀ i j : ι,
        F i (C (t + τ i) (x i)) = F j (C (t + τ j) (x j))) := rfl

@[simp, grind =]
theorem isShiftSynchronized_iff {ι X Y Z : Type*} {C : ℝ → (ℝ → X) → Y} {F : ι → Y → Z}
    {x : ι → ℝ → X} :
    IsShiftSynchronized C F x ↔
      ∃ τ : ι → ℝ, ∀ t ≥ (0 : ℝ), ∀ i j : ι,
        F i (C (t + τ i) (x i)) = F j (C (t + τ j) (x j)) := Iff.rfl

/-- Exact time-shifted coordinate synchronization, obtained from `ODE.IsShiftSynchronized` by
taking point evaluation `C t u = u t` and identity comparison maps `F i y = y`. -/
def IsCoordShiftSynchronized {ι X : Type*} (x : ι → ℝ → X) : Prop :=
  IsShiftSynchronized (fun t u ↦ u t) (fun _ y ↦ y) x

/-- Defining equality for `ODE.IsCoordShiftSynchronized`. -/
theorem isCoordShiftSynchronized_def {ι X : Type*} (x : ι → ℝ → X) :
    IsCoordShiftSynchronized x =
      IsShiftSynchronized (fun t u ↦ u t) (fun _ y ↦ y) x := rfl

@[simp, grind =]
theorem isCoordShiftSynchronized_iff {ι X : Type*} {x : ι → ℝ → X} :
    IsCoordShiftSynchronized x ↔
      ∃ τ : ι → ℝ, ∀ t ≥ (0 : ℝ), ∀ i j : ι, x i (t + τ i) = x j (t + τ j) := Iff.rfl

/-- Zero-shift sufficiency: trajectories that agree pointwise on `[0, ∞)` satisfy exact coordinate
shift synchronization with `τ = 0`. -/
theorem isCoordShiftSynchronized_of_eqOn_Ici {ι X : Type*} {x : ι → ℝ → X}
    (h : ∀ t ≥ (0 : ℝ), ∀ i j : ι, x i t = x j t) :
    IsCoordShiftSynchronized x :=
  ⟨fun _ ↦ 0, fun t ht i j ↦ by simpa only [add_zero] using h t ht i j⟩

/-- Asymptotic coordinate synchronization of two trajectories `x₁, x₂ : ℝ → X` in a pseudometric
space: `dist (x₁ t) (x₂ t) → 0` as `t → +∞`. -/
def IsAsymptoticallyCoordSynchronized {X : Type*} [PseudoMetricSpace X]
    (x₁ x₂ : ℝ → X) : Prop :=
  Tendsto (fun t ↦ dist (x₁ t) (x₂ t)) atTop (𝓝 0)

/-- Defining equality for `ODE.IsAsymptoticallyCoordSynchronized`. -/
theorem isAsymptoticallyCoordSynchronized_def {X : Type*} [PseudoMetricSpace X]
    (x₁ x₂ : ℝ → X) :
    IsAsymptoticallyCoordSynchronized x₁ x₂ =
      Tendsto (fun t ↦ dist (x₁ t) (x₂ t)) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem isAsymptoticallyCoordSynchronized_iff {X : Type*} [PseudoMetricSpace X]
    {x₁ x₂ : ℝ → X} :
    IsAsymptoticallyCoordSynchronized x₁ x₂ ↔
      Tendsto (fun t ↦ dist (x₁ t) (x₂ t)) atTop (𝓝 0) := Iff.rfl

/-- Symmetry of asymptotic coordinate synchronization. -/
theorem IsAsymptoticallyCoordSynchronized.symm {X : Type*} [PseudoMetricSpace X]
    {x₁ x₂ : ℝ → X} (h : IsAsymptoticallyCoordSynchronized x₁ x₂) :
    IsAsymptoticallyCoordSynchronized x₂ x₁ := by
  simpa only [IsAsymptoticallyCoordSynchronized, dist_comm] using h

/-- In a seminormed additive group, asymptotic coordinate synchronization is equivalent to
convergence of the state difference `x₁ t - x₂ t` to `0` as `t → +∞`. -/
theorem isAsymptoticallyCoordSynchronized_iff_tendsto_sub_zero {E : Type*}
    [SeminormedAddCommGroup E] {x₁ x₂ : ℝ → E} :
    IsAsymptoticallyCoordSynchronized x₁ x₂ ↔
      Tendsto (fun t ↦ x₁ t - x₂ t) atTop (𝓝 0) := by
  rw [isAsymptoticallyCoordSynchronized_iff]
  nth_rw 2 [tendsto_zero_iff_norm_tendsto_zero]
  simp only [dist_eq_norm]

/-- Planar coordinate characterization: two `(V, N)` trajectories synchronize asymptotically if and
only if both synchronization errors `V₁ t - V₂ t` and `N₁ t - N₂ t` converge to `0` as `t → +∞`. -/
theorem isAsymptoticallyCoordSynchronized_prod_iff {V₁ N₁ V₂ N₂ : ℝ → ℝ} :
    IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ↔
      Tendsto (fun t ↦ V₁ t - V₂ t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ N₁ t - N₂ t) atTop (𝓝 0) := by
  rw [isAsymptoticallyCoordSynchronized_iff_tendsto_sub_zero, Prod.tendsto_iff]
  rfl

/-- Zero-shift exact synchronization on `[0, ∞)` implies asymptotic coordinate synchronization. -/
theorem isAsymptoticallyCoordSynchronized_of_eqOn_Ici {X : Type*} [PseudoMetricSpace X]
    {x₁ x₂ : ℝ → X} (h : ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) :
    IsAsymptoticallyCoordSynchronized x₁ x₂ := by
  rw [isAsymptoticallyCoordSynchronized_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [h t ht]

/-! ## 3. Diffusively Coupled Pair, Error Dynamics, and Speed-Gradient Adaptive Law -/

namespace MorrisLecarParams

/-- Solution predicate on `s ⊆ ℝ` for two identical Morris–Lecar neurons diffusively coupled in
membrane potential via coupling strength `σ : ℝ → ℝ`. -/
def IsCoupledSolOn (p : MorrisLecarParams) (s : Set ℝ)
    (σ V₁ N₁ V₂ N₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt V₁ (p.voltageRate (V₁ t) (N₁ t) + σ t * (V₂ t - V₁ t)) s t ∧
    HasDerivWithinAt N₁ (p.gateRate (V₁ t) (N₁ t)) s t ∧
    HasDerivWithinAt V₂ (p.voltageRate (V₂ t) (N₂ t) + σ t * (V₁ t - V₂ t)) s t ∧
    HasDerivWithinAt N₂ (p.gateRate (V₂ t) (N₂ t)) s t

/-- Defining equality for `ODE.MorrisLecarParams.IsCoupledSolOn`. -/
theorem isCoupledSolOn_def (p : MorrisLecarParams) (s : Set ℝ)
    (σ V₁ N₁ V₂ N₂ : ℝ → ℝ) :
    p.IsCoupledSolOn s σ V₁ N₁ V₂ N₂ =
      (∀ t ∈ s,
        HasDerivWithinAt V₁ (p.voltageRate (V₁ t) (N₁ t) + σ t * (V₂ t - V₁ t)) s t ∧
        HasDerivWithinAt N₁ (p.gateRate (V₁ t) (N₁ t)) s t ∧
        HasDerivWithinAt V₂ (p.voltageRate (V₂ t) (N₂ t) + σ t * (V₁ t - V₂ t)) s t ∧
        HasDerivWithinAt N₂ (p.gateRate (V₂ t) (N₂ t)) s t) := rfl

@[simp, grind =]
theorem isCoupledSolOn_iff {p : MorrisLecarParams} {s : Set ℝ}
    {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} :
    p.IsCoupledSolOn s σ V₁ N₁ V₂ N₂ ↔
      ∀ t ∈ s,
        HasDerivWithinAt V₁ (p.voltageRate (V₁ t) (N₁ t) + σ t * (V₂ t - V₁ t)) s t ∧
        HasDerivWithinAt N₁ (p.gateRate (V₁ t) (N₁ t)) s t ∧
        HasDerivWithinAt V₂ (p.voltageRate (V₂ t) (N₂ t) + σ t * (V₁ t - V₂ t)) s t ∧
        HasDerivWithinAt N₂ (p.gateRate (V₂ t) (N₂ t)) s t := Iff.rfl

/-- Exact equivalence between the simplified `(voltageRate, gateRate)` coupled system and the
expanded ionic conductance form of two diffusively coupled Morris–Lecar neurons. -/
theorem isCoupledSolOn_iff_ionic (p : MorrisLecarParams) (s : Set ℝ)
    (σ V₁ N₁ V₂ N₂ : ℝ → ℝ) :
    p.IsCoupledSolOn s σ V₁ N₁ V₂ N₂ ↔
      ∀ t ∈ s,
        HasDerivWithinAt V₁
          ((1 / p.cap) * (-p.gL * (V₁ t - p.vL) - p.gCa * p.mInf (V₁ t) * (V₁ t - p.vCa) -
            p.gK * N₁ t * (V₁ t - p.vK) + p.extCurrent) + σ t * (V₂ t - V₁ t)) s t ∧
        HasDerivWithinAt N₁ (p.lam * ((p.nInf (V₁ t) - N₁ t) / p.tauN (V₁ t))) s t ∧
        HasDerivWithinAt V₂
          ((1 / p.cap) * (-p.gL * (V₂ t - p.vL) - p.gCa * p.mInf (V₂ t) * (V₂ t - p.vCa) -
            p.gK * N₂ t * (V₂ t - p.vK) + p.extCurrent) + σ t * (V₁ t - V₂ t)) s t ∧
        HasDerivWithinAt N₂ (p.lam * ((p.nInf (V₂ t) - N₂ t) / p.tauN (V₂ t))) s t := Iff.rfl

/-- Uncoupled voltage nonlinearity difference $F = f(V_1, N_1) - f(V_2, N_2)$. -/
noncomputable def voltageDiff (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ : ℝ) : ℝ :=
  p.voltageRate V₁ N₁ - p.voltageRate V₂ N₂

/-- Defining equality for `ODE.MorrisLecarParams.voltageDiff`. -/
theorem voltageDiff_def (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ : ℝ) :
    p.voltageDiff V₁ N₁ V₂ N₂ = p.voltageRate V₁ N₁ - p.voltageRate V₂ N₂ := rfl

@[simp, grind =]
theorem voltageDiff_self (p : MorrisLecarParams) (V N : ℝ) :
    p.voltageDiff V N V N = 0 := sub_self _

/-- Gating velocity nonlinearity difference $G = g(V_1, N_1) - g(V_2, N_2)$. -/
noncomputable def gateDiff (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ : ℝ) : ℝ :=
  p.gateRate V₁ N₁ - p.gateRate V₂ N₂

/-- Defining equality for `ODE.MorrisLecarParams.gateDiff`. -/
theorem gateDiff_def (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ : ℝ) :
    p.gateDiff V₁ N₁ V₂ N₂ = p.gateRate V₁ N₁ - p.gateRate V₂ N₂ := rfl

@[simp, grind =]
theorem gateDiff_self (p : MorrisLecarParams) (V N : ℝ) :
    p.gateDiff V N V N = 0 := sub_self _

/-- Synchronization error dynamics: along any coupled Morris–Lecar trajectory on `s`, the errors
$e_V = V_1 - V_2$ and $e_N = N_1 - N_2$ satisfy $\dot e_V = F - 2\sigma e_V$ and $\dot e_N = G$. -/
theorem hasDerivWithinAt_error_of_isCoupledSolOn {p : MorrisLecarParams} {s : Set ℝ}
    {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} (hsol : p.IsCoupledSolOn s σ V₁ N₁ V₂ N₂)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ V₁ u - V₂ u)
      (p.voltageDiff (V₁ t) (N₁ t) (V₂ t) (N₂ t) - 2 * σ t * (V₁ t - V₂ t)) s t ∧
    HasDerivWithinAt (fun u ↦ N₁ u - N₂ u)
      (p.gateDiff (V₁ t) (N₁ t) (V₂ t) (N₂ t)) s t := by
  obtain ⟨hV₁, hN₁, hV₂, hN₂⟩ := hsol t ht
  refine ⟨?_, hN₁.sub hN₂⟩
  convert hV₁.sub hV₂ using 1
  rw [voltageDiff_def]
  ring

end MorrisLecarParams

/-- Quadratic speed-gradient goal function $Q(e_V, e_N) = \frac{1}{2}(e_V^2 + e_N^2)$. -/
noncomputable def morrisLecarGoal (eV eN : ℝ) : ℝ :=
  (1 / 2) * (eV ^ 2 + eN ^ 2)

/-- Defining equality for `ODE.morrisLecarGoal`. -/
theorem morrisLecarGoal_def (eV eN : ℝ) :
    morrisLecarGoal eV eN = (1 / 2) * (eV ^ 2 + eN ^ 2) := rfl

@[simp, grind =]
theorem morrisLecarGoal_zero_zero : morrisLecarGoal 0 0 = 0 := by
  simp [morrisLecarGoal_def]

/-- `morrisLecarGoal` is everywhere nonnegative. -/
theorem morrisLecarGoal_nonneg (eV eN : ℝ) : 0 ≤ morrisLecarGoal eV eN := by
  rw [morrisLecarGoal_def]
  positivity

/-- Positive definiteness of `morrisLecarGoal`: it vanishes if and only if `eV = 0` and `eN = 0`. -/
@[simp, grind =]
theorem morrisLecarGoal_eq_zero_iff {eV eN : ℝ} :
    morrisLecarGoal eV eN = 0 ↔ eV = 0 ∧ eN = 0 := by
  rw [morrisLecarGoal_def]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hV, hN⟩ ↦ by simp [hV, hN]⟩ <;>
    nlinarith [sq_nonneg eV, sq_nonneg eN]

/-- Equivalence between decay of the quadratic goal `morrisLecarGoal (eV t) (eN t) → 0` and
componentwise convergence `eV t → 0` and `eN t → 0` as `t → +∞`. -/
theorem tendsto_morrisLecarGoal_zero_iff {eV eN : ℝ → ℝ} :
    Tendsto (fun t ↦ morrisLecarGoal (eV t) (eN t)) atTop (𝓝 0) ↔
      Tendsto eV atTop (𝓝 0) ∧ Tendsto eN atTop (𝓝 0) := by
  refine ⟨fun hQ ↦ ?_, fun ⟨hV, hN⟩ ↦ ?_⟩
  · have h0 : Tendsto (fun t ↦ 2 * morrisLecarGoal (eV t) (eN t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hQ.const_mul 2
    have h2Q : Tendsto (fun t ↦ √(2 * morrisLecarGoal (eV t) (eN t))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp h0
    have hbound : ∀ g : ℝ → ℝ, (∀ t, g t ^ 2 ≤ 2 * morrisLecarGoal (eV t) (eN t)) →
        Tendsto g atTop (𝓝 0) := fun g hg ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2Q
        (fun _ ↦ norm_nonneg _) fun t ↦ ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hg t)
    exact ⟨hbound eV fun t ↦ by rw [morrisLecarGoal_def]; nlinarith [sq_nonneg (eN t)],
      hbound eN fun t ↦ by rw [morrisLecarGoal_def]; nlinarith [sq_nonneg (eV t)]⟩
  · have hsum := ((hV.pow 2).add (hN.pow 2)).const_mul (1 / 2 : ℝ)
    simpa [morrisLecarGoal_def] using hsum

/-- Decay of `morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)` to `0` as `t → +∞` is equivalent to
asymptotic coordinate synchronization of `(V₁, N₁)` and `(V₂, N₂)`. -/
theorem tendsto_morrisLecarGoal_iff_coordSync {V₁ N₁ V₂ N₂ : ℝ → ℝ} :
    Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ↔
      IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) :=
  tendsto_morrisLecarGoal_zero_iff.trans isAsymptoticallyCoordSynchronized_prod_iff.symm

/-- Speed function $\omega(e, \sigma, t) = e_V(F - 2\sigma e_V) + e_N G$ giving the orbital
derivative of `morrisLecarGoal` along the coupled Morris–Lecar error dynamics. -/
noncomputable def morrisLecarOmega (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ σ : ℝ) : ℝ :=
  (V₁ - V₂) * (p.voltageDiff V₁ N₁ V₂ N₂ - 2 * σ * (V₁ - V₂)) +
    (N₁ - N₂) * p.gateDiff V₁ N₁ V₂ N₂

/-- Defining equality for `ODE.morrisLecarOmega`. -/
theorem morrisLecarOmega_def (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ σ : ℝ) :
    morrisLecarOmega p V₁ N₁ V₂ N₂ σ =
      (V₁ - V₂) * (p.voltageDiff V₁ N₁ V₂ N₂ - 2 * σ * (V₁ - V₂)) +
        (N₁ - N₂) * p.gateDiff V₁ N₁ V₂ N₂ := rfl

/-- Lie derivative identity: along any coupled Morris–Lecar trajectory on `s`, the time derivative
of $Q(V_1 - V_2, N_1 - N_2)$ within `s` equals $\omega(V_1, N_1, V_2, N_2, \sigma)$. -/
theorem hasDerivWithinAt_morrisLecarGoal_of_isCoupledSolOn {p : MorrisLecarParams}
    {s : Set ℝ} {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} (hsol : p.IsCoupledSolOn s σ V₁ N₁ V₂ N₂)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u))
      (morrisLecarOmega p (V₁ t) (N₁ t) (V₂ t) (N₂ t) (σ t)) s t := by
  obtain ⟨heV, heN⟩ := p.hasDerivWithinAt_error_of_isCoupledSolOn hsol ht
  have hsq := ((heV.pow 2).add (heN.pow 2)).const_mul (1 / 2 : ℝ)
  refine (hsq.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
  rw [morrisLecarOmega_def]
  norm_num
  ring

/-- Partial derivative of the speed function $\omega$ with respect to the coupling input $\sigma$:
$\partial_\sigma \omega = -2(V_1 - V_2)^2$. -/
theorem hasDerivAt_morrisLecarOmega_sigma (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ σ : ℝ) :
    HasDerivAt (fun σ' ↦ morrisLecarOmega p V₁ N₁ V₂ N₂ σ') (-2 * (V₁ - V₂) ^ 2) σ := by
  have heq : (fun σ' ↦ morrisLecarOmega p V₁ N₁ V₂ N₂ σ') =
      fun σ' ↦ ((V₁ - V₂) * p.voltageDiff V₁ N₁ V₂ N₂ + (N₁ - N₂) * p.gateDiff V₁ N₁ V₂ N₂) +
        (-2 * (V₁ - V₂) ^ 2) * σ' := by
    ext σ'
    rw [morrisLecarOmega_def]
    ring
  rw [heq]
  exact (((hasDerivAt_id' σ).const_mul (-2 * (V₁ - V₂) ^ 2)).const_add
    ((V₁ - V₂) * p.voltageDiff V₁ N₁ V₂ N₂ +
      (N₁ - N₂) * p.gateDiff V₁ N₁ V₂ N₂)).congr_deriv (mul_one _)

/-- Gradient of `morrisLecarOmega` with respect to coupling strength `σ`. -/
@[simp, grind =]
theorem deriv_morrisLecarOmega_sigma (p : MorrisLecarParams) (V₁ N₁ V₂ N₂ σ : ℝ) :
    deriv (fun σ' ↦ morrisLecarOmega p V₁ N₁ V₂ N₂ σ') σ = -2 * (V₁ - V₂) ^ 2 :=
  (hasDerivAt_morrisLecarOmega_sigma p V₁ N₁ V₂ N₂ σ).deriv

/-- Speed-gradient adaptation rate $2\gamma e_V^2$ for the coupling strength $\sigma$. -/
noncomputable def morrisLecarSigmaRate (γ eV : ℝ) : ℝ :=
  2 * γ * eV ^ 2

/-- Defining equality for `ODE.morrisLecarSigmaRate`. -/
theorem morrisLecarSigmaRate_def (γ eV : ℝ) :
    morrisLecarSigmaRate γ eV = 2 * γ * eV ^ 2 := rfl

/-- For nonnegative gain `γ ≥ 0`, the coupling adaptation rate `morrisLecarSigmaRate γ eV` is
nonnegative. -/
theorem morrisLecarSigmaRate_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (eV : ℝ) :
    0 ≤ morrisLecarSigmaRate γ eV := by
  rw [morrisLecarSigmaRate_def]
  positivity

/-- Speed-gradient law $-\gamma \nabla_\sigma \omega = 2\gamma (V_1 - V_2)^2$. -/
theorem neg_mul_deriv_morrisLecarOmega_sigma (p : MorrisLecarParams)
    (γ V₁ N₁ V₂ N₂ σ : ℝ) :
    -γ * deriv (fun σ' ↦ morrisLecarOmega p V₁ N₁ V₂ N₂ σ') σ =
      morrisLecarSigmaRate γ (V₁ - V₂) := by
  rw [deriv_morrisLecarOmega_sigma, morrisLecarSigmaRate_def]
  ring

namespace MorrisLecarParams

/-- Five-dimensional autonomous closed-loop vector field for two Morris–Lecar neurons under
speed-gradient adaptive coupling on `((V₁, N₁), (V₂, N₂), σ) : (ℝ × ℝ) × (ℝ × ℝ) × ℝ`. -/
noncomputable def adaptiveField (p : MorrisLecarParams) (γ : ℝ)
    (z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) × ℝ :=
  ((p.voltageRate z.1.1 z.1.2 + z.2.2 * (z.2.1.1 - z.1.1), p.gateRate z.1.1 z.1.2),
    (p.voltageRate z.2.1.1 z.2.1.2 + z.2.2 * (z.1.1 - z.2.1.1), p.gateRate z.2.1.1 z.2.1.2),
    morrisLecarSigmaRate γ (z.1.1 - z.2.1.1))

/-- Defining equality for `ODE.MorrisLecarParams.adaptiveField`. -/
theorem adaptiveField_def (p : MorrisLecarParams) (γ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    p.adaptiveField γ z =
      ((p.voltageRate z.1.1 z.1.2 + z.2.2 * (z.2.1.1 - z.1.1), p.gateRate z.1.1 z.1.2),
        (p.voltageRate z.2.1.1 z.2.1.2 + z.2.2 * (z.1.1 - z.2.1.1), p.gateRate z.2.1.1 z.2.1.2),
        morrisLecarSigmaRate γ (z.1.1 - z.2.1.1)) := rfl

@[simp, grind =]
theorem adaptiveField_apply (p : MorrisLecarParams) (γ V₁ N₁ V₂ N₂ σ : ℝ) :
    p.adaptiveField γ ((V₁, N₁), (V₂, N₂), σ) =
      ((p.voltageRate V₁ N₁ + σ * (V₂ - V₁), p.gateRate V₁ N₁),
        (p.voltageRate V₂ N₂ + σ * (V₁ - V₂), p.gateRate V₂ N₂),
        2 * γ * (V₁ - V₂) ^ 2) := rfl

/-- The 5D closed-loop adaptive Morris–Lecar vector field `p.adaptiveField γ` is $C^\infty$-smooth.
-/
@[fun_prop]
theorem contDiff_adaptiveField (p : MorrisLecarParams) (γ : ℝ) :
    ContDiff ℝ ⊤ (p.adaptiveField γ) := by
  have hc1 : ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ p.singleField z.1) :=
    p.contDiff_singleField.comp contDiff_fst
  have hc2 : ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ p.singleField z.2.1) :=
    p.contDiff_singleField.comp (contDiff_fst.comp contDiff_snd)
  have hV1 : ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ z.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hV2 : ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ z.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have hsig : ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ z.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hd1 : ContDiff ℝ ⊤
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ (p.singleField z.1).1 + z.2.2 * (z.2.1.1 - z.1.1)) :=
    (contDiff_fst.comp hc1).add (hsig.mul (hV2.sub hV1))
  have hd2 : ContDiff ℝ ⊤
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ (p.singleField z.2.1).1 + z.2.2 * (z.1.1 - z.2.1.1)) :=
    (contDiff_fst.comp hc2).add (hsig.mul (hV1.sub hV2))
  have hd_sig : ContDiff ℝ ⊤
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ ↦ 2 * γ * (z.1.1 - z.2.1.1) ^ 2) :=
    contDiff_const.mul ((hV1.sub hV2).pow 2)
  exact (hd1.prodMk (contDiff_snd.comp hc1)).prodMk
    ((hd2.prodMk (contDiff_snd.comp hc2)).prodMk hd_sig)

/-- `p.adaptiveField γ` is locally Lipschitz on `(ℝ × ℝ) × (ℝ × ℝ) × ℝ`. -/
theorem locallyLipschitz_adaptiveField (p : MorrisLecarParams) (γ : ℝ) :
    LocallyLipschitz (p.adaptiveField γ) :=
  ((p.contDiff_adaptiveField γ).of_le le_top).locallyLipschitz

/-- `p.adaptiveField γ` is locally Lipschitz on any subset `s` of state space. -/
theorem locallyLipschitzOn_adaptiveField (p : MorrisLecarParams) (γ : ℝ)
    (s : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ)) :
    LocallyLipschitzOn s (p.adaptiveField γ) :=
  (p.locallyLipschitz_adaptiveField γ).locallyLipschitzOn

/-- Solution predicate on `s ⊆ ℝ` for the closed-loop 5D speed-gradient adaptive synchronization
system consisting of two coupled Morris–Lecar neurons and adaptation law
$\dot\sigma = 2\gamma(V_1 - V_2)^2$. -/
def IsAdaptiveSyncSolOn (p : MorrisLecarParams) (γ : ℝ) (s : Set ℝ)
    (V₁ N₁ V₂ N₂ σ : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt V₁ (p.voltageRate (V₁ t) (N₁ t) + σ t * (V₂ t - V₁ t)) s t ∧
    HasDerivWithinAt N₁ (p.gateRate (V₁ t) (N₁ t)) s t ∧
    HasDerivWithinAt V₂ (p.voltageRate (V₂ t) (N₂ t) + σ t * (V₁ t - V₂ t)) s t ∧
    HasDerivWithinAt N₂ (p.gateRate (V₂ t) (N₂ t)) s t ∧
    HasDerivWithinAt σ (2 * γ * (V₁ t - V₂ t) ^ 2) s t

/-- Defining equality for `ODE.MorrisLecarParams.IsAdaptiveSyncSolOn`. -/
theorem isAdaptiveSyncSolOn_def (p : MorrisLecarParams) (γ : ℝ) (s : Set ℝ)
    (V₁ N₁ V₂ N₂ σ : ℝ → ℝ) :
    p.IsAdaptiveSyncSolOn γ s V₁ N₁ V₂ N₂ σ =
      (∀ t ∈ s,
        HasDerivWithinAt V₁ (p.voltageRate (V₁ t) (N₁ t) + σ t * (V₂ t - V₁ t)) s t ∧
        HasDerivWithinAt N₁ (p.gateRate (V₁ t) (N₁ t)) s t ∧
        HasDerivWithinAt V₂ (p.voltageRate (V₂ t) (N₂ t) + σ t * (V₁ t - V₂ t)) s t ∧
        HasDerivWithinAt N₂ (p.gateRate (V₂ t) (N₂ t)) s t ∧
        HasDerivWithinAt σ (2 * γ * (V₁ t - V₂ t) ^ 2) s t) := rfl

@[simp, grind =]
theorem isAdaptiveSyncSolOn_iff {p : MorrisLecarParams} {γ : ℝ} {s : Set ℝ}
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} :
    p.IsAdaptiveSyncSolOn γ s V₁ N₁ V₂ N₂ σ ↔
      ∀ t ∈ s,
        HasDerivWithinAt V₁ (p.voltageRate (V₁ t) (N₁ t) + σ t * (V₂ t - V₁ t)) s t ∧
        HasDerivWithinAt N₁ (p.gateRate (V₁ t) (N₁ t)) s t ∧
        HasDerivWithinAt V₂ (p.voltageRate (V₂ t) (N₂ t) + σ t * (V₁ t - V₂ t)) s t ∧
        HasDerivWithinAt N₂ (p.gateRate (V₂ t) (N₂ t)) s t ∧
        HasDerivWithinAt σ (2 * γ * (V₁ t - V₂ t) ^ 2) s t := Iff.rfl

/-- Every closed-loop adaptive synchronization trajectory satisfies the coupled two-neuron
equations with its coupling trajectory `σ`. -/
theorem IsAdaptiveSyncSolOn.isCoupledSolOn {p : MorrisLecarParams} {γ : ℝ} {s : Set ℝ}
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (h : p.IsAdaptiveSyncSolOn γ s V₁ N₁ V₂ N₂ σ) :
    p.IsCoupledSolOn s σ V₁ N₁ V₂ N₂ :=
  fun t ht ↦
    let ⟨hV₁, hN₁, hV₂, hN₂, _⟩ := h t ht
    ⟨hV₁, hN₁, hV₂, hN₂⟩

/-- Along any closed-loop adaptive trajectory on `s`, the coupling strength `σ` has derivative
`2 * γ * (V₁ t - V₂ t) ^ 2` within `s`. -/
theorem IsAdaptiveSyncSolOn.hasDerivWithinAt_sigma {p : MorrisLecarParams} {γ : ℝ} {s : Set ℝ}
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (h : p.IsAdaptiveSyncSolOn γ s V₁ N₁ V₂ N₂ σ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt σ (2 * γ * (V₁ t - V₂ t) ^ 2) s t :=
  (h t ht).2.2.2.2

/-- Exact equivalence on `[0, ∞)` between `IsAdaptiveSyncSolOn` and `ODE.IsGlobalForwardODESol` for
`p.adaptiveField γ` on `Set.univ`. -/
theorem isAdaptiveSyncSolOn_Ici_iff_isGlobalForwardODESol (p : MorrisLecarParams) (γ : ℝ)
    (V₁ N₁ V₂ N₂ σ : ℝ → ℝ) :
    p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ ↔
      IsGlobalForwardODESol (p.adaptiveField γ) univ
        ((V₁ 0, N₁ 0), (V₂ 0, N₂ 0), σ 0)
        (fun t ↦ ((V₁ t, N₁ t), (V₂ t, N₂ t), σ t)) := by
  rw [isAdaptiveSyncSolOn_iff, isGlobalForwardODESol_iff]
  refine ⟨fun h ↦ ⟨rfl, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩,
    fun ⟨_, _, h⟩ t ht ↦ ?_⟩
  · obtain ⟨hV₁, hN₁, hV₂, hN₂, hσ⟩ := h t ht
    exact (hV₁.prodMk hN₁).prodMk ((hV₂.prodMk hN₂).prodMk hσ)
  · have hd := h t ht
    exact ⟨hd.fst.fst, hd.fst.snd, hd.snd.fst.fst, hd.snd.fst.snd, hd.snd.snd⟩

/-- Componentwise characterization of `ODE.IsGlobalForwardODESol (p.adaptiveField γ) Set.univ z₀ z`
for an arbitrary 5D curve `z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ`. -/
theorem isGlobalForwardODESol_adaptiveField_iff (p : MorrisLecarParams) (γ : ℝ)
    (z₀ : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) (z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ) :
    IsGlobalForwardODESol (p.adaptiveField γ) univ z₀ z ↔
      z 0 = z₀ ∧ p.IsAdaptiveSyncSolOn γ (Ici 0)
        (fun t ↦ (z t).1.1) (fun t ↦ (z t).1.2)
        (fun t ↦ (z t).2.1.1) (fun t ↦ (z t).2.1.2) (fun t ↦ (z t).2.2) := by
  rw [isGlobalForwardODESol_iff, isAdaptiveSyncSolOn_iff]
  refine ⟨fun ⟨h0, _, hd⟩ ↦ ⟨h0, fun t ht ↦ ?_⟩,
    fun ⟨h0, hd⟩ ↦ ⟨h0, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩⟩
  · have h := hd t ht
    exact ⟨h.fst.fst, h.fst.snd, h.snd.fst.fst, h.snd.fst.snd, h.snd.snd⟩
  · obtain ⟨hV₁, hN₁, hV₂, hN₂, hσ⟩ := hd t ht
    exact (hV₁.prodMk hN₁).prodMk ((hV₂.prodMk hN₂).prodMk hσ)

end MorrisLecarParams

/-! ## 4. Numerical Simulation Benchmark Configurations -/

/-- Benchmark Morris–Lecar parameter set used in the paper's numerical simulations:
$C = 20$, $g_{Ca} = 4$, $g_K = 8$, $g_L = 2$, $V_{Ca} = 100$, $V_K = -70$, $V_L = -50$, $I = 50$,
$\widetilde{V_1} = -1$, $\widetilde{V_2} = 15$, $\widetilde{V_3} = 10$, $\widetilde{V_4} = 14.5$,
and $\lambda = 0.1$. -/
noncomputable def benchmarkMorrisLecarParams : MorrisLecarParams where
  cap := 20
  gCa := 4
  gK := 8
  gL := 2
  vCa := 100
  vK := -70
  vL := -50
  extCurrent := 50
  v1Tilde := -1
  v2Tilde := 15
  v3Tilde := 10
  v4Tilde := 29 / 2
  lam := 1 / 10

/-- Defining equality for `ODE.benchmarkMorrisLecarParams`. -/
theorem benchmarkMorrisLecarParams_def :
    benchmarkMorrisLecarParams =
      { cap := 20, gCa := 4, gK := 8, gL := 2, vCa := 100, vK := -70, vL := -50,
        extCurrent := 50, v1Tilde := -1, v2Tilde := 15, v3Tilde := 10, v4Tilde := 29 / 2,
        lam := 1 / 10 } := rfl

/-- Single-neuron benchmark initial state $(V_0, N_0) = (-35, 0.9)$. -/
noncomputable def init1SingleState : ℝ × ℝ :=
  (-35, 9 / 10)

/-- Defining equality for `ODE.init1SingleState`. -/
theorem init1SingleState_def : init1SingleState = (-35, 9 / 10) := rfl

/-- Adaptive coupled-system benchmark initial state
$((V_{10}, N_{10}), (V_{20}, N_{20}), \sigma_0) = ((-35, 0.9), (10, 3), -1)$. -/
noncomputable def init2AdaptiveState : (ℝ × ℝ) × (ℝ × ℝ) × ℝ :=
  ((-35, 9 / 10), ((10, 3), -1))

/-- Defining equality for `ODE.init2AdaptiveState`. -/
theorem init2AdaptiveState_def :
    init2AdaptiveState = ((-35, 9 / 10), ((10, 3), -1)) := rfl

/-- Adaptive speed-gradient gain $\gamma = 0.5$ used in the coupled benchmark simulation. -/
noncomputable def init2Gamma : ℝ :=
  1 / 2

/-- Defining equality for `ODE.init2Gamma`. -/
theorem init2Gamma_def : init2Gamma = 1 / 2 := rfl

/-- The simulation parameter vector `benchmarkMorrisLecarParams` satisfies all biophysical
admissibility conditions `IsPhysical`. -/
theorem benchmarkMorrisLecarParams_isPhysical : benchmarkMorrisLecarParams.IsPhysical := by
  rw [MorrisLecarParams.isPhysical_iff, benchmarkMorrisLecarParams_def]
  norm_num

/-- The benchmark adaptation gain `init2Gamma = 1 / 2` is strictly positive. -/
theorem init2Gamma_pos : 0 < init2Gamma := by
  rw [init2Gamma_def]
  norm_num

/-- In the coupled benchmark initial condition `init2AdaptiveState`, the two initial membrane
potentials $V_{10} = -35$ and $V_{20} = 10$ are distinct. -/
theorem init2_voltage_ne : init2AdaptiveState.1.1 ≠ init2AdaptiveState.2.1.1 := by
  rw [init2AdaptiveState_def]
  norm_num

end Papers.arxiv_2311_06955
