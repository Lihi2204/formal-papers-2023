module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Denis Vettoretti, Adolfo Anta, and
Florian Dörfler, "Grid-Forming Hybrid Angle Control: Behavior, Stability, Variants and
Verification", arXiv:2307.09398, https://arxiv.org/abs/2307.09398. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Grid-Connected Converter Dynamics and Hybrid Angle Control

This module formalizes the physical two-level dc-ac converter model connected to a stiff ac grid,
the proportional-integral-derivative dc energy source control, the lossless power-preserving
averaged converter model, the grid-forming hybrid angle control (HAC) law, its behavioral
connections to synchronous machines (governor droop, rotor kinetic energy, and dc-link potential
energy), and the power-invariant Clarke transformation to stationary `αβ`-coordinates.

## Main declarations

* **Balanced modulation & power-preserving averaged converter**:
  - `HybridAngleControl.modulationAbc`: balanced three-phase modulation vector `m_abc(μ, θ)`.
  - `HybridAngleControl.modulationAbc_sum_eq_zero`: zero-sequence balance of `m_abc`.
  - `HybridAngleControl.norm_sq_modulationAbc`: squared Euclidean norm `(3 / 2) * μ ^ 2`.
  - `HybridAngleControl.switchedCurrent`, `HybridAngleControl.switchedVoltageAbc`: dc-side
    switched current `m_abcᵀ i_abc` and ac-side switched voltage `v_dc m_abc`.
  - `HybridAngleControl.powerPreserving_averaged_converter`: lossless dc/ac power preservation.
* **Open-loop converter dynamics & PID dc energy source**:
  - `HybridAngleControl.pidDcCurrent`: proportional-integral-derivative dc current control law.
  - `HybridAngleControl.openLoopDcDynamics_with_pid`,
    `HybridAngleControl.pidDcDerivativeTerm_eq_capCurrent_mul`: equivalence of the derivative term
    to effective dc-link capacitance and scaled capacitor current.
  - `HybridAngleControl.IsOpenLoopConverterSol`: open-loop dc voltage and ac three-phase current
    differential equations.
* **Relative angle & Grid-Forming Hybrid Angle Control**:
  - `HybridAngleControl.hacFrequency`: hybrid angle control frequency law.
  - `HybridAngleControl.hasDerivAt_relativeAngle`: converter-grid relative angle dynamics.
  - `HybridAngleControl.sin_half_sub_eq`, `HybridAngleControl.hacFrequency_expand_sin_half_sub`:
    half-angle trigonometric expansion for implementation.
  - `HybridAngleControl.hacFrequency_sub_eq_reduced_of_vDc_eq`,
    `HybridAngleControl.reducedAngleDeriv_neg_of_gt`,
    `HybridAngleControl.reducedAngleDeriv_pos_of_lt`: reduced synchronizing angle dynamics under
    regulated dc voltage.
* **Pure dc / pure ac regulation & synchronous machine behavioral analogies**:
  - `HybridAngleControl.pureDc_hacFrequency`,
    `HybridAngleControl.tendsto_vDc_iff_tendsto_freq_pureDc`: pure dc matching regulation.
  - `HybridAngleControl.pureAc_hacFrequency_droop_hasDerivAt`,
    `HybridAngleControl.pureAc_hacFrequency_droop_error_le`: pure ac droop linearization and cubic
    approximation error bound.
  - `HybridAngleControl.governor_iff_droop`: equivalence of turbine governor and droop control.
  - `HybridAngleControl.kineticEnergy`, `HybridAngleControl.hasDerivAt_kineticEnergy`,
    `HybridAngleControl.kineticEnergy_deriv_pos_iff`,
    `HybridAngleControl.kineticEnergy_deriv_neg_iff`: rotor kinetic energy balance and sign laws.
  - `HybridAngleControl.dcPotentialEnergy`, `HybridAngleControl.hasDerivAt_dcPotentialEnergy`,
    `HybridAngleControl.dcPotentialEnergy_power_balance`,
    `HybridAngleControl.dcPotentialEnergy_deriv_pos_iff`,
    `HybridAngleControl.dcPotentialEnergy_deriv_neg_iff`: dc-link potential energy balance and sign
    laws.
* **Power-invariant Clarke transformation**:
  - `HybridAngleControl.clarkeMap`: power-invariant Clarke linear map from `abc` to `αβ`.
  - `HybridAngleControl.clarkeMap_inner_eq_of_balanced`: inner-product invariance on balanced
    three-phase signals.
  - `HybridAngleControl.clarkeMap_modulationAbc`: `αβ`-representation of the balanced modulation
    vector.
  - `HybridAngleControl.clarkeMap_openLoop_ac_dynamics`,
    `HybridAngleControl.switchedCurrent_eq_clarke_inner`: transformation of the open-loop ac
    dynamics and switched current into stationary `αβ`-coordinates.

## Source correspondence

Formalizes Section 2 (`TSG-sec: stiff grid`, equations `TSG-eq:1a`, `TSG-eq:1b`, `TSG-eq:2`,
`TSG-eq:3`, `TSG-eq:4`, `TSG-eq:5a`, `TSG-eq:5b`, `TSG-eq:6`, `TSG-eq:7`,
`TSG-eq:droop control`, `TSG-eq:governor`, `TSG-eq: inverse governor`, and
`TSG-subsec:implementation`) and the Clarke transformation step of Section 3.1
(`TSG-eq:alphabeta-model`) of `arXiv:2307.09398`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HybridAngleControl

open Filter Topology
open scoped InnerProductSpace

/-! ### Balanced Three-Phase Modulation and Averaged Converter Model -/

/-- Balanced three-phase converter modulation vector with magnitude `μ` and phase angle `θ`. -/
noncomputable def modulationAbc (μ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ * Real.cos θ, μ * Real.cos (θ + 2 * Real.pi / 3),
    μ * Real.cos (θ - 2 * Real.pi / 3)]

/-- Definitional equation for `modulationAbc`. -/
theorem modulationAbc_def (μ θ : ℝ) :
    modulationAbc μ θ =
      WithLp.toLp 2 ![μ * Real.cos θ, μ * Real.cos (θ + 2 * Real.pi / 3),
        μ * Real.cos (θ - 2 * Real.pi / 3)] :=
  rfl

@[simp]
theorem modulationAbc_zero (μ θ : ℝ) : modulationAbc μ θ 0 = μ * Real.cos θ :=
  rfl

@[simp]
theorem modulationAbc_one (μ θ : ℝ) :
    modulationAbc μ θ 1 = μ * Real.cos (θ + 2 * Real.pi / 3) :=
  rfl

@[simp]
theorem modulationAbc_two (μ θ : ℝ) :
    modulationAbc μ θ 2 = μ * Real.cos (θ - 2 * Real.pi / 3) :=
  rfl

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three_eq : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The three phase components of `modulationAbc μ θ` sum to zero. -/
theorem modulationAbc_sum_eq_zero (μ θ : ℝ) :
    modulationAbc μ θ 0 + modulationAbc μ θ 1 + modulationAbc μ θ 2 = 0 := by
  simp only [modulationAbc_zero, modulationAbc_one, modulationAbc_two,
    Real.cos_add, Real.cos_sub, cos_two_pi_div_three_eq]
  ring

/-- The squared Euclidean norm of `modulationAbc μ θ` equals `(3 / 2) * μ ^ 2`. -/
theorem norm_sq_modulationAbc (μ θ : ℝ) : ‖modulationAbc μ θ‖ ^ 2 = (3 / 2 : ℝ) * μ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    modulationAbc_zero, modulationAbc_one, modulationAbc_two,
    Real.cos_add, Real.cos_sub, cos_two_pi_div_three_eq, sin_two_pi_div_three_eq]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (μ * Real.cos θ) ^ 2 +
        (μ * (Real.cos θ * -(1 / 2) - Real.sin θ * (Real.sqrt 3 / 2))) ^ 2 +
        (μ * (Real.cos θ * -(1 / 2) + Real.sin θ * (Real.sqrt 3 / 2))) ^ 2
      = (3 / 2 : ℝ) * μ ^ 2 * Real.cos θ ^ 2 +
          (1 / 2 : ℝ) * μ ^ 2 * Real.sin θ ^ 2 * Real.sqrt 3 ^ 2 := by ring
    _ = (3 / 2 : ℝ) * μ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        rw [hsq3]
        ring
    _ = (3 / 2 : ℝ) * μ ^ 2 := by
        rw [Real.cos_sq_add_sin_sq]
        ring

/-- DC-side switched current `i_s = m_abcᵀ i_abc` in the averaged converter model. -/
noncomputable def switchedCurrent (m iAbc : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪m, iAbc⟫_ℝ

/-- Definitional equation for `switchedCurrent`. -/
theorem switchedCurrent_def (m iAbc : EuclideanSpace ℝ (Fin 3)) :
    switchedCurrent m iAbc = ⟪m, iAbc⟫_ℝ :=
  rfl

/-- AC-side switched voltage `v_s,abc = v_dc m_abc` in the averaged converter model. -/
noncomputable def switchedVoltageAbc (vDc : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vDc • m

/-- Definitional equation for `switchedVoltageAbc`. -/
theorem switchedVoltageAbc_def (vDc : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    switchedVoltageAbc vDc m = vDc • m :=
  rfl

@[simp]
theorem switchedVoltageAbc_apply (vDc : ℝ) (m : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    switchedVoltageAbc vDc m k = vDc * m k :=
  rfl

/-- Lossless power-preservation identity `v_dc * i_s = ⟨v_s,abc, i_abc⟩` of the averaged converter
model. -/
theorem powerPreserving_averaged_converter (vDc : ℝ) (m iAbc : EuclideanSpace ℝ (Fin 3)) :
    vDc * switchedCurrent m iAbc = ⟪switchedVoltageAbc vDc m, iAbc⟫_ℝ := by
  rw [switchedCurrent_def, switchedVoltageAbc_def, real_inner_smul_left]

/-! ### Open-Loop Converter Dynamics and PID DC Energy Source Control -/

/-- Proportional-integral-derivative dc energy source current control law. -/
noncomputable def pidDcCurrent (kP kI kD vDcRef : ℝ) (vDc vDcDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  -kP * (vDc t - vDcRef) - kI * (∫ τ in (0 : ℝ)..t, (vDc τ - vDcRef)) - kD * vDcDot t

/-- Definitional equation for `pidDcCurrent`. -/
theorem pidDcCurrent_def (kP kI kD vDcRef : ℝ) (vDc vDcDot : ℝ → ℝ) (t : ℝ) :
    pidDcCurrent kP kI kD vDcRef vDc vDcDot t =
      -kP * (vDc t - vDcRef) - kI * (∫ τ in (0 : ℝ)..t, (vDc τ - vDcRef)) - kD * vDcDot t :=
  rfl

/-- Substituting the PID dc current control law into the open-loop dc voltage equation adds the
derivative gain `kD` to the effective dc-link capacitance `cDc`. -/
theorem openLoopDcDynamics_with_pid {cDc gDc kP kI kD vDcRef t : ℝ}
    {vDc vDcDot iS : ℝ → ℝ}
    (hDc : cDc * vDcDot t =
      pidDcCurrent kP kI kD vDcRef vDc vDcDot t - gDc * vDc t - iS t) :
    (cDc + kD) * vDcDot t =
      -kP * (vDc t - vDcRef) - kI * (∫ τ in (0 : ℝ)..t, (vDc τ - vDcRef)) -
        gDc * vDc t - iS t := by
  rw [pidDcCurrent_def] at hDc
  linarith

/-- For nonzero dc-link capacitance `cDc`, the PID derivative term equals the scaled dc-link
capacitor current `(kD / cDc) * (cDc * vDcDot t)`. -/
theorem pidDcDerivativeTerm_eq_capCurrent_mul {cDc kD : ℝ} (hcDc : cDc ≠ 0)
    (vDcDot : ℝ → ℝ) (t : ℝ) :
    kD * vDcDot t = (kD / cDc) * (cDc * vDcDot t) := by
  field_simp [hcDc]

/-- Predicate expressing that `(vDc, iAbc)` satisfies the open-loop dc voltage and ac three-phase
current converter differential equations at time `t`. -/
def IsOpenLoopConverterSol (cDc gDc L R : ℝ) (iDc : ℝ → ℝ)
    (m vGAbc : ℝ → EuclideanSpace ℝ (Fin 3))
    (vDc : ℝ → ℝ) (iAbc : ℝ → EuclideanSpace ℝ (Fin 3))
    (vDcDot : ℝ) (iAbcDot : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  HasDerivAt vDc vDcDot t ∧
    HasDerivAt iAbc iAbcDot t ∧
    cDc * vDcDot = iDc t - gDc * vDc t - switchedCurrent (m t) (iAbc t) ∧
    L • iAbcDot = switchedVoltageAbc (vDc t) (m t) - R • iAbc t - vGAbc t

/-- Definitional characterization of `IsOpenLoopConverterSol`. -/
theorem isOpenLoopConverterSol_def (cDc gDc L R : ℝ) (iDc : ℝ → ℝ)
    (m vGAbc : ℝ → EuclideanSpace ℝ (Fin 3))
    (vDc : ℝ → ℝ) (iAbc : ℝ → EuclideanSpace ℝ (Fin 3))
    (vDcDot : ℝ) (iAbcDot : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    IsOpenLoopConverterSol cDc gDc L R iDc m vGAbc vDc iAbc vDcDot iAbcDot t ↔
      HasDerivAt vDc vDcDot t ∧
      HasDerivAt iAbc iAbcDot t ∧
      cDc * vDcDot = iDc t - gDc * vDc t - switchedCurrent (m t) (iAbc t) ∧
      L • iAbcDot = switchedVoltageAbc (vDc t) (m t) - R • iAbc t - vGAbc t :=
  Iff.rfl

/-! ### Relative Angle and Grid-Forming Hybrid Angle Control -/

/-- Grid-forming hybrid angle control (HAC) converter angular frequency law. -/
noncomputable def hacFrequency (ω₀ kDc kAc vDcRef δRef vDc δ : ℝ) : ℝ :=
  ω₀ + kDc * (vDc - vDcRef) - kAc * Real.sin ((δ - δRef) / 2)

/-- Definitional equation for `hacFrequency`. -/
theorem hacFrequency_def (ω₀ kDc kAc vDcRef δRef vDc δ : ℝ) :
    hacFrequency ω₀ kDc kAc vDcRef δRef vDc δ =
      ω₀ + kDc * (vDc - vDcRef) - kAc * Real.sin ((δ - δRef) / 2) :=
  rfl

/-- Time derivative of the converter-grid relative angle `δ(t) = θ(t) - θ_g(t)` under a stiff grid
with constant angular frequency `ω₀`. -/
theorem hasDerivAt_relativeAngle {θ θg ω : ℝ → ℝ} {ω₀ t : ℝ}
    (hθ : HasDerivAt θ (ω t) t) (hθg : HasDerivAt θg ω₀ t) :
    HasDerivAt (fun s ↦ θ s - θg s) (ω t - ω₀) t :=
  hθ.sub hθg

/-- Half-angle difference identity used in implementing the ac synchronization term of HAC. -/
theorem sin_half_sub_eq (δ δRef : ℝ) :
    Real.sin ((δ - δRef) / 2) =
      Real.sin (δ / 2) * Real.cos (δRef / 2) - Real.cos (δ / 2) * Real.sin (δRef / 2) := by
  rw [sub_div, Real.sin_sub]

/-- Expanded implementation form of `hacFrequency` separating the relative angle `δ` and reference
angle `δRef`. -/
theorem hacFrequency_expand_sin_half_sub (ω₀ kDc kAc vDcRef δRef vDc δ : ℝ) :
    hacFrequency ω₀ kDc kAc vDcRef δRef vDc δ =
      ω₀ + kDc * (vDc - vDcRef) -
        kAc * (Real.sin (δ / 2) * Real.cos (δRef / 2) -
          Real.cos (δ / 2) * Real.sin (δRef / 2)) := by
  rw [hacFrequency_def, sin_half_sub_eq]

/-- When the dc voltage equals its reference `vDcRef`, the HAC frequency deviation reduces to the
pure ac synchronization term `-kAc * sin ((δ - δRef) / 2)`. -/
theorem hacFrequency_sub_eq_reduced_of_vDc_eq (ω₀ kDc kAc vDcRef δRef δ : ℝ) :
    hacFrequency ω₀ kDc kAc vDcRef δRef vDcRef δ - ω₀ =
      -kAc * Real.sin ((δ - δRef) / 2) := by
  rw [hacFrequency_def]
  ring

/-- For `0 < kAc`, when `0 < δ - δRef < 2π`, the reduced relative angle drift is strictly
negative. -/
theorem reducedAngleDeriv_neg_of_gt {kAc δ δRef : ℝ} (hkAc : 0 < kAc)
    (hlo : 0 < δ - δRef) (hhi : δ - δRef < 2 * Real.pi) :
    -kAc * Real.sin ((δ - δRef) / 2) < 0 := by
  have hsin : 0 < Real.sin ((δ - δRef) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  nlinarith

/-- For `0 < kAc`, when `-2π < δ - δRef < 0`, the reduced relative angle drift is strictly
positive. -/
theorem reducedAngleDeriv_pos_of_lt {kAc δ δRef : ℝ} (hkAc : 0 < kAc)
    (hlo : -(2 * Real.pi) < δ - δRef) (hhi : δ - δRef < 0) :
    0 < -kAc * Real.sin ((δ - δRef) / 2) := by
  have hsin : Real.sin ((δ - δRef) / 2) < 0 := by
    have hpos : 0 < Real.sin (-((δ - δRef) / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  nlinarith

/-! ### Pure DC / Pure AC Regulation and Synchronous Machine Analogies -/

/-- Under pure dc feedback (`kAc = 0`), the HAC frequency deviation is proportional to the dc
voltage deviation. -/
theorem pureDc_hacFrequency (ω₀ kDc vDcRef δRef vDc δ : ℝ) :
    hacFrequency ω₀ kDc 0 vDcRef δRef vDc δ - ω₀ = kDc * (vDc - vDcRef) := by
  rw [hacFrequency_def]
  ring

/-- Under pure dc feedback with `kDc ≠ 0`, frequency convergence to `ω₀` along any filter `l` is
equivalent to dc voltage convergence to `vDcRef`. -/
theorem tendsto_vDc_iff_tendsto_freq_pureDc {α : Type*} {l : Filter α}
    {ω₀ kDc vDcRef : ℝ} (hkDc : kDc ≠ 0) (vDc δ : α → ℝ) (δRef : ℝ) :
    Tendsto (fun t ↦ hacFrequency ω₀ kDc 0 vDcRef δRef (vDc t) (δ t)) l (𝓝 ω₀) ↔
      Tendsto vDc l (𝓝 vDcRef) := by
  have hfn : (fun t ↦ hacFrequency ω₀ kDc 0 vDcRef δRef (vDc t) (δ t)) =
      (fun t ↦ ω₀ + kDc * (vDc t - vDcRef)) := by
    ext t
    rw [hacFrequency_def]
    ring
  rw [hfn]
  constructor
  · intro h
    have h1 : Tendsto (fun t ↦ (ω₀ + kDc * (vDc t - vDcRef)) - ω₀) l (𝓝 (ω₀ - ω₀)) :=
      h.sub tendsto_const_nhds
    have h2 : Tendsto (fun t ↦ kDc⁻¹ * (kDc * (vDc t - vDcRef))) l (𝓝 (kDc⁻¹ * 0)) := by
      simpa only [add_sub_cancel_left, sub_self] using h1.const_mul kDc⁻¹
    have h3 : Tendsto (fun t ↦ vDc t - vDcRef) l (𝓝 0) := by
      simpa only [inv_mul_cancel_left₀ hkDc, mul_zero] using h2
    have h4 : Tendsto (fun t ↦ (vDc t - vDcRef) + vDcRef) l (𝓝 (0 + vDcRef)) :=
      h3.add tendsto_const_nhds
    simpa only [sub_add_cancel, zero_add] using h4
  · intro h
    have h1 : Tendsto (fun t ↦ ω₀ + kDc * (vDc t - vDcRef)) l (𝓝 (ω₀ + kDc * (vDcRef - vDcRef))) :=
      tendsto_const_nhds.add ((h.sub tendsto_const_nhds).const_mul kDc)
    simpa only [sub_self, mul_zero, add_zero] using h1

private lemma abs_sin_sub_le_cube_div_six (u : ℝ) : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
  rw [abs_sub_comm]
  exact Real.abs_sub_sin_le u

/-- Under pure ac feedback (`kDc = 0`) and linear power-angle relation
`δ(p) = δRef + kDeltaP * (p - pRef)`, the derivative of the HAC frequency with respect to active
power at `pRef` equals the droop slope `-(kAc * kDeltaP / 2)`. -/
theorem pureAc_hacFrequency_droop_hasDerivAt (ω₀ kAc vDcRef δRef vDc kDeltaP pRef : ℝ) :
    HasDerivAt
      (fun p ↦ hacFrequency ω₀ 0 kAc vDcRef δRef vDc (δRef + kDeltaP * (p - pRef)))
      (-(kAc * kDeltaP / 2)) pRef := by
  have harg : HasDerivAt (fun p ↦ (δRef + kDeltaP * (p - pRef) - δRef) / 2)
      (kDeltaP / 2) pRef := by
    have hlin : HasDerivAt (fun p ↦ kDeltaP * (p - pRef)) kDeltaP pRef := by
      simpa only [mul_one] using ((hasDerivAt_id' pRef).sub_const pRef).const_mul kDeltaP
    have hdiv : HasDerivAt (fun p ↦ (kDeltaP * (p - pRef)) / 2) (kDeltaP / 2) pRef :=
      hlin.div_const 2
    convert hdiv using 1
    ext p
    ring
  have hsin : HasDerivAt
      (fun p ↦ Real.sin ((δRef + kDeltaP * (p - pRef) - δRef) / 2))
      (Real.cos ((δRef + kDeltaP * (pRef - pRef) - δRef) / 2) * (kDeltaP / 2)) pRef :=
    harg.sin
  have hfull : HasDerivAt
      (fun p ↦ ω₀ + 0 * (vDc - vDcRef) -
        kAc * Real.sin ((δRef + kDeltaP * (p - pRef) - δRef) / 2))
      (0 - kAc * (Real.cos ((δRef + kDeltaP * (pRef - pRef) - δRef) / 2) * (kDeltaP / 2)))
      pRef :=
    (hasDerivAt_const pRef (ω₀ + 0 * (vDc - vDcRef))).sub (hsin.const_mul kAc)
  have hval : (0 - kAc * (Real.cos ((δRef + kDeltaP * (pRef - pRef) - δRef) / 2) *
      (kDeltaP / 2))) = -(kAc * kDeltaP / 2) := by
    have hz : (δRef + kDeltaP * (pRef - pRef) - δRef) / 2 = 0 := by ring
    rw [hz, Real.cos_zero]
    ring
  rw [hval] at hfull
  convert hfull using 1
  ext p
  rw [hacFrequency_def]

/-- Cubic error bound between pure ac HAC frequency and its linear power-frequency droop
approximation. -/
theorem pureAc_hacFrequency_droop_error_le (ω₀ kAc vDcRef δRef vDc kDeltaP pRef p : ℝ) :
    |hacFrequency ω₀ 0 kAc vDcRef δRef vDc (δRef + kDeltaP * (p - pRef)) -
      (ω₀ - (kAc * kDeltaP / 2) * (p - pRef))| ≤
      |kAc| * |kDeltaP * (p - pRef)| ^ 3 / 48 := by
  set u : ℝ := kDeltaP * (p - pRef) / 2 with hu_def
  have hsub : hacFrequency ω₀ 0 kAc vDcRef δRef vDc (δRef + kDeltaP * (p - pRef)) -
      (ω₀ - (kAc * kDeltaP / 2) * (p - pRef)) = -kAc * (Real.sin u - u) := by
    rw [hacFrequency_def]
    have harg : (δRef + kDeltaP * (p - pRef) - δRef) / 2 = u := by
      rw [hu_def]
      ring
    rw [harg, hu_def]
    ring
  rw [hsub, abs_mul, abs_neg]
  calc |kAc| * |Real.sin u - u|
      ≤ |kAc| * (|u| ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (abs_sin_sub_le_cube_div_six u) (abs_nonneg kAc)
    _ = |kAc| * |kDeltaP * (p - pRef)| ^ 3 / 48 := by
        rw [hu_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring

/-- Algebraic equivalence between the turbine governor relation and the inverse droop control
relation for nonzero governor gain `kOmegaP`. -/
theorem governor_iff_droop {pM pMRef kOmegaP ωM ωMRef : ℝ} (hk : kOmegaP ≠ 0) :
    pM = pMRef - kOmegaP * (ωM - ωMRef) ↔
      ωM = ωMRef - (1 / kOmegaP) * (pM - pMRef) := by
  constructor
  · intro h
    have h1 : kOmegaP * (ωM - ωMRef) = -(pM - pMRef) := by linarith
    have h2 : ωM - ωMRef = -(1 / kOmegaP) * (pM - pMRef) := by
      field_simp [hk]
      linarith
    linarith
  · intro h
    have h1 : kOmegaP * (ωM - ωMRef) = -(pM - pMRef) := by
      have h2 : ωM - ωMRef = -(1 / kOmegaP) * (pM - pMRef) := by linarith
      rw [h2]
      field_simp [hk]
    linarith

/-- Rotor kinetic energy `E_k = (1 / 2) * J * ω ^ 2` of a synchronous machine. -/
noncomputable def kineticEnergy (J ω : ℝ) : ℝ :=
  (1 / 2 : ℝ) * J * ω ^ 2

/-- Definitional equation for `kineticEnergy`. -/
theorem kineticEnergy_def (J ω : ℝ) : kineticEnergy J ω = (1 / 2 : ℝ) * J * ω ^ 2 :=
  rfl

/-- Time derivative of the rotor kinetic energy along a frequency trajectory `ω`. -/
theorem hasDerivAt_kineticEnergy {J ωDot t : ℝ} {ω : ℝ → ℝ} (hω : HasDerivAt ω ωDot t) :
    HasDerivAt (fun s ↦ kineticEnergy J (ω s)) (J * ω t * ωDot) t := by
  have hsq : HasDerivAt (fun s ↦ ω s ^ 2) (2 * ω t ^ (2 - 1) * ωDot) t := hω.pow 2
  have hmul : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * J * ω s ^ 2)
      ((1 / 2 : ℝ) * J * (2 * ω t ^ (2 - 1) * ωDot)) t :=
    hsq.const_mul ((1 / 2 : ℝ) * J)
  have hval : (1 / 2 : ℝ) * J * (2 * ω t ^ (2 - 1) * ωDot) = J * ω t * ωDot := by
    norm_num
    ring
  rw [hval] at hmul
  exact hmul

/-- For positive inertia `J` and positive angular frequency `ω`, the kinetic energy increases
strictly if and only if the angular frequency increases strictly. -/
theorem kineticEnergy_deriv_pos_iff {J ω ωDot : ℝ} (hJ : 0 < J) (hω : 0 < ω) :
    0 < J * ω * ωDot ↔ 0 < ωDot := by
  have hJω : 0 < J * ω := mul_pos hJ hω
  exact mul_pos_iff_of_pos_left hJω

/-- For positive inertia `J` and positive angular frequency `ω`, the kinetic energy decreases
strictly if and only if the angular frequency decreases strictly. -/
theorem kineticEnergy_deriv_neg_iff {J ω ωDot : ℝ} (hJ : 0 < J) (hω : 0 < ω) :
    J * ω * ωDot < 0 ↔ ωDot < 0 := by
  have hJω : 0 < J * ω := mul_pos hJ hω
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_neg_of_pos_of_neg hJω h

/-- Potential energy `E_p = (1 / 2) * C_dc * v_dc ^ 2` stored in the converter dc-link
capacitor. -/
noncomputable def dcPotentialEnergy (cDc vDc : ℝ) : ℝ :=
  (1 / 2 : ℝ) * cDc * vDc ^ 2

/-- Definitional equation for `dcPotentialEnergy`. -/
theorem dcPotentialEnergy_def (cDc vDc : ℝ) :
    dcPotentialEnergy cDc vDc = (1 / 2 : ℝ) * cDc * vDc ^ 2 :=
  rfl

/-- Time derivative of the dc-link potential energy along a voltage trajectory `vDc`. -/
theorem hasDerivAt_dcPotentialEnergy {cDc vDcDot t : ℝ} {vDc : ℝ → ℝ}
    (hv : HasDerivAt vDc vDcDot t) :
    HasDerivAt (fun s ↦ dcPotentialEnergy cDc (vDc s)) (cDc * vDc t * vDcDot) t := by
  have hsq : HasDerivAt (fun s ↦ vDc s ^ 2) (2 * vDc t ^ (2 - 1) * vDcDot) t := hv.pow 2
  have hmul : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * cDc * vDc s ^ 2)
      ((1 / 2 : ℝ) * cDc * (2 * vDc t ^ (2 - 1) * vDcDot)) t :=
    hsq.const_mul ((1 / 2 : ℝ) * cDc)
  have hval : (1 / 2 : ℝ) * cDc * (2 * vDc t ^ (2 - 1) * vDcDot) = cDc * vDc t * vDcDot := by
    norm_num
    ring
  rw [hval] at hmul
  exact hmul

/-- DC-link potential energy power balance linking the open-loop dc voltage equation and the
lossless power-preserving averaged converter model:
`dE_p/dt = v_dc * (i_dc - G_dc v_dc) - ⟨v_s,abc, i_abc⟩`. -/
theorem dcPotentialEnergy_power_balance {cDc gDc iDc vDc vDcDot : ℝ}
    {m iAbc : EuclideanSpace ℝ (Fin 3)}
    (hDc : cDc * vDcDot = iDc - gDc * vDc - switchedCurrent m iAbc) :
    cDc * vDc * vDcDot =
      vDc * (iDc - gDc * vDc) - ⟪switchedVoltageAbc vDc m, iAbc⟫_ℝ := by
  rw [← powerPreserving_averaged_converter vDc m iAbc]
  calc cDc * vDc * vDcDot
      = vDc * (cDc * vDcDot) := by ring
    _ = vDc * (iDc - gDc * vDc - switchedCurrent m iAbc) := by rw [hDc]
    _ = vDc * (iDc - gDc * vDc) - vDc * switchedCurrent m iAbc := by ring

/-- For positive dc-link capacitance `cDc` and positive dc voltage `vDc`, the dc-link potential
energy increases strictly if and only if `vDc` increases strictly. -/
theorem dcPotentialEnergy_deriv_pos_iff {cDc vDc vDcDot : ℝ} (hcDc : 0 < cDc) (hv : 0 < vDc) :
    0 < cDc * vDc * vDcDot ↔ 0 < vDcDot := by
  have hcv : 0 < cDc * vDc := mul_pos hcDc hv
  exact mul_pos_iff_of_pos_left hcv

/-- For positive dc-link capacitance `cDc` and positive dc voltage `vDc`, the dc-link potential
energy decreases strictly if and only if `vDc` decreases strictly. -/
theorem dcPotentialEnergy_deriv_neg_iff {cDc vDc vDcDot : ℝ} (hcDc : 0 < cDc) (hv : 0 < vDc) :
    cDc * vDc * vDcDot < 0 ↔ vDcDot < 0 := by
  have hcv : 0 < cDc * vDc := mul_pos hcDc hv
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_neg_of_pos_of_neg hcv h

/-! ### Power-Invariant Clarke Transformation -/

/-- Power-invariant Clarke transformation mapping three-phase `abc` signals to stationary `αβ`
coordinates. -/
noncomputable def clarkeMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![Real.sqrt (2 / 3) * (x 0 - x 1 / 2 - x 2 / 2),
      Real.sqrt (2 / 3) * (-Real.sqrt 3 / 2 * x 1 + Real.sqrt 3 / 2 * x 2)]
  map_add' x y := by
    ext k
    fin_cases k <;> simp <;> ring
  map_smul' c x := by
    ext k
    fin_cases k <;> simp <;> ring
  cont := by
    let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun x := WithLp.toLp 2
          ![Real.sqrt (2 / 3) * (x 0 - x 1 / 2 - x 2 / 2),
            Real.sqrt (2 / 3) * (-Real.sqrt 3 / 2 * x 1 + Real.sqrt 3 / 2 * x 2)]
        map_add' x y := by
          ext k
          fin_cases k <;> simp <;> ring
        map_smul' c x := by
          ext k
          fin_cases k <;> simp <;> ring }
    exact LinearMap.continuous_of_finiteDimensional f

/-- Definitional equation for `clarkeMap`. -/
theorem clarkeMap_def (x : EuclideanSpace ℝ (Fin 3)) :
    clarkeMap x = WithLp.toLp 2
      ![Real.sqrt (2 / 3) * (x 0 - x 1 / 2 - x 2 / 2),
        Real.sqrt (2 / 3) * (-Real.sqrt 3 / 2 * x 1 + Real.sqrt 3 / 2 * x 2)] :=
  rfl

/-- Definitional formula for the `α` (0th) coordinate of `clarkeMap x`. -/
@[simp]
theorem clarkeMap_zero (x : EuclideanSpace ℝ (Fin 3)) :
    clarkeMap x 0 = Real.sqrt (2 / 3) * (x 0 - x 1 / 2 - x 2 / 2) :=
  rfl

/-- Definitional formula for the `β` (1st) coordinate of `clarkeMap x`. -/
@[simp]
theorem clarkeMap_one (x : EuclideanSpace ℝ (Fin 3)) :
    clarkeMap x 1 = Real.sqrt (2 / 3) * (-Real.sqrt 3 / 2 * x 1 + Real.sqrt 3 / 2 * x 2) :=
  rfl

/-- Power-invariance of the Clarke transformation: `clarkeMap` preserves the Euclidean inner
product on balanced three-phase vectors (zero-sequence sum equal to zero). -/
theorem clarkeMap_inner_eq_of_balanced {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 + x 1 + x 2 = 0) (hy : y 0 + y 1 + y 2 = 0) :
    ⟪clarkeMap x, clarkeMap y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, clarkeMap_zero, clarkeMap_one]
  have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx0 : x 0 = -(x 1 + x 2) := by linarith
  have hy0 : y 0 = -(y 1 + y 2) := by linarith
  rw [hx0, hy0]
  calc Real.sqrt (2 / 3) * (-(y 1 + y 2) - y 1 / 2 - y 2 / 2) *
          (Real.sqrt (2 / 3) * (-(x 1 + x 2) - x 1 / 2 - x 2 / 2)) +
        Real.sqrt (2 / 3) * (-Real.sqrt 3 / 2 * y 1 + Real.sqrt 3 / 2 * y 2) *
          (Real.sqrt (2 / 3) * (-Real.sqrt 3 / 2 * x 1 + Real.sqrt 3 / 2 * x 2))
      = Real.sqrt (2 / 3) ^ 2 *
          ((-(y 1 + y 2) - y 1 / 2 - y 2 / 2) * (-(x 1 + x 2) - x 1 / 2 - x 2 / 2) +
            Real.sqrt 3 ^ 2 * ((y 2 - y 1) / 2) * ((x 2 - x 1) / 2)) := by ring
    _ = -(y 1 + y 2) * -(x 1 + x 2) + y 1 * x 1 + y 2 * x 2 := by
        rw [hsq23, hsq3]
        ring

/-- The Clarke image of `modulationAbc μ θ` is `√(3 / 2) * μ * (cos θ, sin θ)`. -/
theorem clarkeMap_modulationAbc (μ θ : ℝ) :
    clarkeMap (modulationAbc μ θ) 0 = Real.sqrt (3 / 2) * μ * Real.cos θ ∧
      clarkeMap (modulationAbc μ θ) 1 = Real.sqrt (3 / 2) * μ * Real.sin θ := by
  have hsqrt_alpha : Real.sqrt (2 / 3) * (3 / 2 : ℝ) = Real.sqrt (3 / 2) := by
    have hpos : (0 : ℝ) ≤ Real.sqrt (2 / 3) * (3 / 2) := by positivity
    have hpos' : (0 : ℝ) ≤ Real.sqrt (3 / 2) := by positivity
    have hsq : (Real.sqrt (2 / 3) * (3 / 2)) ^ 2 = Real.sqrt (3 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hsqrt_beta : Real.sqrt (2 / 3) * (Real.sqrt 3 / 2 * (Real.sqrt 3)) =
      Real.sqrt (3 / 2) := by
    rw [show Real.sqrt 3 / 2 * Real.sqrt 3 = Real.sqrt 3 ^ 2 / 2 by ring,
      Real.sq_sqrt (by norm_num)]
    exact hsqrt_alpha
  constructor
  · simp only [clarkeMap_zero, modulationAbc_zero, modulationAbc_one, modulationAbc_two,
      Real.cos_add, Real.cos_sub, cos_two_pi_div_three_eq, sin_two_pi_div_three_eq]
    calc Real.sqrt (2 / 3) * (μ * Real.cos θ -
            μ * (Real.cos θ * -(1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) / 2 -
            μ * (Real.cos θ * -(1 / 2) + Real.sin θ * (Real.sqrt 3 / 2)) / 2)
        = (Real.sqrt (2 / 3) * (3 / 2)) * μ * Real.cos θ := by ring
      _ = Real.sqrt (3 / 2) * μ * Real.cos θ := by rw [hsqrt_alpha]
  · simp only [clarkeMap_one, modulationAbc_one, modulationAbc_two,
      Real.cos_add, Real.cos_sub, cos_two_pi_div_three_eq, sin_two_pi_div_three_eq]
    calc Real.sqrt (2 / 3) *
            (-Real.sqrt 3 / 2 *
                (μ * (Real.cos θ * -(1 / 2) - Real.sin θ * (Real.sqrt 3 / 2))) +
              Real.sqrt 3 / 2 *
                (μ * (Real.cos θ * -(1 / 2) + Real.sin θ * (Real.sqrt 3 / 2))))
        = (Real.sqrt (2 / 3) * (Real.sqrt 3 / 2 * Real.sqrt 3)) * μ * Real.sin θ := by ring
      _ = Real.sqrt (3 / 2) * μ * Real.sin θ := by rw [hsqrt_beta]

/-- Transforming the open-loop ac current dynamics by `clarkeMap` yields the stationary
`αβ`-coordinate differential equation `L • d(i_αβ)/dt = v_s,αβ - R • i_αβ - v_g,αβ`. -/
theorem clarkeMap_openLoop_ac_dynamics {L R t : ℝ} {iAbc : ℝ → EuclideanSpace ℝ (Fin 3)}
    {iDot vSAbc vGAbc : EuclideanSpace ℝ (Fin 3)}
    (hi : HasDerivAt iAbc iDot t)
    (hAc : L • iDot = vSAbc - R • iAbc t - vGAbc) :
    HasDerivAt (fun s ↦ clarkeMap (iAbc s)) (clarkeMap iDot) t ∧
      L • clarkeMap iDot = clarkeMap vSAbc - R • clarkeMap (iAbc t) - clarkeMap vGAbc := by
  constructor
  · exact clarkeMap.hasFDerivAt.comp_hasDerivAt t hi
  · rw [← map_smul, hAc, map_sub, map_sub, map_smul]

/-- For a balanced three-phase current `iAbc`, the dc-side switched current equals the inner
product of the Clarke-transformed modulation vector and current vector. -/
theorem switchedCurrent_eq_clarke_inner {μ θ : ℝ} {iAbc : EuclideanSpace ℝ (Fin 3)}
    (hbal : iAbc 0 + iAbc 1 + iAbc 2 = 0) :
    switchedCurrent (modulationAbc μ θ) iAbc =
      ⟪clarkeMap (modulationAbc μ θ), clarkeMap iAbc⟫_ℝ := by
  rw [switchedCurrent_def, clarkeMap_inner_eq_of_balanced (modulationAbc_sum_eq_zero μ θ) hbal]

end HybridAngleControl

end
