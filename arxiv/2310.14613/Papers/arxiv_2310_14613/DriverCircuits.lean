module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Borisevich, "Optimal Modulation
   Current for Gain-Switching Lasers", arXiv:2310.14613 (v1), https://arxiv.org/abs/2310.14613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hardware Circuit Implementations and Driver Efficiency

This module formalizes Sections 4.1–4.4 and the driver efficiency equation from Section 5 of
Alex Borisevich, *Optimal Modulation Current for Gain-Switching Lasers* (`arXiv:2310.14613v1`).

Specifically, it covers:
1. **Push-Pull BJT Driver (Section 4.1)**: the active-mode Ebers–Moll emitter current law and
   exponential current generation under a linear base–emitter voltage ramp.
2. **Multi-Resonant LC Network (Section 4.2)**: superposed undamped LC branch currents, their
   initial conditions, and the second-order LC oscillator equation `L * I'' + (1 / C) * I = 0`.
3. **Push-Pull Driver and Parallel Capacitor (Section 4.3)**: the inductive precharge ramp
   `I(t) = (V / L) * t` and the underdamped parallel-capacitor step response satisfying
   `L * C * I'' + (L / R) * I' + I = V / R` with `I(0) = 0` and `I'(0) = 0`.
4. **Push-Pull Driver and Saturating Inductor (Section 4.4)**: the arctangent saturating
   inductance curve `L(I)`, its monotonicity, asymptotic limits, flux-linkage integral, and
   global existence and uniqueness for `dI/dt = V / (L(I) + L_diode)`.
5. **Driver Efficiency (Section 5)**: total power conversion efficiency
   `η = P_optical / (P_driver + P_main)` and its specialization to direct drive (`P_main = 0`).

All declarations live inside `namespace Papers.arxiv_2310_14613` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2310_14613

public section

noncomputable section

/-! ### Section 4.1: Push-Pull BJT Driver -/

/-- Emitter current `I_E = I_{ES} (exp(V_{BE} / V_T) - 1)` in the active-mode Ebers–Moll
approximation (`Notes_2023.tex`, Section 4.1). -/
@[expose] def ebersMollCurrent (Ies Vt Vbe : ℝ) : ℝ :=
  Ies * (Real.exp (Vbe / Vt) - 1)

theorem ebersMollCurrent_def :
    ebersMollCurrent = fun Ies Vt Vbe => Ies * (Real.exp (Vbe / Vt) - 1) :=
  rfl

@[simp]
theorem ebersMollCurrent_apply (Ies Vt Vbe : ℝ) :
    ebersMollCurrent Ies Vt Vbe = Ies * (Real.exp (Vbe / Vt) - 1) :=
  rfl

/-- Under a linearly increasing base–emitter voltage `V_{BE}(t) = α t`, the shifted emitter
current `I_E(α t) + I_{ES}` grows purely exponentially (`Notes_2023.tex`, Section 4.1). -/
theorem ebersMoll_linear_ramp (Ies Vt α t : ℝ) :
    ebersMollCurrent Ies Vt (α * t) + Ies = Ies * Real.exp ((α / Vt) * t) := by
  simp only [ebersMollCurrent_apply]
  have hdiv : (α * t) / Vt = (α / Vt) * t := mul_div_right_comm α t Vt
  rw [hdiv]
  ring

/-- Instantaneous rate of change of the Ebers–Moll emitter current under a linear base–emitter
voltage ramp `V_{BE}(t) = α t`. -/
theorem ebersMoll_linear_ramp_hasDerivAt (Ies Vt α t : ℝ) :
    HasDerivAt (fun s => ebersMollCurrent Ies Vt (α * s))
      (Ies * (α / Vt) * Real.exp ((α / Vt) * t)) t := by
  have hlin : HasDerivAt (fun s => (α * s) / Vt) (α / Vt) t := by
    simpa [mul_div_right_comm] using (hasDerivAt_id t).const_mul (α / Vt)
  have hexp : HasDerivAt (fun s => Real.exp ((α * s) / Vt))
      (Real.exp ((α * t) / Vt) * (α / Vt)) t :=
    hlin.exp
  have hsub : HasDerivAt (fun s => Ies * (Real.exp ((α * s) / Vt) - 1))
      (Ies * (Real.exp ((α * t) / Vt) * (α / Vt))) t :=
    (hexp.sub_const 1).const_mul Ies
  refine hsub.congr_deriv ?_
  have hdiv : (α * t) / Vt = (α / Vt) * t := mul_div_right_comm α t Vt
  rw [hdiv]
  ring

/-! ### Section 4.2: Multi-Resonant LC Network -/

/-- Current waveform `-V_0 sin(t / sqrt(L C)) / sqrt(L / C)` of a single undamped `LC` branch
excited from initial capacitor voltage `V_0` (`Notes_2023.tex`, Section 4.2). -/
@[expose] def multiResonantBranchCurrent (V0 L C t : ℝ) : ℝ :=
  -V0 * (Real.sin (t / Real.sqrt (L * C)) / Real.sqrt (L / C))

theorem multiResonantBranchCurrent_def :
    multiResonantBranchCurrent =
      fun V0 L C t => -V0 * (Real.sin (t / Real.sqrt (L * C)) / Real.sqrt (L / C)) :=
  rfl

@[simp]
theorem multiResonantBranchCurrent_apply (V0 L C t : ℝ) :
    multiResonantBranchCurrent V0 L C t =
      -V0 * (Real.sin (t / Real.sqrt (L * C)) / Real.sqrt (L / C)) :=
  rfl

/-- Total load current `I(t) = -V_0 ∑_i sin(t / sqrt(L_i C_i)) / sqrt(L_i / C_i)` produced by
superposing a finite family of parallel undamped `LC` branches (`Notes_2023.tex`, Section 4.2). -/
@[expose] def multiResonantCurrent {ι : Type*} (s : Finset ι) (V0 : ℝ) (L C : ι → ℝ)
    (t : ℝ) : ℝ :=
  ∑ i ∈ s, multiResonantBranchCurrent V0 (L i) (C i) t

theorem multiResonantCurrent_def :
    @multiResonantCurrent = fun {_} s V0 L C t =>
      ∑ i ∈ s, multiResonantBranchCurrent V0 (L i) (C i) t :=
  rfl

@[simp]
theorem multiResonantCurrent_apply {ι : Type*} (s : Finset ι) (V0 : ℝ) (L C : ι → ℝ) (t : ℝ) :
    multiResonantCurrent s V0 L C t =
      ∑ i ∈ s, multiResonantBranchCurrent V0 (L i) (C i) t :=
  rfl

/-- Each undamped `LC` branch current vanishes at `t = 0`. -/
theorem multiResonantBranchCurrent_zero (V0 L C : ℝ) :
    multiResonantBranchCurrent V0 L C 0 = 0 := by
  simp

/-- The total multi-resonant current vanishes at `t = 0`. -/
theorem multiResonantCurrent_zero {ι : Type*} (s : Finset ι) (V0 : ℝ) (L C : ι → ℝ) :
    multiResonantCurrent s V0 L C 0 = 0 := by
  simp

/-- First time derivative of a single undamped `LC` branch current. -/
theorem multiResonantBranchCurrent_hasDerivAt (V0 L C t : ℝ) :
    HasDerivAt (multiResonantBranchCurrent V0 L C)
      (-V0 * (Real.cos (t / Real.sqrt (L * C)) /
        (Real.sqrt (L / C) * Real.sqrt (L * C)))) t := by
  have harg : HasDerivAt (fun s => s / Real.sqrt (L * C)) (1 / Real.sqrt (L * C)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (Real.sqrt (L * C))⁻¹
  have hsin : HasDerivAt (fun s => Real.sin (s / Real.sqrt (L * C)))
      (Real.cos (t / Real.sqrt (L * C)) * (1 / Real.sqrt (L * C))) t :=
    harg.sin
  have hdiv : HasDerivAt (fun s => Real.sin (s / Real.sqrt (L * C)) / Real.sqrt (L / C))
      ((Real.cos (t / Real.sqrt (L * C)) * (1 / Real.sqrt (L * C))) / Real.sqrt (L / C)) t :=
    hsin.div_const (Real.sqrt (L / C))
  refine (hdiv.const_mul (-V0)).congr_deriv ?_
  ring

/-- Second time derivative of a single undamped `LC` branch current for `0 < L` and `0 < C`. -/
theorem multiResonantBranchCurrent_second_hasDerivAt (V0 L C t : ℝ) (hL : 0 < L) (hC : 0 < C) :
    HasDerivAt
      (fun s => -V0 * (Real.cos (s / Real.sqrt (L * C)) /
        (Real.sqrt (L / C) * Real.sqrt (L * C))))
      (V0 * (Real.sin (t / Real.sqrt (L * C)) / (Real.sqrt (L / C) * (L * C)))) t := by
  have hLC : 0 < L * C := mul_pos hL hC
  have harg : HasDerivAt (fun s => s / Real.sqrt (L * C)) (1 / Real.sqrt (L * C)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (Real.sqrt (L * C))⁻¹
  have hcos : HasDerivAt (fun s => Real.cos (s / Real.sqrt (L * C)))
      (-Real.sin (t / Real.sqrt (L * C)) * (1 / Real.sqrt (L * C))) t :=
    harg.cos
  have hdiv : HasDerivAt
      (fun s => Real.cos (s / Real.sqrt (L * C)) / (Real.sqrt (L / C) * Real.sqrt (L * C)))
      ((-Real.sin (t / Real.sqrt (L * C)) * (1 / Real.sqrt (L * C))) /
        (Real.sqrt (L / C) * Real.sqrt (L * C))) t :=
    hcos.div_const (Real.sqrt (L / C) * Real.sqrt (L * C))
  refine (hdiv.const_mul (-V0)).congr_deriv ?_
  have hsq : Real.sqrt (L * C) * Real.sqrt (L * C) = L * C := Real.mul_self_sqrt (le_of_lt hLC)
  calc
    -V0 * ((-Real.sin (t / Real.sqrt (L * C)) * (1 / Real.sqrt (L * C))) /
        (Real.sqrt (L / C) * Real.sqrt (L * C)))
      = V0 * (Real.sin (t / Real.sqrt (L * C)) /
          (Real.sqrt (L / C) * (Real.sqrt (L * C) * Real.sqrt (L * C)))) := by ring
    _ = V0 * (Real.sin (t / Real.sqrt (L * C)) / (Real.sqrt (L / C) * (L * C))) := by rw [hsq]

/-- Initial inductor voltage condition `L * I'(0) = -V_0` for each undamped `LC` branch. -/
theorem multiResonantBranchCurrent_initial_slope (V0 L C : ℝ) (hL : 0 < L) (hC : 0 < C) :
    L * (-V0 * (Real.cos (0 / Real.sqrt (L * C)) /
      (Real.sqrt (L / C) * Real.sqrt (L * C)))) = -V0 := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hC0 : C ≠ 0 := ne_of_gt hC
  have hprod : Real.sqrt (L / C) * Real.sqrt (L * C) = L := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos hL hC))]
    have hsimp : (L / C) * (L * C) = L ^ 2 := by
      field_simp
    rw [hsimp, Real.sqrt_sq (le_of_lt hL)]
  simp only [zero_div, Real.cos_zero]
  rw [hprod]
  field_simp

/-- Each undamped `LC` branch current satisfies the harmonic oscillator ODE
`L * I''(t) + (1 / C) * I(t) = 0` (`Notes_2023.tex`, Section 4.2). -/
theorem multiResonantBranchCurrent_ode (V0 L C t : ℝ) (hL : 0 < L) (hC : 0 < C) :
    L * (V0 * (Real.sin (t / Real.sqrt (L * C)) / (Real.sqrt (L / C) * (L * C)))) +
      (1 / C) * multiResonantBranchCurrent V0 L C t = 0 := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hC0 : C ≠ 0 := ne_of_gt hC
  simp only [multiResonantBranchCurrent_apply]
  field_simp
  ring

/-! ### Section 4.3: Push-Pull Driver and Parallel Capacitor -/

/-- Linear inductive precharge current `I(t) = (V / L) * t` due to parasitic inductance `L`
(`Notes_2023.tex`, Section 4.3). -/
@[expose] def inductiveRampCurrent (V L t : ℝ) : ℝ :=
  V / L * t

theorem inductiveRampCurrent_def :
    inductiveRampCurrent = fun V L t => V / L * t :=
  rfl

@[simp]
theorem inductiveRampCurrent_apply (V L t : ℝ) :
    inductiveRampCurrent V L t = V / L * t :=
  rfl

/-- The inductive ramp current starts at zero (`I(0) = 0`). -/
theorem inductiveRampCurrent_zero (V L : ℝ) :
    inductiveRampCurrent V L 0 = 0 := by
  simp

/-- The inductive ramp current satisfies `dI/dt = V / L` (`Notes_2023.tex`, Section 4.3). -/
theorem inductiveRampCurrent_ode (V L t : ℝ) :
    HasDerivAt (inductiveRampCurrent V L) (V / L) t :=
  ((hasDerivAt_id t).const_mul (V / L)).congr_deriv (mul_one (V / L))

/-- Envelope time constant `τ = 2 R C` of the parallel-capacitor driver (`Notes_2023.tex`,
Section 4.3). -/
@[expose] def parallelCapTimeConstant (R C : ℝ) : ℝ :=
  2 * R * C

theorem parallelCapTimeConstant_def :
    parallelCapTimeConstant = fun R C => 2 * R * C :=
  rfl

@[simp]
theorem parallelCapTimeConstant_apply (R C : ℝ) :
    parallelCapTimeConstant R C = 2 * R * C :=
  rfl

/-- Underdamped frequency ratio `a = sqrt(4 R^2 C / L - 1)` of the parallel-capacitor driver
(`Notes_2023.tex`, Section 4.3). -/
@[expose] def parallelCapDampingRatio (R L C : ℝ) : ℝ :=
  Real.sqrt (4 * R ^ 2 * C / L - 1)

theorem parallelCapDampingRatio_def :
    parallelCapDampingRatio = fun R L C => Real.sqrt (4 * R ^ 2 * C / L - 1) :=
  rfl

@[simp]
theorem parallelCapDampingRatio_apply (R L C : ℝ) :
    parallelCapDampingRatio R L C = Real.sqrt (4 * R ^ 2 * C / L - 1) :=
  rfl

/-- Underdamped load-resistor current `I(t)` for the push-pull driver with a capacitor `C` in
parallel with resistive load `R` and series parasitic inductance `L` (`Notes_2023.tex`,
Section 4.3). -/
@[expose] def parallelCapCurrent (V R L C t : ℝ) : ℝ :=
  (V / R) *
    (1 - Real.exp (-t / parallelCapTimeConstant R C) *
        Real.cos (parallelCapDampingRatio R L C * t / parallelCapTimeConstant R C) -
      (Real.exp (-t / parallelCapTimeConstant R C) / parallelCapDampingRatio R L C) *
        Real.sin (parallelCapDampingRatio R L C * t / parallelCapTimeConstant R C))

theorem parallelCapCurrent_def :
    parallelCapCurrent = fun V R L C t =>
      (V / R) *
        (1 - Real.exp (-t / parallelCapTimeConstant R C) *
            Real.cos (parallelCapDampingRatio R L C * t / parallelCapTimeConstant R C) -
          (Real.exp (-t / parallelCapTimeConstant R C) / parallelCapDampingRatio R L C) *
            Real.sin (parallelCapDampingRatio R L C * t / parallelCapTimeConstant R C)) :=
  rfl

@[simp]
theorem parallelCapCurrent_apply (V R L C t : ℝ) :
    parallelCapCurrent V R L C t =
      (V / R) *
        (1 - Real.exp (-t / parallelCapTimeConstant R C) *
            Real.cos (parallelCapDampingRatio R L C * t / parallelCapTimeConstant R C) -
          (Real.exp (-t / parallelCapTimeConstant R C) / parallelCapDampingRatio R L C) *
            Real.sin (parallelCapDampingRatio R L C * t / parallelCapTimeConstant R C)) :=
  rfl

/-- The parallel-capacitor step response vanishes at `t = 0`. -/
theorem parallelCapCurrent_zero (V R L C : ℝ) :
    parallelCapCurrent V R L C 0 = 0 := by
  simp

private theorem hasDerivAt_exp_neg_div (τ t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s / τ)) (-(1 / τ) * Real.exp (-t / τ)) t := by
  have hlin : HasDerivAt (fun s => -s / τ) (-1 / τ) t := by
    simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id t).neg.mul_const τ⁻¹
  refine ((Real.hasDerivAt_exp (-t / τ)).comp t hlin).congr_deriv ?_
  ring

private theorem hasDerivAt_cos_ratio (a τ t : ℝ) :
    HasDerivAt (fun s => Real.cos (a * s / τ)) (-(a / τ) * Real.sin (a * t / τ)) t := by
  have hlin : HasDerivAt (fun s => a * s / τ) (a / τ) t := by
    simpa [mul_div_right_comm] using (hasDerivAt_id t).const_mul (a / τ)
  refine ((Real.hasDerivAt_cos (a * t / τ)).comp t hlin).congr_deriv ?_
  ring

private theorem hasDerivAt_sin_ratio (a τ t : ℝ) :
    HasDerivAt (fun s => Real.sin (a * s / τ)) ((a / τ) * Real.cos (a * t / τ)) t := by
  have hlin : HasDerivAt (fun s => a * s / τ) (a / τ) t := by
    simpa [mul_div_right_comm] using (hasDerivAt_id t).const_mul (a / τ)
  refine ((Real.hasDerivAt_sin (a * t / τ)).comp t hlin).congr_deriv ?_
  ring

/-- In the underdamped regime `L < 4 R^2 C` (`0 < R, L, C`), the parallel-capacitor current
`I(t)` is twice differentiable with `I'(0) = 0` and solves the second-order step-response ODE
`L * C * I''(t) + (L / R) * I'(t) + I(t) = V / R` (`Notes_2023.tex`, Section 4.3). -/
theorem parallelCapCurrent_ode (V R L C : ℝ) (hR : 0 < R) (hL : 0 < L) (hC : 0 < C)
    (hund : L < 4 * R ^ 2 * C) :
    ∃ I' I'' : ℝ → ℝ,
      (∀ t, HasDerivAt (parallelCapCurrent V R L C) (I' t) t) ∧
      (∀ t, HasDerivAt I' (I'' t) t) ∧
      I' 0 = 0 ∧
      ∀ t, L * C * I'' t + (L / R) * I' t + parallelCapCurrent V R L C t = V / R := by
  set τ : ℝ := parallelCapTimeConstant R C
  set a : ℝ := parallelCapDampingRatio R L C
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hC0 : C ≠ 0 := ne_of_gt hC
  have hτ_pos : 0 < τ := by
    dsimp [τ, parallelCapTimeConstant]
    positivity
  have hτ0 : τ ≠ 0 := ne_of_gt hτ_pos
  have ha_rad : 0 < 4 * R ^ 2 * C / L - 1 := by
    rw [sub_pos, one_lt_div hL]
    exact hund
  have ha_pos : 0 < a := Real.sqrt_pos.mpr ha_rad
  have ha0 : a ≠ 0 := ne_of_gt ha_pos
  have ha_sq : a ^ 2 = 4 * R ^ 2 * C / L - 1 := Real.sq_sqrt (le_of_lt ha_rad)
  let I' : ℝ → ℝ := fun t =>
    (V / R) * ((1 + a ^ 2) / (a * τ)) * Real.exp (-t / τ) * Real.sin (a * t / τ)
  let I'' : ℝ → ℝ := fun t =>
    (V / R) * ((1 + a ^ 2) / (a * τ ^ 2)) * Real.exp (-t / τ) *
      (a * Real.cos (a * t / τ) - Real.sin (a * t / τ))
  refine ⟨I', I'', ?_, ?_, ?_, ?_⟩
  · intro t
    have hE := hasDerivAt_exp_neg_div τ t
    have hC_d := hasDerivAt_cos_ratio a τ t
    have hS_d := hasDerivAt_sin_ratio a τ t
    have hEC : HasDerivAt (fun s => Real.exp (-s / τ) * Real.cos (a * s / τ))
        ((-(1 / τ) * Real.exp (-t / τ)) * Real.cos (a * t / τ) +
          Real.exp (-t / τ) * (-(a / τ) * Real.sin (a * t / τ))) t :=
      hE.mul hC_d
    have hES : HasDerivAt (fun s => (Real.exp (-s / τ) / a) * Real.sin (a * s / τ))
        (((-(1 / τ) * Real.exp (-t / τ)) / a) * Real.sin (a * t / τ) +
          (Real.exp (-t / τ) / a) * ((a / τ) * Real.cos (a * t / τ))) t :=
      (hE.div_const a).mul hS_d
    have hbr : HasDerivAt
        (fun s => 1 - Real.exp (-s / τ) * Real.cos (a * s / τ) -
          (Real.exp (-s / τ) / a) * Real.sin (a * s / τ))
        (0 - (((-(1 / τ) * Real.exp (-t / τ)) * Real.cos (a * t / τ) +
            Real.exp (-t / τ) * (-(a / τ) * Real.sin (a * t / τ)))) -
          (((-(1 / τ) * Real.exp (-t / τ)) / a) * Real.sin (a * t / τ) +
            (Real.exp (-t / τ) / a) * ((a / τ) * Real.cos (a * t / τ)))) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hEC).sub hES
    refine (hbr.const_mul (V / R)).congr_deriv ?_
    dsimp [I']
    field_simp
    ring
  · intro t
    have hE := hasDerivAt_exp_neg_div τ t
    have hS_d := hasDerivAt_sin_ratio a τ t
    have hES : HasDerivAt (fun s => Real.exp (-s / τ) * Real.sin (a * s / τ))
        ((-(1 / τ) * Real.exp (-t / τ)) * Real.sin (a * t / τ) +
          Real.exp (-t / τ) * ((a / τ) * Real.cos (a * t / τ))) t :=
      hE.mul hS_d
    have hprod : HasDerivAt
        (fun s => ((V / R) * ((1 + a ^ 2) / (a * τ))) *
          (Real.exp (-s / τ) * Real.sin (a * s / τ)))
        (((V / R) * ((1 + a ^ 2) / (a * τ))) *
          ((-(1 / τ) * Real.exp (-t / τ)) * Real.sin (a * t / τ) +
            Real.exp (-t / τ) * ((a / τ) * Real.cos (a * t / τ)))) t :=
      hES.const_mul ((V / R) * ((1 + a ^ 2) / (a * τ)))
    have hfun : (fun s => ((V / R) * ((1 + a ^ 2) / (a * τ))) *
        (Real.exp (-s / τ) * Real.sin (a * s / τ))) = I' := by
      ext s
      dsimp [I']
      ring
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    dsimp [I'']
    field_simp
    ring
  · change (V / R) * ((1 + a ^ 2) / (a * τ)) * Real.exp (-0 / τ) * Real.sin (a * 0 / τ) = 0
    simp
  · intro t
    simp only [parallelCapCurrent_apply]
    dsimp [I', I'']
    change L * C *
          ((V / R) * ((1 + a ^ 2) / (a * τ ^ 2)) * Real.exp (-t / τ) *
            (a * Real.cos (a * t / τ) - Real.sin (a * t / τ))) +
        (L / R) *
          ((V / R) * ((1 + a ^ 2) / (a * τ)) * Real.exp (-t / τ) * Real.sin (a * t / τ)) +
        (V / R) *
          (1 - Real.exp (-t / τ) * Real.cos (a * t / τ) -
            (Real.exp (-t / τ) / a) * Real.sin (a * t / τ)) = V / R
    have h1a : 1 + a ^ 2 = 4 * R ^ 2 * C / L := by linarith
    rw [h1a]
    dsimp [τ]
    field_simp
    ring

/-! ### Section 4.4: Push-Pull Driver and Saturating Inductor -/

/-- Current-dependent inductance
`L(I) = L_{sat} + ((L_0 - L_{sat}) / 2) * (1 - (2 / π) arctan(σ (I - I_1)))`
of a saturating inductor (`Notes_2023.tex`, Section 4.4). -/
@[expose] def saturatingInductance (L0 Lsat σ I1 I : ℝ) : ℝ :=
  Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * Real.arctan (σ * (I - I1)))

theorem saturatingInductance_def :
    saturatingInductance = fun L0 Lsat σ I1 I =>
      Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * Real.arctan (σ * (I - I1))) :=
  rfl

@[simp]
theorem saturatingInductance_apply (L0 Lsat σ I1 I : ℝ) :
    saturatingInductance L0 Lsat σ I1 I =
      Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * Real.arctan (σ * (I - I1))) :=
  rfl

/-- At the inflection current `I = I_1`, the saturating inductance takes the midpoint value
`L(I_1) = (L_0 + L_{sat}) / 2` (`Notes_2023.tex`, Section 4.4). -/
theorem saturatingInductance_midpoint (L0 Lsat σ I1 : ℝ) :
    saturatingInductance L0 Lsat σ I1 I1 = (L0 + Lsat) / 2 := by
  simp only [saturatingInductance_apply, sub_self, mul_zero, Real.arctan_zero]
  ring

/-- For `L_{sat} < L_0` and `0 < σ`, the saturating inductance `L(I)` is strictly decreasing in
the current `I`. -/
theorem saturatingInductance_strictAnti (L0 Lsat σ I1 : ℝ) (hL : Lsat < L0) (hσ : 0 < σ) :
    StrictAnti (saturatingInductance L0 Lsat σ I1) := by
  intro x y hxy
  simp only [saturatingInductance_apply]
  have harg : σ * (x - I1) < σ * (y - I1) := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy I1) hσ
  have hatan : Real.arctan (σ * (x - I1)) < Real.arctan (σ * (y - I1)) :=
    Real.arctan_strictMono harg
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hhalf : 0 < (L0 - Lsat) / 2 := half_pos (sub_pos.mpr hL)
  have hstep : (2 / Real.pi) * Real.arctan (σ * (x - I1)) <
      (2 / Real.pi) * Real.arctan (σ * (y - I1)) :=
    mul_lt_mul_of_pos_left hatan hpi
  nlinarith

/-- For `L_{sat} < L_0`, `L(I)` lies strictly inside `(L_{sat}, L_0)` for every current `I`. -/
theorem saturatingInductance_mem_Ioo (L0 Lsat σ I1 : ℝ) (hL : Lsat < L0) (I : ℝ) :
    saturatingInductance L0 Lsat σ I1 I ∈ Set.Ioo Lsat L0 := by
  simp only [saturatingInductance_apply, Set.mem_Ioo]
  have hlow : -(Real.pi / 2) < Real.arctan (σ * (I - I1)) :=
    Real.neg_pi_div_two_lt_arctan (σ * (I - I1))
  have hhigh : Real.arctan (σ * (I - I1)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two (σ * (I - I1))
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hscaled_low : -1 < (2 / Real.pi) * Real.arctan (σ * (I - I1)) := by
    have hmul := mul_lt_mul_of_pos_left hlow hpi
    have hconst : (2 / Real.pi) * (-(Real.pi / 2)) = -1 := by field_simp
    linarith
  have hscaled_high : (2 / Real.pi) * Real.arctan (σ * (I - I1)) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hhigh hpi
    have hconst : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp
    linarith
  have hhalf : 0 < (L0 - Lsat) / 2 := half_pos (sub_pos.mpr hL)
  constructor <;> nlinarith

/-- As `I → +∞` (with `0 < σ`), `L(I)` converges to the fully saturated inductance `L_{sat}`
(`Notes_2023.tex`, Section 4.4). -/
theorem saturatingInductance_tendsto_atTop (L0 Lsat σ I1 : ℝ) (hσ : 0 < σ) :
    Filter.Tendsto (saturatingInductance L0 Lsat σ I1) Filter.atTop (nhds Lsat) := by
  have harg : Filter.Tendsto (fun I => σ * (I - I1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hσ (Filter.tendsto_atTop_add_const_right Filter.atTop (-I1)
      Filter.tendsto_id)
  have hatan : Filter.Tendsto (fun I => Real.arctan (σ * (I - I1)))
      Filter.atTop (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hlim : Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * (Real.pi / 2)) = Lsat := by
    field_simp
    ring
  have ht : Filter.Tendsto
      (fun I => Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * Real.arctan (σ * (I - I1))))
      Filter.atTop
      (nhds (Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * (Real.pi / 2)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hatan)))
  rwa [hlim] at ht

/-- As `I → -∞` (with `0 < σ`), `L(I)` converges to the unsaturated inductance `L_0`
(`Notes_2023.tex`, Section 4.4). -/
theorem saturatingInductance_tendsto_atBot (L0 Lsat σ I1 : ℝ) (hσ : 0 < σ) :
    Filter.Tendsto (saturatingInductance L0 Lsat σ I1) Filter.atBot (nhds L0) := by
  have harg : Filter.Tendsto (fun I => σ * (I - I1)) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot hσ (Filter.tendsto_atBot_add_const_right Filter.atBot (-I1)
      Filter.tendsto_id)
  have hatan : Filter.Tendsto (fun I => Real.arctan (σ * (I - I1)))
      Filter.atBot (nhds (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp harg
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hlim : Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * (-(Real.pi / 2))) = L0 := by
    field_simp
    ring
  have ht : Filter.Tendsto
      (fun I => Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * Real.arctan (σ * (I - I1))))
      Filter.atBot
      (nhds (Lsat + (L0 - Lsat) / 2 * (1 - (2 / Real.pi) * (-(Real.pi / 2))))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hatan)))
  rwa [hlim] at ht

/-- Total magnetic flux linkage `Φ(I) = ∫_{I_0}^I (L(u) + L_{diode}) du` relative to initial
current `I_0` (`Notes_2023.tex`, Section 4.4). -/
@[expose] def saturatingInductorFlux (L0 Lsat σ I1 Ldiode I0 I : ℝ) : ℝ :=
  ∫ u in I0..I, (saturatingInductance L0 Lsat σ I1 u + Ldiode)

theorem saturatingInductorFlux_def :
    saturatingInductorFlux = fun L0 Lsat σ I1 Ldiode I0 I =>
      ∫ u in I0..I, (saturatingInductance L0 Lsat σ I1 u + Ldiode) :=
  rfl

@[simp]
theorem saturatingInductorFlux_apply (L0 Lsat σ I1 Ldiode I0 I : ℝ) :
    saturatingInductorFlux L0 Lsat σ I1 Ldiode I0 I =
      ∫ u in I0..I, (saturatingInductance L0 Lsat σ I1 u + Ldiode) :=
  rfl

private theorem continuous_saturatingInductance_add (L0 Lsat σ I1 Ldiode : ℝ) :
    Continuous (fun u => saturatingInductance L0 Lsat σ I1 u + Ldiode) := by
  unfold saturatingInductance
  fun_prop

/-- The flux linkage `Φ(I)` has derivative `dΦ/dI = L(I) + L_{diode}` at every current `I`. -/
theorem saturatingInductorFlux_hasDerivAt (L0 Lsat σ I1 Ldiode I0 I : ℝ) :
    HasDerivAt (saturatingInductorFlux L0 Lsat σ I1 Ldiode I0)
      (saturatingInductance L0 Lsat σ I1 I + Ldiode) I := by
  have hcont := continuous_saturatingInductance_add L0 Lsat σ I1 Ldiode
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable I0 I)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

private theorem saturatingInductorFlux_lower_bound (L0 Lsat σ I1 Ldiode I0 : ℝ)
    (hL : Lsat < L0) {x y : ℝ} (hxy : x ≤ y) :
    (Lsat + Ldiode) * (y - x) ≤
      saturatingInductorFlux L0 Lsat σ I1 Ldiode I0 y -
        saturatingInductorFlux L0 Lsat σ I1 Ldiode I0 x := by
  let Φ := saturatingInductorFlux L0 Lsat σ I1 Ldiode I0
  let f : ℝ → ℝ := fun u => (Lsat + Ldiode) * (u - x) + Φ x
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun u =>
      (saturatingInductorFlux_hasDerivAt L0 Lsat σ I1 Ldiode I0 u).continuousAt
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (Lsat + Ldiode) u := by
    intro u
    have hlin : HasDerivAt (fun s => (Lsat + Ldiode) * (s - x)) (Lsat + Ldiode) u := by
      simpa using ((hasDerivAt_id u).sub_const x).const_mul (Lsat + Ldiode)
    simpa [f] using hlin.add_const (Φ x)
  have hbound :=
    @image_le_of_deriv_right_le_deriv_boundary f (fun _ => Lsat + Ldiode) x y
      hf_cont.continuousOn
      (fun u _ => (hf_deriv u).hasDerivWithinAt)
      Φ (fun u => saturatingInductance L0 Lsat σ I1 u + Ldiode)
      (by simp [f])
      hΦ_cont.continuousOn
      (fun u _ => (saturatingInductorFlux_hasDerivAt L0 Lsat σ I1 Ldiode I0 u).hasDerivWithinAt)
      (fun u _ => by
        have hmem := (saturatingInductance_mem_Ioo L0 Lsat σ I1 hL u).1
        linarith)
      y (Set.right_mem_Icc.mpr hxy)
  dsimp [f] at hbound
  linarith

private theorem saturatingInductorFlux_strictMono (L0 Lsat σ I1 Ldiode I0 : ℝ)
    (hLpos : 0 < Lsat + Ldiode) (hL : Lsat < L0) :
    StrictMono (saturatingInductorFlux L0 Lsat σ I1 Ldiode I0) := by
  intro x y hxy
  have h := saturatingInductorFlux_lower_bound L0 Lsat σ I1 Ldiode I0 hL (le_of_lt hxy)
  have hpos : 0 < (Lsat + Ldiode) * (y - x) := mul_pos hLpos (sub_pos.mpr hxy)
  linarith

private theorem saturatingInductorFlux_surjective (L0 Lsat σ I1 Ldiode I0 : ℝ)
    (hLpos : 0 < Lsat + Ldiode) (hL : Lsat < L0) :
    Function.Surjective (saturatingInductorFlux L0 Lsat σ I1 Ldiode I0) := by
  let Φ := saturatingInductorFlux L0 Lsat σ I1 Ldiode I0
  have hΦ_mono := saturatingInductorFlux_strictMono L0 Lsat σ I1 Ldiode I0 hLpos hL
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun u =>
      (saturatingInductorFlux_hasDerivAt L0 Lsat σ I1 Ldiode I0 u).continuousAt
  have hΦ_zero : Φ I0 = 0 := by
    simp [Φ]
  have htop : Filter.Tendsto Φ Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun u => (Lsat + Ldiode) * (u - I0)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hLpos
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-I0) Filter.tendsto_id)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
    filter_upwards [Filter.eventually_ge_atTop I0] with u hu
    have h := saturatingInductorFlux_lower_bound L0 Lsat σ I1 Ldiode I0 hL hu
    linarith [hΦ_zero]
  have hbot : Filter.Tendsto Φ Filter.atBot Filter.atBot := by
    have hlin : Filter.Tendsto (fun u => (Lsat + Ldiode) * (u - I0)) Filter.atBot Filter.atBot :=
      Filter.Tendsto.const_mul_atBot hLpos
        (Filter.tendsto_atBot_add_const_right Filter.atBot (-I0) Filter.tendsto_id)
    refine Filter.tendsto_atBot_mono' Filter.atBot ?_ hlin
    filter_upwards [Filter.eventually_le_atBot I0] with u hu
    have h := saturatingInductorFlux_lower_bound L0 Lsat σ I1 Ldiode I0 hL hu
    linarith [hΦ_zero]
  intro y
  obtain ⟨a, ha⟩ := (Filter.tendsto_atBot.mp hbot y).exists
  obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.mp htop y).exists
  have hab : a ≤ b := hΦ_mono.le_iff_le.mp (le_trans ha hb)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hΦ_cont.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- Implicit-function differentiation: if a current waveform `I(t)` satisfies the flux-linkage
identity `Φ(I(t)) = V * t` with `0 < L_{sat} + L_{diode}` and `L_{sat} < L_0`, then `I` solves
the separable ODE `dI/dt = V / (L(I(t)) + L_{diode})` (`Notes_2023.tex`, Section 4.4). -/
theorem saturatingInductor_ode_of_implicit (L0 Lsat σ I1 Ldiode I0 V : ℝ) (I : ℝ → ℝ)
    (hLpos : 0 < Lsat + Ldiode) (hL : Lsat < L0)
    (himp : ∀ t : ℝ, saturatingInductorFlux L0 Lsat σ I1 Ldiode I0 (I t) = V * t)
    (t : ℝ) :
    HasDerivAt I (V / (saturatingInductance L0 Lsat σ I1 (I t) + Ldiode)) t := by
  let Φ := saturatingInductorFlux L0 Lsat σ I1 Ldiode I0
  have hΦ_mono := saturatingInductorFlux_strictMono L0 Lsat σ I1 Ldiode I0 hLpos hL
  have hΦ_surj := saturatingInductorFlux_surjective L0 Lsat σ I1 Ldiode I0 hLpos hL
  let iso := hΦ_mono.orderIsoOfSurjective Φ hΦ_surj
  have hΨ_cont : Continuous iso.symm := iso.symm.continuous
  have hΨ_deriv : ∀ y : ℝ,
      HasDerivAt iso.symm (saturatingInductance L0 Lsat σ I1 (iso.symm y) + Ldiode)⁻¹ y := by
    intro y
    have hg_pos : 0 < saturatingInductance L0 Lsat σ I1 (iso.symm y) + Ldiode := by
      have hmem := (saturatingInductance_mem_Ioo L0 Lsat σ I1 hL (iso.symm y)).1
      linarith
    exact HasDerivAt.of_local_left_inverse hΨ_cont.continuousAt
      (saturatingInductorFlux_hasDerivAt L0 Lsat σ I1 Ldiode I0 (iso.symm y))
      (ne_of_gt hg_pos)
      (Filter.Eventually.of_forall fun z => iso.apply_symm_apply z)
  have hI_eq : I = fun s => iso.symm (V * s) := by
    ext s
    have h1 : iso (I s) = V * s := himp s
    exact iso.eq_symm_apply.mpr h1
  have hlin : HasDerivAt (fun s => V * s) V t := by
    simpa using (hasDerivAt_id t).const_mul V
  have hcomp : HasDerivAt (fun s => iso.symm (V * s))
      (V • (saturatingInductance L0 Lsat σ I1 (iso.symm (V * t)) + Ldiode)⁻¹) t :=
    (hΨ_deriv (V * t)).scomp t hlin
  have hval : iso.symm (V * t) = I t := by
    rw [hI_eq]
  rw [hI_eq]
  refine hcomp.congr_deriv ?_
  dsimp only
  rw [hval, smul_eq_mul, mul_comm, inv_mul_eq_div]

/-- Global existence and uniqueness of the current waveform `I : ℝ → ℝ` solving the saturating
inductor initial-value problem `I(0) = I_0`, `dI/dt = V / (L(I(t)) + L_{diode})` for
`0 < L_{sat} + L_{diode}` and `L_{sat} < L_0` (`Notes_2023.tex`, Section 4.4). -/
theorem saturatingInductor_exists_unique_solution (L0 Lsat σ I1 Ldiode I0 V : ℝ)
    (hLpos : 0 < Lsat + Ldiode) (hL : Lsat < L0) :
    ∃! I : ℝ → ℝ, I 0 = I0 ∧
      ∀ t : ℝ, HasDerivAt I (V / (saturatingInductance L0 Lsat σ I1 (I t) + Ldiode)) t := by
  let Φ := saturatingInductorFlux L0 Lsat σ I1 Ldiode I0
  have hΦ_mono := saturatingInductorFlux_strictMono L0 Lsat σ I1 Ldiode I0 hLpos hL
  have hΦ_surj := saturatingInductorFlux_surjective L0 Lsat σ I1 Ldiode I0 hLpos hL
  let iso := hΦ_mono.orderIsoOfSurjective Φ hΦ_surj
  let I : ℝ → ℝ := fun t => iso.symm (V * t)
  have hI_imp : ∀ t : ℝ, Φ (I t) = V * t := fun t => iso.apply_symm_apply (V * t)
  have hI_init : I 0 = I0 := by
    have h0 : Φ I0 = 0 := by simp [Φ]
    dsimp [I]
    rw [mul_zero, ← h0]
    exact iso.symm_apply_apply I0
  refine ⟨I, ⟨hI_init, fun t =>
    saturatingInductor_ode_of_implicit L0 Lsat σ I1 Ldiode I0 V I hLpos hL hI_imp t⟩,
    ?_⟩
  rintro J ⟨hJ0, hJode⟩
  have hdiff : ∀ t : ℝ, HasDerivAt (fun s => Φ (J s) - V * s) 0 t := by
    intro t
    have hcomp : HasDerivAt (fun s => Φ (J s))
        ((V / (saturatingInductance L0 Lsat σ I1 (J t) + Ldiode)) •
          (saturatingInductance L0 Lsat σ I1 (J t) + Ldiode)) t :=
      (saturatingInductorFlux_hasDerivAt L0 Lsat σ I1 Ldiode I0 (J t)).scomp t (hJode t)
    have hg_pos : 0 < saturatingInductance L0 Lsat σ I1 (J t) + Ldiode := by
      have hmem := (saturatingInductance_mem_Ioo L0 Lsat σ I1 hL (J t)).1
      linarith
    have hg0 : saturatingInductance L0 Lsat σ I1 (J t) + Ldiode ≠ 0 := ne_of_gt hg_pos
    have hlin : HasDerivAt (fun s => V * s) V t := by
      simpa using (hasDerivAt_id t).const_mul V
    refine (hcomp.sub hlin).congr_deriv ?_
    rw [smul_eq_mul]
    field_simp
    ring
  have hconst : ∀ t : ℝ, Φ (J t) - V * t = Φ (J 0) - V * 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hdiff s).differentiableAt)
      (fun s => (hdiff s).deriv) t 0
  ext t
  have hJ_imp : Φ (J t) = V * t := by
    have ht := hconst t
    rw [hJ0] at ht
    have h0 : Φ I0 = 0 := by simp [Φ]
    linarith
  have hiso : iso (J t) = V * t := hJ_imp
  exact iso.eq_symm_apply.mpr hiso

/-! ### Section 5: Driver Efficiency -/

/-- Overall power efficiency `η = P_{optical} / (P_{driver} + P_{main})` accounting for both
gate-driver power `P_{driver}` and main stage supply power `P_{main}` (`Notes_2023.tex`,
Section 5). -/
@[expose] def driverEfficiency (Poptical Pdriver Pmain : ℝ) : ℝ :=
  Poptical / (Pdriver + Pmain)

theorem driverEfficiency_def :
    driverEfficiency = fun Poptical Pdriver Pmain => Poptical / (Pdriver + Pmain) :=
  rfl

@[simp]
theorem driverEfficiency_apply (Poptical Pdriver Pmain : ℝ) :
    driverEfficiency Poptical Pdriver Pmain = Poptical / (Pdriver + Pmain) :=
  rfl

/-- For a direct push-pull driver without a separate high-voltage main supply (`P_{main} = 0`),
the efficiency simplifies to `η = P_{optical} / P_{driver}` (`Notes_2023.tex`, Section 5,
Table 1). -/
theorem driverEfficiency_direct_drive (Poptical Pdriver : ℝ) :
    driverEfficiency Poptical Pdriver 0 = Poptical / Pdriver := by
  simp

/-- At matched optical output power `0 < P_{optical}` and gate-driver power `0 < P_{driver}`,
eliminating the auxiliary main supply loss (`P_{main} = 0` vs `0 < P_{main}`) strictly increases
overall driver efficiency. -/
theorem driverEfficiency_lt_direct_drive {Poptical Pdriver Pmain : ℝ}
    (hopt : 0 < Poptical) (hdrv : 0 < Pdriver) (hmain : 0 < Pmain) :
    driverEfficiency Poptical Pdriver Pmain < driverEfficiency Poptical Pdriver 0 := by
  simp only [driverEfficiency_apply, add_zero]
  exact div_lt_div_of_pos_left hopt hdrv (lt_add_of_pos_right Pdriver hmain)

end

end

end Papers.arxiv_2310_14613
