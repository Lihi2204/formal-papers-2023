module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Masullo, Fabio Zanolin, Josep
   Bonet Avalos, "Folding Domain Functions (FDF): a Random Variable Transformation technique for
   the non-invertible case, with applications to RDEs", arXiv:2308.03455,
   https://arxiv.org/abs/2308.03455, DOI: https://doi.org/10.1016/j.cnsns.2024.107948. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03455.Unfolding
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Pendulum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Folding Domain Functions: Dynamical Models and Input Density

Formalization of the dynamical system models and input probability density from Sections 1, 3,
and 5 of `arXiv:2308.03455` (standard Lean axioms):

- Section 5 (`\eqref{eq-5.1}`): trigonometric input density `trigInputDensity` and probability
  measure `trigInputMeasure` on `[a, b]`.
- Sections 1, 3, and 5(c) (`\eqref{eq-1.4}`, `\eqref{eq-1.5}`, `\eqref{eqINTRO1}`,
  `\eqref{eq-5.4}`): forced harmonic oscillator solution `forcedHarmonicMap`, ODE verification,
  initial conditions, and Section 1 lines 406–407 initial-condition erratum counterexample.
- Sections 1 and 5(a): logistic map `Dynamics.logisticMap` FDF property on `[0, 1]`, and
  third-iterate bounds at `r = 39 / 10`.
- Sections 1 and 5(b) (`\eqref{Duffing}`, `\eqref{pendulum}`, `\eqref{eq-5.2}`,
  `\eqref{eq-5.3}`): Duffing and pendulum energies, conservation along solutions, pendulum
  separatrix confinement inside `(-π, π)`, and explicit analytical pendulum IVP solution
  `pendulumSolution` via `Real.pendulumAngle`.
-/

public section

namespace Papers.arxiv_2308_03455

open Set

/-! ### Section 5: Trigonometric Input Density -/

private noncomputable def trigRaw (ω x : ℝ) : ℝ := Real.sin (ω * x) + 2

private lemma continuous_trigRaw (ω : ℝ) : Continuous (trigRaw ω) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).add continuous_const

/-- Trigonometric probability density on `[a, b]` proportional to `sin (ω * x) + 2`,
extended by `0` outside `[a, b]`. -/
noncomputable def trigInputDensity (a b ω x : ℝ) : ℝ := by
  classical
  exact if x ∈ Icc a b then (Real.sin (ω * x) + 2) / ∫ t in a..b, (Real.sin (ω * t) + 2) else 0

/-- Definitional expansion of `trigInputDensity`. -/
theorem trigInputDensity_def (a b ω x : ℝ) :
    trigInputDensity a b ω x = by
      classical
      exact if x ∈ Icc a b then (Real.sin (ω * x) + 2) / ∫ t in a..b, (Real.sin (ω * t) + 2)
      else 0 := by
  rfl

/-- Evaluation of `trigInputDensity` on its support `[a, b]`. -/
@[simp]
theorem trigInputDensity_of_mem {a b ω x : ℝ} (hx : x ∈ Icc a b) :
    trigInputDensity a b ω x = (Real.sin (ω * x) + 2) / ∫ t in a..b, (Real.sin (ω * t) + 2) := by
  classical
  simp [trigInputDensity, hx]

/-- Evaluation of `trigInputDensity` outside its support `[a, b]`. -/
@[simp]
theorem trigInputDensity_of_notMem {a b ω x : ℝ} (hx : x ∉ Icc a b) :
    trigInputDensity a b ω x = 0 := by
  classical
  simp [trigInputDensity, hx]

/-- Normalization integral `∫ t in a..b, (sin (ω * t) + 2)` is strictly positive when `a < b`. -/
theorem integral_sin_add_two_pos {a b : ℝ} (hab : a < b) (ω : ℝ) :
    0 < ∫ t in a..b, (Real.sin (ω * t) + 2) := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t ↦ Real.sin (ω * t) + 2) MeasureTheory.volume a b :=
    (continuous_trigRaw ω).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono hab.le hint1 hint2 fun t ↦ by
    linarith [Real.neg_one_le_sin (ω * t)]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  linarith

/-- Pointwise nonnegativity of `trigInputDensity` on nondegenerate intervals `[a, b]`. -/
theorem trigInputDensity_nonneg {a b : ℝ} (hab : a < b) (ω x : ℝ) :
    0 ≤ trigInputDensity a b ω x := by
  by_cases hx : x ∈ Icc a b
  · rw [trigInputDensity_of_mem hx]
    refine div_nonneg ?_ (integral_sin_add_two_pos hab ω).le
    linarith [Real.neg_one_le_sin (ω * x)]
  · rw [trigInputDensity_of_notMem hx]

/-- Continuity of `trigInputDensity a b ω` restricted to `[a, b]`. -/
theorem continuousOn_trigInputDensity (a b ω : ℝ) :
    ContinuousOn (trigInputDensity a b ω) (Icc a b) :=
  ((continuous_trigRaw ω).div_const _).continuousOn.congr fun _ hx ↦
    trigInputDensity_of_mem hx

private lemma trigInputDensity_eq_indicator (a b ω : ℝ) :
    trigInputDensity a b ω =
      (Icc a b).indicator fun x ↦
        (Real.sin (ω * x) + 2) / ∫ t in a..b, (Real.sin (ω * t) + 2) := by
  ext x
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Borel measurability of `trigInputDensity a b ω`. -/
theorem measurable_trigInputDensity (a b ω : ℝ) : Measurable (trigInputDensity a b ω) := by
  rw [trigInputDensity_eq_indicator]
  exact ((continuous_trigRaw ω).div_const _).measurable.indicator measurableSet_Icc

/-- Integrability of `trigInputDensity a b ω` with respect to Lebesgue measure. -/
theorem integrable_trigInputDensity (a b ω : ℝ) :
    MeasureTheory.Integrable (trigInputDensity a b ω) := by
  rw [trigInputDensity_eq_indicator]
  exact ((continuous_trigRaw ω).div_const _).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

/-- The interval integral of `trigInputDensity a b ω` over `[a, b]` equals `1`. -/
theorem intervalIntegral_trigInputDensity_eq_one {a b : ℝ} (hab : a < b) (ω : ℝ) :
    (∫ x in a..b, trigInputDensity a b ω x) = 1 := by
  have hpos := integral_sin_add_two_pos hab ω
  have hcongr : EqOn (trigInputDensity a b ω)
      (fun x ↦ (Real.sin (ω * x) + 2) / ∫ t in a..b, (Real.sin (ω * t) + 2))
      (Set.uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    exact trigInputDensity_of_mem hx
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div, div_self hpos.ne']

/-- The Lebesgue integral of `ENNReal.ofReal (trigInputDensity a b ω x)` equals `1`. -/
theorem lintegral_ofReal_trigInputDensity_eq_one {a b : ℝ} (hab : a < b) (ω : ℝ) :
    (∫⁻ x, ENNReal.ofReal (trigInputDensity a b ω x)) = 1 := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume] trigInputDensity a b ω :=
    Filter.Eventually.of_forall fun x ↦ trigInputDensity_nonneg hab ω x
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (integrable_trigInputDensity a b ω) hnn]
  have hint_eq : (∫ x, trigInputDensity a b ω x) = 1 := by
    calc (∫ x, trigInputDensity a b ω x)
        = ∫ x, (Icc a b).indicator (trigInputDensity a b ω) x := by
          congr 1; ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]
      _ = ∫ x in Icc a b, trigInputDensity a b ω x :=
          MeasureTheory.integral_indicator measurableSet_Icc
      _ = ∫ x in Ioc a b, trigInputDensity a b ω x :=
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
      _ = ∫ x in a..b, trigInputDensity a b ω x :=
          (intervalIntegral.integral_of_le hab.le).symm
      _ = 1 := intervalIntegral_trigInputDensity_eq_one hab ω
  rw [hint_eq, ENNReal.ofReal_one]

/-- Probability measure on `ℝ` with density `trigInputDensity a b ω` with respect to Lebesgue
measure. -/
noncomputable def trigInputMeasure (a b ω : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (trigInputDensity a b ω x)

/-- Definitional expansion of `trigInputMeasure`. -/
theorem trigInputMeasure_def (a b ω : ℝ) :
    trigInputMeasure a b ω =
      MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (trigInputDensity a b ω x) := by
  rfl

/-- For `a < b`, `trigInputMeasure a b ω` is a probability measure. -/
theorem isProbabilityMeasure_trigInputMeasure {a b : ℝ} (hab : a < b) (ω : ℝ) :
    MeasureTheory.IsProbabilityMeasure (trigInputMeasure a b ω) := by
  refine ⟨?_⟩
  rw [trigInputMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.setLIntegral_univ]
  exact lintegral_ofReal_trigInputDensity_eq_one hab ω

/-- Almost every sample under `trigInputMeasure a b ω` lies in `[a, b]`. -/
theorem ae_mem_Icc_trigInputMeasure (a b ω : ℝ) :
    ∀ᵐ x ∂(trigInputMeasure a b ω), x ∈ Icc a b := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (trigInputDensity a b ω x) :=
    ENNReal.measurable_ofReal.comp (measurable_trigInputDensity a b ω)
  rw [MeasureTheory.ae_iff, trigInputMeasure_def, MeasureTheory.withDensity_apply_eq_zero hm]
  have h_empty :
      {x | ENNReal.ofReal (trigInputDensity a b ω x) ≠ 0} ∩ {x | x ∉ Icc a b} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hne hx
    simp [hx] at hne
  rw [h_empty, MeasureTheory.measure_empty]

/-! ### Sections 1, 3, and 5(c): Forced Harmonic Oscillator ODE -/

/-- Exact solution `φ(ϕ, t) = k * ϕ + A * cos (ω * t + ϕ)` of the forced harmonic oscillator
with random phase parameter `ϕ`. -/
noncomputable def forcedHarmonicMap (k A ω t ϕ : ℝ) : ℝ :=
  k * ϕ + A * Real.cos (ω * t + ϕ)

/-- Definitional expansion of `forcedHarmonicMap`. -/
theorem forcedHarmonicMap_def (k A ω t ϕ : ℝ) :
    forcedHarmonicMap k A ω t ϕ = k * ϕ + A * Real.cos (ω * t + ϕ) := by
  rfl

/-- Pointwise evaluation of `forcedHarmonicMap`. -/
@[simp]
theorem forcedHarmonicMap_apply (k A ω t ϕ : ℝ) :
    forcedHarmonicMap k A ω t ϕ = k * ϕ + A * Real.cos (ω * t + ϕ) := by
  rfl

/-- First time derivative of `forcedHarmonicMap k A ω · ϕ`. -/
theorem hasDerivAt_forcedHarmonicMap_time (k A ω t ϕ : ℝ) :
    HasDerivAt (fun s ↦ forcedHarmonicMap k A ω s ϕ) (-A * ω * Real.sin (ω * t + ϕ)) t := by
  have hlin : HasDerivAt (fun s ↦ ω * s + ϕ) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const ϕ
  have hcos := (Real.hasDerivAt_cos (ω * t + ϕ)).comp t hlin
  convert (hcos.const_mul A).const_add (k * ϕ) using 1
  · ext s; simp
  · ring

/-- Second time derivative of `forcedHarmonicMap k A ω · ϕ`. -/
theorem hasDerivAt_deriv_forcedHarmonicMap_time (k A ω t ϕ : ℝ) :
    HasDerivAt (deriv fun s ↦ forcedHarmonicMap k A ω s ϕ)
      (-A * ω ^ 2 * Real.cos (ω * t + ϕ)) t := by
  have hderiv : (deriv fun s ↦ forcedHarmonicMap k A ω s ϕ) =
      fun s ↦ -A * ω * Real.sin (ω * s + ϕ) := by
    ext s
    exact (hasDerivAt_forcedHarmonicMap_time k A ω s ϕ).deriv
  rw [hderiv]
  have hlin : HasDerivAt (fun s ↦ ω * s + ϕ) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const ϕ
  have hsin := (Real.hasDerivAt_sin (ω * t + ϕ)).comp t hlin
  convert hsin.const_mul (-A * ω) using 1
  · ext s; simp
  · ring

/-- `forcedHarmonicMap` solves the forced harmonic oscillator ODE `ω⁻² y'' + y = k * ϕ` when
`ω ≠ 0`. -/
theorem forcedHarmonicMap_solves_ode (k A ω t ϕ : ℝ) (hω : ω ≠ 0) :
    (ω ^ 2)⁻¹ * deriv (deriv fun s ↦ forcedHarmonicMap k A ω s ϕ) t +
        forcedHarmonicMap k A ω t ϕ = k * ϕ := by
  rw [(hasDerivAt_deriv_forcedHarmonicMap_time k A ω t ϕ).deriv, forcedHarmonicMap_apply]
  field_simp
  ring

/-- Exact initial position and initial velocity of `forcedHarmonicMap k A ω · ϕ` at `t = 0`. -/
theorem forcedHarmonicMap_initial_cond (k A ω ϕ : ℝ) :
    forcedHarmonicMap k A ω 0 ϕ = k * ϕ + A * Real.cos ϕ ∧
      deriv (fun s ↦ forcedHarmonicMap k A ω s ϕ) 0 = -A * ω * Real.sin ϕ := by
  refine ⟨by simp, ?_⟩
  rw [(hasDerivAt_forcedHarmonicMap_time k A ω 0 ϕ).deriv]
  simp

/-- Counterexample showing that for `A ≠ 0` and `ω ≠ 0`, at `ϕ = π / 2`, `forcedHarmonicMap` does
not satisfy the initial conditions `y(0) = k * ϕ + A` and `y'(0) = 0`. -/
theorem forcedHarmonicMap_initial_cond_erratum {k A ω : ℝ} (hA : A ≠ 0) (hω : ω ≠ 0) :
    forcedHarmonicMap k A ω 0 (Real.pi / 2) ≠ k * (Real.pi / 2) + A ∧
      deriv (fun s ↦ forcedHarmonicMap k A ω s (Real.pi / 2)) 0 ≠ 0 := by
  have h := forcedHarmonicMap_initial_cond k A ω (Real.pi / 2)
  rw [Real.cos_pi_div_two, mul_zero, add_zero, Real.sin_pi_div_two, mul_one] at h
  refine ⟨?_, ?_⟩
  · rw [h.1]
    intro heq
    exact hA (by linarith)
  · rw [h.2]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hω

/-- Derivative of `forcedHarmonicMap k A ω t` with respect to the phase variable `ϕ`. -/
theorem hasDerivAt_forcedHarmonicMap_phase (k A ω t ϕ : ℝ) :
    HasDerivAt (forcedHarmonicMap k A ω t) (k - A * Real.sin (ω * t + ϕ)) ϕ := by
  have hlin : HasDerivAt (fun ψ ↦ ω * t + ψ) 1 ϕ := by
    simpa using (hasDerivAt_id ϕ).const_add (ω * t)
  have hcos := (Real.hasDerivAt_cos (ω * t + ϕ)).comp ϕ hlin
  convert ((hasDerivAt_id ϕ).const_mul k).add (hcos.const_mul A) using 1
  · ext ψ; simp
  · ring

/-- Continuous differentiability of `forcedHarmonicMap k A ω t` in the phase variable `ϕ`. -/
theorem contDiff_forcedHarmonicMap_phase (k A ω t : ℝ) :
    ContDiff ℝ 1 (forcedHarmonicMap k A ω t) := by
  have h_eq : forcedHarmonicMap k A ω t = fun ψ ↦ k * ψ + A * Real.cos (ω * t + ψ) := by
    ext ψ; simp
  rw [h_eq]
  exact (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.add contDiff_id)))

/-! ### Sections 1 and 5(a): Logistic Map (`Dynamics.logisticMap`) and Third Iterate -/

/-- Global upper bound `Dynamics.logisticMap r x ≤ r / 4` when `0 ≤ r`. -/
theorem logisticMap_le_div_four {r : ℝ} (hr0 : 0 ≤ r) {x : ℝ} :
    Dynamics.logisticMap r x ≤ r / 4 := by
  rw [Dynamics.logisticMap_apply]
  nlinarith [mul_nonneg hr0 (sq_nonneg (x - 1 / 2))]

/-- Derivative `L'(x) = r * (1 - 2 * x)` of `Dynamics.logisticMap`. -/
theorem hasDerivAt_logisticMap (r x : ℝ) :
    HasDerivAt (Dynamics.logisticMap r) (r * (1 - 2 * x)) x := by
  have h := ((hasDerivAt_id x).const_mul r).mul ((hasDerivAt_id x).const_sub 1)
  convert h using 1
  · ext y; simp [Dynamics.logisticMap_apply]
  · simp only [id_eq]; ring

/-- Continuous differentiability of `Dynamics.logisticMap r` on `ℝ`. -/
theorem contDiff_logisticMap (r : ℝ) : ContDiff ℝ 1 (Dynamics.logisticMap r) := by
  have h_eq : Dynamics.logisticMap r = fun x ↦ r * x * (1 - x) := by
    ext x; exact Dynamics.logisticMap_apply r x
  rw [h_eq]
  exact (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)

/-- For `0 < r`, `Dynamics.logisticMap r` is a folding domain function on `[0, 1]` with nodes
`[0, 1 / 2, 1]`. -/
theorem isFoldingDomainFunction_logisticMap {r : ℝ} (hr : 0 < r) :
    IsFoldingDomainFunction (Dynamics.logisticMap r) 0 1 ![0, 1 / 2, 1] := by
  refine ⟨by norm_num, ?_, (contDiff_logisticMap r).contDiffOn, ?_, ?_⟩
  · refine Order.isStrictIntervalSubdivision_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · rfl
    · rfl
  · intro j x hx
    rw [(hasDerivAt_logisticMap r x).deriv]
    fin_cases j <;> dsimp at hx
    · exact mul_ne_zero hr.ne' (by linarith [hx.1, hx.2])
    · exact mul_ne_zero hr.ne' (by linarith [hx.1, hx.2])
  · intro j hj0 hjk
    obtain rfl : j = 1 := by omega
    refine Or.inr (Filter.Eventually.of_forall fun x ↦ ?_)
    change Dynamics.logisticMap r x ≤ Dynamics.logisticMap r (1 / 2)
    rw [Dynamics.logisticMap_half r]
    exact logisticMap_le_div_four hr.le

private lemma logisticMap_iterate_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) {x : ℝ}
    (hx : x ∈ Icc 0 1) : ∀ n : ℕ, (Dynamics.logisticMap r)^[n] x ∈ Icc 0 1
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact Dynamics.mapsTo_logisticMap_unitInterval hr0 hr4
      (logisticMap_iterate_mem_Icc hr0 hr4 hx n)

/-- Endpoint values, critical maximum `39 / 40`, and range containment `[0, 39 / 40]` for the
third iterate of `Dynamics.logisticMap (39 / 10)` on `[0, 1]`. -/
theorem logisticMap_ex5a_bounds :
    (Dynamics.logisticMap (39 / 10))^[3] 0 = 0 ∧
      (Dynamics.logisticMap (39 / 10))^[3] 1 = 0 ∧
      Dynamics.logisticMap (39 / 10) (1 / 2) = 39 / 40 ∧
      ∀ x ∈ Icc 0 1, (Dynamics.logisticMap (39 / 10))^[3] x ∈ Icc 0 (39 / 40) := by
  refine ⟨?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp [Function.iterate_succ_apply']
  · simp [Function.iterate_succ_apply']
  · rw [Dynamics.logisticMap_half]; norm_num
  · have h2 := logisticMap_iterate_mem_Icc (r := 39 / 10) (by norm_num) (by norm_num) hx 2
    rw [Function.iterate_succ_apply']
    refine ⟨(Dynamics.mapsTo_logisticMap_unitInterval (r := 39 / 10) (by norm_num)
      (by norm_num) h2).1, ?_⟩
    simpa [show (39 / 10 : ℝ) / 4 = 39 / 40 by norm_num] using
      logisticMap_le_div_four (r := 39 / 10) (by norm_num)
        (x := (Dynamics.logisticMap (39 / 10))^[2] x)

/-- Attainment of the upper bound `39 / 40` by `(Dynamics.logisticMap (39 / 10))^[3]` on
`[0, 1]`. -/
theorem exists_logisticMap_ex5a_max :
    ∃ x ∈ Icc 0 1, (Dynamics.logisticMap (39 / 10))^[3] x = 39 / 40 := by
  have hcont : ContinuousOn (Dynamics.logisticMap (39 / 10)) (Icc 0 (1 / 2)) :=
    (Dynamics.continuous_logisticMap (39 / 10)).continuousOn
  have h0 : Dynamics.logisticMap (39 / 10) 0 = 0 := Dynamics.logisticMap_zero _
  have hhalf : Dynamics.logisticMap (39 / 10) (1 / 2) = 39 / 40 := by
    rw [Dynamics.logisticMap_half]; norm_num
  have himg := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
  rw [h0, hhalf] at himg
  obtain ⟨y, hyI, hy⟩ :=
    himg (show (1 / 2 : ℝ) ∈ Icc 0 (39 / 40) from ⟨by norm_num, by norm_num⟩)
  obtain ⟨x, hxI, hx⟩ :=
    himg (show y ∈ Icc 0 (39 / 40) from ⟨hyI.1, hyI.2.trans (by norm_num)⟩)
  refine ⟨x, ⟨hxI.1, hxI.2.trans (by norm_num)⟩, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hx, hy]
  exact hhalf

/-! ### Sections 1 and 5(b): Duffing and Pendulum Conservative Systems -/

/-- Total mechanical energy `E(y, v) = (1 / 2) * v ^ 2 + y ^ 4` of the Duffing oscillator
`y'' + 4 y^3 = 0`. -/
noncomputable def duffingEnergy (y v : ℝ) : ℝ := (1 / 2) * v ^ 2 + y ^ 4

/-- Definitional expansion of `duffingEnergy`. -/
theorem duffingEnergy_def (y v : ℝ) : duffingEnergy y v = (1 / 2) * v ^ 2 + y ^ 4 := by rfl

/-- Pointwise evaluation of `duffingEnergy`. -/
@[simp]
theorem duffingEnergy_apply (y v : ℝ) : duffingEnergy y v = (1 / 2) * v ^ 2 + y ^ 4 := by rfl

/-- Nonnegativity of `duffingEnergy`. -/
theorem duffingEnergy_nonneg (y v : ℝ) : 0 ≤ duffingEnergy y v := by
  simp only [duffingEnergy_apply]
  positivity

/-- Conservation of `duffingEnergy` along solutions of `y' = v, v' = -4 y^3`. -/
theorem duffingEnergy_constant_along_solution {y v : ℝ → ℝ} {t : ℝ}
    (hy : HasDerivAt y (v t) t) (hv : HasDerivAt v (-4 * (y t) ^ 3) t) :
    HasDerivAt (fun s ↦ duffingEnergy (y s) (v s)) 0 t := by
  have hv2 := (hv.pow 2).const_mul (1 / 2 : ℝ)
  have hy4 := hy.pow 4
  convert hv2.add hy4 using 1
  · ext s; simp
  · ring

/-- Global constancy of `duffingEnergy` along a solution of `y' = v, v' = -4 y^3` on `ℝ`. -/
theorem duffingEnergy_eq_of_solution {y v : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-4 * (y t) ^ 3) t) (t : ℝ) :
    duffingEnergy (y t) (v t) = duffingEnergy (y 0) (v 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (duffingEnergy_constant_along_solution (hy s) (hv s)).differentiableAt)
    (fun s ↦ (duffingEnergy_constant_along_solution (hy s) (hv s)).deriv) t 0

/-- Total mechanical energy `E(y, v) = (1 / 2) * v ^ 2 + (1 - cos y)` of the mathematical
pendulum `y'' + sin y = 0`. -/
noncomputable def pendulumEnergy (y v : ℝ) : ℝ := (1 / 2) * v ^ 2 + (1 - Real.cos y)

/-- Definitional expansion of `pendulumEnergy`. -/
theorem pendulumEnergy_def (y v : ℝ) :
    pendulumEnergy y v = (1 / 2) * v ^ 2 + (1 - Real.cos y) := by
  rfl

/-- Pointwise evaluation of `pendulumEnergy`. -/
@[simp]
theorem pendulumEnergy_apply (y v : ℝ) :
    pendulumEnergy y v = (1 / 2) * v ^ 2 + (1 - Real.cos y) := by
  rfl

/-- Nonnegativity of `pendulumEnergy`. -/
theorem pendulumEnergy_nonneg (y v : ℝ) : 0 ≤ pendulumEnergy y v := by
  simp only [pendulumEnergy_apply]
  have h1 : 0 ≤ (1 / 2 : ℝ) * v ^ 2 := by positivity
  linarith [Real.cos_le_one y]

/-- Conservation of `pendulumEnergy` along solutions of `y' = v, v' = -sin y`. -/
theorem pendulumEnergy_constant_along_solution {y v : ℝ → ℝ} {t : ℝ}
    (hy : HasDerivAt y (v t) t) (hv : HasDerivAt v (-Real.sin (y t)) t) :
    HasDerivAt (fun s ↦ pendulumEnergy (y s) (v s)) 0 t := by
  have hv2 := (hv.pow 2).const_mul (1 / 2 : ℝ)
  have hcos : HasDerivAt (fun s ↦ 1 - Real.cos (y s)) (-(-Real.sin (y t) * v t)) t :=
    ((Real.hasDerivAt_cos (y t)).comp t hy).const_sub 1
  convert hv2.add hcos using 1
  · ext s; simp
  · ring

/-- Global constancy of `pendulumEnergy` along a solution of `y' = v, v' = -sin y` on `ℝ`. -/
theorem pendulumEnergy_eq_of_solution {y v : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-Real.sin (y t)) t) (t : ℝ) :
    pendulumEnergy (y t) (v t) = pendulumEnergy (y 0) (v 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (pendulumEnergy_constant_along_solution (hy s) (hv s)).differentiableAt)
    (fun s ↦ (pendulumEnergy_constant_along_solution (hy s) (hv s)).deriv) t 0

/-- Any continuous pendulum trajectory starting at `y 0 = 0` with `|v 0| < 2` and conserving
`pendulumEnergy` remains strictly inside the separatrix strip `(-π, π)`. -/
theorem pendulum_orbit_sub_pi {y v : ℝ → ℝ} (hy0 : y 0 = 0) (hv0 : |v 0| < 2)
    (hcons : ∀ t, pendulumEnergy (y t) (v t) = pendulumEnergy (y 0) (v 0))
    (hy_cont : Continuous y) :
    ∀ t, y t ∈ Ioo (-Real.pi) Real.pi := by
  have he0 : pendulumEnergy (y 0) (v 0) < 2 := by
    rw [pendulumEnergy_apply, hy0, Real.cos_zero, sub_self, add_zero]
    have hsq : (v 0) ^ 2 < 4 := by nlinarith [abs_nonneg (v 0), sq_abs (v 0)]
    linarith
  have hcos_gt : ∀ s, -1 < Real.cos (y s) := by
    intro s
    have h := hcons s
    rw [pendulumEnergy_apply] at h
    have hv_nn : 0 ≤ (1 / 2 : ℝ) * (v s) ^ 2 := by positivity
    linarith
  intro t
  by_contra hnot
  have hpi : -Real.pi < 0 := neg_neg_iff_pos.mpr Real.pi_pos
  rcases not_and_or.mp hnot with hle | hge
  · have hmem : -Real.pi ∈ Icc (y t) (y 0) := ⟨not_lt.mp hle, by linarith⟩
    obtain ⟨s, -, hs⟩ := isPreconnected_uIcc.intermediate_value right_mem_uIcc left_mem_uIcc
      hy_cont.continuousOn hmem
    have := hcos_gt s
    rw [hs, Real.cos_neg, Real.cos_pi] at this
    linarith
  · have hmem : Real.pi ∈ Icc (y 0) (y t) := ⟨by linarith [Real.pi_pos], not_lt.mp hge⟩
    obtain ⟨s, -, hs⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc
      hy_cont.continuousOn hmem
    have := hcos_gt s
    rw [hs, Real.cos_pi] at this
    linarith

/-- Exact analytical solution `y_ϕ(t)` of the nonlinear pendulum IVP `\eqref{eq-5.3}`
(`y'' + sin y = 0, y(0) = 0, y'(0) = ϕ`) for initial velocity `|ϕ| < 2`, defined by quarter-period
time-shifting `Real.pendulumAngle`. -/
noncomputable def pendulumSolution (ϕ t : ℝ) : ℝ :=
  Real.pendulumAngle 1 (2 * Real.arcsin (ϕ / 2))
    (t - Real.pendulumPeriod 1 (2 * Real.arcsin (ϕ / 2)) / 4)

/-- Definitional expansion of `pendulumSolution`. -/
theorem pendulumSolution_def (ϕ t : ℝ) :
    pendulumSolution ϕ t = Real.pendulumAngle 1 (2 * Real.arcsin (ϕ / 2))
      (t - Real.pendulumPeriod 1 (2 * Real.arcsin (ϕ / 2)) / 4) := by
  rfl

private lemma abs_two_mul_arcsin_lt_pi {ϕ : ℝ} (hϕ : |ϕ| < 2) :
    |2 * Real.arcsin (ϕ / 2)| < Real.pi := by
  have hhalf := abs_lt.mp hϕ
  have hle1 : Real.arcsin (ϕ / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (ϕ / 2)
  have hle2 : -(Real.pi / 2) ≤ Real.arcsin (ϕ / 2) := Real.neg_pi_div_two_le_arcsin (ϕ / 2)
  have hne1 : Real.arcsin (ϕ / 2) ≠ Real.pi / 2 := fun h ↦ by
    have := congrArg Real.sin h
    rw [Real.sin_arcsin (by linarith) (by linarith), Real.sin_pi_div_two] at this
    linarith
  have hne2 : Real.arcsin (ϕ / 2) ≠ -(Real.pi / 2) := fun h ↦ by
    have := congrArg Real.sin h
    rw [Real.sin_arcsin (by linarith) (by linarith), Real.sin_neg, Real.sin_pi_div_two] at this
    linarith
  rw [abs_lt]
  constructor <;> linarith [lt_of_le_of_ne hle1 hne1, lt_of_le_of_ne hle2 hne2.symm]

private lemma sin_half_two_arcsin {ϕ : ℝ} (hϕ : |ϕ| < 2) :
    Real.sin ((2 * Real.arcsin (ϕ / 2)) / 2) = ϕ / 2 := by
  have hhalf := abs_lt.mp hϕ
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) (by linarith)]

/-- For `|ϕ| < 2`, `pendulumSolution ϕ` solves the pendulum IVP `\eqref{eq-5.3}`:
`y(0) = 0`, `y'(0) = ϕ`, `y''(t) = -sin (y(t))`, and `y(t) ∈ (-π, π)` for all `t`. -/
theorem pendulumSolution_ivp {ϕ : ℝ} (hϕ : |ϕ| < 2) :
    pendulumSolution ϕ 0 = 0 ∧
      deriv (pendulumSolution ϕ) 0 = ϕ ∧
      (∀ t : ℝ, HasDerivAt (deriv (pendulumSolution ϕ)) (-Real.sin (pendulumSolution ϕ t)) t) ∧
      (∀ t : ℝ, pendulumSolution ϕ t ∈ Ioo (-Real.pi) Real.pi) := by
  let θ₀ := 2 * Real.arcsin (ϕ / 2)
  let T := Real.pendulumPeriod 1 θ₀
  have hθ₀ : |θ₀| < Real.pi := abs_two_mul_arcsin_lt_pi hϕ
  have hsin : Real.sin (θ₀ / 2) = ϕ / 2 := sin_half_two_arcsin hϕ
  have hT4 : T / 4 = TauCeti.Real.legendreK (ϕ / 2) := by
    simp only [T, Real.pendulumPeriod_def, hsin]
    ring
  have hd1 : ∀ t : ℝ, HasDerivAt (pendulumSolution ϕ)
      (deriv (Real.pendulumAngle 1 θ₀) (t - T / 4)) t := fun t ↦ by
    have hcomp := (Real.hasDerivAt_pendulumAngle hθ₀ 1 (t - T / 4)).comp t
      ((hasDerivAt_id t).sub_const (T / 4))
    rw [mul_one, ← (Real.hasDerivAt_pendulumAngle hθ₀ 1 (t - T / 4)).deriv] at hcomp
    exact hcomp
  have hd_eq : deriv (pendulumSolution ϕ) = fun t ↦ deriv (Real.pendulumAngle 1 θ₀) (t - T / 4) :=
    funext fun t ↦ (hd1 t).deriv
  have hd1' : ∀ t : ℝ, HasDerivAt (pendulumSolution ϕ) (deriv (pendulumSolution ϕ) t) t :=
    fun t ↦ hd_eq ▸ hd1 t
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (pendulumSolution ϕ))
      (-Real.sin (pendulumSolution ϕ t)) t := fun t ↦ by
    rw [hd_eq]
    have hcomp : HasDerivAt (fun s ↦ deriv (Real.pendulumAngle 1 θ₀) (s - T / 4))
        (-Real.sin (pendulumSolution ϕ t)) t := by
      have hc := (Real.hasDerivAt_deriv_pendulumAngle hθ₀ 1 (t - T / 4)).comp t
        ((hasDerivAt_id t).sub_const (T / 4))
      simpa [Function.comp_def, pendulumSolution_def, θ₀, T] using hc
    exact hcomp
  have hy0 : pendulumSolution ϕ 0 = 0 := by
    rw [pendulumSolution_def, Real.pendulumAngle_def]
    change 2 * Real.arcsin (Real.sin (θ₀ / 2) * TauCeti.Real.jacobiSn (Real.sin (θ₀ / 2))
      (1 * (0 - T / 4) + TauCeti.Real.legendreK (Real.sin (θ₀ / 2)))) = 0
    rw [hsin, hT4, one_mul, zero_sub, neg_add_cancel, TauCeti.Real.jacobiSn_zero, mul_zero,
      Real.arcsin_zero, mul_zero]
  have hv0 : deriv (pendulumSolution ϕ) 0 = ϕ := by
    rw [(hd1 0).deriv, Real.deriv_pendulumAngle hθ₀ 1, zero_sub, hsin, hT4]
    simp [TauCeti.Real.jacobiCn_zero]
    ring
  have hcons : ∀ t : ℝ,
      pendulumEnergy (pendulumSolution ϕ t) (deriv (pendulumSolution ϕ) t) =
        pendulumEnergy (pendulumSolution ϕ 0) (deriv (pendulumSolution ϕ) 0) :=
    pendulumEnergy_eq_of_solution hd1' hd2
  have hcont : Continuous (pendulumSolution ϕ) := continuous_iff_continuousAt.mpr fun t ↦
    (hd1 t).continuousAt
  refine ⟨hy0, hv0, hd2, pendulum_orbit_sub_pi hy0 (by rwa [hv0]) hcons hcont⟩

end Papers.arxiv_2308_03455
