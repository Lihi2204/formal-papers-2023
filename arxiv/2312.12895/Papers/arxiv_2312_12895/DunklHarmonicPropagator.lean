module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklFreePropagator

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2312_12895.BesselKernel
import Papers.arxiv_2312_12895.DunklKernelAsymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Real-Time Wigner-Dunkl Harmonic Oscillator Propagator and Semigroup Law

Formalization of the real-time Wigner-Dunkl harmonic oscillator propagator (`\eqref{KHO}`),
Mehler reduction at `ν = 0`, parameter continuity, `ω → 0⁺` free-particle limit, and the
Chapman–Kolmogorov semigroup identity (`\eqref{KPIHO2}`) from Section 4 of Georg Junker,
*"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`),
under standard Lean axioms.

## Main declarations

* `dunklHOKernel`, `dunklHOKernel_eq_rescaled_free`, `dunklHOKernel_zero_order`,
  `continuousAt_dunklHOKernel_param`, `tendsto_dunklHOKernel_omega_zero`: harmonic oscillator
  propagator (`\eqref{KHO}`), Mehler reduction at `ν = 0`, parameter continuity, and `ω → 0⁺`
  free-particle limit.
* `dunklHOKernel_add`: Chapman–Kolmogorov semigroup identity (`\eqref{KPIHO2}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_12895

/-! ### 1. Wigner-Dunkl Harmonic Oscillator Propagator (`\eqref{KHO}`) -/

/-- Real-time Wigner-Dunkl harmonic oscillator propagator `K^{HO}(x, y; t)` (`\eqref{KHO}`).
Returns `0` outside the regular region `0 < ħ ∧ 0 < ω ∧ 0 < t ∧ 0 < Real.sin (ω * t) ∧ m ≠ 0`. -/
def dunklHOKernel (ν ħ ω t : ℝ) (m : ℂ) (x y : ℝ) : ℂ :=
  if 0 < ħ ∧ 0 < ω ∧ 0 < t ∧ 0 < Real.sin (ω * t) ∧ m ≠ 0 then
    ((dunklNormConst ν)⁻¹ : ℂ) *
      (m * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
        ((Real.cos (ω * t) / Real.sin (ω * t) : ℝ) : ℂ)) *
      dunklKernel ν (m * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
        (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)))
  else 0

/-- Definitional unfolding of `dunklHOKernel`. -/
theorem dunklHOKernel_def (ν ħ ω t : ℝ) (m : ℂ) (x y : ℝ) :
    dunklHOKernel ν ħ ω t m x y =
      if 0 < ħ ∧ 0 < ω ∧ 0 < t ∧ 0 < Real.sin (ω * t) ∧ m ≠ 0 then
        ((dunklNormConst ν)⁻¹ : ℂ) *
          (m * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ))) ^
            ((ν + 1 / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
            ((Real.cos (ω * t) / Real.sin (ω * t) : ℝ) : ℂ)) *
          dunklKernel ν (m * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
            (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)))
      else 0 := by rfl

/-- Symmetry of `dunklHOKernel` in `x` and `y`. -/
theorem dunklHOKernel_comm (ν ħ ω t : ℝ) (m : ℂ) (x y : ℝ) :
    dunklHOKernel ν ħ ω t m x y = dunklHOKernel ν ħ ω t m y x := by
  simp only [dunklHOKernel_def, add_comm (x ^ 2) (y ^ 2), mul_comm x y]

/-- Reflection invariance `K^{HO}(-x, -y; t) = K^{HO}(x, y; t)`. -/
theorem dunklHOKernel_neg_neg (ν ħ ω t : ℝ) (m : ℂ) (x y : ℝ) :
    dunklHOKernel ν ħ ω t m (-x) (-y) = dunklHOKernel ν ħ ω t m x y := by
  simp only [dunklHOKernel_def, neg_sq, neg_mul_neg]

/-- Representation of `dunklHOKernel` as an exponential gauge factor times `dunklFreeKernel`
at the rescaled time `u = sin (ω t) / ω`. -/
theorem dunklHOKernel_eq_rescaled_free (ν : ℝ) {ħ ω t : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (ht : 0 < t) (hsin : 0 < Real.sin (ω * t)) {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    dunklHOKernel ν ħ ω t m x y =
      Complex.exp (Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ)) *
          (((Real.cos (ω * t) - 1) / Real.sin (ω * t) : ℝ) : ℂ) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) *
        dunklFreeKernel ν ħ (Real.sin (ω * t) / ω) m x y := by
  have hu : 0 < ħ * (Real.sin (ω * t) / ω) := mul_pos hħ (div_pos hsin hω)
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hsC : (Real.sin (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  rw [dunklHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, ht, hsin, hm⟩ h,
    dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu, hm⟩ h]
  have h1 : m / (Complex.I * ((ħ * (Real.sin (ω * t) / ω) : ℝ) : ℂ)) =
      m * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) := by
    push_cast; field_simp [Complex.I_ne_zero, hħC, hωC, hsC]
  have h2 : m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * (Real.sin (ω * t) / ω) : ℝ) : ℂ)) =
      m * (ω : ℂ) * ((x * y : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) := by
    push_cast; field_simp [Complex.I_ne_zero, hħC, hωC, hsC]
  have hexp :
      Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ)) *
          (((Real.cos (ω * t) - 1) / Real.sin (ω * t) : ℝ) : ℂ) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) +
        -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) /
          (2 * Complex.I * ((ħ * (Real.sin (ω * t) / ω) : ℝ) : ℂ)) =
      Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
        ((Real.cos (ω * t) / Real.sin (ω * t) : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero, hħC, hωC, hsC]; rw [Complex.I_sq]; ring
  rw [h1, h2]
  calc _ = ((dunklNormConst ν)⁻¹ : ℂ) *
        (m * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ)) *
            (((Real.cos (ω * t) - 1) / Real.sin (ω * t) : ℝ) : ℂ) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) /
            (2 * Complex.I * ((ħ * (Real.sin (ω * t) / ω) : ℝ) : ℂ)))) *
        dunklKernel ν (m * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
          (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ))) := by rw [← Complex.exp_add, hexp]
    _ = _ := by ring

/-- Undeformed (`ν = 0`) harmonic oscillator propagator (Mehler kernel). -/
theorem dunklHOKernel_zero_order {ħ ω t : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) (ht : 0 < t)
    (hsin : 0 < Real.sin (ω * t)) {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    dunklHOKernel 0 ħ ω t m x y =
      (m * (ω : ℂ) / (2 * Real.pi * Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ))) ^
          ((1 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) *
          (((x ^ 2 + y ^ 2) * Real.cos (ω * t) - 2 * x * y : ℝ) : ℂ)) := by
  have hu : 0 < ħ * (Real.sin (ω * t) / ω) := mul_pos hħ (div_pos hsin hω)
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hsC : (Real.sin (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  rw [dunklHOKernel_eq_rescaled_free 0 hħ hω ht hsin hm x y,
    dunklFreeKernel_zero_order hu hm x y, mul_left_comm, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast
    field_simp [Complex.I_ne_zero, hħC, hωC, hsC, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · congr 1; push_cast; field_simp [hħC, hωC, hsC]; ring

private lemma cpow_div_I_factor {a : ℝ} (ha : 0 ≤ a) (m c : ℂ) :
    (m * (a : ℂ) / Complex.I) ^ c = ((a : ℂ) ^ c) * (m / Complex.I) ^ c := by
  rw [show m * (a : ℂ) / Complex.I = (a : ℂ) * (m / Complex.I) by ring,
    TauCeti.ofReal_mul_cpow ha]

/-- Joint continuity of `(ω, t) ↦ dunklHOKernel ν ħ ω t m x y` on
`{(ω, t) | 0 < ω ∧ 0 < t ∧ ω * t < π}`. -/
theorem continuousAt_dunklHOKernel_param {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t : ℝ} (hħ : 0 < ħ)
    (hω : 0 < ω) (ht : 0 < t) (hωt : ω * t < Real.pi) {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ dunklHOKernel ν ħ p.1 p.2 m x y) (ω, t) := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 < Real.pi} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const))
  let g : ℝ × ℝ → ℂ := fun p ↦
    ((dunklNormConst ν)⁻¹ : ℂ) *
      ((((p.1 / (ħ * Real.sin (p.1 * p.2))) ^ (ν + 1 / 2) : ℝ) : ℂ) *
        (m / Complex.I) ^ ((ν + 1 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * m * (p.1 : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
        ((Real.cos (p.1 * p.2) / Real.sin (p.1 * p.2) : ℝ) : ℂ)) *
      dunklKernel ν (m * (p.1 : ℂ) * ((x * y : ℝ) : ℂ) /
        (Complex.I * (ħ : ℂ) * (Real.sin (p.1 * p.2) : ℂ)))
  have hev : g =ᶠ[𝓝 (ω, t)] fun p : ℝ × ℝ ↦ dunklHOKernel ν ħ p.1 p.2 m x y := by
    filter_upwards [hopen.mem_nhds ⟨hω, ht, hωt⟩] with p ⟨hp1, hp2, hp12⟩
    have hsin : 0 < Real.sin (p.1 * p.2) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp1 hp2) hp12
    have hpos : 0 < p.1 / (ħ * Real.sin (p.1 * p.2)) := div_pos hp1 (mul_pos hħ hsin)
    rw [dunklHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hp1, hp2, hsin, hm⟩ h]
    dsimp only [g]
    rw [show m * (p.1 : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (p.1 * p.2) : ℂ)) =
        m * ((p.1 / (ħ * Real.sin (p.1 * p.2)) : ℝ) : ℂ) / Complex.I by push_cast; ring,
      cpow_div_I_factor hpos.le, ← Complex.ofReal_cpow hpos.le]
  refine ContinuousAt.congr ?_ hev
  have hsin : 0 < Real.sin (ω * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht) hωt
  have hpos : 0 < ω / (ħ * Real.sin (ω * t)) := div_pos hω (mul_pos hħ hsin)
  have hE : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  have hsc : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sin (p.1 * p.2)) (ω, t) :=
    Real.continuous_sin.continuousAt.comp (continuous_fst.mul continuous_snd).continuousAt
  have hcc : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cos (p.1 * p.2)) (ω, t) :=
    Real.continuous_cos.continuousAt.comp (continuous_fst.mul continuous_snd).continuousAt
  have hrat : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 / (ħ * Real.sin (p.1 * p.2))) (ω, t) :=
    continuous_fst.continuousAt.div (continuousAt_const.mul hsc) (mul_ne_zero hħ.ne' hsin.ne')
  have hpow : ContinuousAt
      (fun p : ℝ × ℝ ↦ (((p.1 / (ħ * Real.sin (p.1 * p.2))) ^ (ν + 1 / 2) : ℝ) : ℂ)) (ω, t) :=
    Complex.continuous_ofReal.continuousAt.comp (hrat.rpow_const (Or.inl hpos.ne'))
  have hexp : ContinuousAt (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * m * (p.1 : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
        ((Real.cos (p.1 * p.2) / Real.sin (p.1 * p.2) : ℝ) : ℂ))) (ω, t) :=
    Complex.continuous_exp.continuousAt.comp
      (((((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        continuous_fst.continuousAt)).div_const _).mul continuousAt_const).mul
        (Complex.continuous_ofReal.continuousAt.comp (hcc.div hsc hsin.ne'))))
  have hker : ContinuousAt (fun p : ℝ × ℝ ↦ dunklKernel ν (m * (p.1 : ℂ) * ((x * y : ℝ) : ℂ) /
      (Complex.I * (ħ : ℂ) * (Real.sin (p.1 * p.2) : ℂ)))) (ω, t) :=
    hE.continuousAt.comp (((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      continuous_fst.continuousAt)).mul continuousAt_const).div
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hsc))
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ.ne'))
        (Complex.ofReal_ne_zero.mpr hsin.ne')))
  exact ((continuousAt_const.mul (hpow.mul continuousAt_const)).mul hexp).mul hker

/-- Zero-frequency limit: `dunklHOKernel ν ħ ω t m x y → dunklFreeKernel ν ħ t m x y` as
`ω → 0⁺`. -/
theorem tendsto_dunklHOKernel_omega_zero {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (hħ : 0 < ħ)
    (ht : 0 < t) {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    Tendsto (fun ω : ℝ ↦ dunklHOKernel ν ħ ω t m x y) (𝓝[>] 0)
      (𝓝 (dunklFreeKernel ν ħ t m x y)) := by
  have hsin_slope : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
    rw [Real.cos_zero] at h
    exact h.congr fun u ↦ by simp [slope_def_field, Real.sin_zero]
  have hωt0 : Tendsto (fun ω : ℝ ↦ ω * t) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuousAt_id.mul continuousAt_const :
      ContinuousAt (fun ω : ℝ ↦ ω * t) 0).tendsto).mono_left nhdsWithin_le_nhds
  have hωt_ne : Tendsto (fun ω : ℝ ↦ ω * t) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hωt0
      (eventually_nhdsWithin_of_forall fun ω (hω : 0 < ω) ↦ (mul_pos hω ht).ne')
  have hu_lim : Tendsto (fun ω : ℝ ↦ Real.sin (ω * t) / ω) (𝓝[>] 0) (𝓝 t) := by
    have h1 := (hsin_slope.comp hωt_ne).const_mul t; rw [mul_one] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun ω (hω : 0 < ω) ↦ by
      dsimp only [Function.comp_apply]; field_simp [hω.ne', ht.ne'])
  have hcos_lim : Tendsto (fun ω : ℝ ↦ Real.cos (ω * t) - 1) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.cos_zero] using (Real.continuous_cos.continuousAt.tendsto.comp hωt0).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hexp_lim : Tendsto (fun ω : ℝ ↦
      Complex.exp (Complex.I * m / (2 * (ħ : ℂ)) *
        (((Real.cos (ω * t) - 1) / (Real.sin (ω * t) / ω) : ℝ) : ℂ) *
        ((x ^ 2 + y ^ 2 : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have hreal : Tendsto (fun ω : ℝ ↦
        (Real.cos (ω * t) - 1) / (Real.sin (ω * t) / ω)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.div_def] using hcos_lim.div hu_lim ht.ne'
    have hofReal : Tendsto (fun ω : ℝ ↦
        (((Real.cos (ω * t) - 1) / (Real.sin (ω * t) / ω) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
    simpa using ((tendsto_const_nhds.mul hofReal).mul tendsto_const_nhds).cexp
  have hfree_cont : ContinuousAt (fun u : ℝ ↦ dunklFreeKernel ν ħ u m x y) t := by
    let g : ℝ → ℂ := fun u ↦
      ((dunklNormConst ν)⁻¹ : ℂ) *
        (((((ħ * u)⁻¹) ^ (ν + 1 / 2) : ℝ) : ℂ) * (m / Complex.I) ^ ((ν + 1 / 2 : ℝ) : ℂ)) *
        Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * u : ℝ) : ℂ))) *
        dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * u : ℝ) : ℂ)))
    have hev : g =ᶠ[𝓝 t] fun u : ℝ ↦ dunklFreeKernel ν ħ u m x y := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
      have hhu : 0 < ħ * u := mul_pos hħ hu
      rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hhu, hm⟩ h]
      dsimp only [g]
      rw [show m / (Complex.I * ((ħ * u : ℝ) : ℂ)) = m * (((ħ * u)⁻¹ : ℝ) : ℂ) / Complex.I by
          push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hħ.ne',
            Complex.ofReal_ne_zero.mpr hu.ne'],
        cpow_div_I_factor (inv_nonneg.mpr hhu.le), ← Complex.ofReal_cpow (inv_nonneg.mpr hhu.le)]
    refine ContinuousAt.congr ?_ hev
    have hE : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
    have hht : 0 < ħ * t := mul_pos hħ ht
    have hinv : ContinuousAt (fun u : ℝ ↦ (ħ * u)⁻¹) t :=
      (continuousAt_const.mul continuousAt_id).inv₀ hht.ne'
    have hpow : ContinuousAt (fun u : ℝ ↦ ((((ħ * u)⁻¹) ^ (ν + 1 / 2) : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp (hinv.rpow_const (Or.inl (inv_pos.mpr hht).ne'))
    have hden : ContinuousAt (fun u : ℝ ↦ ((ħ * u : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    have hexp : ContinuousAt (fun u : ℝ ↦ Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) /
        (2 * Complex.I * ((ħ * u : ℝ) : ℂ)))) t :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.div
        (continuousAt_const.mul hden)
        (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hht.ne')))
    have hker : ContinuousAt (fun u : ℝ ↦ dunklKernel ν (m * ((x * y : ℝ) : ℂ) /
        (Complex.I * ((ħ * u : ℝ) : ℂ)))) t :=
      hE.continuousAt.comp (continuousAt_const.div (continuousAt_const.mul hden)
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hht.ne')))
    exact ((continuousAt_const.mul (hpow.mul continuousAt_const)).mul hexp).mul hker
  have hprod := hexp_lim.mul (hfree_cont.tendsto.comp hu_lim)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos ht)] with ω ⟨hω, hωlt⟩
  have hωt_lt : ω * t < Real.pi := (lt_div_iff₀ ht).mp hωlt
  have hsin : 0 < Real.sin (ω * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht) hωt_lt
  rw [dunklHOKernel_eq_rescaled_free ν hħ hω ht hsin hm x y]
  congr 2; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hħ.ne', Complex.ofReal_ne_zero.mpr hω.ne',
    Complex.ofReal_ne_zero.mpr hsin.ne']

/-! ### 2. Generalized Gaussian–Bessel Convolution & Chapman–Kolmogorov (`\eqref{KPIHO2}`) -/

private lemma exp_arg_scale_id {u₁ u₂ lam κ x y z : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hκ : κ ≠ 0) (hκu : κ * (u₁ + u₂) = u₁ + u₂ + 2 * lam * u₁ * u₂) :
    -lam * z ^ 2 + -(x ^ 2 + z ^ 2) / (2 * u₂) + -(z ^ 2 + y ^ 2) / (2 * u₁) =
      (-((κ - 1) / (2 * κ * u₂)) * x ^ 2 - ((κ - 1) / (2 * κ * u₁)) * y ^ 2) +
        (-((x / κ) ^ 2 + z ^ 2) / (2 * (u₂ / κ)) + -(z ^ 2 + (y / κ) ^ 2) / (2 * (u₁ / κ))) := by
  field_simp [hu₁, hu₂, hκ]
  linear_combination (κ * z ^ 2) * hκu

private lemma integral_exp_mul_besselTransitionDensity_of_pos {α u₁ u₂ lam : ℝ} (hα : -1 < α)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu : 0 < u₁ + u₂ + 2 * lam * u₁ * u₂) (x y : ℝ) :
    ∫ z in Set.Ioi (0 : ℝ),
        2 * z ^ (2 * α + 1) * Real.exp (-lam * z ^ 2) *
          besselTransitionDensity α u₂ x z * besselTransitionDensity α u₁ z y =
      Real.exp (-(lam * u₁ / (u₁ + u₂ + 2 * lam * u₁ * u₂)) * x ^ 2 -
          (lam * u₂ / (u₁ + u₂ + 2 * lam * u₁ * u₂)) * y ^ 2) *
        besselTransitionDensity α (u₁ + u₂ + 2 * lam * u₁ * u₂) x y := by
  let u : ℝ := u₁ + u₂ + 2 * lam * u₁ * u₂
  let κ : ℝ := u / (u₁ + u₂)
  have hκ : 0 < κ := div_pos hu (add_pos hu₁ hu₂)
  let t₁ : ℝ := u₁ / κ; let t₂ : ℝ := u₂ / κ
  have ht₁ : 0 < t₁ := div_pos hu₁ hκ; have ht₂ : 0 < t₂ := div_pos hu₂ hκ
  let x' : ℝ := x / κ; let y' : ℝ := y / κ
  have ht_sum : t₁ + t₂ = (u₁ + u₂) / κ := by dsimp [t₁, t₂]; ring
  have hpow_ratio : ∀ (a : ℝ), 0 < a →
      (2 * a) ^ (-(α + 1)) = κ ^ (-(α + 1)) * (2 * (a / κ)) ^ (-(α + 1)) := fun a ha ↦ by
    rw [show 2 * (a / κ) = (2 * a) / κ by ring, Real.div_rpow (by positivity) hκ.le,
      div_eq_mul_inv, mul_left_comm, ← Real.rpow_neg hκ.le, ← Real.rpow_add hκ,
      add_neg_cancel, Real.rpow_zero, mul_one]
  have hpt : ∀ z : ℝ,
      2 * z ^ (2 * α + 1) * Real.exp (-lam * z ^ 2) *
          besselTransitionDensity α u₂ x z * besselTransitionDensity α u₁ z y =
      (κ ^ (-(2 * (α + 1))) *
        Real.exp (-((κ - 1) / (2 * κ * u₂)) * x ^ 2 - ((κ - 1) / (2 * κ * u₁)) * y ^ 2)) *
        (2 * z ^ (2 * α + 1) * besselTransitionDensity α t₂ x' z *
          besselTransitionDensity α t₁ z y') := fun z ↦ by
    rw [besselTransitionDensity_def α u₂, besselTransitionDensity_def α u₁,
      besselTransitionDensity_def α t₂, besselTransitionDensity_def α t₁,
      ite_eq_left_iff.mpr fun h ↦ absurd hu₂ h, ite_eq_left_iff.mpr fun h ↦ absurd hu₁ h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h, ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h]
    have harg2 : x' * z / (2 * t₂) = x * z / (2 * u₂) := by
      dsimp [x', t₂]; field_simp [hκ.ne', hu₂.ne']
    have harg1 : z * y' / (2 * t₁) = z * y / (2 * u₁) := by
      dsimp [y', t₁]; field_simp [hκ.ne', hu₁.ne']
    have hexp_eq :
        -lam * z ^ 2 + -(x ^ 2 + z ^ 2) / (2 * u₂) + -(z ^ 2 + y ^ 2) / (2 * u₁) =
        (-((κ - 1) / (2 * κ * u₂)) * x ^ 2 - ((κ - 1) / (2 * κ * u₁)) * y ^ 2) +
          (-(x' ^ 2 + z ^ 2) / (2 * t₂) + -(z ^ 2 + y' ^ 2) / (2 * t₁)) :=
      exp_arg_scale_id hu₁.ne' hu₂.ne' hκ.ne' (div_mul_cancel₀ _ (add_pos hu₁ hu₂).ne')
    have hκ2 : κ ^ (-(α + 1)) * κ ^ (-(α + 1)) = κ ^ (-(2 * (α + 1))) := by
      rw [← Real.rpow_add hκ]; congr 1; ring
    rw [harg2, harg1, hpow_ratio u₂ hu₂, hpow_ratio u₁ hu₁]
    set H₂ := (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((x * z / (2 * u₂)) ^ 2 : ℝ) : ℂ)).re
    set H₁ := (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((z * y / (2 * u₁)) ^ 2 : ℝ) : ℂ)).re
    calc 2 * z ^ (2 * α + 1) * Real.exp (-lam * z ^ 2) *
          (κ ^ (-(α + 1)) * (2 * t₂) ^ (-(α + 1)) * Real.exp (-(x ^ 2 + z ^ 2) / (2 * u₂)) * H₂) *
          (κ ^ (-(α + 1)) * (2 * t₁) ^ (-(α + 1)) * Real.exp (-(z ^ 2 + y ^ 2) / (2 * u₁)) * H₁)
        = (κ ^ (-(α + 1)) * κ ^ (-(α + 1))) *
            (Real.exp (-lam * z ^ 2) * Real.exp (-(x ^ 2 + z ^ 2) / (2 * u₂)) *
              Real.exp (-(z ^ 2 + y ^ 2) / (2 * u₁))) *
            (2 * z ^ (2 * α + 1) * (2 * t₂) ^ (-(α + 1)) * (2 * t₁) ^ (-(α + 1)) * H₂ * H₁) := by
          ring
      _ = κ ^ (-(2 * (α + 1))) *
            (Real.exp (-((κ - 1) / (2 * κ * u₂)) * x ^ 2 - ((κ - 1) / (2 * κ * u₁)) * y ^ 2) *
              (Real.exp (-(x' ^ 2 + z ^ 2) / (2 * t₂)) *
                Real.exp (-(z ^ 2 + y' ^ 2) / (2 * t₁)))) *
            (2 * z ^ (2 * α + 1) * (2 * t₂) ^ (-(α + 1)) * (2 * t₁) ^ (-(α + 1)) * H₂ * H₁) := by
          rw [hκ2, ← Real.exp_add, ← Real.exp_add, hexp_eq, Real.exp_add, Real.exp_add]
      _ = _ := by ring
  simp_rw [hpt]
  rw [integral_const_mul, ← besselTransitionDensity_add hα ht₁ ht₂ x' y',
    besselTransitionDensity_def α (t₁ + t₂), besselTransitionDensity_def α u,
    ite_eq_left_iff.mpr fun h ↦ absurd (add_pos ht₁ ht₂) h,
    ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  have harg_fin : x' * y' / (2 * (t₁ + t₂)) = x * y / (2 * u) := by
    rw [ht_sum]; dsimp [x', y', κ, u]; field_simp [hu.ne', (add_pos hu₁ hu₂).ne']
  have hpow_fin : κ ^ (-(2 * (α + 1))) * (2 * (t₁ + t₂)) ^ (-(α + 1)) = (2 * u) ^ (-(α + 1)) := by
    have h2 : 2 * (t₁ + t₂) = (2 * u) / κ ^ 2 := by
      rw [ht_sum]; dsimp [κ, u]; field_simp [hu.ne', (add_pos hu₁ hu₂).ne']
    rw [h2, Real.div_rpow (by positivity) (sq_nonneg κ), div_eq_mul_inv,
      ← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ.le, ← Real.rpow_neg hκ.le,
      mul_left_comm, ← Real.rpow_add hκ,
      show -(2 * (α + 1)) + -((2 : ℕ) * -(α + 1)) = 0 by push_cast; ring,
      Real.rpow_zero, mul_one]
  have hexp_fin :
      (-((κ - 1) / (2 * κ * u₂)) * x ^ 2 - ((κ - 1) / (2 * κ * u₁)) * y ^ 2) +
        -(x' ^ 2 + y' ^ 2) / (2 * (t₁ + t₂)) =
      (-(lam * u₁ / u) * x ^ 2 - (lam * u₂ / u) * y ^ 2) + -(x ^ 2 + y ^ 2) / (2 * u) := by
    rw [ht_sum]; dsimp [x', y', κ, u]
    field_simp [hu₁.ne', hu₂.ne', (add_pos hu₁ hu₂).ne', hu.ne']; ring
  rw [harg_fin]
  set H := (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ)).re
  calc κ ^ (-(2 * (α + 1))) *
        Real.exp (-((κ - 1) / (2 * κ * u₂)) * x ^ 2 - ((κ - 1) / (2 * κ * u₁)) * y ^ 2) *
        ((2 * (t₁ + t₂)) ^ (-(α + 1)) * Real.exp (-(x' ^ 2 + y' ^ 2) / (2 * (t₁ + t₂))) * H)
      = (κ ^ (-(2 * (α + 1))) * (2 * (t₁ + t₂)) ^ (-(α + 1))) *
          (Real.exp (-((κ - 1) / (2 * κ * u₂)) * x ^ 2 - ((κ - 1) / (2 * κ * u₁)) * y ^ 2) *
            Real.exp (-(x' ^ 2 + y' ^ 2) / (2 * (t₁ + t₂)))) * H := by ring
    _ = (2 * u) ^ (-(α + 1)) *
          (Real.exp (-(lam * u₁ / u) * x ^ 2 - (lam * u₂ / u) * y ^ 2) *
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * u))) * H := by
        rw [hpow_fin, ← Real.exp_add, hexp_fin, Real.exp_add]
    _ = _ := by ring

private lemma eqOn_im_gt_of_I_mul {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {m : ℂ | 0 < m.im})
    (hg : AnalyticOnNhd ℂ g {m : ℂ | 0 < m.im})
    (hI : ∀ s : ℝ, 0 < s → f (Complex.I * (s : ℂ)) = g (Complex.I * (s : ℂ))) :
    Set.EqOn f g {m : ℂ | 0 < m.im} := by
  have hfreq : ∃ᶠ m in 𝓝[≠] Complex.I, f m = g m := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨U₀, hU₀_open, hIU₀, hsub⟩ := mem_nhdsWithin.mp hs
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₀_open Complex.I hIU₀
    let ε : ℝ := min (1 / 2) (r / 2)
    have hε : 0 < ε := lt_min (by norm_num) (half_pos hr)
    refine ⟨Complex.I * ((1 + ε : ℝ) : ℂ), hsub ⟨hball ?_, fun h ↦ ?_⟩, hI (1 + ε) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show Complex.I * ((1 + ε : ℝ) : ℂ) - Complex.I = Complex.I * (ε : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      linarith [min_le_right (1 / 2) (r / 2)]
    · have him := congrArg Complex.im h; simp at him; linarith
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_im_gt 0).isPreconnected
    (by simp : (Complex.I : ℂ) ∈ {m : ℂ | 0 < m.im}) hfreq

private lemma integrable_poly_mul_exp_dunkl {ν c : ℝ} (hν : -1 / 2 < ν) (hc : 0 < c) (n : ℕ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ n * Real.exp (-c * y ^ 2)) (dunklMeasure ν) := by
  have h1 : ∀ γ : ℝ, -1 < γ → Integrable (fun k : ℝ ↦ |k| ^ γ * Real.exp (-c * k ^ 2)) volume :=
    fun γ hγ ↦ by
      have hi : IntegrableOn (fun k : ℝ ↦ |k| ^ γ * Real.exp (-c * k ^ 2)) (Set.Ioi 0) volume :=
        (integrableOn_rpow_mul_exp_neg_mul_sq hc hγ).congr_fun
          (fun k (hk : 0 < k) ↦ by rw [abs_of_pos hk]) measurableSet_Ioi
      have hIci : IntegrableOn (fun k : ℝ ↦ |k| ^ γ * Real.exp (-c * k ^ 2)) (Set.Ici 0) volume :=
        by rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      have hIic : IntegrableOn (fun k : ℝ ↦ |k| ^ γ * Real.exp (-c * k ^ 2)) (Set.Iic 0) volume :=
        by
          have hmap : (volume : Measure ℝ) = Measure.map (Homeomorph.neg ℝ) volume :=
            (Measure.map_neg_eq_self (volume : Measure ℝ)).symm
          rw [hmap, (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff,
            show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext x; simp]
          exact hIci.congr_fun (fun k _ ↦ by simp [abs_neg]) measurableSet_Ici
      simpa [Set.Iic_union_Ici, integrableOn_univ] using hIic.union hIci
  rw [integrable_dunklMeasure_iff]
  have hdom : Integrable (fun y : ℝ ↦ (2 : ℝ) ^ n *
      (|y| ^ (2 * ν) * Real.exp (-c * y ^ 2) +
        |y| ^ (2 * ν + (n : ℝ)) * Real.exp (-c * y ^ 2))) volume :=
    ((h1 (2 * ν) (by linarith)).add
      (h1 (2 * ν + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))).const_mul _
  refine hdom.mono' ((continuous_abs.measurable.pow_const _).smul
    (by fun_prop : Continuous fun y : ℝ ↦ (1 + |y|) ^ n * Real.exp (-c * y ^ 2)).measurable
    ).aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 0} = 0)] with y hy0
  have hpow : (1 + |y|) ^ n ≤ (2 : ℝ) ^ n * (1 + |y| ^ n) := by
    have hmax : (1 + |y|) ^ n ≤ (2 * max 1 |y|) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 |y|, le_max_right 1 |y|]) n
    rw [mul_pow] at hmax
    refine hmax.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total 1 |y| with h | h
    · rw [max_eq_right h]; linarith [one_pow (M := ℝ) n]
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg y) n]
  have hp : |y| ^ (2 * ν + (n : ℝ)) = |y| ^ (2 * ν) * |y| ^ n := by
    rw [Real.rpow_add (abs_pos.mpr hy0), Real.rpow_natCast]
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc |y| ^ (2 * ν) * ((1 + |y|) ^ n * Real.exp (-c * y ^ 2))
      ≤ |y| ^ (2 * ν) * ((2 : ℝ) ^ n * (1 + |y| ^ n) * Real.exp (-c * y ^ 2)) := by gcongr
    _ = _ := by rw [hp]; ring

private lemma norm_deriv_dunklKernel_bound {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖deriv (dunklKernel ν) z‖ ≤ C * (1 + ‖z‖) * Real.exp |z.re| := by
  have hcont : Continuous (deriv (dunklKernel ν)) :=
    continuousOn_univ.mp ((analyticOnNhd_dunklKernel hν).deriv.continuousOn)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont.continuousOn
  let C₀ : ℝ := max M 0
  have hC₀ : 0 ≤ C₀ := le_max_right M 0
  have h2ν : 0 < 2 * ν + 1 := by linarith
  let C : ℝ := C₀ + (1 + 2 * |ν|) * (1 + 1 / (2 * ν + 1))
  refine ⟨C, add_nonneg hC₀ (by positivity), fun z ↦ ?_⟩
  have hexp : 1 ≤ Real.exp |z.re| := Real.one_le_exp (abs_nonneg _)
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hMb : ‖deriv (dunklKernel ν) z‖ ≤ C₀ :=
      (hM z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1)).trans (le_max_left _ _)
    have hC0 : C₀ ≤ C := le_add_of_nonneg_right (by positivity)
    have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖deriv (dunklKernel ν) z‖ ≤ C₀ * 1 * 1 := by linarith
      _ ≤ C * (1 + ‖z‖) * Real.exp |z.re| := by gcongr
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hd : deriv (dunklKernel ν) z =
        dunklKernel ν z - (ν : ℂ) / z * (dunklKernel ν z - dunklKernel ν (-z)) := by
      have hsub := congrArg (z⁻¹ * ·) (eq_sub_iff_add_eq.mpr (mul_deriv_dunklKernel_add hν z))
      rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hz0,
        one_mul] at hsub
      rw [hsub]; ring
    have hb1 := norm_dunklKernel_le hν z
    have hb2 := norm_dunklKernel_le hν (-z)
    rw [norm_neg, Complex.neg_re, abs_neg] at hb2
    have hinv : |ν| / ‖z‖ ≤ |ν| := div_le_self (abs_nonneg ν) hz1.le
    have h1z : 1 + ‖z‖ / (2 * ν + 1) ≤ (1 + 1 / (2 * ν + 1)) * (1 + ‖z‖) := by
      have h0 : 0 ≤ 1 / (2 * ν + 1) := by positivity
      rw [show ‖z‖ / (2 * ν + 1) = (1 / (2 * ν + 1)) * ‖z‖ by ring]; nlinarith [norm_nonneg z]
    calc ‖deriv (dunklKernel ν) z‖
        ≤ ‖dunklKernel ν z‖ + |ν| / ‖z‖ * (‖dunklKernel ν z‖ + ‖dunklKernel ν (-z)‖) := by
          rw [hd]; refine (norm_sub_le _ _).trans ?_; gcongr
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re| +
            |ν| * (2 * ((1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re|)) := by gcongr; linarith
      _ = (1 + 2 * |ν|) * (1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re| := by ring
      _ ≤ (1 + 2 * |ν|) * ((1 + 1 / (2 * ν + 1)) * (1 + ‖z‖)) * Real.exp |z.re| := by gcongr
      _ ≤ C * (1 + ‖z‖) * Real.exp |z.re| := by
          rw [← mul_assoc (1 + 2 * |ν|)]; dsimp [C]; gcongr; exact le_add_of_nonneg_left hC₀

private lemma dunklHOKernel_I_mul_ofReal {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t s : ℝ} (hħ : 0 < ħ)
    (hω : 0 < ω) (ht : 0 < t) (hsin : 0 < Real.sin (ω * t)) (hs : 0 < s) (x y : ℝ) :
    dunklHOKernel ν ħ ω t (Complex.I * (s : ℂ)) x y =
      ((Real.exp (-((Real.cos (ω * t) - 1) / (2 * (ħ * Real.sin (ω * t) / (s * ω)))) *
          (x ^ 2 + y ^ 2)) *
        (besselTransitionDensity (ν - 1 / 2) (ħ * Real.sin (ω * t) / (s * ω)) x y +
          x * y * besselTransitionDensity (ν + 1 / 2) (ħ * Real.sin (ω * t) / (s * ω)) x y) : ℝ) :
        ℂ) := by
  set u : ℝ := ħ * Real.sin (ω * t) / (s * ω)
  have hu : 0 < u := div_pos (mul_pos hħ hsin) (mul_pos hs hω)
  have hm0 : Complex.I * (s : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hsC : (Real.sin (ω * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hw : Complex.I * (s : ℂ) * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) =
      ((u⁻¹ : ℝ) : ℂ) := by
    dsimp [u]; push_cast; field_simp [Complex.I_ne_zero, hħC, hωC, hsC, hsc]
  have hpow : (((u⁻¹ : ℝ) : ℂ)) ^ ((ν + 1 / 2 : ℝ) : ℂ) =
      (((2 * u) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (inv_nonneg.mpr hu.le)]
    exact_mod_cast (by
      rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, Real.mul_rpow two_pos.le hu.le,
        Real.rpow_neg two_pos.le, Real.rpow_neg hu.le, mul_right_comm,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne', one_mul] :
      u⁻¹ ^ (ν + 1 / 2) = (2 * u) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2))
  have hexp : Complex.I * (Complex.I * (s : ℂ)) * (ω : ℂ) / (2 * (ħ : ℂ)) *
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) * ((Real.cos (ω * t) / Real.sin (ω * t) : ℝ) : ℂ) =
      ((-((Real.cos (ω * t) - 1) / (2 * u)) * (x ^ 2 + y ^ 2) + -(x ^ 2 + y ^ 2) / (2 * u) : ℝ) :
        ℂ) := by
    dsimp [u]; push_cast; field_simp [hħC, hωC, hsC, hsc]; rw [Complex.I_sq]; ring
  have hxy : Complex.I * (s : ℂ) * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
      (Complex.I * (ħ : ℂ) * (Real.sin (ω * t) : ℂ)) = ((x * y / u : ℝ) : ℂ) := by
    dsimp [u]; push_cast; field_simp [Complex.I_ne_zero, hħC, hωC, hsC, hsc]
  have hF1 : Complex.regularizedHGFun 0 {((ν + 1 / 2 : ℝ) : ℂ)}
      ((((x * y / u : ℝ) : ℂ) ^ 2) / 4) =
      (((Complex.regularizedHGFun 0 {((ν - 1 / 2 + 1 : ℝ) : ℂ)}
        (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    rw [show (((x * y / u : ℝ) : ℂ) ^ 2) / 4 = (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
      show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact
      Complex.regularizedHGFun_zero_singleton_ofReal_im _ _)
  have hF3 : Complex.regularizedHGFun 0 {((ν + 3 / 2 : ℝ) : ℂ)}
      ((((x * y / u : ℝ) : ℂ) ^ 2) / 4) =
      (((Complex.regularizedHGFun 0 {((ν + 1 / 2 + 1 : ℝ) : ℂ)}
        (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    rw [show (((x * y / u : ℝ) : ℂ) ^ 2) / 4 = (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
      show ν + 1 / 2 + 1 = ν + 3 / 2 by ring]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact
      Complex.regularizedHGFun_zero_singleton_ofReal_im _ _)
  have hG1 : (dunklNormConst ν)⁻¹ * Real.Gamma (ν + 1 / 2) = (2 : ℝ) ^ (-(ν + 1 / 2)) := by
    rw [dunklNormConst_def, mul_inv, mul_assoc,
      inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne', mul_one,
      Real.rpow_neg two_pos.le]
  have hG3 : (dunklNormConst ν)⁻¹ * Real.Gamma (ν + 3 / 2) / (2 * ν + 1) =
      (2 : ℝ) ^ (-(ν + 1 / 2)) / 2 := by
    rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have h12 : (ν + 1 / 2) / (2 * ν + 1) = 1 / 2 := by rw [div_eq_iff (by linarith)]; ring
    calc (dunklNormConst ν)⁻¹ * ((ν + 1 / 2) * Real.Gamma (ν + 1 / 2)) / (2 * ν + 1)
        = ((dunklNormConst ν)⁻¹ * Real.Gamma (ν + 1 / 2)) * ((ν + 1 / 2) / (2 * ν + 1)) := by ring
      _ = _ := by rw [hG1, h12]; ring
  have h2v : (2 : ℝ) ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hc1 : (dunklNormConst ν)⁻¹ * ((2 * u) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
      Real.Gamma (ν + 1 / 2) = (2 * u) ^ (-(ν - 1 / 2 + 1)) := by
    calc _ = ((dunklNormConst ν)⁻¹ * Real.Gamma (ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2) *
          (2 * u) ^ (-(ν + 1 / 2)) := by ring
      _ = _ := by
          rw [hG1, Real.rpow_neg two_pos.le, inv_mul_cancel₀ h2v, one_mul,
            show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
  have hc2 : (dunklNormConst ν)⁻¹ * ((2 * u) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
      (x * y / u / (2 * ν + 1)) * Real.Gamma (ν + 3 / 2) =
      x * y * (2 * u) ^ (-(ν + 1 / 2 + 1)) := by
    have h2up : (2 * u) ^ (-(ν + 1 / 2)) * (2 * u)⁻¹ = (2 * u) ^ (-(ν + 1 / 2 + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
    calc _ = ((dunklNormConst ν)⁻¹ * Real.Gamma (ν + 3 / 2) / (2 * ν + 1)) *
          (2 : ℝ) ^ (ν + 1 / 2) * (2 * u) ^ (-(ν + 1 / 2)) * (x * y / u) := by ring
      _ = (2 : ℝ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2) *
          (x * y * ((2 * u) ^ (-(ν + 1 / 2)) * (2 * u)⁻¹)) := by rw [hG3]; ring
      _ = _ := by rw [Real.rpow_neg two_pos.le, inv_mul_cancel₀ h2v, one_mul, h2up]
  rw [dunklHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, ht, hsin, hm0⟩ h,
    hw, hpow, hexp, hxy, dunklKernel_eq_regularizedHGFun hν,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, hF1, hF3, ← Complex.ofReal_exp, Real.exp_add,
    besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
    besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  exact_mod_cast (by
    set R1 := (Complex.regularizedHGFun 0 {((ν - 1 / 2 + 1 : ℝ) : ℂ)}
      (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ)).re
    set R3 := (Complex.regularizedHGFun 0 {((ν + 1 / 2 + 1 : ℝ) : ℂ)}
      (((x * y / (2 * u)) ^ 2 : ℝ) : ℂ)).re
    set E0 := Real.exp (-((Real.cos (ω * t) - 1) / (2 * u)) * (x ^ 2 + y ^ 2))
    set E1 := Real.exp (-(x ^ 2 + y ^ 2) / (2 * u))
    calc (dunklNormConst ν)⁻¹ * ((2 * u) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) * (E0 * E1) *
          (Real.Gamma (ν + 1 / 2) * R1 + x * y / u / (2 * ν + 1) * Real.Gamma (ν + 3 / 2) * R3)
        = E0 * (((dunklNormConst ν)⁻¹ * ((2 * u) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
            Real.Gamma (ν + 1 / 2)) * E1 * R1 +
          ((dunklNormConst ν)⁻¹ * ((2 * u) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
            (x * y / u / (2 * ν + 1)) * Real.Gamma (ν + 3 / 2)) * E1 * R3) := by ring
      _ = _ := by rw [hc1, hc2]; ring)

private lemma ho_integrand_bound_dF {ν c_cot a₂ a₁ r E_q B₂ B₁ D₂ D₁ S : ℝ}
    (hc : 0 ≤ c_cot) (hEq : 0 ≤ E_q) (hB₂ : 0 ≤ B₂) (hB₁ : 0 ≤ B₁) (hD₂ : 0 ≤ D₂) (hD₁ : 0 ≤ D₁)
    (hS3 : c_cot * B₂ * B₁ + |a₂| * D₂ * B₁ + |a₁| * B₂ * D₁ ≤ S)
    (w : ℂ) (z : ℝ)
    (hquad : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
        Real.exp |(w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)).re| *
        Real.exp |(w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)).re| ≤
      E_q * Real.exp (-(r * c_cot / 2) * z ^ 2))
    (hE2 : ‖dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ))‖ ≤
      B₂ * (1 + |z|) * Real.exp |(w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)).re|)
    (hE1 : ‖dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖ ≤
      B₁ * (1 + |z|) * Real.exp |(w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)).re|)
    (hdE2 : ‖deriv (dunklKernel ν) (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ))‖ ≤
      D₂ * (1 + |z|) * Real.exp |(w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)).re|)
    (hdE1 : ‖deriv (dunklKernel ν) (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖ ≤
      D₁ * (1 + |z|) * Real.exp |(w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)).re|)
    (hF_le : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
        dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖ ≤
      E_q * (B₂ * B₁) * (1 + |z|) ^ 2 * Real.exp (-(r * c_cot / 2) * z ^ 2)) :
    ‖(Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
        dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)) +
      Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        ((-Complex.I * (a₂ : ℂ)) * (z : ℂ) *
          deriv (dunklKernel ν) (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ))) *
        dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)) +
      Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
        ((-Complex.I * (a₁ : ℂ)) * (z : ℂ) *
          deriv (dunklKernel ν) (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)))‖ ≤
      E_q * S * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) := by
  have hz2 : z ^ 2 * (1 + |z|) ^ 2 ≤ (1 + |z|) ^ 4 := by
    have : z ^ 2 ≤ (1 + |z|) ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
    nlinarith [sq_nonneg (1 + |z|)]
  have hz1 : |z| * (1 + |z|) ^ 2 ≤ (1 + |z|) ^ 4 := by
    have h1 : |z| ≤ (1 + |z|) ^ 2 := by nlinarith [abs_nonneg z]
    nlinarith [sq_nonneg (1 + |z|)]
  have ha2 : ‖(-Complex.I * (a₂ : ℂ))‖ = |a₂| := by simp
  have ha1 : ‖(-Complex.I * (a₁ : ℂ))‖ = |a₁| := by simp
  have ht1_le : ‖(Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
      dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖ ≤
      E_q * (c_cot * B₂ * B₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) := by
    have hmul : (Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
        dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)) =
        (Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) *
        (Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
          dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
          dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))) := by ring
    rw [hmul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hc, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 := mul_le_mul_of_nonneg_left hF_le (mul_nonneg hc (sq_nonneg z))
    have h2 : c_cot * z ^ 2 *
          (E_q * (B₂ * B₁) * (1 + |z|) ^ 2 * Real.exp (-(r * c_cot / 2) * z ^ 2)) ≤
        E_q * (c_cot * B₂ * B₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) := by
      have h3 : E_q * (c_cot * B₂ * B₁) * (z ^ 2 * (1 + |z|) ^ 2) *
            Real.exp (-(r * c_cot / 2) * z ^ 2) ≤
          E_q * (c_cot * B₂ * B₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz2 (mul_nonneg hEq (mul_nonneg (mul_nonneg hc hB₂) hB₁)))
          (Real.exp_pos _).le
      linarith [show c_cot * z ^ 2 *
          (E_q * (B₂ * B₁) * (1 + |z|) ^ 2 * Real.exp (-(r * c_cot / 2) * z ^ 2)) =
          E_q * (c_cot * B₂ * B₁) * (z ^ 2 * (1 + |z|) ^ 2) *
            Real.exp (-(r * c_cot / 2) * z ^ 2) by ring]
    exact h1.trans h2
  have ht2_le : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      ((-Complex.I * (a₂ : ℂ)) * (z : ℂ) *
        deriv (dunklKernel ν) (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ))) *
      dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖ ≤
      E_q * (|a₂| * D₂ * B₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, ha2, Complex.norm_real, Real.norm_eq_abs]
    have hstep1 : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
          (|a₂| * |z| * ‖deriv (dunklKernel ν) (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ))‖) *
          ‖dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖ ≤
        (|a₂| * D₂ * B₁) * (|z| * (1 + |z|) ^ 2) *
          (‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
            Real.exp |(w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)).re| *
            Real.exp |(w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)).re|) := by
      have hmul := mul_le_mul
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdE2 (mul_nonneg (abs_nonneg a₂) (abs_nonneg z)))
          (norm_nonneg (Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2))))
        hE1 (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg a₂) (abs_nonneg z))
          (mul_nonneg (mul_nonneg hD₂ (by positivity)) (Real.exp_pos _).le)))
      exact hmul.trans_eq (by ring)
    refine hstep1.trans ?_
    have hmul2 : (|a₂| * D₂ * B₁) * (|z| * (1 + |z|) ^ 2) *
          (‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
            Real.exp |(w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)).re| *
            Real.exp |(w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)).re|) ≤
        (|a₂| * D₂ * B₁) * (1 + |z|) ^ 4 * (E_q * Real.exp (-(r * c_cot / 2) * z ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz1 (mul_nonneg (mul_nonneg (abs_nonneg a₂) hD₂) hB₁))
        hquad (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg a₂) hD₂) hB₁) (by positivity))
    exact hmul2.trans_eq (by ring)
  have ht3_le : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
      ((-Complex.I * (a₁ : ℂ)) * (z : ℂ) *
        deriv (dunklKernel ν) (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)))‖ ≤
      E_q * (|a₁| * B₂ * D₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, ha1, Complex.norm_real, Real.norm_eq_abs]
    have hstep1 : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
          ‖dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ))‖ *
          (|a₁| * |z| * ‖deriv (dunklKernel ν) (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖) ≤
        (|a₁| * B₂ * D₁) * (|z| * (1 + |z|) ^ 2) *
          (‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
            Real.exp |(w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)).re| *
            Real.exp |(w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)).re|) := by
      have hmul := mul_le_mul
        (mul_le_mul_of_nonneg_left hE2
          (norm_nonneg (Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2))))
        (mul_le_mul_of_nonneg_left hdE1 (mul_nonneg (abs_nonneg a₁) (abs_nonneg z)))
        (mul_nonneg (mul_nonneg (abs_nonneg a₁) (abs_nonneg z)) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hB₂ (by positivity))
          (Real.exp_pos _).le))
      exact hmul.trans_eq (by ring)
    refine hstep1.trans ?_
    have hmul2 : (|a₁| * B₂ * D₁) * (|z| * (1 + |z|) ^ 2) *
          (‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
            Real.exp |(w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)).re| *
            Real.exp |(w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)).re|) ≤
        (|a₁| * B₂ * D₁) * (1 + |z|) ^ 4 * (E_q * Real.exp (-(r * c_cot / 2) * z ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz1 (mul_nonneg (mul_nonneg (abs_nonneg a₁) hB₂) hD₁))
        hquad (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg a₁) hB₂) hD₁) (by positivity))
    exact hmul2.trans_eq (by ring)
  calc _ ≤ _ + _ + _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ E_q * (c_cot * B₂ * B₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) +
          E_q * (|a₂| * D₂ * B₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) +
          E_q * (|a₁| * B₂ * D₁) * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) :=
        add_le_add (add_le_add ht1_le ht2_le) ht3_le
    _ = E_q * (c_cot * B₂ * B₁ + |a₂| * D₂ * B₁ + |a₁| * B₂ * D₁) * (1 + |z|) ^ 4 *
          Real.exp (-(r * c_cot / 2) * z ^ 2) := by ring
    _ ≤ E_q * S * (1 + |z|) ^ 4 * Real.exp (-(r * c_cot / 2) * z ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 hEq) (by positivity))
          (Real.exp_pos _).le

private lemma ho_integrand_bound {ν c_cot a₂ a₁ : ℝ} (hν : -1 / 2 < ν) (hc : 0 < c_cot)
    (w₀ : ℂ) (hw₀ : 0 < w₀.im) :
    ∃ C ≥ 0, ∀ w ∈ Metric.ball w₀ (w₀.im / 2), ∀ z : ℝ,
      ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
          dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
          dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ))‖ ≤
        C * (1 + |z|) ^ 2 * Real.exp (-(w₀.im / 2 * c_cot / 2) * z ^ 2) ∧
      ‖(Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) *
          Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
          dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
          dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)) +
        Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
          ((-Complex.I * (a₂ : ℂ)) * (z : ℂ) *
            deriv (dunklKernel ν) (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ))) *
          dunklKernel ν (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)) +
        Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
          dunklKernel ν (w * (-Complex.I * (a₂ : ℂ)) * (z : ℂ)) *
          ((-Complex.I * (a₁ : ℂ)) * (z : ℂ) *
            deriv (dunklKernel ν) (w * (-Complex.I * (a₁ : ℂ)) * (z : ℂ)))‖ ≤
        C * (1 + |z|) ^ 4 * Real.exp (-(w₀.im / 2 * c_cot / 2) * z ^ 2) := by
  let α₂ : ℂ := -Complex.I * (a₂ : ℂ)
  let α₁ : ℂ := -Complex.I * (a₁ : ℂ)
  let A : ℝ := |a₂| + |a₁|
  obtain ⟨Cd, hCd, hd_le⟩ := norm_deriv_dunklKernel_bound hν
  have hre_negI (w : ℂ) (a z : ℝ) : (w * (-Complex.I * (a : ℂ)) * (z : ℂ)).re = w.im * a * z := by
    rw [show w * (-Complex.I * (a : ℂ)) * (z : ℂ) = (w * (-Complex.I)) * ((a * z : ℝ) : ℂ) by
        push_cast; ring,
      Complex.re_mul_ofReal]; simp [mul_assoc]
  set r : ℝ := w₀.im / 2
  have hr : 0 < r := half_pos hw₀
  set M : ℝ := ‖w₀‖ + r
  have hM0 : 0 ≤ M := by positivity
  have h2ν : 0 < 2 * ν + 1 := by linarith
  set E_q : ℝ := Real.exp ((3 * r * A) ^ 2 / (2 * (r * c_cot)))
  set B₂ : ℝ := 1 + M * |a₂| / (2 * ν + 1)
  set B₁ : ℝ := 1 + M * |a₁| / (2 * ν + 1)
  set D₂ : ℝ := Cd * (1 + M * |a₂|)
  set D₁ : ℝ := Cd * (1 + M * |a₁|)
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  set S : ℝ := B₂ * B₁ + c_cot * B₂ * B₁ + |a₂| * D₂ * B₁ + |a₁| * B₂ * D₁
  refine ⟨E_q * S, by positivity, fun w hw z ↦ ?_⟩
  have hball_im : r ≤ w.im ∧ w.im ≤ 3 * r := by
    have hdist := (Complex.abs_im_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [Complex.sub_im] at hdist
    dsimp [r] at hdist ⊢; constructor <;> linarith [(abs_lt.mp hdist).1, (abs_lt.mp hdist).2]
  have hwn : ‖w‖ ≤ M := by
    have h1 : ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
    rw [h1]; exact (norm_add_le _ _).trans (by linarith [mem_ball_iff_norm.mp hw])
  have hwim0 : 0 ≤ w.im := hr.le.trans hball_im.1
  have hexp_n : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ =
      Real.exp (-w.im * c_cot * z ^ 2) := by
    rw [Complex.norm_exp, show Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2 =
        (Complex.I * w) * ((c_cot * z ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_mul_ofReal, Complex.I_mul_re]; ring_nf
  have hquad : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
      Real.exp |(w * α₂ * (z : ℂ)).re| * Real.exp |(w * α₁ * (z : ℂ)).re| ≤
      E_q * Real.exp (-(r * c_cot / 2) * z ^ 2) := by
    rw [hexp_n, hre_negI w a₂ z, hre_negI w a₁ z, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hab2 : |w.im * a₂ * z| = w.im * |a₂| * |z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hwim0]
    have hab1 : |w.im * a₁ * z| = w.im * |a₁| * |z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hwim0]
    rw [hab2, hab1]
    have h1 : w.im * |a₂| * |z| + w.im * |a₁| * |z| ≤ 3 * r * A * |z| := by
      have : w.im * |a₂| * |z| + w.im * |a₁| * |z| = w.im * A * |z| := by dsimp [A]; ring
      rw [this]; gcongr; exact hball_im.2
    have h2 : r * c_cot * z ^ 2 ≤ w.im * c_cot * z ^ 2 := by gcongr; exact hball_im.1
    have hsq : 0 ≤ (r * c_cot / 2) * (|z| - 3 * r * A / (r * c_cot)) ^ 2 := by positivity
    have halg : (3 * r * A) ^ 2 / (2 * (r * c_cot)) - (r * c_cot / 2) * z ^ 2 -
        (-r * c_cot * z ^ 2 + 3 * r * A * |z|) =
        (r * c_cot / 2) * (|z| - 3 * r * A / (r * c_cot)) ^ 2 := by
      have hrc : r * c_cot ≠ 0 := (mul_pos hr hc).ne'
      rw [← sq_abs z]; field_simp [hrc]; ring
    linarith
  have hE2 : ‖dunklKernel ν (w * α₂ * (z : ℂ))‖ ≤
      B₂ * (1 + |z|) * Real.exp |(w * α₂ * (z : ℂ)).re| := by
    refine (norm_dunklKernel_le hν _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [norm_mul, norm_mul, show ‖α₂‖ = |a₂| by simp [α₂], Complex.norm_real, Real.norm_eq_abs]
    have : ‖w‖ * |a₂| * |z| / (2 * ν + 1) ≤ M * |a₂| / (2 * ν + 1) * |z| := by
      rw [mul_div_right_comm]; gcongr
    dsimp [B₂]; nlinarith [abs_nonneg z, show 0 ≤ M * |a₂| / (2 * ν + 1) by positivity]
  have hE1 : ‖dunklKernel ν (w * α₁ * (z : ℂ))‖ ≤
      B₁ * (1 + |z|) * Real.exp |(w * α₁ * (z : ℂ)).re| := by
    refine (norm_dunklKernel_le hν _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [norm_mul, norm_mul, show ‖α₁‖ = |a₁| by simp [α₁], Complex.norm_real, Real.norm_eq_abs]
    have : ‖w‖ * |a₁| * |z| / (2 * ν + 1) ≤ M * |a₁| / (2 * ν + 1) * |z| := by
      rw [mul_div_right_comm]; gcongr
    dsimp [B₁]; nlinarith [abs_nonneg z, show 0 ≤ M * |a₁| / (2 * ν + 1) by positivity]
  have hdE2 : ‖deriv (dunklKernel ν) (w * α₂ * (z : ℂ))‖ ≤
      D₂ * (1 + |z|) * Real.exp |(w * α₂ * (z : ℂ)).re| := by
    refine (hd_le _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [norm_mul, norm_mul, show ‖α₂‖ = |a₂| by simp [α₂], Complex.norm_real, Real.norm_eq_abs]
    calc Cd * (1 + ‖w‖ * |a₂| * |z|)
        ≤ Cd * (1 + M * |a₂| * |z|) := by gcongr
      _ ≤ Cd * ((1 + M * |a₂|) * (1 + |z|)) := by
          gcongr; nlinarith [abs_nonneg z, show 0 ≤ M * |a₂| by positivity]
      _ = D₂ * (1 + |z|) := by dsimp [D₂]; ring
  have hdE1 : ‖deriv (dunklKernel ν) (w * α₁ * (z : ℂ))‖ ≤
      D₁ * (1 + |z|) * Real.exp |(w * α₁ * (z : ℂ)).re| := by
    refine (hd_le _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [norm_mul, norm_mul, show ‖α₁‖ = |a₁| by simp [α₁], Complex.norm_real, Real.norm_eq_abs]
    calc Cd * (1 + ‖w‖ * |a₁| * |z|)
        ≤ Cd * (1 + M * |a₁| * |z|) := by gcongr
      _ ≤ Cd * ((1 + M * |a₁|) * (1 + |z|)) := by
          gcongr; nlinarith [abs_nonneg z, show 0 ≤ M * |a₁| by positivity]
      _ = D₁ * (1 + |z|) := by dsimp [D₁]; ring
  have hF_le : ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      dunklKernel ν (w * α₂ * (z : ℂ)) * dunklKernel ν (w * α₁ * (z : ℂ))‖ ≤
      E_q * (B₂ * B₁) * (1 + |z|) ^ 2 * Real.exp (-(r * c_cot / 2) * z ^ 2) := by
    rw [norm_mul, norm_mul]
    calc _ ≤ ‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
          (B₂ * (1 + |z|) * Real.exp |(w * α₂ * (z : ℂ)).re|) *
          (B₁ * (1 + |z|) * Real.exp |(w * α₁ * (z : ℂ)).re|) := by gcongr
      _ = (B₂ * B₁) * (1 + |z|) ^ 2 *
          (‖Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)‖ *
            Real.exp |(w * α₂ * (z : ℂ)).re| * Real.exp |(w * α₁ * (z : ℂ)).re|) := by ring
      _ ≤ (B₂ * B₁) * (1 + |z|) ^ 2 * (E_q * Real.exp (-(r * c_cot / 2) * z ^ 2)) := by gcongr
      _ = _ := by ring
  have hB_le_S : B₂ * B₁ ≤ S := by
    dsimp [S]; linarith [show 0 ≤ c_cot * B₂ * B₁ by positivity,
      show 0 ≤ |a₂| * D₂ * B₁ by positivity, show 0 ≤ |a₁| * B₂ * D₁ by positivity]
  have hS3 : c_cot * B₂ * B₁ + |a₂| * D₂ * B₁ + |a₁| * B₂ * D₁ ≤ S := by
    dsimp [S]; linarith [show 0 ≤ B₂ * B₁ by positivity]
  refine ⟨hF_le.trans (by gcongr), ?_⟩
  exact ho_integrand_bound_dF hc.le (Real.exp_pos _).le hB₂ hB₁ hD₂ hD₁ hS3 w z
    hquad hE2 hE1 hdE2 hdE1 hF_le

private lemma ho_integrand_analytic_and_integrable {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t₁ t₂ : ℝ}
    (hħ : 0 < ħ) (hω : 0 < ω) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hωt : ω * (t₁ + t₂) < Real.pi)
    (x y : ℝ) :
    (∀ m : ℂ, 0 < m.im → Integrable (fun z : ℝ ↦
      dunklHOKernel ν ħ ω t₂ m x z * dunklHOKernel ν ħ ω t₁ m z y) (dunklMeasure ν)) ∧
    AnalyticOnNhd ℂ (fun m : ℂ ↦
      ∫ z : ℝ, dunklHOKernel ν ħ ω t₂ m x z * dunklHOKernel ν ħ ω t₁ m z y ∂(dunklMeasure ν))
      {m : ℂ | 0 < m.im} := by
  have hs₁ : 0 < Real.sin (ω * t₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht₁) (by nlinarith)
  have hs₂ : 0 < Real.sin (ω * t₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht₂) (by nlinarith)
  have hs₁₂ : 0 < Real.sin (ω * (t₁ + t₂)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (add_pos ht₁ ht₂)) hωt
  let c_cot : ℝ :=
    ω / (2 * ħ) * (Real.cos (ω * t₂) / Real.sin (ω * t₂) + Real.cos (ω * t₁) / Real.sin (ω * t₁))
  have hc_cot : 0 < c_cot := by
    have heq : Real.cos (ω * t₂) / Real.sin (ω * t₂) + Real.cos (ω * t₁) / Real.sin (ω * t₁) =
        Real.sin (ω * (t₁ + t₂)) / (Real.sin (ω * t₁) * Real.sin (ω * t₂)) := by
      rw [mul_add ω t₁ t₂, Real.sin_add]; field_simp [hs₁.ne', hs₂.ne']
    dsimp only [c_cot]; rw [heq]; positivity
  let a₂ : ℝ := ω * x / (ħ * Real.sin (ω * t₂))
  let a₁ : ℝ := ω * y / (ħ * Real.sin (ω * t₁))
  let α₂ : ℂ := -Complex.I * (a₂ : ℂ)
  let α₁ : ℂ := -Complex.I * (a₁ : ℂ)
  let a_xy : ℝ := ω / (2 * ħ) *
    (x ^ 2 * (Real.cos (ω * t₂) / Real.sin (ω * t₂)) +
      y ^ 2 * (Real.cos (ω * t₁) / Real.sin (ω * t₁)))
  let c_pref : ℂ := (((dunklNormConst ν)⁻¹ ^ 2 *
    (ω / (ħ * Real.sin (ω * t₂))) ^ (ν + 1 / 2) *
    (ω / (ħ * Real.sin (ω * t₁))) ^ (ν + 1 / 2) : ℝ) : ℂ)
  let g₀ : ℂ → ℂ := fun w ↦ c_pref * ((w / Complex.I) ^ ((ν + 1 / 2 : ℝ) : ℂ)) ^ 2 *
    Complex.exp (Complex.I * w * (a_xy : ℂ))
  let F : ℂ → ℝ → ℂ := fun w z ↦
    Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      dunklKernel ν (w * α₂ * (z : ℂ)) * dunklKernel ν (w * α₁ * (z : ℂ))
  let dF : ℂ → ℝ → ℂ := fun w z ↦
    (Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      dunklKernel ν (w * α₂ * (z : ℂ)) * dunklKernel ν (w * α₁ * (z : ℂ)) +
    Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      (α₂ * (z : ℂ) * deriv (dunklKernel ν) (w * α₂ * (z : ℂ))) *
      dunklKernel ν (w * α₁ * (z : ℂ)) +
    Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2) *
      dunklKernel ν (w * α₂ * (z : ℂ)) *
      (α₁ * (z : ℂ) * deriv (dunklKernel ν) (w * α₁ * (z : ℂ)))
  have hfactor : ∀ w : ℂ, 0 < w.im → ∀ z : ℝ,
      dunklHOKernel ν ħ ω t₂ w x z * dunklHOKernel ν ħ ω t₁ w z y = g₀ w * F w z := by
    intro w hw z
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    have hs₁C : (Real.sin (ω * t₁) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₁.ne'
    have hs₂C : (Real.sin (ω * t₂) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₂.ne'
    rw [dunklHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, ht₂, hs₂, hw0⟩ h,
      dunklHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, ht₁, hs₁, hw0⟩ h]
    have hpos₂ : 0 < ω / (ħ * Real.sin (ω * t₂)) := div_pos hω (mul_pos hħ hs₂)
    have hpos₁ : 0 < ω / (ħ * Real.sin (ω * t₁)) := div_pos hω (mul_pos hħ hs₁)
    have hp₂ : (w * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t₂) : ℂ))) ^
        ((ν + 1 / 2 : ℝ) : ℂ) = (((ω / (ħ * Real.sin (ω * t₂))) ^ (ν + 1 / 2) : ℝ) : ℂ) *
        (w / Complex.I) ^ ((ν + 1 / 2 : ℝ) : ℂ) := by
      rw [show w * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t₂) : ℂ)) =
          w * ((ω / (ħ * Real.sin (ω * t₂)) : ℝ) : ℂ) / Complex.I by push_cast; ring,
        cpow_div_I_factor hpos₂.le, ← Complex.ofReal_cpow hpos₂.le]
    have hp₁ : (w * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t₁) : ℂ))) ^
        ((ν + 1 / 2 : ℝ) : ℂ) = (((ω / (ħ * Real.sin (ω * t₁))) ^ (ν + 1 / 2) : ℝ) : ℂ) *
        (w / Complex.I) ^ ((ν + 1 / 2 : ℝ) : ℂ) := by
      rw [show w * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t₁) : ℂ)) =
          w * ((ω / (ħ * Real.sin (ω * t₁)) : ℝ) : ℂ) / Complex.I by push_cast; ring,
        cpow_div_I_factor hpos₁.le, ← Complex.ofReal_cpow hpos₁.le]
    have harg₂ : w * (ω : ℂ) * ((x * z : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t₂) : ℂ)) =
        w * α₂ * (z : ℂ) := by
      dsimp [α₂, a₂]; push_cast; field_simp [Complex.I_ne_zero, hħC, hs₂C]; rw [Complex.I_sq]; ring
    have harg₁ : w * (ω : ℂ) * ((z * y : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * t₁) : ℂ)) =
        w * α₁ * (z : ℂ) := by
      dsimp [α₁, a₁]; push_cast; field_simp [Complex.I_ne_zero, hħC, hs₁C]; rw [Complex.I_sq]; ring
    have hexp_sum :
        Complex.I * w * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + z ^ 2 : ℝ) : ℂ) *
            ((Real.cos (ω * t₂) / Real.sin (ω * t₂) : ℝ) : ℂ) +
          Complex.I * w * (ω : ℂ) / (2 * (ħ : ℂ)) * ((z ^ 2 + y ^ 2 : ℝ) : ℂ) *
            ((Real.cos (ω * t₁) / Real.sin (ω * t₁) : ℝ) : ℂ) =
        Complex.I * w * (a_xy : ℂ) + Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2 := by
      dsimp [a_xy, c_cot]; push_cast; ring
    rw [hp₂, hp₁, harg₂, harg₁]
    dsimp only [g₀, F, c_pref]
    calc _ = (((dunklNormConst ν)⁻¹ ^ 2 * (ω / (ħ * Real.sin (ω * t₂))) ^ (ν + 1 / 2) *
          (ω / (ħ * Real.sin (ω * t₁))) ^ (ν + 1 / 2) : ℝ) : ℂ) *
          ((w / Complex.I) ^ ((ν + 1 / 2 : ℝ) : ℂ)) ^ 2 *
          (Complex.exp (Complex.I * w * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + z ^ 2 : ℝ) : ℂ) *
              ((Real.cos (ω * t₂) / Real.sin (ω * t₂) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * w * (ω : ℂ) / (2 * (ħ : ℂ)) * ((z ^ 2 + y ^ 2 : ℝ) : ℂ) *
              ((Real.cos (ω * t₁) / Real.sin (ω * t₁) : ℝ) : ℂ))) *
          dunklKernel ν (w * α₂ * (z : ℂ)) * dunklKernel ν (w * α₁ * (z : ℂ)) := by
            push_cast; ring
      _ = _ := by rw [← Complex.exp_add, hexp_sum, Complex.exp_add]; ring
  have hF_bd : ∀ w₀ : ℂ, 0 < w₀.im → ∃ C ≥ 0, ∀ w ∈ Metric.ball w₀ (w₀.im / 2), ∀ z : ℝ,
      ‖F w z‖ ≤ C * (1 + |z|) ^ 2 * Real.exp (-(w₀.im / 2 * c_cot / 2) * z ^ 2) ∧
      ‖dF w z‖ ≤ C * (1 + |z|) ^ 4 * Real.exp (-(w₀.im / 2 * c_cot / 2) * z ^ 2) :=
    fun w₀ hw₀ ↦ ho_integrand_bound (a₂ := a₂) (a₁ := a₁) hν hc_cot w₀ hw₀
  have hE : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  have hdE : Continuous (deriv (dunklKernel ν)) :=
    continuousOn_univ.mp ((analyticOnNhd_dunklKernel hν).deriv.continuousOn)
  have hF_int : ∀ m : ℂ, 0 < m.im → Integrable (F m) (dunklMeasure ν) := fun m hm ↦ by
    obtain ⟨C, _, hbd⟩ := hF_bd m hm
    refine ((integrable_poly_mul_exp_dunkl hν (show 0 < m.im / 2 * c_cot / 2 by positivity)
      2).const_mul C).mono' (by dsimp [F]; fun_prop : Continuous (F m)).aestronglyMeasurable
      (ae_of_all _ fun z ↦
        (hbd m (Metric.mem_ball_self (half_pos hm)) z).1.trans_eq (mul_assoc _ _ _))
  have hP_int : ∀ m : ℂ, 0 < m.im → Integrable (fun z : ℝ ↦
      dunklHOKernel ν ħ ω t₂ m x z * dunklHOKernel ν ħ ω t₁ m z y) (dunklMeasure ν) :=
    fun m hm ↦ ((hF_int m hm).const_mul (g₀ m)).congr (ae_of_all _ fun z ↦ (hfactor m hm z).symm)
  refine ⟨hP_int, ?_⟩
  have hU_open : IsOpen {m : ℂ | 0 < m.im} := isOpen_lt continuous_const Complex.continuous_im
  have hg₀_an : AnalyticOnNhd ℂ g₀ {m : ℂ | 0 < m.im} := by
    refine DifferentiableOn.analyticOnNhd (fun w₀ (hw₀ : 0 < w₀.im) ↦ ?_) hU_open
    have hslit : w₀ / Complex.I ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hw₀))
    have hd1 : HasDerivAt (fun w ↦ w / Complex.I) Complex.I⁻¹ w₀ :=
      ((hasDerivAt_id w₀).div_const Complex.I).congr_deriv (one_div Complex.I)
    have hd_pow := (hd1.cpow_const (c := ((ν + 1 / 2 : ℝ) : ℂ)) hslit).pow 2
    have hd_exp : DifferentiableAt ℂ (fun w ↦ Complex.exp (Complex.I * w * (a_xy : ℂ))) w₀ := by
      fun_prop
    exact ((hd_pow.differentiableAt.const_mul c_pref).mul hd_exp).differentiableWithinAt
  have hintF_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ z : ℝ, F w z ∂(dunklMeasure ν))
      {m : ℂ | 0 < m.im} := by
    refine DifferentiableOn.analyticOnNhd (fun w₀ (hw₀ : 0 < w₀.im) ↦ ?_) hU_open
    obtain ⟨C, _, hbd⟩ := hF_bd w₀ hw₀
    have h_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (dunklMeasure ν) := by
      filter_upwards [hU_open.mem_nhds hw₀] with w hw; exact (hF_int w hw).1
    have hd_meas : AEStronglyMeasurable (dF w₀) (dunklMeasure ν) :=
      (by dsimp [dF]; fun_prop : Continuous (dF w₀)).aestronglyMeasurable
    have h_diff : ∀ᵐ z ∂(dunklMeasure ν), ∀ w ∈ Metric.ball w₀ (w₀.im / 2),
        HasDerivAt (fun u ↦ F u z) (dF w z) w := by
      refine ae_of_all _ fun z w _ ↦ ?_
      have he : HasDerivAt (fun u ↦ Complex.exp (Complex.I * u * (c_cot : ℂ) * (z : ℂ) ^ 2))
          ((Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) *
            Complex.exp (Complex.I * w * (c_cot : ℂ) * (z : ℂ) ^ 2)) w := by
        have hlin : HasDerivAt (fun u ↦ Complex.I * u * (c_cot : ℂ) * (z : ℂ) ^ 2)
            (Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2) w :=
          (((hasDerivAt_id w).mul_const (Complex.I * (c_cot : ℂ) * (z : ℂ) ^ 2)).congr_deriv
            (one_mul _)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by dsimp only [id]; ring)
        exact hlin.cexp.congr_deriv (by ring)
      have hk2 : HasDerivAt (fun u ↦ dunklKernel ν (u * α₂ * (z : ℂ)))
          (α₂ * (z : ℂ) * deriv (dunklKernel ν) (w * α₂ * (z : ℂ))) w := by
        have hlin : HasDerivAt (fun u ↦ u * α₂ * (z : ℂ)) (α₂ * (z : ℂ)) w :=
          (((hasDerivAt_id w).mul_const (α₂ * (z : ℂ))).congr_deriv
            (one_mul _)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by dsimp only [id]; ring)
        exact (((differentiable_dunklKernel hν _).hasDerivAt).comp w hlin).congr_deriv (by ring)
      have hk1 : HasDerivAt (fun u ↦ dunklKernel ν (u * α₁ * (z : ℂ)))
          (α₁ * (z : ℂ) * deriv (dunklKernel ν) (w * α₁ * (z : ℂ))) w := by
        have hlin : HasDerivAt (fun u ↦ u * α₁ * (z : ℂ)) (α₁ * (z : ℂ)) w :=
          (((hasDerivAt_id w).mul_const (α₁ * (z : ℂ))).congr_deriv
            (one_mul _)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by dsimp only [id]; ring)
        exact (((differentiable_dunklKernel hν _).hasDerivAt).comp w hlin).congr_deriv (by ring)
      exact ((he.mul hk2).mul hk1).congr_deriv (by dsimp [dF]; ring)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w₀ (half_pos hw₀)) h_meas (hF_int w₀ hw₀) hd_meas
      (ae_of_all _ fun z w hw ↦ (hbd w hw z).2.trans_eq (mul_assoc _ _ _))
      ((integrable_poly_mul_exp_dunkl hν (show 0 < w₀.im / 2 * c_cot / 2 by positivity)
        4).const_mul C)
      h_diff).2.differentiableAt.differentiableWithinAt
  exact (hg₀_an.mul hintF_an).congr hU_open fun w hw ↦ by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun z ↦ (hfactor w hw z).symm)

/-- **Chapman–Kolmogorov semigroup identity** for `dunklHOKernel` (`\eqref{KPIHO2}`):
valid for ALL `-1 / 2 < ν`, `0 < ħ`, `0 < ω`, `0 < t₁`, `0 < t₂`, `ω * (t₁ + t₂) < π`,
`0 < m.im`, and all `x, y : ℝ`. -/
theorem dunklHOKernel_add {ν : ℝ} (hν : -1 / 2 < ν) {ħ ω t₁ t₂ : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hωt : ω * (t₁ + t₂) < Real.pi) {m : ℂ} (hm : 0 < m.im)
    (x y : ℝ) :
    dunklHOKernel ν ħ ω (t₁ + t₂) m x y =
      ∫ z : ℝ, dunklHOKernel ν ħ ω t₂ m x z * dunklHOKernel ν ħ ω t₁ m z y ∂(dunklMeasure ν) := by
  have hs₁ : 0 < Real.sin (ω * t₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht₁) (by nlinarith)
  have hs₂ : 0 < Real.sin (ω * t₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω ht₂) (by nlinarith)
  have hs₁₂ : 0 < Real.sin (ω * (t₁ + t₂)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (add_pos ht₁ ht₂)) hωt
  have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hand_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ dunklHOKernel ν ħ ω (t₁ + t₂) w x y)
      {w : ℂ | 0 < w.im} := by
    refine DifferentiableOn.analyticOnNhd (fun w₀ (hw₀ : 0 < w₀.im) ↦ ?_) hU_open
    let g : ℂ → ℂ := fun w ↦
      ((dunklNormConst ν)⁻¹ : ℂ) *
        (w * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * (t₁ + t₂)) : ℂ))) ^
          ((ν + 1 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * w * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
          ((Real.cos (ω * (t₁ + t₂)) / Real.sin (ω * (t₁ + t₂)) : ℝ) : ℂ)) *
        dunklKernel ν (w * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
          (Complex.I * (ħ : ℂ) * (Real.sin (ω * (t₁ + t₂)) : ℂ)))
    have hev : g =ᶠ[𝓝 w₀] fun w ↦ dunklHOKernel ν ħ ω (t₁ + t₂) w x y := by
      filter_upwards [hU_open.mem_nhds hw₀] with w (hw : 0 < w.im)
      rw [dunklHOKernel_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, add_pos ht₁ ht₂, hs₁₂, fun e ↦ by
          simp [e] at hw⟩ h]
    have hslit : w₀ * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * (t₁ + t₂)) : ℂ)) ∈
        Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      rw [show w₀ * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * (t₁ + t₂)) : ℂ)) =
          (-Complex.I * w₀) * ((ω / (ħ * Real.sin (ω * (t₁ + t₂))) : ℝ) : ℂ) by
          push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hħ.ne',
            Complex.ofReal_ne_zero.mpr hs₁₂.ne']; rw [Complex.I_sq]; ring,
        Complex.re_mul_ofReal]
      simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul,
        Complex.I_im, neg_mul, one_mul, zero_sub, neg_neg]
      exact mul_pos hw₀ (div_pos hω (mul_pos hħ hs₁₂))
    have hdg : DifferentiableAt ℂ g w₀ := by
      have h1 : DifferentiableAt ℂ
          (fun w ↦ (w * (ω : ℂ) / (Complex.I * (ħ : ℂ) * (Real.sin (ω * (t₁ + t₂)) : ℂ))) ^
            ((ν + 1 / 2 : ℝ) : ℂ)) w₀ :=
        ((differentiableAt_id.mul_const _).div_const _).cpow_const hslit
      have h2 : DifferentiableAt ℂ (fun w ↦ Complex.exp (Complex.I * w * (ω : ℂ) / (2 * (ħ : ℂ)) *
          ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
          ((Real.cos (ω * (t₁ + t₂)) / Real.sin (ω * (t₁ + t₂)) : ℝ) : ℂ))) w₀ := by fun_prop
      have h3 : DifferentiableAt ℂ (fun w ↦ dunklKernel ν (w * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
          (Complex.I * (ħ : ℂ) * (Real.sin (ω * (t₁ + t₂)) : ℂ)))) w₀ :=
        (differentiable_dunklKernel hν _).comp w₀ (by fun_prop)
      exact ((h1.const_mul _).mul h2).mul h3
    exact (hdg.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  have ⟨hP_int, hand_rhs⟩ := ho_integrand_analytic_and_integrable hν hħ hω ht₁ ht₂ hωt x y
  refine eqOn_im_gt_of_I_mul hand_lhs hand_rhs (fun s hs ↦ ?_) hm
  set u₁ : ℝ := ħ * Real.sin (ω * t₁) / (s * ω)
  set u₂ : ℝ := ħ * Real.sin (ω * t₂) / (s * ω)
  set u₁₂ : ℝ := ħ * Real.sin (ω * (t₁ + t₂)) / (s * ω)
  have hu₁ : 0 < u₁ := div_pos (mul_pos hħ hs₁) (mul_pos hs hω)
  have hu₂ : 0 < u₂ := div_pos (mul_pos hħ hs₂) (mul_pos hs hω)
  have hu₁₂ : 0 < u₁₂ := div_pos (mul_pos hħ hs₁₂) (mul_pos hs hω)
  let c₁ := Real.cos (ω * t₁); let c₂ := Real.cos (ω * t₂)
  let lam : ℝ := (c₂ - 1) / (2 * u₂) + (c₁ - 1) / (2 * u₁)
  have hu_eq : u₁ + u₂ + 2 * lam * u₁ * u₂ = u₁₂ := by
    dsimp [u₁, u₂, u₁₂, lam, c₁, c₂]
    rw [mul_add ω t₁ t₂, Real.sin_add]
    field_simp [hħ.ne', hω.ne', hs.ne', hs₁.ne', hs₂.ne']; ring
  let E_xy : ℝ := Real.exp (-((c₂ - 1) / (2 * u₂)) * x ^ 2 - ((c₁ - 1) / (2 * u₁)) * y ^ 2)
  let A₂ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν - 1 / 2) u₂ x z
  let B₂ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν + 1 / 2) u₂ x z
  let A₁ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν - 1 / 2) u₁ z y
  let B₁ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν + 1 / 2) u₁ z y
  let f₁ : ℝ → ℂ := fun z ↦ ((E_xy * Real.exp (-lam * z ^ 2) * (A₂ z * A₁ z) : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun z ↦
    ((E_xy * Real.exp (-lam * z ^ 2) * (x * y * (z ^ 2 * B₂ z * B₁ z)) : ℝ) : ℂ)
  let fo : ℝ → ℂ := fun z ↦
    ((E_xy * Real.exp (-lam * z ^ 2) * (x * z * B₂ z * A₁ z + y * z * A₂ z * B₁ z) : ℝ) : ℂ)
  let P (a b z : ℝ) : ℂ := dunklHOKernel ν ħ ω t₂ (Complex.I * (s : ℂ)) a z *
    dunklHOKernel ν ħ ω t₁ (Complex.I * (s : ℂ)) z b
  have hKR (a b z : ℝ) : P a b z =
      ((Real.exp (-((c₂ - 1) / (2 * u₂)) * a ^ 2 - ((c₁ - 1) / (2 * u₁)) * b ^ 2) *
        Real.exp (-lam * z ^ 2) *
        ((besselTransitionDensity (ν - 1 / 2) u₂ a z +
            a * z * besselTransitionDensity (ν + 1 / 2) u₂ a z) *
          (besselTransitionDensity (ν - 1 / 2) u₁ z b +
            z * b * besselTransitionDensity (ν + 1 / 2) u₁ z b)) : ℝ) : ℂ) := by
    dsimp [P]
    rw [dunklHOKernel_I_mul_ofReal hν hħ hω ht₂ hs₂ hs a z,
      dunklHOKernel_I_mul_ofReal hν hħ hω ht₁ hs₁ hs z b]
    have hexp_ab : Real.exp (-((c₂ - 1) / (2 * u₂)) * (a ^ 2 + z ^ 2)) *
          Real.exp (-((c₁ - 1) / (2 * u₁)) * (z ^ 2 + b ^ 2)) =
        Real.exp (-((c₂ - 1) / (2 * u₂)) * a ^ 2 - ((c₁ - 1) / (2 * u₁)) * b ^ 2) *
          Real.exp (-lam * z ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [lam]; ring
    exact_mod_cast (by
      calc _ = (Real.exp (-((c₂ - 1) / (2 * u₂)) * (a ^ 2 + z ^ 2)) *
            Real.exp (-((c₁ - 1) / (2 * u₁)) * (z ^ 2 + b ^ 2))) *
            ((besselTransitionDensity (ν - 1 / 2) u₂ a z +
              a * z * besselTransitionDensity (ν + 1 / 2) u₂ a z) *
            (besselTransitionDensity (ν - 1 / 2) u₁ z b +
              z * b * besselTransitionDensity (ν + 1 / 2) u₁ z b)) := by ring
        _ = _ := by rw [hexp_ab])
  have hI (a b : ℝ) : Integrable (P a b) (dunklMeasure ν) :=
    (ho_integrand_analytic_and_integrable hν hħ hω ht₁ ht₂ hωt a b).1 (Complex.I * (s : ℂ))
      (by simpa using hs)
  have hf1_int : Integrable f₁ (dunklMeasure ν) := by
    refine (((((hI x y).add (hI (-x) y)).add ((hI x (-y)).add (hI (-x) (-y)))).div_const 4)).congr
      (ae_of_all _ fun z ↦ ?_)
    change (P x y z + P (-x) y z + (P x (-y) z + P (-x) (-y) z)) / 4 = f₁ z
    rw [hKR x y z, hKR (-x) y z, hKR x (-y) z, hKR (-x) (-y) z]
    dsimp [f₁, E_xy, A₂, B₂, A₁, B₁]
    simp only [neg_sq, besselTransitionDensity_neg_left, besselTransitionDensity_neg_right]
    push_cast; ring
  have hf2_int : Integrable f₂ (dunklMeasure ν) := by
    refine (((((hI x y).sub (hI (-x) y)).sub ((hI x (-y)).sub (hI (-x) (-y)))).div_const 4)).congr
      (ae_of_all _ fun z ↦ ?_)
    change (P x y z - P (-x) y z - (P x (-y) z - P (-x) (-y) z)) / 4 = f₂ z
    rw [hKR x y z, hKR (-x) y z, hKR x (-y) z, hKR (-x) (-y) z]
    dsimp [f₂, E_xy, A₂, B₂, A₁, B₁]
    simp only [neg_sq, besselTransitionDensity_neg_left, besselTransitionDensity_neg_right]
    push_cast; ring
  have hsplit (z : ℝ) : P x y z = (f₁ z + f₂ z) + fo z := by
    rw [hKR x y z]; dsimp [f₁, f₂, fo, E_xy, A₂, B₂, A₁, B₁]; push_cast; ring
  have hf1_even : IsEvenFun f₁ := (isEvenFun_def _).mpr fun z ↦ by
    dsimp [f₁, A₂, A₁]; rw [neg_sq, besselTransitionDensity_neg_right,
      besselTransitionDensity_neg_left]
  have hf2_even : IsEvenFun f₂ := (isEvenFun_def _).mpr fun z ↦ by
    dsimp [f₂, B₂, B₁]; rw [neg_sq, besselTransitionDensity_neg_right,
      besselTransitionDensity_neg_left]
  have hfo_odd : IsOddFun fo := (isOddFun_def _).mpr fun z ↦ by
    dsimp [fo, A₂, B₂, A₁, B₁]; simp only [neg_sq, besselTransitionDensity_neg_left,
      besselTransitionDensity_neg_right]; push_cast; ring
  have hfo_int : Integrable fo (dunklMeasure ν) :=
    ((hI x y).sub (hf1_int.add hf2_int)).congr (ae_of_all _ fun z ↦ by
      rw [Pi.sub_apply, Pi.add_apply, hsplit z]; ring)
  have hint_eq : ∫ z : ℝ, P x y z ∂(dunklMeasure ν) =
      ∫ z : ℝ, f₁ z ∂(dunklMeasure ν) + ∫ z : ℝ, f₂ z ∂(dunklMeasure ν) := by
    rw [integral_congr_ae (ae_of_all _ hsplit)]
    have hadd := integral_add (hf1_int.add hf2_int) hfo_int
    dsimp only [Pi.add_apply] at hadd
    rw [hadd, integral_dunklMeasure_of_isOddFun ν hfo_odd, add_zero, integral_add hf1_int hf2_int]
  have hexp_comb :
      E_xy * Real.exp (-(lam * u₁ / u₁₂) * x ^ 2 - (lam * u₂ / u₁₂) * y ^ 2) =
      Real.exp (-((Real.cos (ω * (t₁ + t₂)) - 1) / (2 * u₁₂)) * (x ^ 2 + y ^ 2)) := by
    dsimp only [E_xy]; rw [← Real.exp_add]; congr 1
    have h1 : Real.cos (ω * (t₁ + t₂)) = c₁ * c₂ - Real.sin (ω * t₁) * Real.sin (ω * t₂) := by
      rw [mul_add ω t₁ t₂, Real.cos_add]
    have hsq1 : c₁ ^ 2 + Real.sin (ω * t₁) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hsq2 : c₂ ^ 2 + Real.sin (ω * t₂) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hs12' : Real.sin (ω * (t₁ + t₂)) =
        c₂ * Real.sin (ω * t₁) + Real.sin (ω * t₂) * c₁ := by
      rw [mul_add ω t₁ t₂, Real.sin_add]; ring
    have hden : c₂ * Real.sin (ω * t₁) + Real.sin (ω * t₂) * c₁ ≠ 0 := by
      rw [← hs12']; exact hs₁₂.ne'
    rw [h1]; dsimp [lam, u₁, u₂, u₁₂]
    rw [hs12']; field_simp [hħ.ne', hω.ne', hs.ne', hs₁.ne', hs₂.ne', hden]
    linear_combination -(x ^ 2 * Real.sin (ω * t₁) ^ 2) * hsq2 -
      (y ^ 2 * Real.sin (ω * t₂) ^ 2) * hsq1
  have hu_pos : 0 < u₁ + u₂ + 2 * lam * u₁ * u₂ := hu_eq ▸ hu₁₂
  have hf1_val : ∫ z : ℝ, f₁ z ∂(dunklMeasure ν) =
      ((Real.exp (-((Real.cos (ω * (t₁ + t₂)) - 1) / (2 * u₁₂)) * (x ^ 2 + y ^ 2)) *
        besselTransitionDensity (ν - 1 / 2) u₁₂ x y : ℝ) : ℂ) := by
    rw [integral_dunklMeasure_of_isEvenFun ν hf1_even, integral_besselMeasure1D_eq_setIntegral]
    have hR : ∫ z in Set.Ioi (0 : ℝ), (z ^ (2 * ν)) • f₁ z =
        (((∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) *
          (E_xy * Real.exp (-lam * z ^ 2) * (A₂ z * A₁ z)) : ℝ) : ℂ)) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by dsimp [f₁]; push_cast; rfl
    rw [hR, Complex.real_smul]
    exact_mod_cast (by
      have hconv := integral_exp_mul_besselTransitionDensity_of_pos (by linarith : -1 < ν - 1 / 2)
        hu₁ hu₂ hu_pos x y
      rw [hu_eq] at hconv
      calc 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) *
            (E_xy * Real.exp (-lam * z ^ 2) * (A₂ z * A₁ z))
          = E_xy * ∫ z in Set.Ioi (0 : ℝ), 2 * z ^ (2 * (ν - 1 / 2) + 1) *
              Real.exp (-lam * z ^ 2) * A₂ z * A₁ z := by
            rw [← integral_const_mul, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
            rw [show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]; ring
        _ = (E_xy * Real.exp (-(lam * u₁ / u₁₂) * x ^ 2 - (lam * u₂ / u₁₂) * y ^ 2)) *
              besselTransitionDensity (ν - 1 / 2) u₁₂ x y := by rw [hconv]; ring
        _ = _ := by rw [hexp_comb])
  have hf2_val : ∫ z : ℝ, f₂ z ∂(dunklMeasure ν) =
      ((Real.exp (-((Real.cos (ω * (t₁ + t₂)) - 1) / (2 * u₁₂)) * (x ^ 2 + y ^ 2)) *
        (x * y * besselTransitionDensity (ν + 1 / 2) u₁₂ x y) : ℝ) : ℂ) := by
    rw [integral_dunklMeasure_of_isEvenFun ν hf2_even, integral_besselMeasure1D_eq_setIntegral]
    have hR : ∫ z in Set.Ioi (0 : ℝ), (z ^ (2 * ν)) • f₂ z =
        (((∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) *
          (E_xy * Real.exp (-lam * z ^ 2) * (x * y * (z ^ 2 * B₂ z * B₁ z))) : ℝ) : ℂ)) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by dsimp [f₂]; push_cast; rfl
    rw [hR, Complex.real_smul]
    exact_mod_cast (by
      have hconv := integral_exp_mul_besselTransitionDensity_of_pos (by linarith : -1 < ν + 1 / 2)
        hu₁ hu₂ hu_pos x y
      rw [hu_eq] at hconv
      calc 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) *
            (E_xy * Real.exp (-lam * z ^ 2) * (x * y * (z ^ 2 * B₂ z * B₁ z)))
          = (E_xy * (x * y)) * ∫ z in Set.Ioi (0 : ℝ), 2 * z ^ (2 * (ν + 1 / 2) + 1) *
              Real.exp (-lam * z ^ 2) * B₂ z * B₁ z := by
            rw [← integral_const_mul, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
            rw [show 2 * (ν + 1 / 2) + 1 = 2 * ν + 2 by ring, Real.rpow_add hz, Real.rpow_two]
            ring
        _ = (E_xy * Real.exp (-(lam * u₁ / u₁₂) * x ^ 2 - (lam * u₂ / u₁₂) * y ^ 2)) *
              (x * y * besselTransitionDensity (ν + 1 / 2) u₁₂ x y) := by rw [hconv]; ring
        _ = _ := by rw [hexp_comb])
  change ∫ z : ℝ, P x y z ∂(dunklMeasure ν) = _ at hint_eq
  have hu12_eq : ħ * Real.sin (ω * (t₁ + t₂)) / (s * ω) = u₁₂ := rfl
  rw [hint_eq, hf1_val, hf2_val,
    dunklHOKernel_I_mul_ofReal hν hħ hω (add_pos ht₁ ht₂) hs₁₂ hs x y, hu12_eq]
  push_cast; ring

end Papers.arxiv_2312_12895

end
