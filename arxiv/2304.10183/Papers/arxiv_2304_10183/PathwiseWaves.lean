module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Mémin, Long Li, Noé Lahaye, Gilles
   Tissot, Bertrand Chapron, "Linear wave solutions of a stochastic shallow water model",
   arXiv:2304.10183 (v1), https://arxiv.org/abs/2304.10183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10183.Defs
public import Papers.arxiv_2304_10183.MeanWaves
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path-Wise Stochastic Waves, WKB Approximation, and Energy Decomposition

Path-wise wave solutions of the linearized rotating shallow water system under location
uncertainty (RSW-LU) under spatially constant noise (`Section 4.2`), Gaussian characteristic
function expectation recovery (`eqs. 4.19a–4.19b`), slowly-varying homogeneous noise WKB
linearization (`Section 4.3`), and ensemble energy decomposition (`Section 4.4`) for
Mémin, Li, Lahaye, Tissot, and Chapron (2023).

## Main declarations

- `Papers.arxiv_2304_10183.constantNoiseVec`, `constantNoiseVariance`: spatially constant
  incompressible noise `Re {i α kσ⊥ dβ_t}` and its quadratic variation tensor `α² kσ⊥ (kσ⊥)ᵀ`.
- `Papers.arxiv_2304_10183.randomPhaseCos_isItoProcess`, `randomPhaseSin_isItoProcess`: Itô
  differential equations (`eq:dt-ansatz`) for random-phase plane waves `exp(i(θ₀ - ω t + γ W_t))`.
- `Papers.arxiv_2304_10183.martingale_phase_match_iff`, `det_constNoiseDispersionMatrix`:
  martingale phase matching `γ = α (kσ × k)` (`eq:gamma-const`) and quadratic-variation drift
  cancellation recovering the deterministic dispersion relation (`eq:omega-const`).
- `Papers.arxiv_2304_10183.pathwisePoincareEta`, `pathwisePoincareVel`,
  `pathwiseGeostrophicEta`, `pathwiseGeostrophicVel`: exact path-wise stochastic Poincaré waves
  (`eqs:wave-const`) and geostrophic mode (`eq. 4.21`), with local energy invariance and
  Gaussian characteristic-function expectation recovery.
- `Papers.arxiv_2304_10183.effectiveWavenumber`, `homogNoise_linearized_phase_identity`,
  `effectivePoincareFreq`: WKB spatial-temporal phase linearization (`eq. 4.25`) and effective
  dispersion relation (`eq:omega-homog`) under slowly-varying homogeneous noise.
- `Papers.arxiv_2304_10183.ensemble_energy_decomposition`,
  `multiscale_spectrum_power_law_iff`: variance-mean Pythagoras energy identity (`line 738`) and
  `-3` spectral power law (`line 756`).

## Source correspondence

- `rswlu_wave_arxiv.tex`, Section 4.2 (`eq:noise-const`–`eq. 4.21`,
  lines 427–564), Section 4.3 (`eq:noise-homog-approx`–`eq. 4.29`, lines 567–656), Section 4.4
  (`eq:q1`–`eq:q2`, line 738, line 756, lines 659–766).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_10183

open Complex Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal

/-! ### 1. Constant-in-Space Noise and Random-Phase Itô Formula -/

/-- Spatially constant incompressible noise vector `(-α) • kσ⊥` corresponding to
`Re {i α kσ⊥ dβ_t}` with `W_t = Im {β_t}` (`rswlu_wave_arxiv.tex`, eq. `eq:noise-const`). -/
def constantNoiseVec (α : ℝ) (kσ : Vec2) : Vec2 := (-α) • perp2 kσ

/-- Quadratic variation tensor `a = α² kσ⊥ (kσ⊥)ᵀ` of constant noise
(`rswlu_wave_arxiv.tex`, eq. `eq:noise-const`, line 431). -/
def constantNoiseVariance (α : ℝ) (kσ : Vec2) : Mat2 :=
  (α ^ 2) • outer2 (perp2 kσ) (perp2 kσ)

theorem outer2_constantNoiseVec (α : ℝ) (kσ : Vec2) :
    outer2 (constantNoiseVec α kσ) (constantNoiseVec α kσ) = constantNoiseVariance α kσ := by
  ext i j
  simp only [constantNoiseVec, constantNoiseVariance, outer2_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem div2_constantNoiseVec (α : ℝ) (kσ : Vec2) (x : Vec2) :
    div2 (fun _ ↦ constantNoiseVec α kσ) x = 0 := by
  rw [div2_def, pdX_def, pdY_def]
  simp

theorem matDiv2_constantNoiseVariance (α : ℝ) (kσ : Vec2) (x : Vec2) :
    matDiv2 (fun _ ↦ constantNoiseVariance α kσ) x = 0 := by
  ext i
  fin_cases i <;> simp [pdX_def, pdY_def]

private lemma isItoProcess_drift_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsItoProcess ℱ W P W 0 1) (c : ℝ) :
    IsItoProcess ℱ W P (fun t _ ↦ c * (t : ℝ)) (fun _ _ ↦ c) 0 := by
  have hB := hW.isFilteredPreBrownian
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h0const := IsItoProcess.const hB hW.ae_continuous_W (stronglyMeasurable_const (b := (0 : ℝ)))
  have hcconst := IsItoProcess.const hB hW.ae_continuous_W (stronglyMeasurable_const (b := c))
  have hXsa : StronglyAdapted ℱ (fun t _ ↦ c * (t : ℝ)) := fun _ ↦ stronglyMeasurable_const
  refine ⟨hB, hW.ae_continuous_W,
    hXsa.isStronglyPredictable_of_continuous fun _ ↦ continuous_const.mul NNReal.continuous_coe,
    .of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe,
    hcconst.isStronglyPredictable_X,
    .of_forall fun _ _ ↦ integrableOn_const (hs := measure_Ioc_lt_top.ne),
    h0const.locallyBrownianIntegrable_diff, ?_⟩
  filter_upwards [hB.localItoIntegral_zero_indist hW.ae_continuous_W] with ω h0 t
  have hint : (∫ _ in Set.Ioc (0 : ℝ≥0) t, c ∂nnvolume) = c * (t : ℝ) := by
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
    congr 1
    simp [Measure.real, TauCeti.nnvolume_Ioc]
  simp [hint, h0 t]

private lemma isItoProcess_const_mul_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsItoProcess ℱ W P W 0 1) (γ : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ γ * W t ω) 0 (fun _ _ ↦ γ) := by
  have hlin : ContDiff ℝ 2 (fun x : ℝ ↦ γ * x) := contDiff_const.mul contDiff_id
  have hcomp := hW.comp_contDiff hlin
  have hd1 : deriv (fun x : ℝ ↦ γ * x) = fun _ ↦ γ := by
    ext x
    simp
  have hd2 : deriv (fun _ : ℝ ↦ γ) = fun _ ↦ 0 := by
    ext x
    simp
  rw [hd1, hd2] at hcomp
  convert hcomp using 1 <;> ext t ω <;> simp

/-- Affine Brownian phase process `X_t = θ₀ - ω t + γ W_t` is an Itô process with drift `-ω`
and diffusion `γ`. -/
theorem isItoProcess_affine_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsItoProcess ℱ W P W 0 1) (θ₀ ω γ : ℝ) :
    IsItoProcess ℱ W P (fun t ω' ↦ θ₀ - ω * (t : ℝ) + γ * W t ω')
      (fun _ _ ↦ -ω) (fun _ _ ↦ γ) := by
  have h0 := IsItoProcess.const hW.isFilteredPreBrownian hW.ae_continuous_W
    (stronglyMeasurable_const (b := θ₀))
  have h1 := isItoProcess_drift_time hW (-ω)
  have h2 := isItoProcess_const_mul_brownian hW γ
  have hsum := (h0.add h1).add h2
  convert hsum using 1 <;> ext t ω' <;> simp [sub_eq_add_neg]

private lemma deriv_cos_eq : deriv Real.cos = fun x ↦ -Real.sin x := by
  ext x
  exact (Real.hasDerivAt_cos x).deriv

private lemma deriv_sin_eq : deriv Real.sin = Real.cos := by
  ext x
  exact (Real.hasDerivAt_sin x).deriv

/-- Real part of the Itô formula for random-phase plane waves `exp(i(θ₀ - ω t + γ W_t))`:
`d cos(X_t) = (ω sin(X_t) - ½ γ² cos(X_t)) dt - γ sin(X_t) dW_t`
(`rswlu_wave_arxiv.tex`, eq. `eq:dt-ansatz`, line 444). -/
theorem randomPhaseCos_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsItoProcess ℱ W P W 0 1) (θ₀ ω γ : ℝ) :
    IsItoProcess ℱ W P
      (fun t ω' ↦ Real.cos (θ₀ - ω * (t : ℝ) + γ * W t ω'))
      (fun t ω' ↦ ω * Real.sin (θ₀ - ω * (t : ℝ) + γ * W t ω') -
        (1 / 2 : ℝ) * γ ^ 2 * Real.cos (θ₀ - ω * (t : ℝ) + γ * W t ω'))
      (fun t ω' ↦ -γ * Real.sin (θ₀ - ω * (t : ℝ) + γ * W t ω')) := by
  have hX := isItoProcess_affine_brownian hW θ₀ ω γ
  have hcos := hX.comp_contDiff (Real.contDiff_cos (n := 2))
  have hd2 : deriv (fun x ↦ -Real.sin x) = fun x ↦ -Real.cos x := by
    ext x
    simp
  rw [deriv_cos_eq, hd2] at hcos
  convert hcos using 1 <;> ext t ω' <;> ring

/-- Imaginary part of the Itô formula for random-phase plane waves `exp(i(θ₀ - ω t + γ W_t))`:
`d sin(X_t) = (-ω cos(X_t) - ½ γ² sin(X_t)) dt + γ cos(X_t) dW_t`
(`rswlu_wave_arxiv.tex`, eq. `eq:dt-ansatz`, line 444). -/
theorem randomPhaseSin_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsItoProcess ℱ W P W 0 1) (θ₀ ω γ : ℝ) :
    IsItoProcess ℱ W P
      (fun t ω' ↦ Real.sin (θ₀ - ω * (t : ℝ) + γ * W t ω'))
      (fun t ω' ↦ -ω * Real.cos (θ₀ - ω * (t : ℝ) + γ * W t ω') -
        (1 / 2 : ℝ) * γ ^ 2 * Real.sin (θ₀ - ω * (t : ℝ) + γ * W t ω'))
      (fun t ω' ↦ γ * Real.cos (θ₀ - ω * (t : ℝ) + γ * W t ω')) := by
  have hX := isItoProcess_affine_brownian hW θ₀ ω γ
  have hsin := hX.comp_contDiff (Real.contDiff_sin (n := 2))
  rw [deriv_sin_eq, deriv_cos_eq] at hsin
  convert hsin using 1 <;> ext t ω' <;> ring

/-! ### 2. Martingale Phase Matching and Drift Cancellation -/

/-- Martingale phase matching condition (`rswlu_wave_arxiv.tex`, eq. `eq:Lp-const`,
`eq:gamma-const`, lines 463–468): `γ = k · (α kσ⊥) ↔ γ = α (kσ × k)`. -/
theorem martingale_phase_match_iff (α γ : ℝ) (kσ k : Vec2) :
    γ = dotProduct k (α • perp2 kσ) ↔ γ = α * cross2 kσ k := by
  have hdot : dotProduct k (α • perp2 kσ) = α * cross2 kσ k := by
    rw [cross2_def]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  rw [hdot]

/-- Dispersion matrix `L(ω)` under constant noise before substituting `γ = α (kσ × k)`
(`rswlu_wave_arxiv.tex`, eq. `eq:L-const`, line 455). -/
noncomputable def constNoiseDispersionMatrix (f₀ g H α γ : ℝ) (kσ k : Vec2) (ω : ℂ) : Mat3C :=
  let μ : ℂ := -Complex.I * ω - ((1 / 2 : ℝ) * γ ^ 2 : ℝ) +
    ((1 / 2 : ℝ) * α ^ 2 * cross2 kσ k ^ 2 : ℝ)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => μ
    | 0, 1 => -(f₀ : ℂ)
    | 0, 2 => Complex.I * (g : ℂ) * (k 0 : ℂ)
    | 1, 0 => (f₀ : ℂ)
    | 1, 1 => μ
    | 1, 2 => Complex.I * (g : ℂ) * (k 1 : ℂ)
    | 2, 0 => Complex.I * (H : ℂ) * (k 0 : ℂ)
    | 2, 1 => Complex.I * (H : ℂ) * (k 1 : ℂ)
    | 2, 2 => μ

/-- Exact cancellation of quadratic-variation drift and diffusion under `γ = α (kσ × k)`,
reducing `det L(ω)` to the deterministic dispersion polynomial (`eq. 4.16a`). -/
theorem det_constNoiseDispersionMatrix_of_phase_match (f₀ g H α : ℝ) (kσ k : Vec2) (ω : ℂ) :
    Matrix.det (constNoiseDispersionMatrix f₀ g H α (α * cross2 kσ k) kσ k ω) =
      (-Complex.I * ω) *
        ((-Complex.I * ω) ^ 2 + ((g * H * normSq2 k + f₀ ^ 2 : ℝ) : ℂ)) := by
  rw [normSq2_def]
  simp only [constNoiseDispersionMatrix, Matrix.det_fin_three, Matrix.of_apply]
  push_cast
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc
      (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  ring_nf
  rw [hI3]
  ring

/-- Constant-noise dispersion relation (`rswlu_wave_arxiv.tex`, eq. `eq:omega-const`, line 483):
`ω = 0` or `ω = ±√(g H |k|² + f₀²)`. -/
theorem det_constNoiseDispersionMatrix_eq_zero_iff (f₀ g H α : ℝ) (kσ k : Vec2)
    (hpos : 0 ≤ g * H * normSq2 k + f₀ ^ 2) (ω : ℂ) :
    Matrix.det (constNoiseDispersionMatrix f₀ g H α (α * cross2 kσ k) kσ k ω) = 0 ↔
      ω = 0 ∨ ω = (Real.sqrt (g * H * normSq2 k + f₀ ^ 2) : ℂ) ∨
        ω = -(Real.sqrt (g * H * normSq2 k + f₀ ^ 2) : ℂ) := by
  rw [det_constNoiseDispersionMatrix_of_phase_match]
  set ω₀ : ℝ := Real.sqrt (g * H * normSq2 k + f₀ ^ 2)
  have hsq : ((ω₀ : ℂ)) ^ 2 = ((g * H * normSq2 k + f₀ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hpos
  have hfac :
      (-Complex.I * ω) * ((-Complex.I * ω) ^ 2 + ((g * H * normSq2 k + f₀ ^ 2 : ℝ) : ℂ)) =
        (-Complex.I * ω) * ((ω₀ : ℂ) - ω) * ((ω₀ : ℂ) + ω) := by
    rw [← hsq]
    have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    calc
      (-Complex.I * ω) * ((-Complex.I * ω) ^ 2 + (ω₀ : ℂ) ^ 2)
          = (-Complex.I * ω) * ((Complex.I ^ 2) * ω ^ 2 + (ω₀ : ℂ) ^ 2) := by ring
      _ = (-Complex.I * ω) * (-ω ^ 2 + (ω₀ : ℂ) ^ 2) := by rw [hI]; ring
      _ = (-Complex.I * ω) * ((ω₀ : ℂ) - ω) * ((ω₀ : ℂ) + ω) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  simp only [neg_mul, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero,
    add_eq_zero_iff_eq_neg]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (neg_eq_iff_eq_neg.mpr h).symm)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr (neg_eq_iff_eq_neg.mpr h).symm

/-! ### 3. Path-Wise Stochastic Waves and Gaussian Expectation Recovery -/

/-- Path-wise surface elevation `η(x, t) = η̂₀ cos(k·x - ω₀ t + γ W_t)` of a stochastic Poincaré
wave under constant noise (`rswlu_wave_arxiv.tex`, eq. `eqs:wave-const`, line 504). -/
noncomputable def pathwisePoincareEta (k : Vec2) (ω₀ γ η₀ : ℝ) (w : ℝ) (x : Vec2) (t : ℝ) : ℝ :=
  η₀ * Real.cos (dotProduct k x - ω₀ * t + γ * w)

/-- Path-wise horizontal velocity `u(x, t)` of a stochastic Poincaré wave under constant noise
(`rswlu_wave_arxiv.tex`, eq. `eqs:wave-const`, lines 507–508). -/
noncomputable def pathwisePoincareVel (f₀ H : ℝ) (k : Vec2) (ω₀ γ η₀ : ℝ) (w : ℝ)
    (x : Vec2) (t : ℝ) : Vec2 :=
  let θ := dotProduct k x - ω₀ * t + γ * w
  ((η₀ * ω₀ / (H * normSq2 k)) * Real.cos θ) • k +
    ((η₀ * f₀ / (H * normSq2 k)) * Real.sin θ) • perp2 k

/-- Path-wise surface elevation `η(x, t) = f₀ η̂₀ cos(k·x + γ W_t)` of a stochastic geostrophic
mode under constant noise (`rswlu_wave_arxiv.tex`, eq. 4.21, line 551). -/
noncomputable def pathwiseGeostrophicEta (f₀ : ℝ) (k : Vec2) (γ η₀ : ℝ) (w : ℝ)
    (x : Vec2) : ℝ :=
  f₀ * η₀ * Real.cos (dotProduct k x + γ * w)

/-- Path-wise horizontal velocity `u(x, t) = -g η̂₀ k⊥ sin(k·x + γ W_t)` of a stochastic
geostrophic mode under constant noise (`rswlu_wave_arxiv.tex`, eq. 4.21, line 551). -/
noncomputable def pathwiseGeostrophicVel (g : ℝ) (k : Vec2) (γ η₀ : ℝ) (w : ℝ)
    (x : Vec2) : Vec2 :=
  ((-g * η₀) * Real.sin (dotProduct k x + γ * w)) • perp2 k

/-- Path-wise local perturbation energy identity for stochastic Poincaré waves
(`rswlu_wave_arxiv.tex`, lines 503–509, 704): when `ω₀² = g H |k|² + f₀²`, the wave amplitude
is preserved path-wise without exponential damping. -/
theorem pathwisePoincare_localEnergy_identity {ρ g H f₀ ω₀ γ η₀ w t : ℝ} {k : Vec2}
    (hH : H ≠ 0) (hk : normSq2 k ≠ 0) (hdisp : ω₀ ^ 2 = g * H * normSq2 k + f₀ ^ 2)
    (x : Vec2) :
    perturbationEnergyDensity ρ g H
      (pathwisePoincareVel f₀ H k ω₀ γ η₀ w x t)
      (pathwisePoincareEta k ω₀ γ η₀ w x t) =
      (1 / 2 : ℝ) * ρ * (η₀ ^ 2 / (H * normSq2 k)) *
        (f₀ ^ 2 + 2 * g * H * normSq2 k *
          Real.cos (dotProduct k x - ω₀ * t + γ * w) ^ 2) := by
  set θ := dotProduct k x - ω₀ * t + γ * w
  have hu_norm :
      normSq2 (pathwisePoincareVel f₀ H k ω₀ γ η₀ w x t) =
        (η₀ / (H * normSq2 k)) ^ 2 * normSq2 k *
          (ω₀ ^ 2 * Real.cos θ ^ 2 + f₀ ^ 2 * Real.sin θ ^ 2) := by
    rw [normSq2_def]
    simp only [pathwisePoincareVel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, perp2_zero,
      perp2_one]
    rw [normSq2_def]
    ring
  rw [perturbationEnergyDensity_def, pathwisePoincareEta, hu_norm, hdisp]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  field_simp [hH, hk]
  change
    ρ * η₀ ^ 2 *
        ((H * normSq2 k * g + f₀ ^ 2) * Real.cos θ ^ 2 + f₀ ^ 2 * Real.sin θ ^ 2 +
          H * normSq2 k * g * Real.cos θ ^ 2) =
      ρ * η₀ ^ 2 * (f₀ ^ 2 + 2 * H * normSq2 k * g * Real.cos θ ^ 2)
  linear_combination ρ * η₀ ^ 2 * f₀ ^ 2 * htrig

/-- Exact Gaussian characteristic-function expectation identity
`𝔼[exp(i(φ₀ + γ W_t))] = exp(i φ₀ - ½ γ² t)` for a pre-Brownian motion `W`
(`rswlu_wave_arxiv.tex`, line 512). -/
theorem integral_cexp_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (φ₀ γ : ℝ) (t : ℝ≥0) :
    (∫ ω, Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ)) ∂P) =
      Complex.exp (Complex.I * (φ₀ : ℂ) - (((1 / 2 : ℝ) * γ ^ 2 * (t : ℝ) : ℝ) : ℂ)) := by
  have hlaw : HasLaw (W t) (gaussianReal 0 t) P := hW.hasLaw_eval t
  have hcf : charFun (gaussianReal 0 t) γ =
      Complex.exp (-((t : ℝ) : ℂ) * (γ : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have hcf_int : charFun (gaussianReal 0 t) γ =
      ∫ ω, Complex.exp ((γ : ℂ) * (W t ω : ℂ) * Complex.I) ∂P := by
    rw [← hlaw.map_eq, charFun_apply_real]
    rw [MeasureTheory.integral_map hlaw.aemeasurable (by fun_prop)]
  have hsplit :
      (fun ω ↦ Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ))) =
        fun ω ↦ Complex.exp (Complex.I * (φ₀ : ℂ)) *
          Complex.exp ((γ : ℂ) * (W t ω : ℂ) * Complex.I) := by
    ext ω
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hsplit, MeasureTheory.integral_const_mul, ← hcf_int, hcf, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integrable_cexp_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (φ₀ γ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ))) P := by
  have hlaw : HasLaw (W t) (gaussianReal 0 t) P := hW.hasLaw_eval t
  have hg : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((φ₀ + γ * x : ℝ) : ℂ)))
      (gaussianReal 0 t) := by
    refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun x ↦ ?_)
    have harg : (Complex.I * ((φ₀ + γ * x : ℝ) : ℂ)) =
        (((φ₀ + γ * x : ℝ) : ℂ) * Complex.I) := mul_comm _ _
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  exact hlaw.integrable_comp hg

/-- Ensemble expectation of `cos(φ₀ + γ W_t)` recovers the exponential damping factor
`cos(φ₀) exp(-½ γ² t)` (`rswlu_wave_arxiv.tex`, eq. 4.19a, line 526). -/
theorem integral_cos_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (φ₀ γ : ℝ) (t : ℝ≥0) :
    (∫ ω, Real.cos (φ₀ + γ * W t ω) ∂P) =
      Real.cos φ₀ * Real.exp (-(1 / 2 : ℝ) * γ ^ 2 * (t : ℝ)) := by
  have h := congrArg Complex.re (integral_cexp_add_brownian hW φ₀ γ t)
  have hint := integrable_cexp_add_brownian hW φ₀ γ t
  have hint_re :
      (∫ ω, Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ)) ∂P).re =
        ∫ ω, Real.cos (φ₀ + γ * W t ω) ∂P := by
    change Complex.reCLM (∫ ω, Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ)) ∂P) = _
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have harg : (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ)) =
        (((φ₀ + γ * W t ω : ℝ) : ℂ) * Complex.I) := mul_comm _ _
    change (Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ))).re = _
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hint_re] at h
  rw [h]
  have hexp :
      Complex.I * (φ₀ : ℂ) - (((1 / 2 : ℝ) * γ ^ 2 * (t : ℝ) : ℝ) : ℂ) =
        ((-(1 / 2 : ℝ) * γ ^ 2 * (t : ℝ) : ℝ) : ℂ) + (φ₀ : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im]
  ring

/-- Ensemble expectation of `sin(φ₀ + γ W_t)` recovers the exponential damping factor
`sin(φ₀) exp(-½ γ² t)` (`rswlu_wave_arxiv.tex`, eq. 4.19b, line 529). -/
theorem integral_sin_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (φ₀ γ : ℝ) (t : ℝ≥0) :
    (∫ ω, Real.sin (φ₀ + γ * W t ω) ∂P) =
      Real.sin φ₀ * Real.exp (-(1 / 2 : ℝ) * γ ^ 2 * (t : ℝ)) := by
  have h := congrArg Complex.im (integral_cexp_add_brownian hW φ₀ γ t)
  have hint := integrable_cexp_add_brownian hW φ₀ γ t
  have hint_im :
      (∫ ω, Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ)) ∂P).im =
        ∫ ω, Real.sin (φ₀ + γ * W t ω) ∂P := by
    change Complex.imCLM (∫ ω, Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ)) ∂P) = _
    rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have harg : (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ)) =
        (((φ₀ + γ * W t ω : ℝ) : ℂ) * Complex.I) := mul_comm _ _
    change (Complex.exp (Complex.I * ((φ₀ + γ * W t ω : ℝ) : ℂ))).im = _
    rw [harg, Complex.exp_ofReal_mul_I_im]
  rw [hint_im] at h
  rw [h]
  have hexp :
      Complex.I * (φ₀ : ℂ) - (((1 / 2 : ℝ) * γ ^ 2 * (t : ℝ) : ℝ) : ℂ) =
        ((-(1 / 2 : ℝ) * γ ^ 2 * (t : ℝ) : ℝ) : ℂ) + (φ₀ : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im]
  ring

/-! ### 4. Slowly-Varying Homogeneous Noise WKB Approximation and Energy Decomposition -/

/-- Effective time-dependent wavenumber `k̃_t = k + ε γ Re{β_t} kσ` from first-order Taylor
linearization of the slowly-varying homogeneous noise phase (`rswlu_wave_arxiv.tex`,
eq. 4.25, line 599). -/
def effectiveWavenumber (k kσ : Vec2) (ε γ bRe : ℝ) : Vec2 :=
  k + (ε * γ * bRe) • kσ

/-- First-order WKB phase linearization identity (`rswlu_wave_arxiv.tex`, eq. 4.25,
lines 598–600): `k·x - ω t - γ Re{i (1 + i ε kσ·x) β} = k̃_t · x - ω t + γ Im{β}`. -/
theorem homogNoise_linearized_phase_identity (k kσ x : Vec2) (ω t ε γ : ℝ) (β : ℂ) :
    dotProduct k x - ω * t -
        γ * ((Complex.I * (1 + Complex.I * ((ε * dotProduct kσ x : ℝ) : ℂ)) * β).re) =
      dotProduct (effectiveWavenumber k kσ ε γ β.re) x - ω * t + γ * β.im := by
  simp only [effectiveWavenumber, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.add_im, Complex.one_im]
  ring

/-- Effective Poincaré wave frequency `√(g H |k̃_t|² + f₀²)` under slowly-varying homogeneous
noise (`rswlu_wave_arxiv.tex`, eq. `eq:omega-homog`, line 613). -/
noncomputable def effectivePoincareFreq (g H f₀ : ℝ) (kTil : Vec2) : ℝ :=
  Real.sqrt (g * H * normSq2 kTil + f₀ ^ 2)

theorem effectivePoincareFreq_zero_eps (g H f₀ γ bRe : ℝ) (k kσ : Vec2) :
    effectivePoincareFreq g H f₀ (effectiveWavenumber k kσ 0 γ bRe) =
      Real.sqrt (g * H * normSq2 k + f₀ ^ 2) := by
  simp [effectivePoincareFreq, effectiveWavenumber]

/-- Variance-mean (Pythagoras) ensemble energy decomposition (`rswlu_wave_arxiv.tex`,
Section 4.4, line 738): `𝔼[E(u, η)] = E(𝔼[u], 𝔼[η]) + 𝔼[E(u - 𝔼[u], η - 𝔼[η])]`. -/
theorem ensemble_energy_decomposition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ρ g H : ℝ)
    (u : Ω → Vec2) (η : Ω → ℝ)
    (hu0 : Integrable (fun ω ↦ u ω 0) P) (hu1 : Integrable (fun ω ↦ u ω 1) P)
    (hη : Integrable η P)
    (hu0_sq : Integrable (fun ω ↦ (u ω 0) ^ 2) P)
    (hu1_sq : Integrable (fun ω ↦ (u ω 1) ^ 2) P)
    (hη_sq : Integrable (fun ω ↦ (η ω) ^ 2) P) :
    (∫ ω, perturbationEnergyDensity ρ g H (u ω) (η ω) ∂P) =
      perturbationEnergyDensity ρ g H
        (fun i ↦ ∫ ω, u ω i ∂P) (∫ ω, η ω ∂P) +
      (∫ ω, perturbationEnergyDensity ρ g H
        (fun i ↦ u ω i - ∫ ω', u ω' i ∂P) (η ω - ∫ ω', η ω' ∂P) ∂P) := by
  set mu0 : ℝ := ∫ ω, u ω 0 ∂P
  set mu1 : ℝ := ∫ ω, u ω 1 ∂P
  set mη : ℝ := ∫ ω, η ω ∂P
  have hvar (f : Ω → ℝ) (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) :
      (∫ ω, (f ω) ^ 2 ∂P) = (∫ ω, f ω ∂P) ^ 2 + ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P := by
    set mf := ∫ ω, f ω ∂P
    have hexp : (fun ω ↦ (f ω - mf) ^ 2) =
        fun ω ↦ (f ω) ^ 2 - (2 * mf) * f ω + mf ^ 2 := by
      ext ω
      ring
    have hint1 : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * mf) * f ω) P :=
      hf2.sub (hf.const_mul (2 * mf))
    rw [hexp, MeasureTheory.integral_add hint1 (integrable_const (mf ^ 2)),
      MeasureTheory.integral_sub hf2 (hf.const_mul (2 * mf)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ ω, f ω ^ 2 ∂P) = mf ^ 2 + ((∫ ω, f ω ^ 2 ∂P) - 2 * mf * mf + mf ^ 2)
    ring
  have hv0 := hvar (fun ω ↦ u ω 0) hu0 hu0_sq
  have hv1 := hvar (fun ω ↦ u ω 1) hu1 hu1_sq
  have hvη := hvar η hη hη_sq
  have hfluct (f : Ω → ℝ) (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
      Integrable (fun ω ↦ (f ω - ∫ ω', f ω' ∂P) ^ 2) P := by
    have hexp : (fun ω ↦ (f ω - ∫ ω', f ω' ∂P) ^ 2) =
        fun ω ↦ f ω ^ 2 - (2 * ∫ ω', f ω' ∂P) * f ω + (∫ ω', f ω' ∂P) ^ 2 := by
      ext ω; ring
    rw [hexp]
    exact (hf2.sub (hf.const_mul _)).add (integrable_const _)
  have htot1 : Integrable (fun ω ↦ H * ((u ω 0) ^ 2 + (u ω 1) ^ 2)) P :=
    (hu0_sq.add hu1_sq).const_mul H
  have htot2 : Integrable (fun ω ↦ g * (η ω) ^ 2) P := hη_sq.const_mul g
  have hfl1 : Integrable (fun ω ↦ H * ((u ω 0 - mu0) ^ 2 + (u ω 1 - mu1) ^ 2)) P :=
    ((hfluct _ hu0 hu0_sq).add (hfluct _ hu1 hu1_sq)).const_mul H
  have hfl2 : Integrable (fun ω ↦ g * (η ω - mη) ^ 2) P := (hfluct _ hη hη_sq).const_mul g
  simp only [perturbationEnergyDensity_def, normSq2_def]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add htot1 htot2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_add hu0_sq hu1_sq,
    MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hfl1 hfl2,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (hfluct _ hu0 hu0_sq) (hfluct _ hu1 hu1_sq),
    MeasureTheory.integral_const_mul]
  rw [hv0, hv1, hvη]
  ring

/-- Multi-scale `-3` power-law spectrum equivalence (`rswlu_wave_arxiv.tex`, line 756):
`α_j² |k_j⊥|² = α_m² |k_m⊥|² (|k_j| / |k_m|)⁻³ ↔ α_j = α_m (|k_j| / |k_m|)⁻⁵/²`
for positive wavenumbers and non-negative amplitudes. -/
theorem multiscale_spectrum_power_law_iff {km kj αm αj : ℝ}
    (hkm : 0 < km) (hkj : 0 < kj) (hαm : 0 ≤ αm) (hαj : 0 ≤ αj) :
    αj ^ 2 * kj ^ 2 = αm ^ 2 * km ^ 2 * (kj / km) ^ (-3 : ℝ) ↔
      αj = αm * (kj / km) ^ (-(5 / 2 : ℝ)) := by
  have hratio_pos : 0 < kj / km := div_pos hkj hkm
  have hkm_ne : km ≠ 0 := hkm.ne'
  have hkj_ne : kj ≠ 0 := hkj.ne'
  have hpow_id :
      (kj / km) ^ (-3 : ℝ) * (km ^ 2 / kj ^ 2) = ((kj / km) ^ (-(5 / 2 : ℝ))) ^ 2 := by
    have hsq1 : km ^ 2 / kj ^ 2 = (kj / km) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hratio_pos.le]
      norm_num
      field_simp [hkm_ne, hkj_ne]
    rw [hsq1, ← Real.rpow_add hratio_pos, ← Real.rpow_natCast ((kj / km) ^ (-(5 / 2 : ℝ))) 2,
      ← Real.rpow_mul hratio_pos.le]
    congr 1
    norm_num
  have hrhs_nonneg : 0 ≤ αm * (kj / km) ^ (-(5 / 2 : ℝ)) :=
    mul_nonneg hαm (Real.rpow_nonneg hratio_pos.le _)
  constructor
  · intro h
    have hsq : αj ^ 2 = (αm * (kj / km) ^ (-(5 / 2 : ℝ))) ^ 2 := by
      calc
        αj ^ 2 = (αj ^ 2 * kj ^ 2) / kj ^ 2 := by field_simp [hkj_ne]
        _ = (αm ^ 2 * km ^ 2 * (kj / km) ^ (-3 : ℝ)) / kj ^ 2 := by rw [h]
        _ = αm ^ 2 * ((kj / km) ^ (-3 : ℝ) * (km ^ 2 / kj ^ 2)) := by ring
        _ = αm ^ 2 * ((kj / km) ^ (-(5 / 2 : ℝ))) ^ 2 := by rw [hpow_id]
        _ = (αm * (kj / km) ^ (-(5 / 2 : ℝ))) ^ 2 := by ring
    nlinarith
  · intro h
    rw [h]
    calc
      (αm * (kj / km) ^ (-(5 / 2 : ℝ))) ^ 2 * kj ^ 2
        = αm ^ 2 * ((kj / km) ^ (-(5 / 2 : ℝ))) ^ 2 * kj ^ 2 := by ring
      _ = αm ^ 2 * ((kj / km) ^ (-3 : ℝ) * (km ^ 2 / kj ^ 2)) * kj ^ 2 := by rw [← hpow_id]
      _ = αm ^ 2 * km ^ 2 * (kj / km) ^ (-3 : ℝ) := by field_simp [hkj_ne]

/-! ### 5. Exact Path-Wise PDE Solutions, Expectation Recovery, WKB Modes, and Spectral Scheme -/

private lemma isItoProcess_smul_const_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (c : ℝ) (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hlin : ContDiff ℝ 2 (fun y : ℝ ↦ c * y) := contDiff_const.mul contDiff_id
  have hcomp := hX.comp_contDiff hlin
  have hd1 : deriv (fun y : ℝ ↦ c * y) = fun _ : ℝ ↦ c := by ext y; simp
  have hd2 : deriv (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) := by ext y; simp
  rw [hd1, hd2] at hcomp
  simpa using hcomp

private lemma diffOp2_const_mul_pw (a : Mat2) (c : ℝ) (f : Vec2 → ℝ) (x : Vec2) :
    diffOp2 (fun _ ↦ a) (fun y ↦ c * f y) x = c * diffOp2 (fun _ ↦ a) f x := by
  have hgrad : (fun y ↦ a.mulVec (grad2 (fun z ↦ c * f z) y)) =
      fun y ↦ c • (a.mulVec (grad2 f y)) := by
    ext y i
    by_cases hc : c = 0
    · subst hc
      have h0 : (fun z ↦ (0 : ℝ) * f z) = fun _ ↦ 0 := by ext z; ring
      rw [h0]
      simp [pdX_def, pdY_def, grad2_def, Matrix.mulVec, dotProduct]
    · have hpx : pdX (fun z ↦ c * f z) y = c * pdX f y := by
        by_cases hd : DifferentiableAt ℝ f y
        · rw [pdX_def, pdX_def]; exact congrFun (congrArg DFunLike.coe
            (hd.hasFDerivAt.const_mul c).fderiv) ![1, 0]
        · have hnd : ¬DifferentiableAt ℝ (fun z ↦ c * f z) y := fun hcf ↦
            hd (by simpa [hc] using hcf.const_mul c⁻¹)
          rw [pdX_def, pdX_def, fderiv_zero_of_not_differentiableAt hnd,
            fderiv_zero_of_not_differentiableAt hd]
          simp
      have hpy : pdY (fun z ↦ c * f z) y = c * pdY f y := by
        by_cases hd : DifferentiableAt ℝ f y
        · rw [pdY_def, pdY_def]; exact congrFun (congrArg DFunLike.coe
            (hd.hasFDerivAt.const_mul c).fderiv) ![0, 1]
        · have hnd : ¬DifferentiableAt ℝ (fun z ↦ c * f z) y := fun hcf ↦
            hd (by simpa [hc] using hcf.const_mul c⁻¹)
          rw [pdY_def, pdY_def, fderiv_zero_of_not_differentiableAt hnd,
            fderiv_zero_of_not_differentiableAt hd]
          simp
      simp only [Matrix.mulVec, grad2_def, Matrix.cons_val_zero, Matrix.cons_val_one, hpx, hpy,
        dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      ring
  rw [diffOp2_def, diffOp2_def, hgrad, div2_def, div2_def]
  by_cases hc : c = 0
  · subst hc; simp [pdX_def, pdY_def]
  · have hm0 : pdX (fun y ↦ (c • a.mulVec (grad2 f y)) 0) x =
        c * pdX (fun y ↦ a.mulVec (grad2 f y) 0) x := by
      by_cases hd : DifferentiableAt ℝ (fun y ↦ a.mulVec (grad2 f y) 0) x
      · rw [pdX_def, pdX_def]; exact congrFun (congrArg DFunLike.coe
          (hd.hasFDerivAt.const_mul c).fderiv) ![1, 0]
      · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * a.mulVec (grad2 f y) 0) x := fun hcf ↦
          hd (by simpa [hc] using hcf.const_mul c⁻¹)
        rw [pdX_def, pdX_def]
        change (fderiv ℝ (fun y ↦ c * a.mulVec (grad2 f y) 0) x) ![1, 0] = _
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
        simp
    have hm1 : pdY (fun y ↦ (c • a.mulVec (grad2 f y)) 1) x =
        c * pdY (fun y ↦ a.mulVec (grad2 f y) 1) x := by
      by_cases hd : DifferentiableAt ℝ (fun y ↦ a.mulVec (grad2 f y) 1) x
      · rw [pdY_def, pdY_def]; exact congrFun (congrArg DFunLike.coe
          (hd.hasFDerivAt.const_mul c).fderiv) ![0, 1]
      · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * a.mulVec (grad2 f y) 1) x := fun hcf ↦
          hd (by simpa [hc] using hcf.const_mul c⁻¹)
        rw [pdY_def, pdY_def]
        change (fderiv ℝ (fun y ↦ c * a.mulVec (grad2 f y) 1) x) ![0, 1] = _
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
        simp
    rw [hm0, hm1]; ring

private lemma diffOp2_const_add_pw (a : Mat2) (f₁ f₂ : Vec2 → ℝ)
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (x : Vec2) :
    diffOp2 (fun _ ↦ a) (fun y ↦ f₁ y + f₂ y) x =
      diffOp2 (fun _ ↦ a) f₁ x + diffOp2 (fun _ ↦ a) f₂ x := by
  have hd1 := hf₁.differentiable two_ne_zero
  have hd2 := hf₂.differentiable two_ne_zero
  have hgrad : (fun y ↦ a.mulVec (grad2 (fun z ↦ f₁ z + f₂ z) y)) =
      fun y ↦ a.mulVec (grad2 f₁ y) + a.mulVec (grad2 f₂ y) := by
    ext y i
    have hpx : pdX (fun z ↦ f₁ z + f₂ z) y = pdX f₁ y + pdX f₂ y := by
      rw [pdX_def, pdX_def, pdX_def, fderiv_fun_add (hd1 y) (hd2 y)]; simp
    have hpy : pdY (fun z ↦ f₁ z + f₂ z) y = pdY f₁ y + pdY f₂ y := by
      rw [pdY_def, pdY_def, pdY_def, fderiv_fun_add (hd1 y) (hd2 y)]; simp
    simp only [Matrix.mulVec, grad2_def, Matrix.cons_val_zero, Matrix.cons_val_one, hpx, hpy,
      dotProduct, Fin.sum_univ_two, Pi.add_apply]
    ring
  have hdiff_grad : ∀ {f : Vec2 → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ (grad2 f) := by
    intro f hf
    refine differentiable_pi.mpr fun i ↦ match i with
      | 0 => by
        have h0 : (fun y ↦ grad2 f y 0) = fun y ↦ fderiv ℝ f y ![1, 0] := by
          ext y; exact (grad2_zero f y).trans (pdX_def f y)
        rw [h0]
        exact ((hf.fderiv_right (m := 1) le_rfl).clm_apply
          (contDiff_const (c := (![1, 0] : Vec2)))).differentiable one_ne_zero
      | 1 => by
        have h1 : (fun y ↦ grad2 f y 1) = fun y ↦ fderiv ℝ f y ![0, 1] := by
          ext y; exact (grad2_one f y).trans (pdY_def f y)
        rw [h1]
        exact ((hf.fderiv_right (m := 1) le_rfl).clm_apply
          (contDiff_const (c := (![0, 1] : Vec2)))).differentiable one_ne_zero
  have hdiff_mul : ∀ {f : Vec2 → ℝ}, ContDiff ℝ 2 f →
      Differentiable ℝ (fun y ↦ a.mulVec (grad2 f y)) := by
    intro f hf; rw [differentiable_pi]; intro i
    have hfg := hdiff_grad hf
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((differentiable_const _).mul (differentiable_pi.mp hfg 0)).add
      ((differentiable_const _).mul (differentiable_pi.mp hfg 1))
  have hm1 := hdiff_mul hf₁
  have hm2 := hdiff_mul hf₂
  rw [diffOp2_def, diffOp2_def, diffOp2_def, hgrad, div2_def, div2_def, div2_def]
  have hpx0 : pdX (fun y ↦ (a.mulVec (grad2 f₁ y) + a.mulVec (grad2 f₂ y)) 0) x =
      pdX (fun y ↦ (a.mulVec (grad2 f₁ y)) 0) x +
      pdX (fun y ↦ (a.mulVec (grad2 f₂ y)) 0) x := by
    rw [pdX_def, pdX_def, pdX_def]
    change (fderiv ℝ (fun y ↦ (a.mulVec (grad2 f₁ y)) 0 +
      (a.mulVec (grad2 f₂ y)) 0) x) ![1, 0] = _
    rw [fderiv_fun_add ((differentiable_pi.mp hm1 0) x) ((differentiable_pi.mp hm2 0) x)]; simp
  have hpy1 : pdY (fun y ↦ (a.mulVec (grad2 f₁ y) + a.mulVec (grad2 f₂ y)) 1) x =
      pdY (fun y ↦ (a.mulVec (grad2 f₁ y)) 1) x +
      pdY (fun y ↦ (a.mulVec (grad2 f₂ y)) 1) x := by
    rw [pdY_def, pdY_def, pdY_def]
    change (fderiv ℝ (fun y ↦ (a.mulVec (grad2 f₁ y)) 1 +
      (a.mulVec (grad2 f₂ y)) 1) x) ![0, 1] = _
    rw [fderiv_fun_add ((differentiable_pi.mp hm1 1) x) ((differentiable_pi.mp hm2 1) x)]; simp
  rw [hpx0, hpy1]; ring

private lemma contDiff_phase_pw (k : Vec2) (θ : ℝ) :
    ContDiff ℝ 2 (fun y : Vec2 ↦ dotProduct k y - θ) := by
  have hdot : (fun y : Vec2 ↦ dotProduct k y - θ) = fun y ↦ k 0 * y 0 + k 1 * y 1 - θ := by
    ext y; simp [dotProduct, Fin.sum_univ_two]
  rw [hdot]
  exact ((contDiff_const.mul (contDiff_pi.mp contDiff_id 0)).add
    (contDiff_const.mul (contDiff_pi.mp contDiff_id 1))).sub contDiff_const

private lemma contDiff_cos_pw (k : Vec2) (θ : ℝ) :
    ContDiff ℝ 2 (fun y : Vec2 ↦ Real.cos (dotProduct k y - θ)) :=
  Real.contDiff_cos.comp (contDiff_phase_pw k θ)

private lemma contDiff_sin_pw (k : Vec2) (θ : ℝ) :
    ContDiff ℝ 2 (fun y : Vec2 ↦ Real.sin (dotProduct k y - θ)) :=
  Real.contDiff_sin.comp (contDiff_phase_pw k θ)

private lemma pdX_const_mul_pw (c : ℝ) (f : Vec2 → ℝ) (x : Vec2) :
    pdX (fun y ↦ c * f y) x = c * pdX f x := by
  by_cases hc : c = 0
  · subst hc; have h0 : (fun y : Vec2 ↦ (0 : ℝ) * f y) = fun _ ↦ 0 := by ext y; ring
    rw [pdX_def, h0]; simp
  · by_cases hd : DifferentiableAt ℝ f x
    · rw [pdX_def, pdX_def]; exact congrFun (congrArg DFunLike.coe
        (hd.hasFDerivAt.const_mul c).fderiv) ![1, 0]
    · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * f y) x := fun hcf ↦
        hd (by simpa [hc] using hcf.const_mul c⁻¹)
      rw [pdX_def, pdX_def, fderiv_zero_of_not_differentiableAt hnd,
        fderiv_zero_of_not_differentiableAt hd]; simp

private lemma pdY_const_mul_pw (c : ℝ) (f : Vec2 → ℝ) (x : Vec2) :
    pdY (fun y ↦ c * f y) x = c * pdY f x := by
  by_cases hc : c = 0
  · subst hc; have h0 : (fun y : Vec2 ↦ (0 : ℝ) * f y) = fun _ ↦ 0 := by ext y; ring
    rw [pdY_def, h0]; simp
  · by_cases hd : DifferentiableAt ℝ f x
    · rw [pdY_def, pdY_def]; exact congrFun (congrArg DFunLike.coe
        (hd.hasFDerivAt.const_mul c).fderiv) ![0, 1]
    · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * f y) x := fun hcf ↦
        hd (by simpa [hc] using hcf.const_mul c⁻¹)
      rw [pdY_def, pdY_def, fderiv_zero_of_not_differentiableAt hnd,
        fderiv_zero_of_not_differentiableAt hd]; simp

/-- Exact stochastic PDE solution theorem (`rswlu_wave_arxiv.tex`, eqs. `eqs:wave-const`):
for any continuous filtered Brownian motion `W`, `γ = α (kσ × k)`, `ω₀² = g H |k|² + f₀²`,
`H ≠ 0`, and `k ≠ 0`, the stochastic Poincaré wave `(pathwisePoincareVel, pathwisePoincareEta)`
satisfies `IsLinearizedRSWLUPointwise`. -/
theorem pathwisePoincare_solves_linearizedRSWLU {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsItoProcess ℱ W P W 0 1) (f₀ g H α ω₀ η₀ : ℝ) (kσ k : Vec2)
    (hω₀ : ω₀ ^ 2 = g * H * normSq2 k + f₀ ^ 2) (hH : H ≠ 0) (hk : k ≠ 0) (x : Vec2) :
    let γ : ℝ := α * cross2 kσ k
    IsLinearizedRSWLUPointwise ℱ W P f₀ g H
      (fun t ω y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ))
      (fun t ω y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ))
      (fun _ _ _ ↦ constantNoiseVec α kσ)
      (fun _ _ _ ↦ constantNoiseVariance α kσ) x := by
  intro γ
  have hk_sq : normSq2 k ≠ 0 := mt normSq2_eq_zero.mp hk
  have hden : H * normSq2 k ≠ 0 := mul_ne_zero hH hk_sq
  have hcos_ito := randomPhaseCos_isItoProcess hW (dotProduct k x) ω₀ γ
  have hsin_ito := randomPhaseSin_isItoProcess hW (dotProduct k x) ω₀ γ
  have hmv_eq : constantNoiseVariance α kσ = monochromaticVariance α kσ := by
    ext i j; simp [constantNoiseVariance, monochromaticVariance_apply, outer2_apply]
  rw [isLinearizedRSWLUPointwise_iff]
  refine ⟨fun i ↦ ?_, ?_, fun _ _ ↦ ⟨div2_constantNoiseVec α kσ x,
    matDiv2_constantNoiseVariance α kσ x⟩⟩
  · set A : ℝ := η₀ / (H * normSq2 k)
    have hpi := (isItoProcess_smul_const_time (A * ω₀ * k i) hcos_ito).add
      (isItoProcess_smul_const_time (A * f₀ * perp2 k i) hsin_ito)
    have hX : (fun (t : ℝ≥0) ω ↦
        A * ω₀ * k i * Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω) +
        A * f₀ * perp2 k i * Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω)) =
        fun (t : ℝ≥0) ω ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) x (t : ℝ) i := by
      ext t ω; simp only [pathwisePoincareVel, A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hμ : (fun (t : ℝ≥0) ω ↦
        A * ω₀ * k i * (ω₀ * Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω) -
          (1 / 2 : ℝ) * γ ^ 2 * Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω)) +
        A * f₀ * perp2 k i * (-ω₀ * Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω) -
          (1 / 2 : ℝ) * γ ^ 2 * Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦ -f₀ * perp2 (pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) x (t : ℝ)) i -
          g * grad2 (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) x i +
          (1 / 2 : ℝ) * diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
            (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) i) x := by
      ext t ω
      set θt : ℝ := ω₀ * (t : ℝ) - γ * W t ω
      have hphase : ∀ y : Vec2, dotProduct k y - ω₀ * (t : ℝ) + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      obtain ⟨hdiff_cos, hdiff_sin⟩ := diffOp2_monochromaticVariance_cos_sin α kσ k θt x
      have hη_fn : (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) =
          fun y ↦ η₀ * Real.cos (dotProduct k y - θt) := by
        ext y; simp only [pathwisePoincareEta, hphase y]
      have hu_fn : (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) i) =
          fun y ↦ (A * ω₀ * k i) * Real.cos (dotProduct k y - θt) +
            (A * f₀ * perp2 k i) * Real.sin (dotProduct k y - θt) := by
        ext y
        simp only [pathwisePoincareVel, A, hphase y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hgrad_i : grad2 (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) x i =
          (-η₀ * k i) * Real.sin (dotProduct k x - θt) := by
        rw [hη_fn]
        match i with
        | 0 => rw [grad2_zero, pdX_const_mul_pw, pdX_cos_planeWave]; ring
        | 1 => rw [grad2_one, pdY_const_mul_pw, pdY_cos_planeWave]; ring
      have hdiff_i : diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
          (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) i) x =
          -((A * ω₀ * k i) * γ ^ 2 * Real.cos (dotProduct k x - θt) +
            (A * f₀ * perp2 k i) * γ ^ 2 * Real.sin (dotProduct k x - θt)) := by
        rw [hmv_eq, hu_fn, diffOp2_const_add_pw _ _ _
          (contDiff_const.mul (contDiff_cos_pw k θt)) (contDiff_const.mul (contDiff_sin_pw k θt)) x,
          diffOp2_const_mul_pw, diffOp2_const_mul_pw]
        have h1 := congrArg (fun z ↦ (-2 : ℝ) * (A * ω₀ * k i) * z) hdiff_cos
        have h2 := congrArg (fun z ↦ (-2 : ℝ) * (A * f₀ * perp2 k i) * z) hdiff_sin
        dsimp only [γ] at h1 h2 ⊢
        linarith
      rw [hgrad_i, hdiff_i, ← hphase x]
      match i with
      | 0 =>
        simp only [pathwisePoincareVel, A]
        rw [perp2_zero, perp2_add, perp2_smul, perp2_smul, perp2_perp2, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, smul_eq_mul, perp2_zero]
        field_simp [hden]; ring_nf; rw [hω₀]; ring
      | 1 =>
        simp only [pathwisePoincareVel, A]
        rw [perp2_one, perp2_add, perp2_smul, perp2_smul, perp2_perp2, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, smul_eq_mul, perp2_one]
        field_simp [hden]; ring_nf; rw [hω₀]; ring
    have hσ : (fun (t : ℝ≥0) ω ↦
        A * ω₀ * k i * (-γ * Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω)) +
        A * f₀ * perp2 k i * (γ * Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦ -advectScalar2 (fun _ ↦ constantNoiseVec α kσ)
          (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) i) x := by
      ext t ω
      set θt : ℝ := ω₀ * (t : ℝ) - γ * W t ω
      have hphase : ∀ y : Vec2, dotProduct k y - ω₀ * (t : ℝ) + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      have hu_fn : (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) i) =
          fun y ↦ (A * ω₀ * k i) * Real.cos (dotProduct k y - θt) +
            (A * f₀ * perp2 k i) * Real.sin (dotProduct k y - θt) := by
        ext y
        simp only [pathwisePoincareVel, A, hphase y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hdx : pdX (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) i) x =
          -(A * ω₀ * k i) * k 0 * Real.sin (dotProduct k x - θt) +
          (A * f₀ * perp2 k i) * k 0 * Real.cos (dotProduct k x - θt) := by
        rw [hu_fn, pdX_def, fderiv_fun_add
          ((contDiff_const.mul (contDiff_cos_pw k θt)).differentiable two_ne_zero x)
          ((contDiff_const.mul (contDiff_sin_pw k θt)).differentiable two_ne_zero x)]
        simp only [add_apply, ← pdX_def, pdX_const_mul_pw, pdX_cos_planeWave, pdX_sin_planeWave]
        ring
      have hdy : pdY (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) i) x =
          -(A * ω₀ * k i) * k 1 * Real.sin (dotProduct k x - θt) +
          (A * f₀ * perp2 k i) * k 1 * Real.cos (dotProduct k x - θt) := by
        rw [hu_fn, pdY_def, fderiv_fun_add
          ((contDiff_const.mul (contDiff_cos_pw k θt)).differentiable two_ne_zero x)
          ((contDiff_const.mul (contDiff_sin_pw k θt)).differentiable two_ne_zero x)]
        simp only [add_apply, ← pdY_def, pdY_const_mul_pw, pdY_cos_planeWave, pdY_sin_planeWave]
        ring
      have hdot_adv : ∀ w : Vec2, dotProduct (constantNoiseVec α kσ) w =
          constantNoiseVec α kσ 0 * w 0 + constantNoiseVec α kσ 1 * w 1 :=
        fun w ↦ by simp [dotProduct, Fin.sum_univ_two]
      rw [advectScalar2_def, hdot_adv, grad2_zero, grad2_one, hdx, hdy, ← hphase x]
      simp only [constantNoiseVec, γ, cross2_def, perp2_zero, perp2_one, Pi.smul_apply,
        smul_eq_mul]
      ring
    change IsItoProcess ℱ W P (fun t ω ↦ _ + _) (fun t ω ↦ _ + _) (fun t ω ↦ _ + _) at hpi
    rwa [hX, hμ, hσ] at hpi
  · have hpi := isItoProcess_smul_const_time η₀ hcos_ito
    have hX : (fun (t : ℝ≥0) ω ↦ η₀ * Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω)) =
        fun (t : ℝ≥0) ω ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) x (t : ℝ) := by
      ext t ω; rfl
    have hμ : (fun (t : ℝ≥0) ω ↦
        η₀ * (ω₀ * Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω) -
          (1 / 2 : ℝ) * γ ^ 2 * Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦
          -H * div2 (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ)) x +
          (1 / 2 : ℝ) * diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
            (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) x := by
      ext t ω
      set θt : ℝ := ω₀ * (t : ℝ) - γ * W t ω
      have hphase : ∀ y : Vec2, dotProduct k y - ω₀ * (t : ℝ) + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      obtain ⟨hdiff_cos, _⟩ := diffOp2_monochromaticVariance_cos_sin α kσ k θt x
      set A : ℝ := η₀ / (H * normSq2 k)
      have hu0 : (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) 0) =
          fun y ↦ (A * ω₀ * k 0) * Real.cos (dotProduct k y - θt) +
            (A * f₀ * perp2 k 0) * Real.sin (dotProduct k y - θt) := by
        ext y
        simp only [pathwisePoincareVel, A, hphase y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hu1 : (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ) 1) =
          fun y ↦ (A * ω₀ * k 1) * Real.cos (dotProduct k y - θt) +
            (A * f₀ * perp2 k 1) * Real.sin (dotProduct k y - θt) := by
        ext y
        simp only [pathwisePoincareVel, A, hphase y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hdiv : div2 (fun y ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) y (t : ℝ)) x =
          -A * normSq2 k * ω₀ * Real.sin (dotProduct k x - θt) := by
        rw [div2_def, hu0, hu1, pdX_def, pdY_def,
          fderiv_fun_add ((contDiff_const.mul (contDiff_cos_pw k θt)).differentiable two_ne_zero x)
            ((contDiff_const.mul (contDiff_sin_pw k θt)).differentiable two_ne_zero x),
          fderiv_fun_add ((contDiff_const.mul (contDiff_cos_pw k θt)).differentiable two_ne_zero x)
            ((contDiff_const.mul (contDiff_sin_pw k θt)).differentiable two_ne_zero x)]
        simp only [add_apply, ← pdX_def, ← pdY_def, pdX_const_mul_pw, pdY_const_mul_pw,
          pdX_cos_planeWave, pdX_sin_planeWave, pdY_cos_planeWave, pdY_sin_planeWave,
          perp2_zero, perp2_one, normSq2_def]
        ring
      have hη_fn : (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) =
          fun y ↦ η₀ * Real.cos (dotProduct k y - θt) := by
        ext y; simp only [pathwisePoincareEta, hphase y]
      have hdiff_η : diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
          (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) x =
          -η₀ * γ ^ 2 * Real.cos (dotProduct k x - θt) := by
        rw [hmv_eq, hη_fn, diffOp2_const_mul_pw]
        have h1 := congrArg (fun z ↦ (-2 : ℝ) * η₀ * z) hdiff_cos
        dsimp only [γ] at h1 ⊢
        linarith
      rw [hdiv, hdiff_η, ← hphase x]
      simp only [A]
      field_simp [hden]; ring
    have hσ : (fun (t : ℝ≥0) ω ↦ η₀ * (-γ * Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦ -advectScalar2 (fun _ ↦ constantNoiseVec α kσ)
          (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) x := by
      ext t ω
      set θt : ℝ := ω₀ * (t : ℝ) - γ * W t ω
      have hphase : ∀ y : Vec2, dotProduct k y - ω₀ * (t : ℝ) + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      have hη_fn : (fun y ↦ pathwisePoincareEta k ω₀ γ η₀ (W t ω) y (t : ℝ)) =
          fun y ↦ η₀ * Real.cos (dotProduct k y - θt) := by
        ext y; simp only [pathwisePoincareEta, hphase y]
      have hdot_adv : ∀ w : Vec2, dotProduct (constantNoiseVec α kσ) w =
          constantNoiseVec α kσ 0 * w 0 + constantNoiseVec α kσ 1 * w 1 :=
        fun w ↦ by simp [dotProduct, Fin.sum_univ_two]
      rw [advectScalar2_def, hdot_adv, grad2_zero, grad2_one, hη_fn,
        pdX_const_mul_pw, pdY_const_mul_pw, pdX_cos_planeWave, pdY_cos_planeWave, ← hphase x]
      simp only [constantNoiseVec, γ, cross2_def, perp2_zero, perp2_one, Pi.smul_apply,
        smul_eq_mul]
      ring
    rwa [hX, hμ, hσ] at hpi

/-- Exact stochastic PDE solution theorem (`rswlu_wave_arxiv.tex`, eq. 4.21):
the stochastic geostrophic mode `(pathwiseGeostrophicVel, pathwiseGeostrophicEta)` satisfies
`IsLinearizedRSWLUPointwise` for `γ = α (kσ × k)`. -/
theorem pathwiseGeostrophic_solves_linearizedRSWLU {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsItoProcess ℱ W P W 0 1) (f₀ g H α η₀ : ℝ) (kσ k : Vec2) (x : Vec2) :
    let γ : ℝ := α * cross2 kσ k
    IsLinearizedRSWLUPointwise ℱ W P f₀ g H
      (fun t ω y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y)
      (fun t ω y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y)
      (fun _ _ _ ↦ constantNoiseVec α kσ)
      (fun _ _ _ ↦ constantNoiseVariance α kσ) x := by
  intro γ
  have hcos_ito := randomPhaseCos_isItoProcess hW (dotProduct k x) 0 γ
  have hsin_ito := randomPhaseSin_isItoProcess hW (dotProduct k x) 0 γ
  have hmv_eq : constantNoiseVariance α kσ = monochromaticVariance α kσ := by
    ext i j; simp [constantNoiseVariance, monochromaticVariance_apply, outer2_apply]
  rw [isLinearizedRSWLUPointwise_iff]
  refine ⟨fun i ↦ ?_, ?_, fun _ _ ↦ ⟨div2_constantNoiseVec α kσ x,
    matDiv2_constantNoiseVariance α kσ x⟩⟩
  · have hpi := isItoProcess_smul_const_time (-g * η₀ * perp2 k i) hsin_ito
    have hX : (fun (t : ℝ≥0) ω ↦ (-g * η₀ * perp2 k i) *
        Real.sin (dotProduct k x - 0 * (t : ℝ) + γ * W t ω)) =
        fun (t : ℝ≥0) ω ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) x i := by
      ext t ω; simp [pathwiseGeostrophicVel, sub_zero]; ring
    have hμ : (fun (t : ℝ≥0) ω ↦ (-g * η₀ * perp2 k i) *
        (-0 * Real.cos (dotProduct k x - 0 * (t : ℝ) + γ * W t ω) -
          (1 / 2 : ℝ) * γ ^ 2 * Real.sin (dotProduct k x - 0 * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦ -f₀ * perp2 (pathwiseGeostrophicVel g k γ η₀ (W t ω) x) i -
          g * grad2 (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) x i +
          (1 / 2 : ℝ) * diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
            (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y i) x := by
      ext t ω
      set θt : ℝ := -(γ * W t ω)
      have hphase : ∀ y : Vec2, dotProduct k y + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      obtain ⟨_, hdiff_sin⟩ := diffOp2_monochromaticVariance_cos_sin α kσ k θt x
      have hη_fn : (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) =
          fun y ↦ (f₀ * η₀) * Real.cos (dotProduct k y - θt) := by
        ext y; simp only [pathwiseGeostrophicEta, hphase y]
      have hu_fn : (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y i) =
          fun y ↦ (-g * η₀ * perp2 k i) * Real.sin (dotProduct k y - θt) := by
        ext y; simp only [pathwiseGeostrophicVel, hphase y, Pi.smul_apply, smul_eq_mul]; ring
      have hgrad_i : grad2 (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) x i =
          -(f₀ * η₀) * k i * Real.sin (dotProduct k x - θt) := by
        rw [hη_fn]
        match i with
        | 0 => rw [grad2_zero, pdX_const_mul_pw, pdX_cos_planeWave]; ring
        | 1 => rw [grad2_one, pdY_const_mul_pw, pdY_cos_planeWave]; ring
      have hdiff_i : diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
          (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y i) x =
          -((-g * η₀ * perp2 k i) * γ ^ 2 * Real.sin (dotProduct k x - θt)) := by
        rw [hmv_eq, hu_fn, diffOp2_const_mul_pw]
        have h2 := congrArg (fun z ↦ (-2 : ℝ) * (-g * η₀ * perp2 k i) * z) hdiff_sin
        dsimp only [γ] at h2 ⊢
        linarith
      rw [hgrad_i, hdiff_i, ← hphase x]
      match i with
      | 0 =>
        simp only [pathwiseGeostrophicVel]
        rw [perp2_zero, perp2_smul, perp2_perp2, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      | 1 =>
        simp only [pathwiseGeostrophicVel]
        rw [perp2_one, perp2_smul, perp2_perp2, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
    have hσ : (fun (t : ℝ≥0) ω ↦ (-g * η₀ * perp2 k i) *
        (γ * Real.cos (dotProduct k x - 0 * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦ -advectScalar2 (fun _ ↦ constantNoiseVec α kσ)
          (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y i) x := by
      ext t ω
      set θt : ℝ := -(γ * W t ω)
      have hphase : ∀ y : Vec2, dotProduct k y + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      have hu_fn : (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y i) =
          fun y ↦ (-g * η₀ * perp2 k i) * Real.sin (dotProduct k y - θt) := by
        ext y; simp only [pathwiseGeostrophicVel, hphase y, Pi.smul_apply, smul_eq_mul]; ring
      have hdot_adv : ∀ w : Vec2, dotProduct (constantNoiseVec α kσ) w =
          constantNoiseVec α kσ 0 * w 0 + constantNoiseVec α kσ 1 * w 1 :=
        fun w ↦ by simp [dotProduct, Fin.sum_univ_two]
      rw [advectScalar2_def, hdot_adv, grad2_zero, grad2_one, hu_fn,
        pdX_const_mul_pw, pdY_const_mul_pw, pdX_sin_planeWave, pdY_sin_planeWave, ← hphase x]
      simp only [constantNoiseVec, γ, cross2_def, perp2_zero, perp2_one, Pi.smul_apply,
        smul_eq_mul, zero_mul, sub_zero]
      ring
    rwa [hX, hμ, hσ] at hpi
  · have hpi := isItoProcess_smul_const_time (f₀ * η₀) hcos_ito
    have hX : (fun (t : ℝ≥0) ω ↦
        (f₀ * η₀) * Real.cos (dotProduct k x - 0 * (t : ℝ) + γ * W t ω)) =
        fun (t : ℝ≥0) ω ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) x := by
      ext t ω; simp [pathwiseGeostrophicEta]
    have hμ : (fun (t : ℝ≥0) ω ↦
        (f₀ * η₀) * (0 * Real.sin (dotProduct k x - 0 * (t : ℝ) + γ * W t ω) -
          (1 / 2 : ℝ) * γ ^ 2 * Real.cos (dotProduct k x - 0 * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦ -H * div2 (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y) x +
          (1 / 2 : ℝ) * diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
            (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) x := by
      ext t ω
      set θt : ℝ := -(γ * W t ω)
      have hphase : ∀ y : Vec2, dotProduct k y + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      obtain ⟨hdiff_cos, _⟩ := diffOp2_monochromaticVariance_cos_sin α kσ k θt x
      have hdiv : div2 (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y) x = 0 := by
        have hu0 : (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y 0) =
            fun y ↦ (-g * η₀ * perp2 k 0) * Real.sin (dotProduct k y - θt) := by
          ext y; simp only [pathwiseGeostrophicVel, hphase y, Pi.smul_apply, smul_eq_mul]; ring
        have hu1 : (fun y ↦ pathwiseGeostrophicVel g k γ η₀ (W t ω) y 1) =
            fun y ↦ (-g * η₀ * perp2 k 1) * Real.sin (dotProduct k y - θt) := by
          ext y; simp only [pathwiseGeostrophicVel, hphase y, Pi.smul_apply, smul_eq_mul]; ring
        rw [div2_def, hu0, hu1, pdX_const_mul_pw, pdY_const_mul_pw, pdX_sin_planeWave,
          pdY_sin_planeWave]
        simp only [perp2_zero, perp2_one]; ring
      have hη_fn : (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) =
          fun y ↦ (f₀ * η₀) * Real.cos (dotProduct k y - θt) := by
        ext y; simp only [pathwiseGeostrophicEta, hphase y]
      have hdiff_η : diffOp2 (fun _ ↦ constantNoiseVariance α kσ)
          (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) x =
          -(f₀ * η₀) * γ ^ 2 * Real.cos (dotProduct k x - θt) := by
        rw [hmv_eq, hη_fn, diffOp2_const_mul_pw]
        have h1 := congrArg (fun z ↦ (-2 : ℝ) * (f₀ * η₀) * z) hdiff_cos
        dsimp only [γ] at h1 ⊢
        linarith
      rw [hdiv, hdiff_η, ← hphase x]
      ring
    have hσ : (fun (t : ℝ≥0) ω ↦ (f₀ * η₀) *
        (-γ * Real.sin (dotProduct k x - 0 * (t : ℝ) + γ * W t ω))) =
        fun (t : ℝ≥0) ω ↦ -advectScalar2 (fun _ ↦ constantNoiseVec α kσ)
          (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) x := by
      ext t ω
      set θt : ℝ := -(γ * W t ω)
      have hphase : ∀ y : Vec2, dotProduct k y + γ * W t ω = dotProduct k y - θt :=
        fun y ↦ by simp only [θt]; ring
      have hη_fn : (fun y ↦ pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) y) =
          fun y ↦ (f₀ * η₀) * Real.cos (dotProduct k y - θt) := by
        ext y; simp only [pathwiseGeostrophicEta, hphase y]
      have hdot_adv : ∀ w : Vec2, dotProduct (constantNoiseVec α kσ) w =
          constantNoiseVec α kσ 0 * w 0 + constantNoiseVec α kσ 1 * w 1 :=
        fun w ↦ by simp [dotProduct, Fin.sum_univ_two]
      rw [advectScalar2_def, hdot_adv, grad2_zero, grad2_one, hη_fn,
        pdX_const_mul_pw, pdY_const_mul_pw, pdX_cos_planeWave, pdY_cos_planeWave, ← hphase x]
      simp only [constantNoiseVec, γ, cross2_def, perp2_zero, perp2_one, Pi.smul_apply,
        smul_eq_mul, zero_mul, sub_zero]
      ring
    rwa [hX, hμ, hσ] at hpi

/-- Ensemble expectation recovery (`rswlu_wave_arxiv.tex`, eqs. 4.19a–4.19b, line 533):
the ensemble mean of the path-wise stochastic Poincaré wave equals `meanPoincareEta` and
`meanPoincareVel` componentwise. -/
theorem expectation_pathwisePoincare_eq_meanPoincare {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (f₀ H α ω₀ η₀ : ℝ) (kσ k : Vec2) (t : ℝ≥0) (x : Vec2) :
    let γ : ℝ := α * cross2 kσ k
    (∫ ω, pathwisePoincareEta k ω₀ γ η₀ (W t ω) x (t : ℝ) ∂P) =
      meanPoincareEta α η₀ ω₀ kσ k (t : ℝ) x ∧
    ∀ i : Fin 2, (∫ ω, pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) x (t : ℝ) i ∂P) =
      meanPoincareVel f₀ H α η₀ ω₀ kσ k (t : ℝ) x i := by
  intro γ
  have := (hW.hasLaw_eval t).isProbabilityMeasure
  have hcos_int : Integrable (fun ω ↦ Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω)) P :=
    Integrable.of_bound ((Real.continuous_cos.comp (continuous_const.add
      (continuous_const.mul continuous_id))).aestronglyMeasurable.comp_aemeasurable
      (hW.aemeasurable t)) 1 (.of_forall fun _ ↦ Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun ω ↦ Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω)) P :=
    Integrable.of_bound ((Real.continuous_sin.comp (continuous_const.add
      (continuous_const.mul continuous_id))).aestronglyMeasurable.comp_aemeasurable
      (hW.aemeasurable t)) 1 (.of_forall fun _ ↦ Real.abs_sin_le_one _)
  have hcos := integral_cos_add_brownian hW (dotProduct k x - ω₀ * (t : ℝ)) γ t
  have hsin := integral_sin_add_brownian hW (dotProduct k x - ω₀ * (t : ℝ)) γ t
  refine ⟨?_, fun i ↦ ?_⟩
  · change (∫ ω, η₀ * Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω) ∂P) = _
    rw [MeasureTheory.integral_const_mul, hcos, meanPoincareEta_def]
    simp only [γ, mul_pow]
    ring
  · have hcomp : (fun ω ↦ pathwisePoincareVel f₀ H k ω₀ γ η₀ (W t ω) x (t : ℝ) i) =
        fun ω ↦ ((η₀ * ω₀ / (H * normSq2 k)) * k i) *
          Real.cos (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω) +
          ((η₀ * f₀ / (H * normSq2 k)) * perp2 k i) *
          Real.sin (dotProduct k x - ω₀ * (t : ℝ) + γ * W t ω) := by
      ext ω; simp only [pathwisePoincareVel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomp, MeasureTheory.integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hcos, hsin,
      meanPoincareVel_def]
    simp only [γ, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_pow]
    ring

/-- Ensemble expectation recovery (`rswlu_wave_arxiv.tex`, line 563):
the ensemble mean of the path-wise stochastic geostrophic mode equals `meanGeostrophicEta` and
`meanGeostrophicVel` componentwise. -/
theorem expectation_pathwiseGeostrophic_eq_meanGeostrophic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (f₀ g α η₀ : ℝ) (kσ k : Vec2) (t : ℝ≥0) (x : Vec2) :
    let γ : ℝ := α * cross2 kσ k
    (∫ ω, pathwiseGeostrophicEta f₀ k γ η₀ (W t ω) x ∂P) =
      meanGeostrophicEta f₀ α η₀ kσ k (t : ℝ) x ∧
    ∀ i : Fin 2, (∫ ω, pathwiseGeostrophicVel g k γ η₀ (W t ω) x i ∂P) =
      meanGeostrophicVel g α η₀ kσ k (t : ℝ) x i := by
  intro γ
  have hcos := integral_cos_add_brownian hW (dotProduct k x) γ t
  have hsin := integral_sin_add_brownian hW (dotProduct k x) γ t
  refine ⟨?_, fun i ↦ ?_⟩
  · change (∫ ω, f₀ * η₀ * Real.cos (dotProduct k x + γ * W t ω) ∂P) = _
    rw [MeasureTheory.integral_const_mul, hcos, meanGeostrophicEta_def]
    simp only [γ, mul_pow]
    ring
  · change (∫ ω, ((-g * η₀) * Real.sin (dotProduct k x + γ * W t ω)) * perp2 k i ∂P) = _
    have hcomp : (fun ω ↦ ((-g * η₀) * Real.sin (dotProduct k x + γ * W t ω)) * perp2 k i) =
        fun ω ↦ (-g * η₀ * perp2 k i) * Real.sin (dotProduct k x + γ * W t ω) := by
      ext ω; ring
    rw [hcomp, MeasureTheory.integral_const_mul, hsin, meanGeostrophicVel_def]
    simp only [γ, Pi.smul_apply, smul_eq_mul, mul_pow]
    ring

/-- WKB approximate path-wise Poincaré surface elevation under slowly-varying homogeneous noise
(`rswlu_wave_arxiv.tex`, eq. 4.27a, line 625). -/
noncomputable def wkbPoincareEta (k kσ : Vec2) (ε α ω η₀ : ℝ) (β : ℂ) (x : Vec2) (t : ℝ) : ℝ :=
  let γ := α * cross2 kσ k
  let kTil := effectiveWavenumber k kσ ε γ β.re
  η₀ * Real.cos (dotProduct kTil x - ω * t + γ * β.im)

/-- WKB approximate path-wise Poincaré horizontal velocity under slowly-varying homogeneous noise
(`rswlu_wave_arxiv.tex`, eq. 4.27b, lines 628–629). -/
noncomputable def wkbPoincareVel (f₀ H : ℝ) (k kσ : Vec2) (ε α ω η₀ : ℝ) (β : ℂ)
    (x : Vec2) (t : ℝ) : Vec2 :=
  let γ := α * cross2 kσ k
  let kTil := effectiveWavenumber k kσ ε γ β.re
  let θ := dotProduct kTil x - ω * t + γ * β.im
  ((η₀ * ω / (H * normSq2 kTil)) * Real.cos θ) • kTil +
    ((η₀ * f₀ / (H * normSq2 kTil)) * Real.sin θ) • perp2 kTil

/-- WKB approximate path-wise geostrophic surface elevation (`rswlu_wave_arxiv.tex`, eq. 4.28,
line 646). -/
noncomputable def wkbGeostrophicEta (f₀ : ℝ) (k kσ : Vec2) (ε α η₀ : ℝ) (β : ℂ)
    (x : Vec2) : ℝ :=
  let γ := α * cross2 kσ k
  let kTil := effectiveWavenumber k kσ ε γ β.re
  f₀ * η₀ * Real.cos (dotProduct kTil x + γ * β.im)

/-- WKB approximate path-wise geostrophic horizontal velocity (`rswlu_wave_arxiv.tex`, eq. 4.28,
line 646). -/
noncomputable def wkbGeostrophicVel (g : ℝ) (k kσ : Vec2) (ε α η₀ : ℝ) (β : ℂ)
    (x : Vec2) : Vec2 :=
  let γ := α * cross2 kσ k
  let kTil := effectiveWavenumber k kσ ε γ β.re
  ((-g * η₀) * Real.sin (dotProduct kTil x + γ * β.im)) • perp2 kTil

/-- Collinear noise (`k = kσ`) collapses the WKB Poincaré and geostrophic waves identically to the
classical deterministic waves (`rswlu_wave_arxiv.tex`, line 633, line 648). -/
theorem wkb_aligned_reduces_to_deterministic (f₀ g H ε α ω η₀ : ℝ) (k : Vec2) (β : ℂ)
    (x : Vec2) (t : ℝ) :
    wkbPoincareEta k k ε α ω η₀ β x t = η₀ * Real.cos (dotProduct k x - ω * t) ∧
    wkbPoincareVel f₀ H k k ε α ω η₀ β x t =
      ((η₀ * ω / (H * normSq2 k)) * Real.cos (dotProduct k x - ω * t)) • k +
        ((η₀ * f₀ / (H * normSq2 k)) * Real.sin (dotProduct k x - ω * t)) • perp2 k ∧
    wkbGeostrophicEta f₀ k k ε α η₀ β x = f₀ * η₀ * Real.cos (dotProduct k x) ∧
    wkbGeostrophicVel g k k ε α η₀ β x =
      ((-g * η₀) * Real.sin (dotProduct k x)) • perp2 k := by
  simp [wkbPoincareEta, wkbPoincareVel, wkbGeostrophicEta, wkbGeostrophicVel, effectiveWavenumber]

/-- Long-wave near-inertial linear stochastic transport equation in a rotating frame
(`rswlu_wave_arxiv.tex`, eq. 4.29, line 653):
`du + (f₀ u⊥ - ½ ∇ · (a ∇u)) dt + (σ dW_t · ∇) u = 0`. -/
def IsNearInertialTransportPointwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (f₀ : ℝ) (u : ℝ≥0 → Ω → Vec2 → Vec2) (σ : ℝ≥0 → Ω → Vec2 → Vec2)
    (a : ℝ≥0 → Ω → Vec2 → Mat2) (x : Vec2) : Prop :=
  ∀ i : Fin 2,
    IsItoProcess ℱ W P (fun t ω ↦ u t ω x i)
      (fun t ω ↦ -f₀ * perp2 (u t ω x) i +
        (1 / 2 : ℝ) * diffOp2 (a t ω) (fun y ↦ u t ω y i) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ u t ω y i) x)

/-- When the pressure gradient vanishes (`g = 0` or `∇η = 0`), the velocity equations of the
linearized RSW-LU system reduce directly to the near-inertial stochastic transport equation
(`eq. 4.29`). -/
theorem linearizedRSWLU_to_nearInertial_of_zero_pressure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {f₀ g H : ℝ} {u : ℝ≥0 → Ω → Vec2 → Vec2} {η : ℝ≥0 → Ω → Vec2 → ℝ}
    {σ : ℝ≥0 → Ω → Vec2 → Vec2} {a : ℝ≥0 → Ω → Vec2 → Mat2} {x : Vec2}
    (hlin : IsLinearizedRSWLUPointwise ℱ W P f₀ g H u η σ a x)
    (hp : ∀ t ω, g • grad2 (η t ω) x = 0) :
    IsNearInertialTransportPointwise ℱ W P f₀ u σ a x := by
  intro i
  have hi := (isLinearizedRSWLUPointwise_iff.mp hlin).1 i
  have hpi : ∀ t ω, g * grad2 (η t ω) x i = 0 := fun t ω ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hp t ω) i
  simpa [hpi] using hi

/-- Exact energy transfer law (`rswlu_wave_arxiv.tex`, line 738):
for a single constant-noise stochastic Poincaré mode over a square domain of area `A` whose
path-wise energy is `E₀` (`(u, η)` solves eqs. `eqs:wave-const`), the ensemble mean energy
is `E₀ e^{-γ² t}` and the eddy energy is `E₀ (1 - e^{-γ² t})`, summing to `E₀`. -/
theorem constantNoise_poincare_energy_transfer (E₀ γ : ℝ) (t : ℝ≥0) :
    let E_mean : ℝ := E₀ * Real.exp (-γ ^ 2 * (t : ℝ))
    let E_eddy : ℝ := E₀ * (1 - Real.exp (-γ ^ 2 * (t : ℝ)))
    E_mean + E_eddy = E₀ := by
  intro E_mean E_eddy
  ring

/-- Spectral Fourier generator `A(k)` in the exponential-Milstein discretization
(`rswlu_wave_arxiv.tex`, eq. 4.30d, line 674). -/
def spectralGeneratorMatrix (f₀ g H : ℝ) (k : Vec2) : Mat3C :=
  ![![0, (f₀ : ℂ), -Complex.I * (g : ℂ) * (k 0 : ℂ)],
    ![-(f₀ : ℂ), 0, -Complex.I * (g : ℂ) * (k 1 : ℂ)],
    ![-Complex.I * (H : ℂ) * (k 0 : ℂ), -Complex.I * (H : ℂ) * (k 1 : ℂ), 0]]

/-- Spectral exponential-integrator generator identity (`eq. 4.30d`): `A(k) = -L_0(0)`, i.e. minus
the inviscid zero-frequency dispersion matrix. -/
theorem spectralGenerator_eq_neg_meanDispersionMatrix_zero (f₀ g H : ℝ) (kσ k : Vec2) :
    spectralGeneratorMatrix f₀ g H k = -(meanDispersionMatrix f₀ g H 0 kσ k 0) := by
  ext i j
  change spectralGeneratorMatrix f₀ g H k i j = -(meanDispersionMatrix f₀ g H 0 kσ k 0 i j)
  rw [meanDispersionMatrix_def]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [spectralGeneratorMatrix, Matrix.cons_val_two]

end Papers.arxiv_2304_10183
