module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Stochastic Differential
   Equation For Laser Propagation In Medias With Random Gaussian Absorption Coefficients: A
   Modified Beer's Law Solution Via A Van Kampen Cluster Expansion", arXiv:2301.12752 (v2),
   https://arxiv.org/abs/2301.12752. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12752.DeterministicBeer
public import Papers.arxiv_2301_12752.StochasticIntegration
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stochastic Beam SDE, Modified Beer's Law, and Modified Beer–Lambert Law

This module formalizes the main theorems of `arXiv:2301.12752v2` (Abstract and Section 3,
including Sections 3.1 and 3.2):

- **Pathwise beam SDE and exact solution** (`Proposition 3.1` & `Theorem 3.2`, Equations
  (3.1)–(3.7)): for a sample-continuous random absorption coefficient
  `A(Z) = sigmaA + α * sigmaA * G(Z)`, the unique pathwise solution to
  `dI(Z)/dZ = -A(Z) * I(Z)` with `I(0) = I₀` is
  `stochasticBeerIntensity I₀ sigmaA α G Z ω =`
  `I₀ * exp(-sigmaA * Z) * exp(-α * sigmaA * ∫_0^Z G(z) dz)`.
- **Averaged intensity, small-fluctuation limits, and effective ODE** (`Theorem 3.3`, `Lemma 3.4`,
  `Corollary 3.5`, and `Lemma 3.6`, Equations (3.8)–(3.30)): taking the expectation via the Van
  Kampen cumulant expansion yields
  `averagedBeerIntensity I₀ sigmaA α corr Z =`
  `I₀ * exp(-sigmaA * Z) * exp((1/2) * α^2 * sigmaA^2 * doubleCorrelationIntegral corr Z)`,
  which converges to deterministic Beer's law pathwise and on average as `α → 0`, `G → 0`, or
  `corr → 0` uniformly (`Corollary 3.5`), and satisfies
  `d⟨I⟩/dZ = sigmaA * (α^2 * sigmaA * θ(Z) - 1) * ⟨I⟩` (`Lemma 3.6`).
- **Closed-form Gaussian correlation integrals and Modified Beer's Law** (`Lemma 3.7` &
  `Theorem 3.8`, Equations (3.31)–(3.43)): for the Gaussian decay kernel
  `corr(Z₁, Z₂; ζ) = C * exp(-|Z₁ - Z₂|^2 / ζ^2)`, the inner and outer simplex integrals evaluate
  in closed form via `TauCeti.Real.erf`, producing the Modified Beer's Law and proving that
  spatial fluctuations strictly reduce mean beam attenuation (`I_Beer(Z) < ⟨I(Z)⟩` for `Z > 0`).
- **Modified Beer–Lambert Law** (`Section 3.3`, Equations (3.44)–(3.47)): when both absorption
  and scattering fluctuate coherently with total coefficient `sigmaT = sigmaA + sigmaS`, the
  averaged intensity obeys the same modified attenuation law with `sigmaA` replaced by `sigmaT`.

## Main declarations

- `IsBeamSDEPathwiseSolution`, `stochasticBeerIntensity`,
  `stochasticBeerIntensity_zero_alpha`, `stochasticBeerIntensity_zero_field`,
  `tendsto_stochasticBeerIntensity_alpha_zero`,
  `tendsto_stochasticBeerIntensity_of_tendsto_sup_zero`,
  `isBeamSDEPathwiseSolution_stochasticBeerIntensity`, `eq_stochasticBeerIntensity_of_hasDerivAt`,
  `integral_stochasticBeerIntensity`: pathwise SDE, exact solution, small-fluctuation and
  vanishing-field limits, uniqueness, and expectation.
- `averagedBeerIntensity`, `averagedBeerIntensity_eq_simplex`, `averagedBeerIntensity_zero_alpha`,
  `averagedBeerIntensity_zero_corr`, `tendsto_averagedBeerIntensity_alpha_zero`,
  `tendsto_averagedBeerIntensity_of_tendsto_sup_zero`, `hasDerivAt_averagedBeerIntensity`,
  `eq_averagedBeerIntensity_of_hasDerivAt`: averaged Beer intensity, small-`α` and zero-field
  limits, and effective ODE.
- `innerGaussianCorrelationIntegral`, `outerGaussianCorrelationIntegral`,
  `innerGaussianCorrelationIntegral_eq`, `outerGaussianCorrelationIntegral_eq`,
  `outerGaussianCorrelationIntegral_eq_bracketed`, `outerGaussianCorrelationIntegral_eq_abs`,
  `outerGaussianCorrelationIntegral_pos`, `tendsto_outerGaussianCorrelationIntegral_zero`:
  closed-form evaluation and `ζ → 0⁺` limit of the Gaussian double simplex integral via
  `TauCeti.Real.erf`.
- `modifiedBeerIntensity`, `modifiedBeerLaw`, `modifiedBeerIntensity_unit_params`,
  `deterministicBeerIntensity_lt_modifiedBeerIntensity`,
  `tendsto_modifiedBeerIntensity_zeta_zero`, `modifiedBeerLambertLaw`: the Modified Beer's Law,
  unit-parameter benchmark, attenuation boost inequality, `ζ → 0⁺` limit, and Modified
  Beer–Lambert Law.

## Source correspondence

- `LASERTEXNTNUPDATE.tex` (`arXiv:2301.12752v2`, Abstract &
  Section 3):
  - Abstract (`LASERTEXNTNUPDATE.tex:51-65`, Abstract display):
    `tendsto_outerGaussianCorrelationIntegral_zero`, `tendsto_modifiedBeerIntensity_zeta_zero`.
  - Proposition 3.1 (`LASERTEXNTNUPDATE.tex:339-360`, Eqs. (3.1)–(3.3)):
    `IsBeamSDEPathwiseSolution`.
  - Theorem 3.2 (`LASERTEXNTNUPDATE.tex:362-393`, Eqs. (3.4)–(3.7)): `stochasticBeerIntensity`,
    `isBeamSDEPathwiseSolution_stochasticBeerIntensity`, `eq_stochasticBeerIntensity_of_hasDerivAt`,
    `integral_stochasticBeerIntensity`.
  - Corollary 3.5 (`LASERTEXNTNUPDATE.tex:518-523`, Eq. (3.27)):
    `stochasticBeerIntensity_zero_alpha`, `stochasticBeerIntensity_zero_field`,
    `tendsto_stochasticBeerIntensity_alpha_zero`,
    `tendsto_stochasticBeerIntensity_of_tendsto_sup_zero`,
    `averagedBeerIntensity_zero_alpha`, `averagedBeerIntensity_zero_corr`,
    `tendsto_averagedBeerIntensity_alpha_zero`,
    `tendsto_averagedBeerIntensity_of_tendsto_sup_zero`.
  - Lemma 3.6 (`LASERTEXNTNUPDATE.tex:524-541`, Eqs. (3.28)–(3.30)):
    `hasDerivAt_averagedBeerIntensity`, `eq_averagedBeerIntensity_of_hasDerivAt`.
  - Lemma 3.7 (`LASERTEXNTNUPDATE.tex:556-588`, Eqs. (3.32)–(3.38)):
    `innerGaussianCorrelationIntegral_eq`, `outerGaussianCorrelationIntegral_eq`,
    `outerGaussianCorrelationIntegral_eq_bracketed`, `outerGaussianCorrelationIntegral_eq_abs`.
  - Theorem 3.8 (`LASERTEXNTNUPDATE.tex:590-615`, Eqs. (3.39)–(3.42)): `modifiedBeerIntensity`,
    `modifiedBeerLaw`.
  - Section 3.2 Plots (`LASERTEXNTNUPDATE.tex:616-629`, Eq. (3.43)):
    `modifiedBeerIntensity_unit_params`.
  - Section 3.3 (`LASERTEXNTNUPDATE.tex:630-650`, Eqs. (3.44)–(3.47)): `modifiedBeerLambertLaw`.

## Formalization notes

- In the Abstract display (`LASERTEXNTNUPDATE.tex:60-63`), Section 3.1 (Equation (3.31)),
  Lemma 3.7 proof (Equation (3.38)), Theorem 3.8 (Equation (3.42)), Section 3.2 (Equation (3.43)),
  and Section 3.3 (Equation (3.47)) of `arXiv:2301.12752v2` (`LASERTEXNTNUPDATE.tex`), the source
  retains an extra factor of `1/2` in front of the ordered simplex integral
  `∫_0^Z ∫_0^{z₁} φ(z₁, z₂) dz₂ dz₁` (despite `1/2! * 2` giving coefficient `1` in Lemma 3.4,
  Equation (3.25)), yielding `(1/4)` instead of the exact `(1/2)` in the closed-form exponent;
  additionally, the Abstract display and Equations (3.31), (3.42), and (3.47) write a duplicated
  `C` outside `∫_0^Z |∫_0^{z₁} φ(z₁, z₂) dz₂| dz₁` (or `∫_0^Z ∫_0^{z₁} φ(z₁, z₂) dz₁ dz₂`) even
  though `φ(z₁, z₂) = C * exp(-|z₁ - z₂|^2 / ζ^2)` already carries `C`. Here
  `modifiedBeerIntensity` and `modifiedBeerLaw` / `modifiedBeerLambertLaw` use the exact `(1/2)`
  prefactor and single factor `C`. See `Papers/arxiv-2301.12752/README.md`
  (`## Formalization Notes`) and `WitnessesAndErrata.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Interval Real

namespace Papers.arxiv_2301_12752

/-! ### 1. Pathwise Beam SDE and Exact Solution (Proposition 3.1 & Theorem 3.2) -/

/-- Pathwise stochastic differential equation (`Proposition 3.1`, Equations (3.1)–(3.3)) for
collimated beam propagation in a medium with random absorption coefficient
`stochasticAbsorption sigmaA alpha G` and initial intensity `I₀`:
`I(0, ω) = I₀` and `dI(Z, ω)/dZ = -A(Z, ω) * I(Z, ω)`. -/
def IsBeamSDEPathwiseSolution {Ω : Type*} (I₀ sigmaA alpha : ℝ)
    (G : ℝ → Ω → ℝ) (I : ℝ → Ω → ℝ) : Prop :=
  (∀ ω : Ω, I 0 ω = I₀) ∧
    ∀ (ω : Ω) (Z : ℝ),
      HasDerivAt (fun z : ℝ ↦ I z ω) (-stochasticAbsorption sigmaA alpha G Z ω * I Z ω) Z

theorem isBeamSDEPathwiseSolution_def {Ω : Type*} (I₀ sigmaA alpha : ℝ)
    (G : ℝ → Ω → ℝ) (I : ℝ → Ω → ℝ) :
    IsBeamSDEPathwiseSolution I₀ sigmaA alpha G I ↔
      (∀ ω : Ω, I 0 ω = I₀) ∧
        ∀ (ω : Ω) (Z : ℝ),
          HasDerivAt (fun z : ℝ ↦ I z ω) (-stochasticAbsorption sigmaA alpha G Z ω * I Z ω) Z :=
  Iff.rfl

/-- Exact pathwise solution of the stochastic beam propagation SDE (`Theorem 3.2`, Equation (3.4)):
`I(Z, ω) = I₀ * exp(-sigmaA * Z) * exp(-alpha * sigmaA * ∫ z in 0..Z, G z ω)`. -/
def stochasticBeerIntensity {Ω : Type*} (I₀ sigmaA alpha : ℝ)
    (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  deterministicBeerIntensity I₀ sigmaA Z * Real.exp (-alpha * sigmaA * fieldIntegral G Z ω)

theorem stochasticBeerIntensity_def {Ω : Type*} (I₀ sigmaA alpha : ℝ)
    (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) :
    stochasticBeerIntensity I₀ sigmaA alpha G Z ω =
      deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp (-alpha * sigmaA * fieldIntegral G Z ω) := rfl

/-- At the entry boundary `Z = 0`, the stochastic beam intensity equals `I₀` pathwise. -/
@[simp]
theorem stochasticBeerIntensity_zero {Ω : Type*} (I₀ sigmaA alpha : ℝ)
    (G : ℝ → Ω → ℝ) (ω : Ω) :
    stochasticBeerIntensity I₀ sigmaA alpha G 0 ω = I₀ := by
  simp [stochasticBeerIntensity]

/-- When `alpha = 0`, the stochastic beam intensity reduces pathwise to deterministic Beer's law
(`Corollary 3.5`, Equation (3.27)). -/
@[simp]
theorem stochasticBeerIntensity_zero_alpha {Ω : Type*} (I₀ sigmaA : ℝ)
    (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) :
    stochasticBeerIntensity I₀ sigmaA 0 G Z ω = deterministicBeerIntensity I₀ sigmaA Z := by
  simp [stochasticBeerIntensity]

/-- For a vanishing random field `G = 0`, the stochastic beam intensity reduces pathwise to
deterministic Beer's law (`Corollary 3.5`, Equation (3.27)). -/
@[simp]
theorem stochasticBeerIntensity_zero_field {Ω : Type*} (I₀ sigmaA alpha Z : ℝ) (ω : Ω) :
    stochasticBeerIntensity I₀ sigmaA alpha (fun _ _ ↦ 0) Z ω =
      deterministicBeerIntensity I₀ sigmaA Z := by
  simp [stochasticBeerIntensity, fieldIntegral_def]

/-- In the small-fluctuation limit `alpha → 0`, the stochastic beam intensity converges pathwise to
deterministic Beer's law (`Corollary 3.5`, Equation (3.27)). -/
theorem tendsto_stochasticBeerIntensity_alpha_zero {Ω : Type*} (I₀ sigmaA : ℝ)
    (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) :
    Tendsto (fun alpha : ℝ ↦ stochasticBeerIntensity I₀ sigmaA alpha G Z ω)
      (𝓝 0) (𝓝 (deterministicBeerIntensity I₀ sigmaA Z)) := by
  have hcont :
      Continuous (fun alpha : ℝ ↦ stochasticBeerIntensity I₀ sigmaA alpha G Z ω) := by
    unfold stochasticBeerIntensity
    fun_prop
  simpa [stochasticBeerIntensity_zero_alpha] using hcont.tendsto (0 : ℝ)

/-- In the uniform vanishing-field limit `sup_{z ∈ [0, Z]} |Gₙ(z, ω)| → 0`, the stochastic beam
intensity converges pathwise to deterministic Beer's law (`Corollary 3.5`, Equation (3.27)). -/
theorem tendsto_stochasticBeerIntensity_of_tendsto_sup_zero {Ω : Type*}
    {I₀ sigmaA alpha : ℝ} {G : ℕ → ℝ → Ω → ℝ} {Z : ℝ} {ω : Ω}
    (hG_cont : ∀ n : ℕ, Continuous (fun z : ℝ ↦ G n z ω))
    {b : ℕ → ℝ} (hb_bound : ∀ n : ℕ, ∀ z ∈ [[(0 : ℝ), Z]], |G n z ω| ≤ b n)
    (hb_tend : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ stochasticBeerIntensity I₀ sigmaA alpha (G n) Z ω)
      atTop (𝓝 (deterministicBeerIntensity I₀ sigmaA Z)) := by
  have hfield : Tendsto (fun n : ℕ ↦ fieldIntegral (G n) Z ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun n : ℕ ↦ b n * |Z - 0|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_) ?_
    · rw [fieldIntegral_def, Real.norm_eq_abs]
      rcases le_total 0 Z with hZ | hZ
      · calc
          |∫ z in (0 : ℝ)..Z, G n z ω|
              ≤ ∫ z in (0 : ℝ)..Z, |G n z ω| := intervalIntegral.abs_integral_le_integral_abs hZ
          _ ≤ ∫ _z in (0 : ℝ)..Z, b n :=
            intervalIntegral.integral_mono_on hZ ((hG_cont n).abs.intervalIntegrable 0 Z)
              (continuous_const.intervalIntegrable 0 Z) fun z hz ↦
                hb_bound n z (mem_uIcc.mpr (Or.inl hz))
          _ = b n * |Z - 0| := by
            simp [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg hZ, mul_comm]
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc
          |∫ z in Z..(0 : ℝ), G n z ω|
              ≤ ∫ z in Z..(0 : ℝ), |G n z ω| := intervalIntegral.abs_integral_le_integral_abs hZ
          _ ≤ ∫ _z in Z..(0 : ℝ), b n :=
            intervalIntegral.integral_mono_on hZ ((hG_cont n).abs.intervalIntegrable Z 0)
              (continuous_const.intervalIntegrable Z 0) fun z hz ↦
                hb_bound n z (mem_uIcc.mpr (Or.inr hz))
          _ = b n * |Z - 0| := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
              abs_of_nonpos hZ, mul_comm]
            ring
    · simpa using hb_tend.mul_const |Z - 0|
  have hexp :
      Tendsto (fun n : ℕ ↦ Real.exp (-alpha * sigmaA * fieldIntegral (G n) Z ω))
        atTop (𝓝 1) := by
    have h1 := hfield.const_mul (-alpha * sigmaA)
    rw [mul_zero] at h1
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
  simpa [stochasticBeerIntensity_def] using
    (hexp.const_mul (deterministicBeerIntensity I₀ sigmaA Z))

/-- For any sample-continuous random field `G`, `stochasticBeerIntensity I₀ sigmaA alpha G` is a
pathwise solution to the beam propagation SDE (`Theorem 3.2`). -/
theorem isBeamSDEPathwiseSolution_stochasticBeerIntensity {Ω : Type*}
    {I₀ sigmaA alpha : ℝ} {G : ℝ → Ω → ℝ}
    (hG_cont : ∀ ω : Ω, Continuous (fun z : ℝ ↦ G z ω)) :
    IsBeamSDEPathwiseSolution I₀ sigmaA alpha G (stochasticBeerIntensity I₀ sigmaA alpha G) := by
  refine ⟨fun ω ↦ stochasticBeerIntensity_zero I₀ sigmaA alpha G ω, fun ω Z ↦ ?_⟩
  have hftc : HasDerivAt (fun z : ℝ ↦ fieldIntegral G z ω) (G Z ω) Z :=
    (hG_cont ω).integral_hasStrictDerivAt 0 Z |>.hasDerivAt
  have hexp :
      HasDerivAt (fun z : ℝ ↦ Real.exp (-alpha * sigmaA * fieldIntegral G z ω))
        (Real.exp (-alpha * sigmaA * fieldIntegral G Z ω) * (-alpha * sigmaA * G Z ω)) Z :=
    (hftc.const_mul (-alpha * sigmaA)).exp
  have hprod := (hasDerivAt_deterministicBeerIntensity I₀ sigmaA Z).mul hexp
  refine hprod.congr_deriv ?_
  simp only [stochasticBeerIntensity, stochasticAbsorption_def]
  ring

/-- Pathwise uniqueness for the linear beam propagation SDE: any sample-differentiable solution
`I` agrees everywhere with `stochasticBeerIntensity I₀ sigmaA alpha G`. -/
theorem eq_stochasticBeerIntensity_of_hasDerivAt {Ω : Type*}
    {I₀ sigmaA alpha : ℝ} {G : ℝ → Ω → ℝ} {I : ℝ → Ω → ℝ}
    (hG_cont : ∀ ω : Ω, Continuous (fun z : ℝ ↦ G z ω))
    (hsol : IsBeamSDEPathwiseSolution I₀ sigmaA alpha G I) (Z : ℝ) (ω : Ω) :
    I Z ω = stochasticBeerIntensity I₀ sigmaA alpha G Z ω := by
  let g : ℝ → ℝ := fun z ↦
    I z ω * Real.exp (sigmaA * z + alpha * sigmaA * fieldIntegral G z ω)
  have hg : ∀ z : ℝ, HasDerivAt g 0 z := by
    intro z
    have hlin : HasDerivAt (fun t : ℝ ↦ sigmaA * t) sigmaA z := by
      simpa using (hasDerivAt_id z).const_mul sigmaA
    have hftc : HasDerivAt (fun t : ℝ ↦ fieldIntegral G t ω) (G z ω) z :=
      (hG_cont ω).integral_hasStrictDerivAt 0 z |>.hasDerivAt
    have harg : HasDerivAt (fun t : ℝ ↦ sigmaA * t + alpha * sigmaA * fieldIntegral G t ω)
        (sigmaA + alpha * sigmaA * G z ω) z :=
      hlin.add (hftc.const_mul (alpha * sigmaA))
    have hmul := (hsol.2 ω z).mul harg.exp
    convert hmul using 1
    simp only [stochasticAbsorption_def]
    ring
  have hconst : g Z = g 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hg z).differentiableAt) (fun z ↦ (hg z).deriv) Z 0
  simp only [g, mul_zero, fieldIntegral_zero, add_zero, Real.exp_zero, mul_one, hsol.1 ω] at hconst
  calc
    I Z ω = (I Z ω * Real.exp (sigmaA * Z + alpha * sigmaA * fieldIntegral G Z ω)) *
        (Real.exp (-sigmaA * Z) * Real.exp (-alpha * sigmaA * fieldIntegral G Z ω)) := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have hsum :
          (sigmaA * Z + alpha * sigmaA * fieldIntegral G Z ω) +
            (-sigmaA * Z + -alpha * sigmaA * fieldIntegral G Z ω) = 0 := by ring
      rw [hsum, Real.exp_zero, mul_one]
    _ = stochasticBeerIntensity I₀ sigmaA alpha G Z ω := by
      rw [hconst, stochasticBeerIntensity, deterministicBeerIntensity_def]
      ring

/-- Stochastic expectation of the exact SDE solution (`Theorem 3.2`, Equation (3.5)):
`E[I(Z)] = I₀ * exp(-sigmaA * Z) * E[exp(-alpha * sigmaA * ∫_0^Z G(z) dz)]`. -/
theorem integral_stochasticBeerIntensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (I₀ sigmaA alpha : ℝ) (G : ℝ → Ω → ℝ) (Z : ℝ) (P : Measure Ω) :
    ∫ ω, stochasticBeerIntensity I₀ sigmaA alpha G Z ω ∂P =
      deterministicBeerIntensity I₀ sigmaA Z *
        ∫ ω, Real.exp (-alpha * sigmaA * fieldIntegral G Z ω) ∂P := by
  simp only [stochasticBeerIntensity]
  exact integral_const_mul _ _

/-! ### 2. Averaged Beer's Law, Small-Fluctuation Limits, and Effective ODE -/

/-- Cumulant-expanded stochastic average intensity (`Lemma 3.4`, Equations (3.25)–(3.26), and
Equation (3.31)):
`⟨I(Z)⟩ = I₀ * exp(-sigmaA * Z) *`
`exp((1/2) * alpha^2 * sigmaA^2 * ∫_0^Z ∫_0^Z corr(z₁, z₂) dz₂ dz₁)`. -/
def averagedBeerIntensity (I₀ sigmaA alpha : ℝ) (corr : ℝ → ℝ → ℝ) (Z : ℝ) : ℝ :=
  deterministicBeerIntensity I₀ sigmaA Z *
    Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z)

theorem averagedBeerIntensity_def (I₀ sigmaA alpha : ℝ) (corr : ℝ → ℝ → ℝ) (Z : ℝ) :
    averagedBeerIntensity I₀ sigmaA alpha corr Z =
      deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z) := rfl

/-- Exact equality between the expectation of the pathwise SDE solution and
`averagedBeerIntensity` (`Theorem 3.2`, `Theorem 3.3`, and `Lemma 3.4`). -/
theorem integral_stochasticBeerIntensity_eq_averaged {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (I₀ sigmaA alpha Z : ℝ) :
    ∫ ω, stochasticBeerIntensity I₀ sigmaA alpha G Z ω ∂P =
      averagedBeerIntensity I₀ sigmaA alpha corr Z := by
  rw [integral_stochasticBeerIntensity,
    integral_exp_neg_mul_fieldIntegral hG hcorr sigmaA alpha Z, averagedBeerIntensity]

/-- Ordered-simplex form of `averagedBeerIntensity` (`Lemma 3.4`, Equations (3.25)–(3.26)) for a
jointly continuous symmetric correlation kernel `corr`. -/
theorem averagedBeerIntensity_eq_simplex {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2))
    (hsymm : ∀ x y : ℝ, corr x y = corr y x) (I₀ sigmaA alpha Z : ℝ) :
    averagedBeerIntensity I₀ sigmaA alpha corr Z =
      deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp (alpha ^ 2 * sigmaA ^ 2 *
          ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁, corr z₁ z₂) := by
  rw [averagedBeerIntensity, doubleCorrelationIntegral_eq_two_mul_simplex hcorr hsymm Z]
  congr 2
  ring

/-- At `Z = 0`, the averaged intensity equals the incident intensity `I₀`. -/
@[simp]
theorem averagedBeerIntensity_zero_depth (I₀ sigmaA alpha : ℝ) (corr : ℝ → ℝ → ℝ) :
    averagedBeerIntensity I₀ sigmaA alpha corr 0 = I₀ := by
  simp [averagedBeerIntensity]

/-- At `alpha = 0`, the averaged intensity reduces identically to deterministic Beer's law
(`Corollary 3.5`, Equation (3.27)). -/
@[simp]
theorem averagedBeerIntensity_zero_alpha (I₀ sigmaA : ℝ) (corr : ℝ → ℝ → ℝ) (Z : ℝ) :
    averagedBeerIntensity I₀ sigmaA 0 corr Z = deterministicBeerIntensity I₀ sigmaA Z := by
  simp [averagedBeerIntensity]

/-- For an uncorrelated or vanishing random field (`corr = 0`), the averaged intensity reduces
identically to deterministic Beer's law (`Corollary 3.5`, Equation (3.27)). -/
@[simp]
theorem averagedBeerIntensity_zero_corr (I₀ sigmaA alpha Z : ℝ) :
    averagedBeerIntensity I₀ sigmaA alpha (fun _ _ ↦ 0) Z =
      deterministicBeerIntensity I₀ sigmaA Z := by
  simp [averagedBeerIntensity, doubleCorrelationIntegral_def]

/-- In the small-fluctuation limit `alpha → 0`, the averaged intensity converges to deterministic
Beer's law (`Corollary 3.5`, Equation (3.27)). -/
theorem tendsto_averagedBeerIntensity_alpha_zero (I₀ sigmaA : ℝ)
    (corr : ℝ → ℝ → ℝ) (Z : ℝ) :
    Tendsto (fun alpha : ℝ ↦ averagedBeerIntensity I₀ sigmaA alpha corr Z)
      (𝓝 0) (𝓝 (deterministicBeerIntensity I₀ sigmaA Z)) := by
  have hcont : Continuous (fun alpha : ℝ ↦ averagedBeerIntensity I₀ sigmaA alpha corr Z) := by
    unfold averagedBeerIntensity
    fun_prop
  simpa [averagedBeerIntensity_zero_alpha] using hcont.tendsto (0 : ℝ)

/-- In the uniform vanishing-correlation limit `sup_{z₁, z₂ ∈ [0, Z]} |corrₙ(z₁, z₂)| → 0`, the
averaged intensity converges to deterministic Beer's law (`Corollary 3.5`, Equation (3.27)). -/
theorem tendsto_averagedBeerIntensity_of_tendsto_sup_zero
    {I₀ sigmaA alpha : ℝ} {corr : ℕ → ℝ → ℝ → ℝ} {Z : ℝ}
    (hcorr_cont : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ ↦ corr n p.1 p.2))
    {b : ℕ → ℝ} (hb_bound : ∀ n : ℕ, ∀ z₁ ∈ [[(0 : ℝ), Z]], ∀ z₂ ∈ [[(0 : ℝ), Z]],
      |corr n z₁ z₂| ≤ b n)
    (hb_tend : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ averagedBeerIntensity I₀ sigmaA alpha (corr n) Z)
      atTop (𝓝 (deterministicBeerIntensity I₀ sigmaA Z)) := by
  have hdbl : Tendsto (fun n : ℕ ↦ doubleCorrelationIntegral (corr n) Z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun n : ℕ ↦ b n * |Z - 0| * |Z - 0|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_) ?_
    · rw [doubleCorrelationIntegral_def, Real.norm_eq_abs]
      have hinner : ∀ z₁ ∈ [[(0 : ℝ), Z]],
          |∫ z₂ in (0 : ℝ)..Z, corr n z₁ z₂| ≤ b n * |Z - 0| := by
        intro z₁ hz₁
        have hslice := (continuous_slice_corr (hcorr_cont n) z₁).abs
        rcases le_total 0 Z with hZ | hZ
        · calc
            |∫ z₂ in (0 : ℝ)..Z, corr n z₁ z₂|
                ≤ ∫ z₂ in (0 : ℝ)..Z, |corr n z₁ z₂| :=
              intervalIntegral.abs_integral_le_integral_abs hZ
            _ ≤ ∫ _z₂ in (0 : ℝ)..Z, b n :=
              intervalIntegral.integral_mono_on hZ (hslice.intervalIntegrable 0 Z)
                (continuous_const.intervalIntegrable 0 Z) fun z₂ hz₂ ↦
                  hb_bound n z₁ hz₁ z₂ (mem_uIcc.mpr (Or.inl hz₂))
            _ = b n * |Z - 0| := by
              simp [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg hZ, mul_comm]
        · rw [intervalIntegral.integral_symm, abs_neg]
          calc
            |∫ z₂ in Z..(0 : ℝ), corr n z₁ z₂|
                ≤ ∫ z₂ in Z..(0 : ℝ), |corr n z₁ z₂| :=
              intervalIntegral.abs_integral_le_integral_abs hZ
            _ ≤ ∫ _z₂ in Z..(0 : ℝ), b n :=
              intervalIntegral.integral_mono_on hZ (hslice.intervalIntegrable Z 0)
                (continuous_const.intervalIntegrable Z 0) fun z₂ hz₂ ↦
                  hb_bound n z₁ hz₁ z₂ (mem_uIcc.mpr (Or.inr hz₂))
            _ = b n * |Z - 0| := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
                abs_of_nonpos hZ, mul_comm]
              ring
      have houter_cont := (continuous_parametric_intervalIntegral_corr (hcorr_cont n) 0 Z).abs
      rcases le_total 0 Z with hZ | hZ
      · calc
          |∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..Z, corr n z₁ z₂|
              ≤ ∫ z₁ in (0 : ℝ)..Z, |∫ z₂ in (0 : ℝ)..Z, corr n z₁ z₂| :=
            intervalIntegral.abs_integral_le_integral_abs hZ
          _ ≤ ∫ _z₁ in (0 : ℝ)..Z, b n * |Z - 0| :=
            intervalIntegral.integral_mono_on hZ (houter_cont.intervalIntegrable 0 Z)
              (continuous_const.intervalIntegrable 0 Z) fun z₁ hz₁ ↦
                hinner z₁ (mem_uIcc.mpr (Or.inl hz₁))
          _ = b n * |Z - 0| * |Z - 0| := by
            simp [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg hZ, mul_comm]
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc
          |∫ z₁ in Z..(0 : ℝ), ∫ z₂ in (0 : ℝ)..Z, corr n z₁ z₂|
              ≤ ∫ z₁ in Z..(0 : ℝ), |∫ z₂ in (0 : ℝ)..Z, corr n z₁ z₂| :=
            intervalIntegral.abs_integral_le_integral_abs hZ
          _ ≤ ∫ _z₁ in Z..(0 : ℝ), b n * |Z - 0| :=
            intervalIntegral.integral_mono_on hZ (houter_cont.intervalIntegrable Z 0)
              (continuous_const.intervalIntegrable Z 0) fun z₁ hz₁ ↦
                hinner z₁ (mem_uIcc.mpr (Or.inr hz₁))
          _ = b n * |Z - 0| * |Z - 0| := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
              abs_of_nonpos hZ]
            ring
    · simpa using (hb_tend.mul_const |Z - 0|).mul_const |Z - 0|
  have hexp :
      Tendsto
        (fun n : ℕ ↦
          Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral (corr n) Z))
        atTop (𝓝 1) := by
    have h1 := hdbl.const_mul ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2)
    rw [mul_zero] at h1
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
  simpa [averagedBeerIntensity_def] using
    (hexp.const_mul (deterministicBeerIntensity I₀ sigmaA Z))

/-- Effective attenuation ODE (`Lemma 3.6`, Equations (3.28)–(3.29)): for a jointly continuous
symmetric correlation kernel `corr`, `averagedBeerIntensity I₀ sigmaA alpha corr` satisfies
`d⟨I⟩/dZ = sigmaA * (alpha^2 * sigmaA * θ(Z) - 1) * ⟨I(Z)⟩`, where
`θ(Z) = cumulatedCorrelation corr Z = ∫ z₂ in 0..Z, corr Z z₂`. -/
theorem hasDerivAt_averagedBeerIntensity {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2))
    (hsymm : ∀ x y : ℝ, corr x y = corr y x) (I₀ sigmaA alpha Z : ℝ) :
    HasDerivAt (averagedBeerIntensity I₀ sigmaA alpha corr)
      (sigmaA * (alpha ^ 2 * sigmaA * cumulatedCorrelation corr Z - 1) *
        averagedBeerIntensity I₀ sigmaA alpha corr Z) Z := by
  have hdbl := hasDerivAt_doubleCorrelationIntegral hcorr hsymm Z
  have hexp :
      HasDerivAt
        (fun z : ℝ ↦
          Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr z))
        (Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z) *
          ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * (2 * cumulatedCorrelation corr Z))) Z :=
    (hdbl.const_mul ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2)).exp
  have hprod := (hasDerivAt_deterministicBeerIntensity I₀ sigmaA Z).mul hexp
  refine hprod.congr_deriv ?_
  simp only [averagedBeerIntensity]
  ring

/-- Uniqueness of solutions to the effective averaged attenuation ODE
(`Lemma 3.6`, Equations (3.28)–(3.30)). -/
theorem eq_averagedBeerIntensity_of_hasDerivAt {I : ℝ → ℝ} {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2))
    (hsymm : ∀ x y : ℝ, corr x y = corr y x) {I₀ sigmaA alpha : ℝ}
    (h0 : I 0 = I₀)
    (hderiv : ∀ Z : ℝ, HasDerivAt I
      (sigmaA * (alpha ^ 2 * sigmaA * cumulatedCorrelation corr Z - 1) * I Z) Z)
    (Z : ℝ) :
    I Z = averagedBeerIntensity I₀ sigmaA alpha corr Z := by
  let g : ℝ → ℝ := fun z ↦
    I z * Real.exp
      (sigmaA * z - (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr z)
  have hg : ∀ z : ℝ, HasDerivAt g 0 z := by
    intro z
    have hlin : HasDerivAt (fun t : ℝ ↦ sigmaA * t) sigmaA z := by
      simpa using (hasDerivAt_id z).const_mul sigmaA
    have hdbl := (hasDerivAt_doubleCorrelationIntegral hcorr hsymm z).const_mul
      ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2)
    have hmul := (hderiv z).mul (hlin.sub hdbl).exp
    convert hmul using 1
    ring
  have hconst : g Z = g 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hg z).differentiableAt) (fun z ↦ (hg z).deriv) Z 0
  simp only [g, mul_zero, doubleCorrelationIntegral_zero, sub_zero, Real.exp_zero,
    mul_one, h0] at hconst
  calc
    I Z = (I Z * Real.exp (sigmaA * Z -
          (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z)) *
        (Real.exp (-sigmaA * Z) *
          Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z)) := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have hsum :
          (sigmaA * Z - (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z) +
            (-sigmaA * Z +
              (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * doubleCorrelationIntegral corr Z) = 0 := by
        ring
      rw [hsum, Real.exp_zero, mul_one]
    _ = averagedBeerIntensity I₀ sigmaA alpha corr Z := by
      rw [hconst, averagedBeerIntensity, deterministicBeerIntensity_def]
      ring

/-! ### 3. Closed-Form Gaussian Correlation Integrals (Lemma 3.7) -/

/-- Inner Gaussian correlation integral `W(z₁) = ∫ z₂ in 0..z₁, exp(-|z₁ - z₂|^2 / ζ^2)`
(`Lemma 3.7`, Equations (3.33) & (3.35)). -/
def innerGaussianCorrelationIntegral (zeta z₁ : ℝ) : ℝ :=
  ∫ z₂ in (0 : ℝ)..z₁, Real.exp (-|z₁ - z₂| ^ (2 : ℕ) / zeta ^ (2 : ℕ))

/-- Outer Gaussian correlation integral `Y(Z) = ∫ z₁ in 0..Z, W(z₁)`
(`Lemma 3.7`, Equations (3.32)–(3.34)). -/
def outerGaussianCorrelationIntegral (zeta Z : ℝ) : ℝ :=
  ∫ z₁ in (0 : ℝ)..Z, innerGaussianCorrelationIntegral zeta z₁

theorem outerGaussianCorrelationIntegral_def (zeta Z : ℝ) :
    outerGaussianCorrelationIntegral zeta Z =
      ∫ z₁ in (0 : ℝ)..Z, innerGaussianCorrelationIntegral zeta z₁ := rfl

/-- Exact evaluation of the inner Gaussian correlation integral (`Lemma 3.7`, Equation (3.35)):
`∫ z₂ in 0..z₁, exp(-|z₁ - z₂|^2 / ζ^2) = (1/2) * √π * ζ * erf(z₁ / ζ)`. -/
theorem innerGaussianCorrelationIntegral_eq {zeta : ℝ} (hzeta : zeta ≠ 0) (z₁ : ℝ) :
    innerGaussianCorrelationIntegral zeta z₁ =
      (1 / 2 : ℝ) * √π * zeta * TauCeti.Real.erf (z₁ / zeta) := by
  let lhs : ℝ → ℝ := innerGaussianCorrelationIntegral zeta
  let rhs : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * √π * zeta * TauCeti.Real.erf (z / zeta)
  have hlhs_eq : ∀ z : ℝ,
      lhs z = ∫ w in (0 : ℝ)..z, Real.exp (-w ^ (2 : ℕ) / zeta ^ (2 : ℕ)) := by
    intro z
    simp only [lhs, innerGaussianCorrelationIntegral, sq_abs]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun w : ℝ ↦ Real.exp (-w ^ (2 : ℕ) / zeta ^ (2 : ℕ))) z (a := 0) (b := z)
    simpa [sub_self, sub_zero] using hcomp
  have hlhs : ∀ z : ℝ, HasDerivAt lhs (Real.exp (-z ^ (2 : ℕ) / zeta ^ (2 : ℕ))) z := by
    intro z
    have hcont : Continuous (fun w : ℝ ↦ Real.exp (-w ^ (2 : ℕ) / zeta ^ (2 : ℕ))) := by fun_prop
    have hftc := hcont.integral_hasStrictDerivAt 0 z |>.hasDerivAt
    refine hftc.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ hlhs_eq w)
  have hrhs : ∀ z : ℝ, HasDerivAt rhs (Real.exp (-z ^ (2 : ℕ) / zeta ^ (2 : ℕ))) z := by
    intro z
    have hdiv : HasDerivAt (fun w : ℝ ↦ w / zeta) (1 / zeta) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const zeta⁻¹
    have herf := ((TauCeti.Real.hasDerivAt_erf (z / zeta)).comp z hdiv).const_mul
      ((1 / 2 : ℝ) * √π * zeta)
    refine herf.congr_deriv ?_
    have hsq : -(z / zeta) ^ 2 = -z ^ (2 : ℕ) / zeta ^ (2 : ℕ) := by
      rw [div_pow]
      ring
    rw [hsq]
    have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hzeta, hpi]
  have hdiff : ∀ z : ℝ, HasDerivAt (fun w ↦ lhs w - rhs w) 0 z := by
    intro z
    have hsub := (hlhs z).sub (hrhs z)
    rwa [sub_self] at hsub
  have hconst : lhs z₁ - rhs z₁ = lhs 0 - rhs 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hdiff z).differentiableAt) (fun z ↦ (hdiff z).deriv) z₁ 0
  have h0 : lhs 0 - rhs 0 = 0 := by simp [lhs, rhs, innerGaussianCorrelationIntegral]
  rw [h0, sub_eq_zero] at hconst
  exact hconst

/-- Closed-form evaluation of the outer Gaussian correlation integral (`Lemma 3.7`,
Equations (3.34) & (3.37), simplified form):
`Y(Z) = (1/2) * ζ * (√π * Z * erf(Z / ζ) + ζ * exp(-Z^2 / ζ^2) - ζ)`. -/
theorem outerGaussianCorrelationIntegral_eq {zeta : ℝ} (hzeta : zeta ≠ 0) (Z : ℝ) :
    outerGaussianCorrelationIntegral zeta Z =
      (1 / 2 : ℝ) * zeta *
        (√π * Z * TauCeti.Real.erf (Z / zeta) +
          zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta) := by
  let lhs : ℝ → ℝ := outerGaussianCorrelationIntegral zeta
  let rhs : ℝ → ℝ := fun z ↦
    (1 / 2 : ℝ) * zeta *
      (√π * z * TauCeti.Real.erf (z / zeta) +
        zeta * Real.exp (-z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta)
  have hcont_inner : Continuous (innerGaussianCorrelationIntegral zeta) := by
    have heq : innerGaussianCorrelationIntegral zeta =
        fun z ↦ (1 / 2 : ℝ) * √π * zeta * TauCeti.Real.erf (z / zeta) :=
      funext (innerGaussianCorrelationIntegral_eq hzeta)
    rw [heq]
    fun_prop
  have hlhs :
      ∀ z : ℝ, HasDerivAt lhs ((1 / 2 : ℝ) * √π * zeta * TauCeti.Real.erf (z / zeta)) z := by
    intro z
    have hftc := hcont_inner.integral_hasStrictDerivAt 0 z |>.hasDerivAt
    rwa [innerGaussianCorrelationIntegral_eq hzeta z] at hftc
  have hrhs :
      ∀ z : ℝ, HasDerivAt rhs ((1 / 2 : ℝ) * √π * zeta * TauCeti.Real.erf (z / zeta)) z := by
    intro z
    have hdiv : HasDerivAt (fun w : ℝ ↦ w / zeta) (1 / zeta) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const zeta⁻¹
    have herf : HasDerivAt (fun w : ℝ ↦ TauCeti.Real.erf (w / zeta))
        (2 / √π * Real.exp (-(z / zeta) ^ 2) * (1 / zeta)) z :=
      (TauCeti.Real.hasDerivAt_erf (z / zeta)).comp z hdiv
    have hterm1 : HasDerivAt (fun w : ℝ ↦ √π * w * TauCeti.Real.erf (w / zeta))
        (√π * 1 * TauCeti.Real.erf (z / zeta) +
          √π * z * (2 / √π * Real.exp (-(z / zeta) ^ 2) * (1 / zeta))) z :=
      ((hasDerivAt_id z).const_mul √π).mul herf
    have harg2 : HasDerivAt (fun w : ℝ ↦ -w ^ (2 : ℕ) / zeta ^ (2 : ℕ))
        (-((2 : ℝ) * z) / zeta ^ (2 : ℕ)) z := by
      have hpow : HasDerivAt (fun w : ℝ ↦ w ^ (2 : ℕ)) ((2 : ℝ) * z) z := by
        simpa using hasDerivAt_pow 2 z
      exact (hpow.neg).div_const (zeta ^ (2 : ℕ))
    have hterm2 : HasDerivAt (fun w : ℝ ↦ zeta * Real.exp (-w ^ (2 : ℕ) / zeta ^ (2 : ℕ)))
        (zeta *
          (Real.exp (-z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) * (-((2 : ℝ) * z) / zeta ^ (2 : ℕ)))) z :=
      (harg2.exp).const_mul zeta
    have hcomb := ((hterm1.add hterm2).sub_const zeta).const_mul ((1 / 2 : ℝ) * zeta)
    refine hcomb.congr_deriv ?_
    have hsq : -(z / zeta) ^ 2 = -z ^ (2 : ℕ) / zeta ^ (2 : ℕ) := by
      rw [div_pow]; ring
    rw [hsq]
    have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hzeta, hpi]
    ring
  have hdiff : ∀ z : ℝ, HasDerivAt (fun w ↦ lhs w - rhs w) 0 z := by
    intro z
    have hsub := (hlhs z).sub (hrhs z)
    rwa [sub_self] at hsub
  have hconst : lhs Z - rhs Z = lhs 0 - rhs 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hdiff z).differentiableAt) (fun z ↦ (hdiff z).deriv) Z 0
  have h0 : lhs 0 - rhs 0 = 0 := by simp [lhs, rhs, outerGaussianCorrelationIntegral]
  rw [h0, sub_eq_zero] at hconst
  exact hconst

/-- Exact bracketed algebraic form of `outerGaussianCorrelationIntegral` written in `Lemma 3.7`
(Equations (3.34) and (3.37)) of `arXiv:2301.12752v2`. -/
theorem outerGaussianCorrelationIntegral_eq_bracketed {zeta : ℝ} (hzeta : zeta ≠ 0) (Z : ℝ) :
    outerGaussianCorrelationIntegral zeta Z =
      (1 / 2 : ℝ) * zeta *
        (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
          (√π * Z * TauCeti.Real.erf (Z / zeta) *
            Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) := by
  rw [outerGaussianCorrelationIntegral_eq hzeta Z]
  congr 1
  have hexp_cancel :
      Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) * Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) = 1 := by
    rw [← Real.exp_add]
    have hzero : -Z ^ (2 : ℕ) / zeta ^ (2 : ℕ) + Z ^ (2 : ℕ) / zeta ^ (2 : ℕ) = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc
    √π * Z * TauCeti.Real.erf (Z / zeta) + zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta =
        √π * Z * TauCeti.Real.erf (Z / zeta) *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) * Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ))) +
          zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta := by
      rw [hexp_cancel, mul_one]
    _ = Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
          (√π * Z * TauCeti.Real.erf (Z / zeta) *
            Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta := by
      ring

/-- For `0 ≤ Z` and `0 < zeta`, the inner Gaussian correlation integral is nonnegative on `[0, Z]`,
so inserting the absolute value in Equation (3.33) leaves the outer integral unchanged. -/
theorem outerGaussianCorrelationIntegral_eq_abs {zeta Z : ℝ} (hzeta : 0 < zeta) (hZ : 0 ≤ Z) :
    (∫ z₁ in (0 : ℝ)..Z, |innerGaussianCorrelationIntegral zeta z₁|) =
      outerGaussianCorrelationIntegral zeta Z := by
  simp only [outerGaussianCorrelationIntegral]
  refine intervalIntegral.integral_congr fun z₁ hz₁ ↦ ?_
  rw [uIcc_of_le hZ] at hz₁
  have hnonneg : 0 ≤ innerGaussianCorrelationIntegral zeta z₁ := by
    rw [innerGaussianCorrelationIntegral_eq hzeta.ne' z₁]
    exact mul_nonneg (by positivity) (TauCeti.Real.erf_nonneg (div_nonneg hz₁.1 hzeta.le))
  exact abs_of_nonneg hnonneg

/-- For positive correlation length `0 < zeta` and positive depth `0 < Z`, the outer Gaussian
correlation integral `outerGaussianCorrelationIntegral zeta Z` is strictly positive. -/
theorem outerGaussianCorrelationIntegral_pos {zeta Z : ℝ} (hzeta : 0 < zeta) (hZ : 0 < Z) :
    0 < outerGaussianCorrelationIntegral zeta Z := by
  simp only [outerGaussianCorrelationIntegral]
  have hcont : Continuous (innerGaussianCorrelationIntegral zeta) := by
    have heq : innerGaussianCorrelationIntegral zeta =
        fun z ↦ (1 / 2 : ℝ) * √π * zeta * TauCeti.Real.erf (z / zeta) :=
      funext (innerGaussianCorrelationIntegral_eq hzeta.ne')
    rw [heq]
    fun_prop
  refine intervalIntegral.integral_pos hZ hcont.continuousOn
    (fun z₁ hz₁ ↦ ?_) ⟨Z, right_mem_Icc.mpr hZ.le, ?_⟩
  · rw [innerGaussianCorrelationIntegral_eq hzeta.ne' z₁]
    exact mul_nonneg (by positivity) (TauCeti.Real.erf_nonneg (div_nonneg hz₁.1.le hzeta.le))
  · rw [innerGaussianCorrelationIntegral_eq hzeta.ne' Z]
    exact mul_pos (by positivity) (TauCeti.Real.erf_pos (div_pos hZ hzeta))

/-- In the short-correlation-length limit `ζ → 0⁺` (`Z ≫ ζ`), the outer Gaussian correlation
integral `outerGaussianCorrelationIntegral zeta Z` converges to `0` (`Abstract`,
  `LASERTEXNTNUPDATE.tex:51-65`). -/
theorem tendsto_outerGaussianCorrelationIntegral_zero (Z : ℝ) :
    Tendsto (fun zeta ↦ outerGaussianCorrelationIntegral zeta Z) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun zeta ↦ (1 / 2 : ℝ) * zeta * (√π * |Z| + 2 * zeta))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with zeta (hzeta : 0 < zeta)
    rw [outerGaussianCorrelationIntegral_eq hzeta.ne' Z, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (by positivity) hzeta)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have herf : |√π * Z * TauCeti.Real.erf (Z / zeta)| ≤ √π * |Z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg π)]
      calc
        √π * |Z| * |TauCeti.Real.erf (Z / zeta)| ≤ √π * |Z| * 1 := by
          gcongr
          exact (TauCeti.Real.abs_erf_lt_one (Z / zeta)).le
        _ = √π * |Z| := mul_one _
    have hexp : |zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ))| ≤ zeta := by
      rw [abs_mul, abs_of_pos hzeta, abs_of_pos (Real.exp_pos _)]
      have harg : -Z ^ (2 : ℕ) / zeta ^ (2 : ℕ) ≤ 0 := by
        rw [neg_div, Left.neg_nonpos_iff]
        positivity
      calc
        zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) ≤ zeta * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr harg
        _ = zeta := mul_one _
    calc
      |√π * Z * TauCeti.Real.erf (Z / zeta) +
          zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta| ≤
          |√π * Z * TauCeti.Real.erf (Z / zeta) +
            zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ))| + |zeta| := abs_sub _ _
      _ ≤ (|√π * Z * TauCeti.Real.erf (Z / zeta)| +
            |zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ))|) + |zeta| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ (√π * |Z| + zeta) + zeta := by
          rw [abs_of_pos hzeta]
          gcongr
      _ = √π * |Z| + 2 * zeta := by ring
  · have hcont : Continuous (fun zeta : ℝ ↦ (1 / 2 : ℝ) * zeta * (√π * |Z| + 2 * zeta)) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-! ### 4. Modified Beer's Law and Modified Beer–Lambert Law (Theorem 3.8 & Section 3.3) -/

/-- Closed-form Modified Beer's Law average intensity (`Theorem 3.8`, Equation (3.42), with exact
`1/2` prefactor):
`I₀ * exp(-sigmaA * Z) *`
`exp((1/2) * α^2 * sigmaA^2 * C * ζ *`
`  [exp(-Z^2/ζ^2) * (√π * Z * erf(Z/ζ) * exp(Z^2/ζ^2) + ζ) - ζ])`.
-/
def modifiedBeerIntensity (I₀ sigmaA alpha C zeta Z : ℝ) : ℝ :=
  deterministicBeerIntensity I₀ sigmaA Z *
    Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
      (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
        (√π * Z * TauCeti.Real.erf (Z / zeta) *
          Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta))

theorem modifiedBeerIntensity_def (I₀ sigmaA alpha C zeta Z : ℝ) :
    modifiedBeerIntensity I₀ sigmaA alpha C zeta Z =
      deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta)) := rfl

/-- Simplified algebraic form of `modifiedBeerIntensity` canceling
`exp(-Z^2/ζ^2) * exp(Z^2/ζ^2)`. -/
theorem modifiedBeerIntensity_eq_simplified (I₀ sigmaA alpha C zeta Z : ℝ) :
    modifiedBeerIntensity I₀ sigmaA alpha C zeta Z =
      deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
          (√π * Z * TauCeti.Real.erf (Z / zeta) +
            zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta)) := by
  unfold modifiedBeerIntensity
  congr 3
  have hexp_cancel :
      Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) * Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) = 1 := by
    rw [← Real.exp_add]
    have hzero : -Z ^ (2 : ℕ) / zeta ^ (2 : ℕ) + Z ^ (2 : ℕ) / zeta ^ (2 : ℕ) = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc
    Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
        (√π * Z * TauCeti.Real.erf (Z / zeta) *
          Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta =
        √π * Z * TauCeti.Real.erf (Z / zeta) *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) * Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ))) +
          zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta := by
      ring
    _ = √π * Z * TauCeti.Real.erf (Z / zeta) +
          zeta * Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) - zeta := by
      rw [hexp_cancel, mul_one]

/-- For the Gaussian decay kernel `gaussianCorrelationKernel C zeta` with `zeta ≠ 0`,
`averagedBeerIntensity` evaluates in closed form to `modifiedBeerIntensity`. -/
theorem averagedBeerIntensity_gaussianKernel_eq {C zeta : ℝ} (hzeta : zeta ≠ 0)
    (I₀ sigmaA alpha Z : ℝ) :
    averagedBeerIntensity I₀ sigmaA alpha (gaussianCorrelationKernel C zeta) Z =
      modifiedBeerIntensity I₀ sigmaA alpha C zeta Z := by
  rw [averagedBeerIntensity_eq_simplex (continuous_gaussianCorrelationKernel C zeta)
    (gaussianCorrelationKernel_comm C zeta)]
  have hsimplex :
      (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁, gaussianCorrelationKernel C zeta z₁ z₂) =
        C * outerGaussianCorrelationIntegral zeta Z := by
    simp only [gaussianCorrelationKernel_def, outerGaussianCorrelationIntegral,
      innerGaussianCorrelationIntegral]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hsimplex, outerGaussianCorrelationIntegral_eq_bracketed hzeta Z]
  unfold modifiedBeerIntensity
  congr 2
  ring

/-- **Modified Beer's Law** (`Theorem 3.8`, Equations (3.39)–(3.42)): for a sample-continuous
centered Gaussian random field `G` with Gaussian decay correlation
`corr(Z₁, Z₂; ζ) = C * exp(-|Z₁ - Z₂|^2 / ζ^2)` (`0 < ζ`), the stochastic average of the beam
SDE solution at depth `Z ≥ 0` satisfies both the ordered-simplex exponential representation
and the closed-form error-function formula `modifiedBeerIntensity I₀ sigmaA alpha C zeta Z`. -/
theorem modifiedBeerLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {P : Measure Ω} {C zeta : ℝ}
    (hG : IsCenteredGaussianField G (gaussianCorrelationKernel C zeta) P)
    (hzeta : 0 < zeta) (I₀ sigmaA alpha : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) :
    (∫ ω, stochasticBeerIntensity I₀ sigmaA alpha G Z ω ∂P) =
        deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp (alpha ^ 2 * sigmaA ^ 2 * C *
            ∫ z₁ in (0 : ℝ)..Z, |innerGaussianCorrelationIntegral zeta z₁|) ∧
      (∫ ω, stochasticBeerIntensity I₀ sigmaA alpha G Z ω ∂P) =
        modifiedBeerIntensity I₀ sigmaA alpha C zeta Z := by
  have havg := integral_stochasticBeerIntensity_eq_averaged hG
    (continuous_gaussianCorrelationKernel C zeta) I₀ sigmaA alpha Z
  have hmod := averagedBeerIntensity_gaussianKernel_eq (C := C) hzeta.ne' I₀ sigmaA alpha Z
  refine ⟨?_, havg.trans hmod⟩
  rw [havg, hmod, modifiedBeerIntensity, outerGaussianCorrelationIntegral_eq_abs hzeta hZ,
    outerGaussianCorrelationIntegral_eq_bracketed hzeta.ne' Z]
  congr 2
  ring

/-- Unit-parameter benchmark specialization of the Modified Beer's Law (`Section 3.2`,
Equation (3.43)): when `sigmaA = 1`, `zeta = 1`, and `C = 1`,
`modifiedBeerIntensity I₀ 1 alpha 1 1 Z =`
`I₀ * exp(-Z) * exp((1/2) * α^2 * [exp(-Z^2) * (√π * Z * erf(Z) * exp(Z^2) + 1) - 1])`. -/
theorem modifiedBeerIntensity_unit_params (I₀ alpha Z : ℝ) :
    modifiedBeerIntensity I₀ 1 alpha 1 1 Z =
      I₀ * Real.exp (-Z) *
        Real.exp ((1 / 2 : ℝ) * alpha ^ 2 *
          (Real.exp (-Z ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf Z * Real.exp (Z ^ (2 : ℕ)) + 1) - 1)) := by
  simp [modifiedBeerIntensity, deterministicBeerIntensity_def]

/-- Attenuation boost inequality (`Section 3.1`–`Section 3.2`): for positive incident intensity
`0 < I₀`, nonzero fluctuations `alpha ≠ 0`, nonzero mean absorption `sigmaA ≠ 0`, `0 < C`,
`0 < zeta`, and positive depth `0 < Z`, the averaged intensity `modifiedBeerIntensity` is strictly
greater than the deterministic Beer's law intensity `deterministicBeerIntensity`. -/
theorem deterministicBeerIntensity_lt_modifiedBeerIntensity
    {I₀ sigmaA alpha C zeta Z : ℝ}
    (hI₀ : 0 < I₀) (hSigma : sigmaA ≠ 0) (halpha : alpha ≠ 0)
    (hC : 0 < C) (hzeta : 0 < zeta) (hZ : 0 < Z) :
    deterministicBeerIntensity I₀ sigmaA Z <
      modifiedBeerIntensity I₀ sigmaA alpha C zeta Z := by
  rw [← averagedBeerIntensity_gaussianKernel_eq hzeta.ne' I₀ sigmaA alpha Z,
    averagedBeerIntensity_eq_simplex (continuous_gaussianCorrelationKernel C zeta)
      (gaussianCorrelationKernel_comm C zeta)]
  have hsimplex :
      (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁, gaussianCorrelationKernel C zeta z₁ z₂) =
        C * outerGaussianCorrelationIntegral zeta Z := by
    simp only [gaussianCorrelationKernel_def, outerGaussianCorrelationIntegral,
      innerGaussianCorrelationIntegral]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hsimplex]
  have hYpos : 0 < outerGaussianCorrelationIntegral zeta Z :=
    outerGaussianCorrelationIntegral_pos hzeta hZ
  have ha2 : 0 < alpha ^ 2 := sq_pos_of_ne_zero halpha
  have hs2 : 0 < sigmaA ^ 2 := sq_pos_of_ne_zero hSigma
  have hexp_gt :
      1 < Real.exp (alpha ^ 2 * sigmaA ^ 2 * (C * outerGaussianCorrelationIntegral zeta Z)) := by
    rw [Real.one_lt_exp_iff]
    positivity
  calc
    deterministicBeerIntensity I₀ sigmaA Z =
        deterministicBeerIntensity I₀ sigmaA Z * 1 := (mul_one _).symm
    _ < deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp (alpha ^ 2 * sigmaA ^ 2 * (C * outerGaussianCorrelationIntegral zeta Z)) :=
      mul_lt_mul_of_pos_left hexp_gt (deterministicBeerIntensity_pos hI₀ sigmaA Z)

/-- In the short-correlation-length limit `ζ → 0⁺` (`Z ≫ ζ`), the Modified Beer's Law average
intensity converges to deterministic Beer's law (`Abstract`, `LASERTEXNTNUPDATE.tex:51-65`). -/
theorem tendsto_modifiedBeerIntensity_zeta_zero (I₀ sigmaA alpha C Z : ℝ) :
    Tendsto (fun zeta ↦ modifiedBeerIntensity I₀ sigmaA alpha C zeta Z)
      (𝓝[>] 0) (𝓝 (deterministicBeerIntensity I₀ sigmaA Z)) := by
  have hev :
      (fun zeta ↦ modifiedBeerIntensity I₀ sigmaA alpha C zeta Z) =ᶠ[𝓝[>] 0]
        fun zeta ↦ deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp (alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z) := by
    filter_upwards [self_mem_nhdsWithin] with zeta (hzeta : 0 < zeta)
    rw [modifiedBeerIntensity_def, outerGaussianCorrelationIntegral_eq_bracketed hzeta.ne' Z]
    congr 2
    ring
  have hlim :
      Tendsto
        (fun zeta ↦ deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp (alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z))
        (𝓝[>] 0) (𝓝 (deterministicBeerIntensity I₀ sigmaA Z)) := by
    have h1 := (tendsto_outerGaussianCorrelationIntegral_zero Z).const_mul
      (alpha ^ 2 * sigmaA ^ 2 * C)
    rw [mul_zero] at h1
    have h2 := ((Real.continuous_exp.tendsto 0).comp h1).const_mul
      (deterministicBeerIntensity I₀ sigmaA Z)
    simpa using h2
  exact hlim.congr' hev.symm

/-- **Modified Beer–Lambert Law** (`Section 3.3`, Equations (3.44)–(3.47)): when both absorption
`A(Z) = sigmaA + α * sigmaA * G(Z)` and scattering `S(Z) = sigmaS + α * sigmaS * G(Z)` fluctuate
coherently with total attenuation `sigmaT = sigmaA + sigmaS`, their sum equals
`stochasticAbsorption (sigmaA + sigmaS) alpha G Z ω`, and the stochastic average of the beam
intensity is given by `modifiedBeerIntensity I₀ (sigmaA + sigmaS) alpha C zeta Z`. -/
theorem modifiedBeerLambertLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {P : Measure Ω} {C zeta : ℝ}
    (hG : IsCenteredGaussianField G (gaussianCorrelationKernel C zeta) P)
    (hzeta : 0 < zeta) (I₀ sigmaA sigmaS alpha : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) :
    (∀ (z : ℝ) (ω : Ω),
        stochasticAbsorption sigmaA alpha G z ω + stochasticAbsorption sigmaS alpha G z ω =
          stochasticAbsorption (sigmaA + sigmaS) alpha G z ω) ∧
      (∫ ω, stochasticBeerIntensity I₀ (sigmaA + sigmaS) alpha G Z ω ∂P) =
        modifiedBeerIntensity I₀ (sigmaA + sigmaS) alpha C zeta Z := by
  refine ⟨fun z ω ↦ ?_, (modifiedBeerLaw hG hzeta I₀ (sigmaA + sigmaS) alpha hZ).2⟩
  simp only [stochasticAbsorption_def]
  ring

end Papers.arxiv_2301_12752
