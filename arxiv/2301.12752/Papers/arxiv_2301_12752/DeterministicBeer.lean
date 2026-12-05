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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic Beer and Beer–Lambert Attenuation Laws

This module formalizes the deterministic steady-state collimated laser attenuation equations
obtained from the radiative transfer equation in the zero-scattering and small-scattering
regimes (`arXiv:2301.12752v2`, Section 1.1). It establishes initial-value characterization,
differential equations, uniqueness of solutions, and attenuation monotonicity for constant
absorption (Beer's law), combined absorption and scattering (Beer–Lambert law), and
depth-varying absorption coefficients.

## Main declarations

- `deterministicBeerIntensity`: deterministic Beer's law intensity
  `I₀ * Real.exp (-sigmaA * Z)` along depth `Z`.
- `hasDerivAt_deterministicBeerIntensity`, `eq_deterministicBeerIntensity_of_hasDerivAt`:
  differential equation `dI/dZ = -sigmaA * I` and uniqueness from `I(0) = I₀`.
- `deterministicBeerLambertIntensity`, `hasDerivAt_deterministicBeerLambertIntensity`,
  `eq_deterministicBeerLambertIntensity_of_hasDerivAt`: Beer–Lambert attenuation with total
  coefficient `sigmaA + sigmaS`.
- `inhomogeneousBeerIntensity`, `hasDerivAt_inhomogeneousBeerIntensity`,
  `eq_inhomogeneousBeerIntensity_of_hasDerivAt`: depth-varying absorption intensity
  `I₀ * Real.exp (-∫ z in 0..Z, sigmaA z)` and its differential equation.

## Source correspondence

- `LASERTEXNTNUPDATE.tex` (`arXiv:2301.12752v2`, Section 1.1):
  - Equations (1.9)–(1.12) (`LASERTEXNTNUPDATE.tex:130-152`): `deterministicBeerIntensity`,
    `hasDerivAt_deterministicBeerIntensity`, `eq_deterministicBeerIntensity_of_hasDerivAt`.
  - Equations (1.13)–(1.14) (`LASERTEXNTNUPDATE.tex:154-160`):
    `deterministicBeerLambertIntensity`, `hasDerivAt_deterministicBeerLambertIntensity`,
    `eq_deterministicBeerLambertIntensity_of_hasDerivAt`.
  - Equations (1.15)–(1.17) (`LASERTEXNTNUPDATE.tex:162-174`): `inhomogeneousBeerIntensity`,
    `hasDerivAt_inhomogeneousBeerIntensity`, `eq_inhomogeneousBeerIntensity_of_hasDerivAt`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2301_12752

/-! ### 1. Constant-Coefficient Beer's Law -/

/-- Deterministic Beer's law collimated beam intensity at depth `Z` for incident intensity `I₀`
and homogeneous absorption coefficient `sigmaA`. -/
def deterministicBeerIntensity (I₀ sigmaA Z : ℝ) : ℝ :=
  I₀ * Real.exp (-sigmaA * Z)

theorem deterministicBeerIntensity_def (I₀ sigmaA Z : ℝ) :
    deterministicBeerIntensity I₀ sigmaA Z = I₀ * Real.exp (-sigmaA * Z) := rfl

/-- At the slab entry boundary `Z = 0`, Beer's law intensity equals the incident intensity `I₀`. -/
@[simp]
theorem deterministicBeerIntensity_zero (I₀ sigmaA : ℝ) :
    deterministicBeerIntensity I₀ sigmaA 0 = I₀ := by
  simp [deterministicBeerIntensity]

/-- When incident intensity `I₀ = 0`, Beer's law intensity vanishes identically. -/
@[simp]
theorem deterministicBeerIntensity_zero_left (sigmaA Z : ℝ) :
    deterministicBeerIntensity 0 sigmaA Z = 0 := by
  simp [deterministicBeerIntensity]

/-- For positive incident intensity `I₀ > 0`, Beer's law intensity is strictly positive. -/
theorem deterministicBeerIntensity_pos {I₀ : ℝ} (hI₀ : 0 < I₀) (sigmaA Z : ℝ) :
    0 < deterministicBeerIntensity I₀ sigmaA Z := by
  rw [deterministicBeerIntensity]
  positivity

/-- Beer's law intensity satisfies the steady-state attenuation differential equation
`dI/dZ = -sigmaA * I(Z)`. -/
theorem hasDerivAt_deterministicBeerIntensity (I₀ sigmaA Z : ℝ) :
    HasDerivAt (deterministicBeerIntensity I₀ sigmaA)
      (-sigmaA * deterministicBeerIntensity I₀ sigmaA Z) Z := by
  have hlin : HasDerivAt (fun z : ℝ ↦ -sigmaA * z) (-sigmaA) Z := by
    simpa using (hasDerivAt_id Z).const_mul (-sigmaA)
  have hexp : HasDerivAt (fun z : ℝ ↦ I₀ * Real.exp (-sigmaA * z))
      (I₀ * (Real.exp (-sigmaA * Z) * (-sigmaA))) Z :=
    (hlin.exp).const_mul I₀
  exact hexp.congr_deriv (by simp [deterministicBeerIntensity]; ring)

/-- Any differentiable function `I : ℝ → ℝ` solving `dI/dZ = -sigmaA * I(Z)` with `I(0) = I₀`
agrees everywhere with `deterministicBeerIntensity I₀ sigmaA`. -/
theorem eq_deterministicBeerIntensity_of_hasDerivAt {I : ℝ → ℝ} {I₀ sigmaA : ℝ}
    (h0 : I 0 = I₀) (hderiv : ∀ Z : ℝ, HasDerivAt I (-sigmaA * I Z) Z) (Z : ℝ) :
    I Z = deterministicBeerIntensity I₀ sigmaA Z := by
  let g : ℝ → ℝ := fun z ↦ I z * Real.exp (sigmaA * z)
  have hg : ∀ z : ℝ, HasDerivAt g 0 z := by
    intro z
    have hlin : HasDerivAt (fun t : ℝ ↦ sigmaA * t) sigmaA z := by
      simpa using (hasDerivAt_id z).const_mul sigmaA
    have hmul := (hderiv z).mul hlin.exp
    convert hmul using 1
    ring
  have hconst : g Z = g 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hg z).differentiableAt) (fun z ↦ (hg z).deriv) Z 0
  simp only [g, mul_zero, Real.exp_zero, mul_one, h0] at hconst
  calc
    I Z = (I Z * Real.exp (sigmaA * Z)) * Real.exp (-sigmaA * Z) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = deterministicBeerIntensity I₀ sigmaA Z := by
      rw [hconst, deterministicBeerIntensity]

/-- For positive incident intensity `I₀ > 0` and positive absorption `sigmaA > 0`, Beer's law
intensity is strictly decreasing in depth `Z`. -/
theorem strictAnti_deterministicBeerIntensity {I₀ sigmaA : ℝ}
    (hI₀ : 0 < I₀) (hSigma : 0 < sigmaA) :
    StrictAnti (deterministicBeerIntensity I₀ sigmaA) := by
  intro Z₁ Z₂ hZ
  simp only [deterministicBeerIntensity]
  apply mul_lt_mul_of_pos_left _ hI₀
  rw [Real.exp_lt_exp]
  nlinarith

/-! ### 2. Beer–Lambert Law with Scattering -/

/-- Deterministic Beer–Lambert collimated beam intensity at depth `Z` with absorption coefficient
`sigmaA` and scattering coefficient `sigmaS`. -/
def deterministicBeerLambertIntensity (I₀ sigmaA sigmaS Z : ℝ) : ℝ :=
  I₀ * Real.exp (-(sigmaA + sigmaS) * Z)

theorem deterministicBeerLambertIntensity_def (I₀ sigmaA sigmaS Z : ℝ) :
    deterministicBeerLambertIntensity I₀ sigmaA sigmaS Z =
      I₀ * Real.exp (-(sigmaA + sigmaS) * Z) := rfl

/-- The Beer–Lambert intensity equals Beer's law intensity with total attenuation coefficient
`sigmaA + sigmaS`. -/
theorem deterministicBeerLambertIntensity_eq_beer (I₀ sigmaA sigmaS Z : ℝ) :
    deterministicBeerLambertIntensity I₀ sigmaA sigmaS Z =
      deterministicBeerIntensity I₀ (sigmaA + sigmaS) Z := rfl

/-- At `Z = 0`, Beer–Lambert intensity equals the incident intensity `I₀`. -/
@[simp]
theorem deterministicBeerLambertIntensity_zero (I₀ sigmaA sigmaS : ℝ) :
    deterministicBeerLambertIntensity I₀ sigmaA sigmaS 0 = I₀ := by
  simp [deterministicBeerLambertIntensity]

/-- Beer–Lambert intensity satisfies `dI/dZ = -(sigmaA + sigmaS) * I(Z)`. -/
theorem hasDerivAt_deterministicBeerLambertIntensity (I₀ sigmaA sigmaS Z : ℝ) :
    HasDerivAt (deterministicBeerLambertIntensity I₀ sigmaA sigmaS)
      (-(sigmaA + sigmaS) * deterministicBeerLambertIntensity I₀ sigmaA sigmaS Z) Z :=
  hasDerivAt_deterministicBeerIntensity I₀ (sigmaA + sigmaS) Z

/-- Uniqueness of solutions to the Beer–Lambert attenuation differential equation. -/
theorem eq_deterministicBeerLambertIntensity_of_hasDerivAt {I : ℝ → ℝ} {I₀ sigmaA sigmaS : ℝ}
    (h0 : I 0 = I₀) (hderiv : ∀ Z : ℝ, HasDerivAt I (-(sigmaA + sigmaS) * I Z) Z) (Z : ℝ) :
    I Z = deterministicBeerLambertIntensity I₀ sigmaA sigmaS Z :=
  eq_deterministicBeerIntensity_of_hasDerivAt h0 hderiv Z

/-! ### 3. Depth-Varying Deterministic Absorption -/

/-- Deterministic collimated beam intensity at depth `Z` for a depth-dependent absorption profile
`sigmaA : ℝ → ℝ`. -/
def inhomogeneousBeerIntensity (I₀ : ℝ) (sigmaA : ℝ → ℝ) (Z : ℝ) : ℝ :=
  I₀ * Real.exp (-∫ z in (0 : ℝ)..Z, sigmaA z)

theorem inhomogeneousBeerIntensity_def (I₀ : ℝ) (sigmaA : ℝ → ℝ) (Z : ℝ) :
    inhomogeneousBeerIntensity I₀ sigmaA Z = I₀ * Real.exp (-∫ z in (0 : ℝ)..Z, sigmaA z) := rfl

/-- At `Z = 0`, the depth-varying Beer intensity equals `I₀`. -/
@[simp]
theorem inhomogeneousBeerIntensity_zero (I₀ : ℝ) (sigmaA : ℝ → ℝ) :
    inhomogeneousBeerIntensity I₀ sigmaA 0 = I₀ := by
  simp [inhomogeneousBeerIntensity]

/-- When the absorption profile is constant `fun _ ↦ sigmaA`, `inhomogeneousBeerIntensity` reduces
to `deterministicBeerIntensity`. -/
theorem inhomogeneousBeerIntensity_const (I₀ sigmaA Z : ℝ) :
    inhomogeneousBeerIntensity I₀ (fun _ ↦ sigmaA) Z =
      deterministicBeerIntensity I₀ sigmaA Z := by
  simp [inhomogeneousBeerIntensity, deterministicBeerIntensity, mul_comm]

/-- For a continuous absorption profile `sigmaA : ℝ → ℝ`, `inhomogeneousBeerIntensity I₀ sigmaA`
satisfies `dI/dZ = -sigmaA(Z) * I(Z)` at every depth `Z`. -/
theorem hasDerivAt_inhomogeneousBeerIntensity (I₀ : ℝ) {sigmaA : ℝ → ℝ}
    (hSigma : Continuous sigmaA) (Z : ℝ) :
    HasDerivAt (inhomogeneousBeerIntensity I₀ sigmaA)
      (-sigmaA Z * inhomogeneousBeerIntensity I₀ sigmaA Z) Z := by
  have hint : HasDerivAt (fun z : ℝ ↦ ∫ t in (0 : ℝ)..z, sigmaA t) (sigmaA Z) Z :=
    hSigma.integral_hasStrictDerivAt 0 Z |>.hasDerivAt
  have hexp : HasDerivAt (fun z : ℝ ↦ I₀ * Real.exp (-∫ t in (0 : ℝ)..z, sigmaA t))
      (I₀ * (Real.exp (-∫ t in (0 : ℝ)..Z, sigmaA t) * (-sigmaA Z))) Z :=
    (hint.neg.exp).const_mul I₀
  exact hexp.congr_deriv (by simp [inhomogeneousBeerIntensity]; ring)

/-- Any differentiable solution to `dI/dZ = -sigmaA(Z) * I(Z)` with `I(0) = I₀` agrees everywhere
with `inhomogeneousBeerIntensity I₀ sigmaA`. -/
theorem eq_inhomogeneousBeerIntensity_of_hasDerivAt {I : ℝ → ℝ} {I₀ : ℝ} {sigmaA : ℝ → ℝ}
    (hSigma : Continuous sigmaA) (h0 : I 0 = I₀)
    (hderiv : ∀ Z : ℝ, HasDerivAt I (-sigmaA Z * I Z) Z) (Z : ℝ) :
    I Z = inhomogeneousBeerIntensity I₀ sigmaA Z := by
  let g : ℝ → ℝ := fun z ↦ I z * Real.exp (∫ t in (0 : ℝ)..z, sigmaA t)
  have hg : ∀ z : ℝ, HasDerivAt g 0 z := by
    intro z
    have hint : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, sigmaA s) (sigmaA z) z :=
      hSigma.integral_hasStrictDerivAt 0 z |>.hasDerivAt
    have hmul := (hderiv z).mul hint.exp
    convert hmul using 1
    ring
  have hconst : g Z = g 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hg z).differentiableAt) (fun z ↦ (hg z).deriv) Z 0
  simp only [g, intervalIntegral.integral_same, Real.exp_zero, mul_one, h0] at hconst
  calc
    I Z = (I Z * Real.exp (∫ t in (0 : ℝ)..Z, sigmaA t)) *
        Real.exp (-∫ t in (0 : ℝ)..Z, sigmaA t) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = inhomogeneousBeerIntensity I₀ sigmaA Z := by
      rw [hconst, inhomogeneousBeerIntensity]

end Papers.arxiv_2301_12752
