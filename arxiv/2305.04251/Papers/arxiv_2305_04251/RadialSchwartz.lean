module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v2 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.MellinTransform.Asymptotics
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Radial Schwartz Functions, Paper Fourier Normalization, and Meromorphic Mellin Continuation

This module develops the radial, Fourier, polar-integration, and Mellin-continuation
preliminaries for radial Schwartz functions on `EuclideanSpace ℝ (Fin n)` (`0 < n`), matching
the Fourier and Mellin conventions of Gianni Pagnini and Claudio Runfola, *Mellin definition of
the fractional Laplacian* (`arXiv:2305.04251`, `main.tex`).

## Main declarations

- **Radial functions & profiles (`Papers.«arxiv-2305.04251»`)**:
  `IsRadial`, `isRadial_def`, `isRadial_iff`, `isRadial_iff_function`, `IsRadial.neg`,
  `IsRadial.smul`, `IsRadial.add`, `IsRadial.sub`, `IsRadial.const`,
  `IsRadial.comp_linearIsometryEquiv`, `radialUnitVec`, `radialUnitVec_def`,
  `norm_radialUnitVec`, `radialProfile`, `radialProfile_def`, `radialProfile_apply`,
  `radialProfile_norm`, `radialProfile_neg`, `radialProfileCLM`,
  `radialProfileCLM_apply`, `coe_radialProfileCLM`,
  `radialProfileCLM_even`, `even_iteratedDeriv_odd_zero`.
- **Paper Fourier transform**:
  `paperFourier`, `paperFourier_def`, `paperFourier_apply`, `paperFourierPrime`,
  `paperFourierPrime_def`, `paperFourierPrime_apply`, `paperFourier_eq_fourier`,
  `paperFourierPrime_eq_fourierInv`, `paperFourierPrime_eq_fourier_of_isRadial`,
  `paperFourierPrimeSchwartz`, `paperFourierPrimeSchwartz_def`,
  `paperFourierPrimeSchwartz_apply`, `coe_paperFourierPrimeSchwartz`,
  `IsRadial.fourier`, `IsRadial.fourierInv`, `IsRadial.paperFourier`,
  `IsRadial.paperFourierPrime`.
- **Polar integration & Schwartz Mellin convergence**:
  `sphereArea`, `sphereArea_def`, `sphereArea_pos`, `sphereArea_one`, `sphereArea_two`,
  `integrable_radial_iff`, `integral_radial_eq_sphereArea_mul`,
  `mellinConvergent_schwartz_of_re_pos`,
  `analyticOnNhd_mellin_schwartz_of_re_pos`.
- **Meromorphic continuation**:
  `mellinRadialMero`, `mellinRadialMero_def`,
  `mellinRadialMero_apply`, `mellinRadialMero_eq_mellin`,
  `mellinRadialMero_eq_mellinMeromorphicLeft`,
  `analyticOnNhd_mellinRadialMero_of_even`,
  `tendsto_mellinRadialMero_div_Gamma_half_zero`.
- **Canonical radial Gaussian**:
  `gaussianPi`, `gaussianPi_def`, `gaussianPi_apply`,
  `isRadial_gaussianPi`, `paperFourierPrime_gaussianPi`,
  `mellin_radialProfile_gaussianPi`, `mellinRadialMero_radialProfile_gaussianPi`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

/-! ### Radial functions and canonical radial profiles -/

section RadialFunctions

/-- A function `g : E → F` on a normed group is radial if `‖x‖ = ‖y‖` implies `g x = g y`. -/
def IsRadial {E F : Type*} [NormedAddCommGroup E] (g : E → F) : Prop :=
  ∀ x y : E, ‖x‖ = ‖y‖ → g x = g y

/-- Function-level unfolding of `IsRadial`. -/
theorem isRadial_def {E F : Type*} [NormedAddCommGroup E] (g : E → F) :
    IsRadial g = (∀ x y : E, ‖x‖ = ‖y‖ → g x = g y) := by rfl

/-- Characterization of `IsRadial`. -/
@[simp, grind =]
theorem isRadial_iff {E F : Type*} [NormedAddCommGroup E] (g : E → F) :
    IsRadial g ↔ ∀ x y : E, ‖x‖ = ‖y‖ → g x = g y := Iff.rfl

/-- Equivalence between `IsRadial` and Mathlib's `Function.IsRadial`. -/
theorem isRadial_iff_function {E F : Type*} [NormedAddCommGroup E] (g : E → F) :
    IsRadial g ↔ Function.IsRadial g :=
  ⟨fun hg ↦ (Function.isRadial_def g).mpr fun hxy ↦ hg _ _ hxy,
    fun hg _ _ hxy ↦ (Function.isRadial_def g).mp hg hxy⟩

namespace IsRadial

/-- Negation preserves radiality. -/
theorem neg {E F : Type*} [NormedAddCommGroup E] [Neg F] {g : E → F} (hg : IsRadial g) :
    IsRadial (-g) := fun x y hxy ↦ by
  simp only [Pi.neg_apply, hg x y hxy]

/-- Scalar multiplication preserves radiality. -/
theorem smul {E F 𝕜 : Type*} [NormedAddCommGroup E] [SMul 𝕜 F] {g : E → F}
    (hg : IsRadial g) (c : 𝕜) : IsRadial (c • g) := fun x y hxy ↦ by
  simp only [Pi.smul_apply, hg x y hxy]

/-- Addition preserves radiality. -/
theorem add {E F : Type*} [NormedAddCommGroup E] [Add F] {g₁ g₂ : E → F}
    (h₁ : IsRadial g₁) (h₂ : IsRadial g₂) : IsRadial (g₁ + g₂) := fun x y hxy ↦ by
  simp only [Pi.add_apply, h₁ x y hxy, h₂ x y hxy]

/-- Subtraction preserves radiality. -/
theorem sub {E F : Type*} [NormedAddCommGroup E] [Sub F] {g₁ g₂ : E → F}
    (h₁ : IsRadial g₁) (h₂ : IsRadial g₂) : IsRadial (g₁ - g₂) := fun x y hxy ↦ by
  simp only [Pi.sub_apply, h₁ x y hxy, h₂ x y hxy]

/-- Constant functions are radial. -/
theorem const {E F : Type*} [NormedAddCommGroup E] (c : F) :
    IsRadial (fun _ : E ↦ c) := fun _ _ _ ↦ rfl

/-- Precomposition by a real linear isometry equivalence preserves radiality. -/
theorem comp_linearIsometryEquiv {E E' F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E] [NormedSpace ℝ E'] {g : E → F}
    (hg : IsRadial g) (T : E' ≃ₗᵢ[ℝ] E) : IsRadial (g ∘ T) := fun x y hxy ↦
  hg (T x) (T y) (by simpa only [LinearIsometryEquiv.norm_map] using hxy)

end IsRadial

/-- The canonical unit vector `e₀` in `EuclideanSpace ℝ (Fin n)` for `0 < n`. -/
noncomputable def radialUnitVec (n : ℕ) (hn : 0 < n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

/-- Unfolding lemma for `radialUnitVec`. -/
theorem radialUnitVec_def (n : ℕ) (hn : 0 < n) :
    radialUnitVec n hn = EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by rfl

/-- The canonical radial unit vector has Euclidean norm `1`. -/
@[simp]
theorem norm_radialUnitVec {n : ℕ} (hn : 0 < n) : ‖radialUnitVec n hn‖ = 1 := by
  rw [radialUnitVec_def]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩

/-- Canonical radial profile `r ↦ g (r • e₀)` of `g : EuclideanSpace ℝ (Fin n) → F`. -/
noncomputable def radialProfile {n : ℕ} (hn : 0 < n) {F : Type*}
    (g : EuclideanSpace ℝ (Fin n) → F) (r : ℝ) : F :=
  g (r • radialUnitVec n hn)

/-- Function-level unfolding of `radialProfile`. -/
theorem radialProfile_def {n : ℕ} (hn : 0 < n) {F : Type*}
    (g : EuclideanSpace ℝ (Fin n) → F) :
    radialProfile hn g = fun r ↦ g (r • radialUnitVec n hn) := by rfl

/-- Pointwise evaluation of `radialProfile`. -/
@[simp, grind =]
theorem radialProfile_apply {n : ℕ} (hn : 0 < n) {F : Type*}
    (g : EuclideanSpace ℝ (Fin n) → F) (r : ℝ) :
    radialProfile hn g r = g (r • radialUnitVec n hn) := by rfl

/-- Evaluating `radialProfile hn g` at `‖x‖` recovers `g x` when `g` is radial. -/
theorem radialProfile_norm {n : ℕ} (hn : 0 < n) {F : Type*}
    {g : EuclideanSpace ℝ (Fin n) → F} (hg : IsRadial g) (x : EuclideanSpace ℝ (Fin n)) :
    radialProfile hn g ‖x‖ = g x := by
  rw [radialProfile_apply]
  refine hg _ _ ?_
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), norm_radialUnitVec hn, mul_one]

/-- The radial profile of a radial function is even. -/
theorem radialProfile_neg {n : ℕ} (hn : 0 < n) {F : Type*}
    {g : EuclideanSpace ℝ (Fin n) → F} (hg : IsRadial g) (r : ℝ) :
    radialProfile hn g (-r) = radialProfile hn g r := by
  rw [radialProfile_apply, radialProfile_apply]
  exact hg _ _ (by simp only [norm_smul, Real.norm_eq_abs, abs_neg])

/-- Every odd-order derivative at `0` of an even function `ℝ → F` vanishes. -/
theorem even_iteratedDeriv_odd_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} (heven : ∀ r : ℝ, φ (-r) = φ r) (k : ℕ) :
    iteratedDeriv (2 * k + 1) φ 0 = 0 := by
  have hcomp : (fun r : ℝ ↦ φ (-r)) = φ := funext heven
  have hderiv : iteratedDeriv (2 * k + 1) (fun r : ℝ ↦ φ (-r)) 0 =
      (-1 : ℝ) ^ (2 * k + 1) • iteratedDeriv (2 * k + 1) φ (-0) :=
    iteratedDeriv_comp_neg (2 * k + 1) φ 0
  rw [hcomp, neg_zero, pow_succ, Even.neg_one_pow (even_two_mul k), one_mul, neg_smul,
    one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at hderiv
  exact (smul_eq_zero.mp hderiv).resolve_left two_ne_zero

end RadialFunctions

/-! ### Continuous linear radial profile map on Schwartz space -/

open SchwartzMap in
/-- Continuous linear map extracting the 1D Schwartz radial profile `r ↦ g (r • e₀)` from a
Schwartz function on `EuclideanSpace ℝ (Fin n)` (`0 < n`). -/
noncomputable def radialProfileCLM {n : ℕ} (hn : 0 < n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (radialUnitVec n hn)
  SchwartzMap.compCLM ℂ L.hasTemperateGrowth ⟨1, 1, fun r ↦ by
    have hnorm : ‖L r‖ = ‖r‖ := by
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        norm_smul, norm_radialUnitVec hn, mul_one]
    rw [hnorm, one_mul, pow_one]
    exact le_add_of_nonneg_left zero_le_one⟩

/-- Pointwise evaluation of `radialProfileCLM`. -/
@[simp, grind =]
theorem radialProfileCLM_apply {n : ℕ} (hn : 0 < n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (r : ℝ) :
    radialProfileCLM hn g r = radialProfile hn g r := by
  rfl

/-- Function-level coercion of `radialProfileCLM`. -/
theorem coe_radialProfileCLM {n : ℕ} (hn : 0 < n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (radialProfileCLM hn g : ℝ → ℂ) = radialProfile hn g :=
  funext (radialProfileCLM_apply hn g)

/-- The radial profile of a radial Schwartz function is even. -/
theorem radialProfileCLM_even {n : ℕ} (hn : 0 < n)
    {g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hg : IsRadial (g : EuclideanSpace ℝ (Fin n) → ℂ)) (r : ℝ) :
    radialProfileCLM hn g (-r) = radialProfileCLM hn g r := by
  simp only [radialProfileCLM_apply, radialProfile_neg hn hg]

/-! ### Paper Fourier transform conventions and radial invariance -/

section PaperFourier

/-- Fourier transform normalization `\mathcal{F} g (\kappa) = \int e^{i \kappa \cdot x} g(x) dx`
used in `arXiv:2305.04251`. -/
noncomputable def paperFourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (g : E → ℂ) (κ : E) : ℂ :=
  ∫ x : E, Complex.exp ((⟪κ, x⟫ : ℂ) * Complex.I) * g x

/-- Function-level unfolding of `paperFourier`. -/
theorem paperFourier_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (g : E → ℂ) :
    paperFourier g = fun κ ↦ ∫ x : E, Complex.exp ((⟪κ, x⟫ : ℂ) * Complex.I) * g x := by rfl

/-- Pointwise evaluation of `paperFourier`. -/
@[simp, grind =]
theorem paperFourier_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (g : E → ℂ) (κ : E) :
    paperFourier g κ = ∫ x : E, Complex.exp ((⟪κ, x⟫ : ℂ) * Complex.I) * g x := by rfl

/-- Rescaled paper Fourier transform `\mathcal{F}' g (\kappa) = \mathcal{F} g (2\pi\kappa)`. -/
noncomputable def paperFourierPrime {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (g : E → ℂ) (κ : E) : ℂ :=
  paperFourier g ((2 * Real.pi) • κ)

/-- Function-level unfolding of `paperFourierPrime`. -/
theorem paperFourierPrime_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (g : E → ℂ) :
    paperFourierPrime g = fun κ ↦ paperFourier g ((2 * Real.pi) • κ) := by rfl

/-- Pointwise evaluation of `paperFourierPrime`. -/
@[simp, grind =]
theorem paperFourierPrime_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] (g : E → ℂ) (κ : E) :
    paperFourierPrime g κ = paperFourier g ((2 * Real.pi) • κ) := by rfl

/-- Dictionary between `paperFourier` and Mathlib's `Real.fourierIntegral`:
`paperFourier g κ = 𝓕 g (-(2 * π)⁻¹ • κ)`. -/
theorem paperFourier_eq_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (g : E → ℂ) (κ : E) :
    paperFourier g κ = 𝓕 g (-(2 * Real.pi)⁻¹ • κ) := by
  rw [paperFourier_apply, Real.fourier_eq']
  congr 1 with x
  rw [smul_eq_mul, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_comm x κ]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  congr 2
  push_cast
  field_simp

/-- On finite-dimensional real inner product spaces, `paperFourierPrime` coincides pointwise with
Mathlib's inverse Fourier transform `𝓕⁻`. -/
theorem paperFourierPrime_eq_fourierInv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℂ) (κ : E) :
    paperFourierPrime g κ = 𝓕⁻ g κ := by
  rw [paperFourierPrime_apply, paperFourier_eq_fourier, Real.fourierInv_eq_fourier_neg, smul_smul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [neg_mul, inv_mul_cancel₀ h2pi, neg_one_smul]

/-- For a radial function `g`, `paperFourierPrime g` coincides with Mathlib's forward Fourier
transform `𝓕 g`. -/
theorem paperFourierPrime_eq_fourier_of_isRadial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg : IsRadial g) (κ : E) :
    paperFourierPrime g κ = 𝓕 g κ := by
  rw [paperFourierPrime_eq_fourierInv, Real.fourierInv_eq_fourier_comp_neg]
  have heq : (fun x : E ↦ g (-x)) = g := funext fun x ↦ hg (-x) x (norm_neg x)
  rw [heq]

/-- The rescaled paper Fourier transform on Schwartz space, equal to `𝓕⁻ g`. -/
noncomputable def paperFourierPrimeSchwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  𝓕⁻ g

/-- Unfolding lemma for `paperFourierPrimeSchwartz`. -/
theorem paperFourierPrimeSchwartz_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : 𝓢(E, ℂ)) : paperFourierPrimeSchwartz g = 𝓕⁻ g := by rfl

/-- Pointwise evaluation of `paperFourierPrimeSchwartz` agrees with `paperFourierPrime`. -/
@[simp, grind =]
theorem paperFourierPrimeSchwartz_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : 𝓢(E, ℂ)) (κ : E) :
    paperFourierPrimeSchwartz g κ = paperFourierPrime (g : E → ℂ) κ := by
  rw [paperFourierPrimeSchwartz_def, SchwartzMap.fourierInv_coe, paperFourierPrime_eq_fourierInv]

/-- Function-level coercion of `paperFourierPrimeSchwartz`. -/
theorem coe_paperFourierPrimeSchwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : 𝓢(E, ℂ)) :
    (paperFourierPrimeSchwartz g : E → ℂ) = paperFourierPrime (g : E → ℂ) :=
  funext (paperFourierPrimeSchwartz_apply g)

namespace IsRadial

/-- The Mathlib Fourier transform preserves radiality via Householder reflections. -/
theorem fourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} (hg : IsRadial g) :
    IsRadial (𝓕 g) := fun x y hxy ↦ by
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x - y))ᗮ.reflection
  have hR : g ∘ R = g := funext fun z ↦ hg (R z) z (R.norm_map z)
  have hRx : R x = y := Submodule.reflection_sub hxy
  rw [← hRx, ← Real.fourier_comp_linearIsometry R g x, hR]

/-- The Mathlib inverse Fourier transform preserves radiality. -/
theorem fourierInv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} (hg : IsRadial g) :
    IsRadial (𝓕⁻ g) := fun x y hxy ↦ by
  simp only [Real.fourierInv_eq_fourier_neg]
  exact hg.fourier (-x) (-y) (by simpa only [norm_neg] using hxy)

/-- The paper Fourier transform `paperFourier` preserves radiality. -/
theorem paperFourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg : IsRadial g) :
    IsRadial (Papers.arxiv_2305_04251.paperFourier g) := fun κ₁ κ₂ hκ ↦ by
  simp only [paperFourier_eq_fourier]
  exact hg.fourier _ _ (by simp only [norm_smul, hκ])

/-- The rescaled paper Fourier transform `paperFourierPrime` preserves radiality. -/
theorem paperFourierPrime {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg : IsRadial g) :
    IsRadial (Papers.arxiv_2305_04251.paperFourierPrime g) := fun κ₁ κ₂ hκ ↦ by
  simp only [paperFourierPrime_eq_fourierInv]
  exact hg.fourierInv κ₁ κ₂ hκ

end IsRadial

end PaperFourier

/-! ### Polar coordinate integration for radial functions -/

section PolarIntegration

/-- Surface area `|S^{n-1}| = 2 π^(n/2) / Γ(n/2)` of the unit sphere in `ℝ^n`. -/
noncomputable def sphereArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

/-- Unfolding lemma for `sphereArea`. -/
theorem sphereArea_def (n : ℕ) :
    sphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by rfl

/-- The unit sphere area `sphereArea n` is strictly positive for `0 < n`. -/
theorem sphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < sphereArea n := by
  rw [sphereArea_def]
  have hGamma : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- In dimension `1`, `sphereArea 1 = 2`. -/
@[simp]
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_def]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq,
    mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

/-- In dimension `2`, `sphereArea 2 = 2 * π`. -/
@[simp]
theorem sphereArea_two : sphereArea 2 = 2 * Real.pi := by
  rw [sphereArea_def]
  norm_num

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨radialUnitVec n hn, 0, fun h ↦ by
    have h1 := norm_radialUnitVec hn
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩⟩

/-- Integrability of a radial function on `EuclideanSpace ℝ (Fin n)` (`0 < n`) is equivalent to
integrability of `r ↦ r ^ (n - 1) • radialProfile hn h r` on `(0, ∞)`. -/
theorem integrable_radial_iff {n : ℕ} (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : EuclideanSpace ℝ (Fin n) → F}
    (hh : IsRadial h) :
    Integrable h ↔
      IntegrableOn (fun r : ℝ ↦ (r ^ (n - 1) : ℝ) • radialProfile hn h r) (Ioi 0) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have heq : h = fun x ↦ radialProfile hn h ‖x‖ :=
    funext fun x ↦ (radialProfile_norm hn hh x).symm
  conv_lhs => rw [heq]
  simpa only [finrank_euclideanSpace_fin] using
    (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := radialProfile hn h))

/-- Polar coordinate integration formula for radial functions on `EuclideanSpace ℝ (Fin n)`
(`0 < n`): `∫ x, h x = sphereArea n • ∫ r in Ioi 0, r ^ (n - 1) • radialProfile hn h r`. -/
theorem integral_radial_eq_sphereArea_mul {n : ℕ} (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : EuclideanSpace ℝ (Fin n) → F}
    (hh : IsRadial h) :
    ∫ x, h x =
      sphereArea n • ∫ r in Ioi (0 : ℝ), (r ^ (n - 1) : ℝ) • radialProfile hn h r := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have heq : h = fun x ↦ radialProfile hn h ‖x‖ :=
    funext fun x ↦ (radialProfile_norm hn hh x).symm
  conv_lhs => rw [heq]
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialProfile hn h),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Measure.toSphere_real_apply_univ, Measure.real,
    TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, ← sphereArea_def,
    ENNReal.toReal_ofReal (sphereArea_pos hn).le]

end PolarIntegration

/-! ### Mellin convergence of Schwartz functions and meromorphic continuation -/

section SchwartzMellin

private lemma schwartz_isBigO_atTop {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(ℝ, F)) (a : ℝ) :
    (φ : ℝ → F) =O[atTop] (· ^ (-a)) := by
  have h1 := (φ.isBigO_cocompact_rpow (-a)).mono atTop_le_cocompact
  refine h1.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_of_nonneg ht.le]

private lemma schwartz_isBigO_nhdsGT_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(ℝ, F)) :
    (φ : ℝ → F) =O[𝓝[>] 0] (· ^ (-0 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := φ.decay 0 0
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun t ↦ ?_)
  have ht := hC t
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, neg_zero, Real.rpow_zero,
    norm_one, mul_one] at ht ⊢
  exact ht

/-- Every 1D Schwartz function is Mellin convergent on the right half-plane `0 < s.re`. -/
theorem mellinConvergent_schwartz_of_re_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(ℝ, F)) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (φ : ℝ → F) s :=
  mellinConvergent_of_isBigO_rpow (φ.continuous.locallyIntegrable.locallyIntegrableOn _)
    (schwartz_isBigO_atTop φ (s.re + 1)) (lt_add_one s.re) (schwartz_isBigO_nhdsGT_zero φ) hs

/-- The Mellin transform of a 1D Schwartz function is complex analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_mellin_schwartz_of_re_pos {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (φ : 𝓢(ℝ, F)) :
    AnalyticOnNhd ℂ (mellin (φ : ℝ → F)) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hstrip : AnalyticOnNhd ℂ (mellin (φ : ℝ → F))
      (Complex.HadamardThreeLines.verticalStrip 0 (s₀.re + 1)) :=
    analyticOnNhd_mellin_verticalStrip (φ.continuous.locallyIntegrable.locallyIntegrableOn _)
      (schwartz_isBigO_atTop φ (s₀.re + 1)) (schwartz_isBigO_nhdsGT_zero φ)
  exact hstrip s₀ ⟨hs₀, lt_add_one s₀.re⟩

end SchwartzMellin

section MeromorphicContinuation

private noncomputable def radialMeroCoeff (φ : 𝓢(ℝ, ℂ)) (N : ℕ) : Fin N → ℂ :=
  fun j ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)

private lemma mellinSingularRemZero_radial_isBigO (φ : 𝓢(ℝ, ℂ)) (N : ℕ) :
    mellinSingularRemZero (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0)
      (radialMeroCoeff φ N) =O[𝓝[>] 0] (· ^ (-(-(N : ℝ)))) := by
  cases N with
  | zero =>
    simpa [mellinSingularRemZero_def, radialMeroCoeff] using schwartz_isBigO_nhdsGT_zero φ
  | succ k =>
    have hsm : ContDiff ℝ (k + 1) (φ : ℝ → ℂ) := (φ.smooth ⊤).of_le (mod_cast le_top)
    have hlo : (fun t : ℝ ↦ φ t - taylorWithinEval (φ : ℝ → ℂ) (k + 1) univ 0 t) =o[𝓝 0]
        fun t : ℝ ↦ t ^ (k + 1) := by
      simpa only [sub_zero] using taylor_isLittleO_univ (x₀ := 0) hsm
    have hterm : (fun t : ℝ ↦ (((k + 1 : ℝ) * (k.factorial : ℝ))⁻¹ * t ^ (k + 1)) •
        iteratedDeriv (k + 1) (φ : ℝ → ℂ) 0) =O[𝓝 0] fun t : ℝ ↦ t ^ (k + 1) := by
      refine Asymptotics.IsBigO.of_bound
        (((k + 1 : ℝ) * (k.factorial : ℝ))⁻¹ * ‖iteratedDeriv (k + 1) (φ : ℝ → ℂ) 0‖)
        (Eventually.of_forall fun t ↦ ?_)
      have hnonneg : 0 ≤ ((k + 1 : ℝ) * (k.factorial : ℝ))⁻¹ := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg, Real.norm_eq_abs]
      exact le_of_eq (by ring)
    have hcomb : (fun t : ℝ ↦ φ t - taylorWithinEval (φ : ℝ → ℂ) k univ 0 t) =O[𝓝 0]
        fun t : ℝ ↦ t ^ (k + 1) := by
      refine (hlo.isBigO.add hterm).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [taylorWithinEval_succ, iteratedDerivWithin_univ, sub_zero]
      abel
    refine (hcomb.mono nhdsWithin_le_nhds).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      rw [mellinSingularRemZero_apply, taylor_within_apply]
      dsimp only [radialMeroCoeff]
      have hsum : (∑ j : Fin (k + 1),
            ((t : ℂ) ^ (j.1 : ℂ) * (Real.log t : ℂ) ^ 0) •
              (iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ))) =
          ∑ j ∈ Finset.range (k + 1),
            ((j.factorial : ℝ)⁻¹ * (t - 0) ^ j) • iteratedDerivWithin j (φ : ℝ → ℂ) univ 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          ((t : ℂ) ^ (j : ℂ) * (Real.log t : ℂ) ^ 0) •
            (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) (k + 1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_zero, mul_one, Complex.cpow_natCast, smul_eq_mul, Complex.real_smul,
          iteratedDerivWithin_univ, sub_zero]
        push_cast
        ring
      rw [hsum]
    · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      rw [neg_neg, Real.rpow_natCast]

private lemma locallyIntegrableOn_indicator_radial {f : ℝ → ℂ} {s t : Set ℝ}
    (hf : LocallyIntegrableOn f t) (hs : MeasurableSet s) :
    LocallyIntegrableOn (s.indicator f) t := fun x hx ↦
  let ⟨u, hu, hfu⟩ := hf x hx; ⟨u, hu, hfu.indicator hs⟩

private lemma locallyIntegrableOn_mellinSingularRemZero_radial (φ : 𝓢(ℝ, ℂ)) (N : ℕ) :
    LocallyIntegrableOn
      (mellinSingularRemZero (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (radialMeroCoeff φ N)) (Ioi 0) := by
  have hcont : ContinuousOn
      (mellinSingularRemZero (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (radialMeroCoeff φ N)) (Ioi 0) := by
    rw [mellinSingularRemZero_def]
    refine φ.continuous.continuousOn.sub (continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦ ?_)
    exact ((Complex.continuousAt_ofReal_cpow_const t (j.1 : ℂ) (Or.inr ht.ne')).mul
      ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')).pow
        0)).smul continuousAt_const
  exact hcont.locallyIntegrableOn measurableSet_Ioi

private lemma isBigO_indicator_Ioc_atTop_radial (f : ℝ → ℂ) (a : ℝ) :
    (Ioc 0 1).indicator f =O[atTop] (· ^ (-a)) := by
  refine Asymptotics.IsBigO.of_bound 0 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 ht
  simp [indicator_of_notMem hnot]

private lemma isBigO_indicator_Ioc_nhdsGT_radial {f : ℝ → ℂ} {b : ℝ}
    (hf : f =O[𝓝[>] 0] (· ^ (-b))) :
    (Ioc 0 1).indicator f =O[𝓝[>] 0] (· ^ (-b)) :=
  hf.congr' (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ ht ↦
    (indicator_of_mem ht f).symm) EventuallyEq.rfl

private lemma mellinConvergent_rem_Ioc_radial (φ : 𝓢(ℝ, ℂ)) (N : ℕ) {s : ℂ}
    (hN : -(N : ℝ) < s.re) :
    MellinConvergent ((Ioc 0 1).indicator (mellinSingularRemZero (φ : ℝ → ℂ)
      (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0) (radialMeroCoeff φ N))) s :=
  mellinConvergent_of_isBigO_rpow
    (locallyIntegrableOn_indicator_radial
      (locallyIntegrableOn_mellinSingularRemZero_radial φ N) measurableSet_Ioc)
    (isBigO_indicator_Ioc_atTop_radial _ (s.re + 1)) (lt_add_one s.re)
    (isBigO_indicator_Ioc_nhdsGT_radial (mellinSingularRemZero_radial_isBigO φ N)) hN

private lemma hasMellin_finset_sum_radial {S : Finset ℕ} {g : ℕ → ℝ → ℂ} {v : ℕ → ℂ}
    {s : ℂ} (hg : ∀ k ∈ S, HasMellin (g k) s (v k)) :
    HasMellin (fun t ↦ ∑ k ∈ S, g k t) s (∑ k ∈ S, v k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | insert k₀ S hk₀ ih =>
    have h0 := hg k₀ (Finset.mem_insert_self k₀ S)
    have hS := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    have hadd := hasMellin_add h0.1 hS.1
    rw [h0.2, hS.2, ← Finset.sum_insert hk₀] at hadd
    refine ⟨hadd.1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi, ?_⟩
    · simp only [Finset.sum_insert hk₀]
    · rw [← hadd.2, mellin, mellin]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp only [Finset.sum_insert hk₀]

private lemma mellinMeromorphicLeft_radial_eq_of_le (φ : 𝓢(ℝ, ℂ)) {N₁ N₂ : ℕ}
    (h12 : N₁ ≤ N₂) {s : ℂ} (hN₁ : -(N₁ : ℝ) < s.re) :
    mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N₁ ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (radialMeroCoeff φ N₁) s =
      mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N₂ ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (radialMeroCoeff φ N₂) s := by
  have hN₂ : -(N₂ : ℝ) < s.re := by
    have hcast : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr h12
    linarith
  let rem₁ := (Ioc 0 1).indicator (mellinSingularRemZero (φ : ℝ → ℂ)
    (fun j : Fin N₁ ↦ (j.1 : ℂ)) (fun _ ↦ 0) (radialMeroCoeff φ N₁))
  let rem₂ := (Ioc 0 1).indicator (mellinSingularRemZero (φ : ℝ → ℂ)
    (fun j : Fin N₂ ↦ (j.1 : ℂ)) (fun _ ↦ 0) (radialMeroCoeff φ N₂))
  let term : ℕ → ℝ → ℂ := fun j t ↦
    (Ioc 0 1).indicator (fun u : ℝ ↦ ((u : ℂ) ^ (j : ℂ) * (Real.log u : ℂ) ^ 0) *
      (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) t
  have hrem₁ : MellinConvergent rem₁ s := mellinConvergent_rem_Ioc_radial φ N₁ hN₁
  have hrem₂ : MellinConvergent rem₂ s := mellinConvergent_rem_Ioc_radial φ N₂ hN₂
  have hterm : ∀ j ∈ Finset.Ico N₁ N₂, HasMellin (term j) s
      ((1 / (s + (j : ℂ))) * (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) := by
    intro j hj
    have hj1 : N₁ ≤ j := (Finset.mem_Ico.mp hj).1
    have hpos : 0 < (s + (j : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have hcast : (N₁ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj1
      linarith
    have hm := hasMellin_indicator_Ioc_cpow_mul_log_pow (j : ℂ) 0 hpos
    have hm' := hasMellin_const_smul hm.1 (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))
    rw [hm.2] at hm'
    refine ⟨hm'.1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi, ?_⟩
    · dsimp only [term]
      by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht, smul_eq_mul, mul_comm]
    · have hm_eq_j : mellin (term j) s =
          mellin (fun t ↦ (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) •
            (Ioc 0 1).indicator (fun u : ℝ ↦ (u : ℂ) ^ (j : ℂ) * (Real.log u : ℂ) ^ 0) t) s := by
        rw [mellin, mellin]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [term]
        by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht, smul_eq_mul, mul_comm]
      rw [hm_eq_j, hm'.2]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one,
        smul_eq_mul, mul_comm]
  have hsum := hasMellin_finset_sum_radial hterm
  have hadd := hasMellin_add hrem₂ hsum.1
  have hcongr : EqOn (fun t ↦ rem₂ t + ∑ j ∈ Finset.Ico N₁ N₂, term j t) rem₁ (Ioi 0) := by
    intro t _
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have h_ico : (∑ j ∈ Finset.range N₂,
            ((t : ℂ) ^ (j : ℂ) * (Real.log t : ℂ) ^ 0) *
              (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) =
          (∑ j ∈ Finset.range N₁,
            ((t : ℂ) ^ (j : ℂ) * (Real.log t : ℂ) ^ 0) *
              (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) +
          ∑ j ∈ Finset.Ico N₁ N₂,
            ((t : ℂ) ^ (j : ℂ) * (Real.log t : ℂ) ^ 0) *
              (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) :=
        (Finset.sum_range_add_sum_Ico _ h12).symm
      simp only [rem₁, rem₂, indicator_of_mem ht, mellinSingularRemZero_apply, term,
        radialMeroCoeff]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        ((t : ℂ) ^ (j : ℂ) * (Real.log t : ℂ) ^ 0) •
          (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) N₁]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        ((t : ℂ) ^ (j : ℂ) * (Real.log t : ℂ) ^ 0) •
          (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) N₂]
      simp only [smul_eq_mul] at h_ico ⊢
      rw [h_ico]
      ring
    · simp [rem₁, rem₂, term, indicator_of_notMem ht]
  have hm_eq : mellin rem₁ s = mellin rem₂ s + ∑ j ∈ Finset.Ico N₁ N₂,
      (1 / (s + (j : ℂ))) * (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) := by
    rw [← hsum.2, ← hadd.2, mellin, mellin]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).symm
    congr 1
    exact hcongr ht
  have hpol_eq : mellinPolarSumZero (fun j : Fin N₂ ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (radialMeroCoeff φ N₂) s =
      mellinPolarSumZero (fun j : Fin N₁ ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (radialMeroCoeff φ N₁) s +
      ∑ j ∈ Finset.Ico N₁ N₂,
        (1 / (s + (j : ℂ))) * (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ)) := by
    simp only [mellinPolarSumZero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      zero_add, pow_one, smul_eq_mul, radialMeroCoeff]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (1 / (s + (j : ℂ))) * (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) N₂]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (1 / (s + (j : ℂ))) * (iteratedDeriv j (φ : ℝ → ℂ) 0 / (j.factorial : ℂ))) N₁]
    exact (Finset.sum_range_add_sum_Ico _ h12).symm
  rw [mellinMeromorphicLeft_apply, mellinMeromorphicLeft_apply, hm_eq, hpol_eq]
  change mellin rem₂ s + _ + _ + _ = mellin rem₂ s + _ + _
  ring

private lemma neg_floor_max_add_one_lt_re (s : ℂ) :
    -((Nat.floor (max (-s.re) 0) + 1 : ℕ) : ℝ) < s.re := by
  have hlt : max (-s.re) 0 < (Nat.floor (max (-s.re) 0) + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one (max (-s.re) 0)
  have hle : -s.re ≤ max (-s.re) 0 := le_max_left _ _
  linarith

/-- Meromorphic continuation of the Mellin transform of a 1D Schwartz function across all
nonpositive integers, defined via `MeasureTheory.mellinMeromorphicLeft` with Taylor subtraction
at `0⁺` of order `Nat.floor (max (-s.re) 0) + 1`. -/
noncomputable def mellinRadialMero (φ : 𝓢(ℝ, ℂ)) (s : ℂ) : ℂ :=
  let N := Nat.floor (max (-s.re) 0) + 1
  mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0)
    (fun j : Fin N ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)) s

/-- Function-level unfolding of `mellinRadialMero`. -/
theorem mellinRadialMero_def (φ : 𝓢(ℝ, ℂ)) :
    mellinRadialMero φ = fun s ↦
      let N := Nat.floor (max (-s.re) 0) + 1
      mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (fun j : Fin N ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)) s := by
  rfl

/-- Pointwise evaluation of `mellinRadialMero`. -/
@[simp, grind =]
theorem mellinRadialMero_apply (φ : 𝓢(ℝ, ℂ)) (s : ℂ) :
    mellinRadialMero φ s =
      let N := Nat.floor (max (-s.re) 0) + 1
      mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (fun j : Fin N ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)) s := by
  rfl

/-- For any Taylor truncation order `N` satisfying `-(N : ℝ) < s.re`, `mellinRadialMero φ s`
equals `mellinMeromorphicLeft` of order `N`. -/
theorem mellinRadialMero_eq_mellinMeromorphicLeft (φ : 𝓢(ℝ, ℂ)) {N : ℕ} {s : ℂ}
    (hN : -(N : ℝ) < s.re) :
    mellinRadialMero φ s = mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ))
      (fun _ ↦ 0) (fun j : Fin N ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)) s := by
  let N₀ : ℕ := Nat.floor (max (-s.re) 0) + 1
  have hN₀ : -(N₀ : ℝ) < s.re := neg_floor_max_add_one_lt_re s
  rw [mellinRadialMero_apply]
  change mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N₀ ↦ (j.1 : ℂ)) (fun _ ↦ 0)
      (radialMeroCoeff φ N₀) s =
    mellinMeromorphicLeft (φ : ℝ → ℂ) (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0)
      (radialMeroCoeff φ N) s
  exact (mellinMeromorphicLeft_radial_eq_of_le φ (le_max_left N₀ N) hN₀).trans
    (mellinMeromorphicLeft_radial_eq_of_le φ (le_max_right N₀ N) hN).symm

/-- On the right half-plane `0 < s.re`, `mellinRadialMero φ s` equals `mellin (φ : ℝ → ℂ) s`. -/
theorem mellinRadialMero_eq_mellin (φ : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    mellinRadialMero φ s = mellin (φ : ℝ → ℂ) s := by
  have hN : -((0 : ℕ) : ℝ) < s.re := by simpa using hs
  rw [mellinRadialMero_eq_mellinMeromorphicLeft φ (N := 0) hN]
  have hzero : mellinSingularRemZero (φ : ℝ → ℂ) (fun j : Fin 0 ↦ (j.1 : ℂ)) (fun _ ↦ 0)
      (fun j : Fin 0 ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)) = (φ : ℝ → ℂ) := by
    ext t
    simp [mellinSingularRemZero_apply]
  have hpol : mellinPolarSumZero (fun j : Fin 0 ↦ (j.1 : ℂ)) (fun _ ↦ 0)
      (fun j : Fin 0 ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)) s = 0 := by
    simp [mellinPolarSumZero_apply]
  rw [mellinMeromorphicLeft_apply, hzero, hpol, add_zero]
  have hconv := mellinConvergent_schwartz_of_re_pos φ hs
  have hIoc : MellinConvergent ((Ioc 0 1).indicator (φ : ℝ → ℂ)) s := by
    refine (hconv.indicator (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]
  have hIoi : MellinConvergent ((Ioi 1).indicator (φ : ℝ → ℂ)) s := by
    refine (hconv.indicator (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [ht]
  have hadd := hasMellin_add hIoc hIoi
  rw [← hadd.2, mellin, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  by_cases ht1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
    have hnot : t ∉ Ioi (1 : ℝ) := not_lt_of_ge ht1
    simp [indicator_of_mem hm, indicator_of_notMem hnot]
  · have hgt : t ∈ Ioi (1 : ℝ) := lt_of_not_ge ht1
    have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hgt
    simp [indicator_of_notMem hnot, indicator_of_mem hgt]

/-- If `φ : 𝓢(ℝ, ℂ)` is even, all odd-order Taylor poles cancel, so `mellinRadialMero φ` is
analytic on `{s : ℂ | ∀ k : ℕ, s ≠ -(2 * k : ℂ)}`. -/
theorem analyticOnNhd_mellinRadialMero_of_even {φ : 𝓢(ℝ, ℂ)}
    (heven : ∀ r : ℝ, φ (-r) = φ r) :
    AnalyticOnNhd ℂ (mellinRadialMero φ) {s : ℂ | ∀ k : ℕ, s ≠ -(2 * k : ℂ)} := by
  intro s₀ hs₀
  let N : ℕ := Nat.floor (max (-s₀.re) 0) + 1
  have hN : -(N : ℝ) < s₀.re := neg_floor_max_add_one_lt_re s₀
  let U : Set ℂ := Complex.HadamardThreeLines.verticalStrip (-(N : ℝ)) (s₀.re + 1)
  have hU_open : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hs₀U : s₀ ∈ U := ⟨hN, lt_add_one s₀.re⟩
  have hreg : AnalyticOnNhd ℂ
      (fun z ↦ mellin ((Ioc 0 1).indicator (mellinSingularRemZero (φ : ℝ → ℂ)
          (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0) (radialMeroCoeff φ N))) z +
        mellin ((Ioi 1).indicator (φ : ℝ → ℂ)) z) U :=
    analyticOnNhd_mellinMeromorphicLeft_regularPart
      (φ.continuous.locallyIntegrable.locallyIntegrableOn _)
      (schwartz_isBigO_atTop φ (s₀.re + 1))
      (mellinSingularRemZero_radial_isBigO φ N)
  have hpol : AnalyticOnNhd ℂ
      (mellinPolarSumZero (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0) (radialMeroCoeff φ N))
      {s : ℂ | ∀ k : ℕ, s ≠ -(2 * k : ℂ)} := by
    intro z hz
    rw [mellinPolarSumZero_def]
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
    rcases Nat.even_or_odd j.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hne : z + (j.1 : ℂ) ≠ 0 := by
        intro hzero
        apply hz k
        have hjk : (j.1 : ℂ) = (2 * k : ℂ) := by
          exact_mod_cast (by omega : j.1 = 2 * k)
        rw [hjk] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      exact (analyticAt_const.div ((analyticAt_id.add analyticAt_const).pow _)
        (pow_ne_zero _ hne)).smul analyticAt_const
    · have hzero : radialMeroCoeff φ N j = 0 := by
        dsimp only [radialMeroCoeff]
        rw [hk, even_iteratedDeriv_odd_zero heven k, zero_div]
      simp only [hzero, smul_zero]
      exact analyticAt_const
  have hm_at : AnalyticAt ℂ (mellinMeromorphicLeft (φ : ℝ → ℂ)
      (fun j : Fin N ↦ (j.1 : ℂ)) (fun _ ↦ 0) (radialMeroCoeff φ N)) s₀ := by
    rw [mellinMeromorphicLeft_def]
    exact (hreg s₀ hs₀U).add (hpol s₀ hs₀)
  refine hm_at.congr ?_
  filter_upwards [hU_open.mem_nhds hs₀U] with z hz
  exact (mellinRadialMero_eq_mellinMeromorphicLeft φ hz.1).symm

/-- Residue normalization at `s = 0`: `mellinRadialMero φ s / Complex.Gamma (s / 2) → φ 0 / 2`
as `s → 0` in `𝓝[≠] 0`. -/
theorem tendsto_mellinRadialMero_div_Gamma_half_zero (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s : ℂ ↦ mellinRadialMero φ s / Complex.Gamma (s / 2)) (𝓝[≠] 0) (𝓝 (φ 0 / 2)) := by
  let reg : ℂ → ℂ := fun s ↦
    mellin ((Ioc 0 1).indicator (mellinSingularRemZero (φ : ℝ → ℂ)
        (fun j : Fin 1 ↦ (j.1 : ℂ)) (fun _ ↦ 0) (radialMeroCoeff φ 1))) s +
      mellin ((Ioi 1).indicator (φ : ℝ → ℂ)) s
  have hreg_an : AnalyticOnNhd ℂ reg (Complex.HadamardThreeLines.verticalStrip (-1) 1) :=
    analyticOnNhd_mellinMeromorphicLeft_regularPart
      (φ.continuous.locallyIntegrable.locallyIntegrableOn _)
      (schwartz_isBigO_atTop φ 1)
      (by simpa using mellinSingularRemZero_radial_isBigO φ 1)
  have h0_mem : (0 : ℂ) ∈ Complex.HadamardThreeLines.verticalStrip (-1) 1 :=
    ⟨by norm_num, by norm_num⟩
  have hreg_tendsto : Tendsto reg (𝓝[≠] 0) (𝓝 (reg 0)) :=
    (hreg_an 0 h0_mem).continuousAt.continuousWithinAt
  have hhalf_tendsto : Tendsto (fun s : ℂ ↦ s / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℂ ↦ s / 2) 0 := continuousAt_id.div_const 2
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      exact div_ne_zero hs two_ne_zero
  have hG_half : Tendsto (fun s : ℂ ↦ s * Complex.Gamma (s / 2)) (𝓝[≠] 0) (𝓝 2) := by
    have h1 := (Complex.tendsto_self_mul_Gamma_nhds_zero.comp hhalf_tendsto).const_mul (2 : ℂ)
    rw [mul_one] at h1
    refine h1.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    ring
  have hG_inv : Tendsto (fun s : ℂ ↦ (s * Complex.Gamma (s / 2))⁻¹) (𝓝[≠] 0) (𝓝 (2⁻¹ : ℂ)) :=
    hG_half.inv₀ two_ne_zero
  have hGamma_inv : Tendsto (fun s : ℂ ↦ (Complex.Gamma (s / 2))⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℂ ↦ s * (s * Complex.Gamma (s / 2))⁻¹) (𝓝[≠] 0) (𝓝 (0 * 2⁻¹)) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id |>.mul hG_inv
    rw [zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hcomb : Tendsto (fun s : ℂ ↦ reg s * (Complex.Gamma (s / 2))⁻¹ +
      φ 0 * (s * Complex.Gamma (s / 2))⁻¹) (𝓝[≠] 0) (𝓝 (reg 0 * 0 + φ 0 * 2⁻¹)) :=
    (hreg_tendsto.mul hGamma_inv).add (tendsto_const_nhds.mul hG_inv)
  rw [mul_zero, zero_add, ← div_eq_mul_inv] at hcomb
  refine hcomb.congr' ?_
  have hopen : IsOpen {s : ℂ | -(1 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem_nhds : {s : ℂ | -(1 : ℝ) < s.re} ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num : -(1 : ℝ) < (0 : ℂ).re))
  filter_upwards [hmem_nhds, self_mem_nhdsWithin] with s hs_re (hs0 : s ≠ 0)
  have hm : mellinRadialMero φ s = reg s + (1 / s) * φ 0 := by
    rw [mellinRadialMero_eq_mellinMeromorphicLeft φ (N := 1) (by simpa using hs_re)]
    rw [mellinMeromorphicLeft_apply]
    have hpol : mellinPolarSumZero (fun j : Fin 1 ↦ (j.1 : ℂ)) (fun _ ↦ 0)
        (fun j : Fin 1 ↦ iteratedDeriv j.1 (φ : ℝ → ℂ) 0 / (j.1.factorial : ℂ)) s =
        (1 / s) * φ 0 := by
      simp [mellinPolarSumZero_apply]
    rw [hpol]
    rfl
  rw [hm]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end MeromorphicContinuation

/-! ### Canonical radial Gaussian and its Mellin transform -/

open SchwartzMap

/-- The canonical `L¹`-normalized radial Gaussian `x ↦ exp (-π ‖x‖²)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gaussianPi (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

/-- Unfolding lemma for `gaussianPi`. -/
theorem gaussianPi_def (n : ℕ) :
    gaussianPi n = SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) := by
  rfl

/-- Pointwise evaluation of `gaussianPi`. -/
@[simp, grind =]
theorem gaussianPi_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianPi n x = Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  rw [gaussianPi_def, SchwartzMap.gaussian_apply]

/-- The canonical Gaussian `gaussianPi n` is radial. -/
theorem isRadial_gaussianPi (n : ℕ) :
    IsRadial (gaussianPi n : EuclideanSpace ℝ (Fin n) → ℂ) := fun x y hxy ↦ by
  simp only [gaussianPi_apply, hxy]

/-- The canonical Gaussian `gaussianPi n` is fixed by the rescaled paper Fourier transform
`paperFourierPrime`. -/
theorem paperFourierPrime_gaussianPi (n : ℕ) (κ : EuclideanSpace ℝ (Fin n)) :
    paperFourierPrime (gaussianPi n : EuclideanSpace ℝ (Fin n) → ℂ) κ = gaussianPi n κ := by
  rw [paperFourierPrime_eq_fourierInv, ← SchwartzMap.fourierInv_coe, gaussianPi_def,
    SchwartzMap.fourierInv_gaussian, SchwartzMap.gaussian_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  congr 1
  field_simp

/-- For `0 < s.re`, the Mellin transform of the radial profile of `gaussianPi n` equals
`(1 / 2) * π ^ (-s / 2) * Γ(s / 2)`. -/
theorem mellin_radialProfile_gaussianPi {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    mellin (radialProfile hn (gaussianPi n : EuclideanSpace ℝ (Fin n) → ℂ)) s =
      (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  have hcongr : EqOn
      (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) •
        radialProfile hn (gaussianPi n : EuclideanSpace ℝ (Fin n) → ℂ) r)
      (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) •
        (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ))) (r ^ (2 : ℝ)))
      (Ioi 0) := fun r (hr : 0 < r) ↦ by
    simp only [radialProfile_apply, gaussianPi_apply, norm_smul, Real.norm_of_nonneg hr.le,
      norm_radialUnitVec hn, mul_one, Real.rpow_two, Complex.ofReal_pow]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr, ← mellin,
    mellin_comp_rpow (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ))) s 2,
    abs_of_pos two_pos, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, one_div]
  have hmul := mellin_comp_mul_left (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (s / 2) Real.pi_pos
  have heq_fun : (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-((Real.pi * t : ℝ) : ℂ)) := by
    ext t; push_cast; ring_nf
  rw [heq_fun, hmul, smul_eq_mul]
  have hs2 : 0 < (s / 2).re := by
    rw [show s / 2 = (2⁻¹ : ℝ) • s by simp [div_eq_inv_mul, Complex.real_smul],
      Complex.real_smul, Complex.re_ofReal_mul]
    positivity
  have hG : mellin (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (s / 2) = Complex.Gamma (s / 2) := by
    rw [Complex.Gamma_eq_integral hs2, Complex.GammaIntegral, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hG, ← neg_div, mul_assoc]

private lemma isOpen_compl_even_neg_nat :
    IsOpen {s : ℂ | ∀ k : ℕ, s ≠ -(2 * k : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro s₀ hs₀
  let M : ℕ := Nat.floor (‖s₀‖ / 2) + 1
  have hM : ‖s₀‖ < 2 * (M : ℝ) := by
    have hlt : ‖s₀‖ / 2 < (M : ℝ) := by
      dsimp only [M]
      push_cast
      exact Nat.lt_floor_add_one (‖s₀‖ / 2)
    linarith
  let r₀ : ℝ := 2 * (M : ℝ) - ‖s₀‖
  have hr₀ : 0 < r₀ := sub_pos.mpr hM
  have hM_ne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let r : ℝ := min r₀ ((Finset.range M).inf' hM_ne fun k ↦ dist s₀ (-(2 * (k : ℂ))))
  have hr_pos : 0 < r := by
    refine lt_min hr₀ ((Finset.lt_inf'_iff hM_ne).mpr fun k _ ↦ ?_)
    exact dist_pos.mpr (hs₀ k)
  refine ⟨r, hr_pos, fun s hs k ↦ ?_⟩
  rw [Metric.mem_ball] at hs
  by_cases hk : k < M
  · have hdist : r ≤ dist s₀ (-(2 * (k : ℂ))) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hk))
    intro heq
    rw [heq, dist_comm] at hs
    exact (hs.trans_le hdist).false
  · have hkM : M ≤ k := Nat.le_of_not_lt hk
    have hle : 2 * (M : ℝ) ≤ 2 * (k : ℝ) := by
      gcongr
    have hnorm_s : ‖s‖ < 2 * (k : ℝ) := by
      calc ‖s‖ = ‖s₀ + (s - s₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_add_le _ _
        _ = ‖s₀‖ + dist s s₀ := by rw [dist_eq_norm]
        _ < ‖s₀‖ + r := add_lt_add_right hs _
        _ ≤ ‖s₀‖ + r₀ := add_le_add_right (min_le_left _ _) _
        _ = 2 * (M : ℝ) := by simp [r₀]
        _ ≤ 2 * (k : ℝ) := hle
    intro heq
    rw [heq, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hnorm_s
    exact lt_irrefl _ hnorm_s

/-- Analytic continuation of `mellin_radialProfile_gaussianPi` to all `s : ℂ` outside the
nonpositive even integers `0, -2, -4, ...`. -/
theorem mellinRadialMero_radialProfile_gaussianPi {n : ℕ} (hn : 0 < n) {s : ℂ}
    (hs : ∀ k : ℕ, s ≠ -(2 * k : ℂ)) :
    mellinRadialMero (radialProfileCLM hn (gaussianPi n)) s =
      (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  let U : Set ℂ := {z : ℂ | ∀ k : ℕ, z ≠ -(2 * k : ℂ)}
  let f : ℂ → ℂ := mellinRadialMero (radialProfileCLM hn (gaussianPi n))
  let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)
  have hf_an : AnalyticOnNhd ℂ f U :=
    analyticOnNhd_mellinRadialMero_of_even
      (radialProfileCLM_even hn (isRadial_gaussianPi n))
  have hg_an : AnalyticOnNhd ℂ g U := by
    have hG_diff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) U := by
      intro w hw
      have hdiv_ne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
        intro m hm
        apply hw m
        have h2 := congrArg (· * (2 : ℂ)) hm
        simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), neg_mul, mul_comm] using h2
      exact ((Complex.differentiableAt_Gamma (w / 2) hdiv_ne).comp w
        (differentiableAt_id.div_const 2)).differentiableWithinAt
    have hG_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) U :=
      hG_diff.analyticOnNhd isOpen_compl_even_neg_nat
    intro z hz
    have hpi_an : AnalyticAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2)) z := by
      have hdiff : Differentiable ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2)) := by
        intro w
        exact ((differentiableAt_id.neg.div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
    exact (analyticAt_const.mul hpi_an).mul (hG_an z hz)
  have hU_pre : IsPreconnected U := by
    have hcompl : U = (Set.range fun k : ℕ ↦ -(2 * (k : ℂ)))ᶜ := by
      ext z
      simp [U, Set.mem_range, eq_comm]
    rw [hcompl]
    exact ((Set.countable_range _).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have h1_mem : (1 : ℂ) ∈ U := by
    intro k hk
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_one, Complex.ofReal_inj] at hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hev : f =ᶠ[𝓝 (1 : ℂ)] g := by
    have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen_pos.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    dsimp only [f, g]
    rw [mellinRadialMero_eq_mellin _ hz]
    have hcoe : (radialProfileCLM hn (gaussianPi n) : ℝ → ℂ) =
        radialProfile hn (gaussianPi n : EuclideanSpace ℝ (Fin n) → ℂ) :=
      coe_radialProfileCLM hn (gaussianPi n)
    rw [hcoe, mellin_radialProfile_gaussianPi hn hz]
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_pre h1_mem hev hs

end Papers.arxiv_2305_04251
