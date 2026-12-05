module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shared Definitions for Coupled Envelope Evolution Equations

Shared canonical carriers and core operators for the formalization of Yan Li's
*On coupled envelope evolution equations in the Hamiltonian theory of nonlinear surface gravity
waves* (`arXiv:2303.09276v1`).

## Main declarations
- `Vec2`: 2D horizontal Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `physFourier`, `physFourierInv`: physicist 2D Fourier transform pair (`(4π²)⁻¹` convention).
- `heaviside`, `envSpectrum`, `envTransform`: harmonic envelope transform `χ_+^{[j]}`.
- `carrierPhase`, `dispersionOmega`, `verticalProfile`, `modalPotential`.
- `partialVec2`, `gradVec2`, `shiftedPartial`, `shiftedGrad`, `cdot2`, `cnormSq2`.
- `ceeeLinMat`, `ceeeExpMat`, `waveActionVar`.

## Source correspondence
- `production.tex`: `sec:problem_Def`, `sub:2operators`,
  `sub:cees_orderM`, `sub:expInt`, `sub:wae`.

## Formalization Notes
- `envSpectrum` uses the repaired wavenumber shift `k + j * α * k₀` matching L431 rather than the
  literal L402 omission of `j`.
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory
open scoped InnerProductSpace

public section

/-- Two-dimensional horizontal position / wavenumber Euclidean space `ℝ²`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Physicist 2D Fourier transform `(1 / (4π²)) ∫ x, exp (-i ⟨k, x⟩) f(x) dx`. -/
noncomputable def physFourier (f : Vec2 → ℂ) (k : Vec2) : ℂ :=
  ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
    ∫ x : Vec2, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * f x

theorem physFourier_def :
    physFourier = fun f k ↦
      ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ x : Vec2, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * f x := by
  funext f k; unfold physFourier; rfl

@[simp]
theorem physFourier_apply (f : Vec2 → ℂ) (k : Vec2) :
    physFourier f k =
      ((4 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ x : Vec2, Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ)) * f x := by
  rw [physFourier_def]

/-- Physicist 2D inverse Fourier transform `∫ k, exp (i ⟨k, x⟩) g(k) dk`. -/
noncomputable def physFourierInv (g : Vec2 → ℂ) (x : Vec2) : ℂ :=
  ∫ k : Vec2, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k

theorem physFourierInv_def :
    physFourierInv = fun g x ↦
      ∫ k : Vec2, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k := by
  funext g x; unfold physFourierInv; rfl

@[simp]
theorem physFourierInv_apply (g : Vec2 → ℂ) (x : Vec2) :
    physFourierInv g x =
      ∫ k : Vec2, Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * g k := by
  rw [physFourierInv_def]

/-- Strict Heaviside step function returning `1` for `r > 0` and `0` for `r ≤ 0`. -/
noncomputable def heaviside (r : ℝ) : ℝ :=
  if 0 < r then 1 else 0

theorem heaviside_def : heaviside = fun r ↦ if 0 < r then 1 else 0 := by
  funext r; unfold heaviside; rfl

@[simp]
theorem heaviside_pos {r : ℝ} (hr : 0 < r) : heaviside r = 1 := by
  rw [heaviside_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

@[simp]
theorem heaviside_nonpos {r : ℝ} (hr : r ≤ 0) : heaviside r = 0 := by
  rw [heaviside_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hr (not_le.mpr h)

/-- Envelope spectrum in Fourier space `2 Θ[(k + j α k₀) · k₀] χ̂(k + j α k₀) e^{i j β ω₀ t}`. -/
noncomputable def envSpectrum (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (k : Vec2) : ℂ :=
  (2 * heaviside (⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ) : ℂ) *
    physFourier χ (k + (j : ℝ) • (α • k₀)) *
    Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ)))

theorem envSpectrum_def :
    envSpectrum = fun (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ) (χ : Vec2 → ℂ) (t : ℝ) (k : Vec2) ↦
      (2 * heaviside (⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ) : ℂ) *
        physFourier χ (k + (j : ℝ) • (α • k₀)) *
        Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) := by
  funext k₀ ω₀ α β j χ t k; unfold envSpectrum; rfl

@[simp]
theorem envSpectrum_apply (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (k : Vec2) :
    envSpectrum k₀ ω₀ α β j χ t k =
      (2 * heaviside (⟪k + (j : ℝ) • (α • k₀), k₀⟫_ℝ) : ℂ) *
        physFourier χ (k + (j : ℝ) • (α • k₀)) *
        Complex.exp (Complex.I * ((j : ℂ) * (β : ℂ) * (ω₀ : ℂ) * (t : ℂ))) := by
  rw [envSpectrum_def]

/-- Repaired envelope transform `χ_+^{[j]}(x, t; α, β)`. -/
noncomputable def envTransform (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (x : Vec2) : ℂ :=
  physFourierInv (envSpectrum k₀ ω₀ α β j χ t) x

theorem envTransform_def :
    envTransform = fun k₀ ω₀ α β j χ t x ↦
      physFourierInv (envSpectrum k₀ ω₀ α β j χ t) x := by
  funext k₀ ω₀ α β j χ t x; unfold envTransform; rfl

@[simp]
theorem envTransform_apply (k₀ : Vec2) (ω₀ α β : ℝ) (j : ℕ)
    (χ : Vec2 → ℂ) (t : ℝ) (x : Vec2) :
    envTransform k₀ ω₀ α β j χ t x =
      physFourierInv (envSpectrum k₀ ω₀ α β j χ t) x := by
  rw [envTransform_def]

/-- Carrier phase factor `Ξ(x, t; α, β) = exp (i (α ⟨k₀, x⟩ - β ω₀ t))`. -/
noncomputable def carrierPhase (k₀ : Vec2) (ω₀ α β : ℝ) (x : Vec2) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))

theorem carrierPhase_def :
    carrierPhase = fun k₀ ω₀ α β x t ↦
      Complex.exp (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)) := by
  funext k₀ ω₀ α β x t; unfold carrierPhase; rfl

@[simp]
theorem carrierPhase_apply (k₀ : Vec2) (ω₀ α β : ℝ) (x : Vec2) (t : ℝ) :
    carrierPhase k₀ ω₀ α β x t =
      Complex.exp (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)) := by
  rw [carrierPhase_def]

theorem star_carrierPhase (k₀ : Vec2) (ω₀ α β : ℝ) (x : Vec2) (t : ℝ) :
    star (carrierPhase k₀ ω₀ α β x t) = (carrierPhase k₀ ω₀ α β x t)⁻¹ := by
  rw [carrierPhase_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem carrierPhase_mul_star (k₀ : Vec2) (ω₀ α β : ℝ) (x : Vec2) (t : ℝ) :
    carrierPhase k₀ ω₀ α β x t * star (carrierPhase k₀ ω₀ α β x t) = 1 := by
  rw [star_carrierPhase, carrierPhase_apply, mul_inv_cancel₀ (Complex.exp_ne_zero _)]

theorem star_mul_carrierPhase (k₀ : Vec2) (ω₀ α β : ℝ) (x : Vec2) (t : ℝ) :
    star (carrierPhase k₀ ω₀ α β x t) * carrierPhase k₀ ω₀ α β x t = 1 := by
  rw [mul_comm, carrierPhase_mul_star]

/-- Linear surface gravity wave dispersion relation `ω(k, h) = √(g |k| tanh(|k| h))`. -/
noncomputable def dispersionOmega (g h : ℝ) (k : Vec2) : ℝ :=
  Real.sqrt (g * ‖k‖ * Real.tanh (‖k‖ * h))

theorem dispersionOmega_def :
    dispersionOmega = fun g h k ↦ Real.sqrt (g * ‖k‖ * Real.tanh (‖k‖ * h)) := by
  funext g h k; unfold dispersionOmega; rfl

@[simp]
theorem dispersionOmega_apply (g h : ℝ) (k : Vec2) :
    dispersionOmega g h k = Real.sqrt (g * ‖k‖ * Real.tanh (‖k‖ * h)) := by
  rw [dispersionOmega_def]

/-- Vertical hyperbolic mode `cosh(|κ|(z + h)) / cosh(|κ|h)`. -/
noncomputable def verticalProfile (h : ℝ) (κ : Vec2) (z : ℝ) : ℝ :=
  Real.cosh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h)

theorem verticalProfile_def :
    verticalProfile = fun h κ z ↦ Real.cosh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h) := by
  funext h κ z; unfold verticalProfile; rfl

@[simp]
theorem verticalProfile_apply (h : ℝ) (κ : Vec2) (z : ℝ) :
    verticalProfile h κ z = Real.cosh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h) := by
  rw [verticalProfile_def]

theorem verticalProfile_zero (h : ℝ) (κ : Vec2) :
    verticalProfile h κ 0 = 1 := by
  rw [verticalProfile_apply, zero_add]
  exact div_self (ne_of_gt (Real.cosh_pos _))

/-- Three-dimensional potential / envelope extension from surface Fourier data `b0Hat`. -/
noncomputable def modalPotential (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (b0Hat : Vec2 → ℂ) (x : Vec2) (z : ℝ) : ℂ :=
  ∫ k : Vec2,
    b0Hat k * (verticalProfile h (k + (j : ℝ) • (α • k₀)) z : ℂ) *
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))

theorem modalPotential_def :
    modalPotential = fun (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2) (b0Hat : Vec2 → ℂ)
        (x : Vec2) (z : ℝ) ↦
      ∫ k : Vec2,
        b0Hat k * (verticalProfile h (k + (j : ℝ) • (α • k₀)) z : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
  funext h j α k₀ b0Hat x z; unfold modalPotential; rfl

@[simp]
theorem modalPotential_apply (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (b0Hat : Vec2 → ℂ) (x : Vec2) (z : ℝ) :
    modalPotential h j α k₀ b0Hat x z =
      ∫ k : Vec2,
        b0Hat k * (verticalProfile h (k + (j : ℝ) • (α • k₀)) z : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
  rw [modalPotential_def]

/-- `l`-th partial derivative of `f : Vec2 → ℂ` at `x`. -/
noncomputable def partialVec2 (l : Fin 2) (f : Vec2 → ℂ) (x : Vec2) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single l (1 : ℝ))

theorem partialVec2_def :
    partialVec2 = fun l f x ↦ fderiv ℝ f x (EuclideanSpace.single l (1 : ℝ)) := by
  funext l f x; unfold partialVec2; rfl

@[simp]
theorem partialVec2_apply (l : Fin 2) (f : Vec2 → ℂ) (x : Vec2) :
    partialVec2 l f x = fderiv ℝ f x (EuclideanSpace.single l (1 : ℝ)) := by
  rw [partialVec2_def]

/-- Horizontal gradient vector `(∂_{x₀} f, ∂_{x₁} f)` on `Vec2 → ℂ`. -/
noncomputable def gradVec2 (f : Vec2 → ℂ) (x : Vec2) : Fin 2 → ℂ :=
  fun l ↦ partialVec2 l f x

theorem gradVec2_def : gradVec2 = fun f x l ↦ partialVec2 l f x := by
  funext f x l; unfold gradVec2; rfl

@[simp]
theorem gradVec2_apply (f : Vec2 → ℂ) (x : Vec2) (l : Fin 2) :
    gradVec2 f x l = partialVec2 l f x := by
  rw [gradVec2_def]

/-- Shifted envelope partial derivative `(∂_{x_l} + i α k_{0,l}) f(x)`. -/
noncomputable def shiftedPartial (k₀ : Vec2) (α : ℝ) (l : Fin 2)
    (f : Vec2 → ℂ) (x : Vec2) : ℂ :=
  partialVec2 l f x + Complex.I * ((α * k₀ l : ℝ) : ℂ) * f x

theorem shiftedPartial_def :
    shiftedPartial = fun k₀ α l f x ↦
      partialVec2 l f x + Complex.I * ((α * k₀ l : ℝ) : ℂ) * f x := by
  funext k₀ α l f x; unfold shiftedPartial; rfl

@[simp]
theorem shiftedPartial_apply (k₀ : Vec2) (α : ℝ) (l : Fin 2)
    (f : Vec2 → ℂ) (x : Vec2) :
    shiftedPartial k₀ α l f x =
      partialVec2 l f x + Complex.I * ((α * k₀ l : ℝ) : ℂ) * f x := by
  rw [shiftedPartial_def]

/-- Shifted envelope gradient `(∇ + i α k₀) f(x)`. -/
noncomputable def shiftedGrad (k₀ : Vec2) (α : ℝ) (f : Vec2 → ℂ) (x : Vec2) : Fin 2 → ℂ :=
  fun l ↦ shiftedPartial k₀ α l f x

theorem shiftedGrad_def : shiftedGrad = fun k₀ α f x l ↦ shiftedPartial k₀ α l f x := by
  funext k₀ α f x l; unfold shiftedGrad; rfl

@[simp]
theorem shiftedGrad_apply (k₀ : Vec2) (α : ℝ) (f : Vec2 → ℂ) (x : Vec2) (l : Fin 2) :
    shiftedGrad k₀ α f x l = shiftedPartial k₀ α l f x := by
  rw [shiftedGrad_def]

/-- Complex bilinear inner product `u₀ v₀ + u₁ v₁` on `Fin 2 → ℂ`. -/
def cdot2 (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 0 + u 1 * v 1

theorem cdot2_def : cdot2 = fun u v ↦ u 0 * v 0 + u 1 * v 1 := by
  funext u v; unfold cdot2; rfl

@[simp]
theorem cdot2_apply (u v : Fin 2 → ℂ) :
    cdot2 u v = u 0 * v 0 + u 1 * v 1 := by
  rw [cdot2_def]

/-- Real squared Euclidean norm `‖u₀‖² + ‖u₁‖²` on `Fin 2 → ℂ`. -/
def cnormSq2 (u : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0) + Complex.normSq (u 1)

theorem cnormSq2_def : cnormSq2 = fun u ↦ Complex.normSq (u 0) + Complex.normSq (u 1) := by
  funext u; unfold cnormSq2; rfl

@[simp]
theorem cnormSq2_apply (u : Fin 2 → ℂ) :
    cnormSq2 u = Complex.normSq (u 0) + Complex.normSq (u 1) := by
  rw [cnormSq2_def]

/-- Linear `2 × 2` system matrix `[[i β ω₀, Ω² / g], [-g, i β ω₀]]` in Fourier space. -/
noncomputable def ceeeLinMat (g ω₀ β Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => Complex.I * (β * ω₀ : ℝ)
    | 0, 1 => ((Ω ^ 2 / g : ℝ) : ℂ)
    | 1, 0 => (-g : ℝ)
    | 1, 1 => Complex.I * (β * ω₀ : ℝ)

theorem ceeeLinMat_def :
    ceeeLinMat = fun g ω₀ β Ω ↦
      Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => Complex.I * (β * ω₀ : ℝ)
        | 0, 1 => ((Ω ^ 2 / g : ℝ) : ℂ)
        | 1, 0 => (-g : ℝ)
        | 1, 1 => Complex.I * (β * ω₀ : ℝ) := by
  funext g ω₀ β Ω; unfold ceeeLinMat; rfl

@[simp]
theorem ceeeLinMat_apply (g ω₀ β Ω : ℝ) (i j : Fin 2) :
    ceeeLinMat g ω₀ β Ω i j = match i, j with
      | 0, 0 => Complex.I * (β * ω₀ : ℝ)
      | 0, 1 => ((Ω ^ 2 / g : ℝ) : ℂ)
      | 1, 0 => (-g : ℝ)
      | 1, 1 => Complex.I * (β * ω₀ : ℝ) := by
  rw [ceeeLinMat_def]; rfl

/-- Analytical exponential propagator matrix `ℰ(s Ω)` from the linear CEEEs. -/
noncomputable def ceeeExpMat (g ω₀ β Ω s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Complex.I * ((β * ω₀ * s : ℝ) : ℂ)) •
    Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => (Real.cos (s * Ω) : ℂ)
      | 0, 1 => ((Ω / g * Real.sin (s * Ω) : ℝ) : ℂ)
      | 1, 0 => ((-(g / Ω) * Real.sin (s * Ω) : ℝ) : ℂ)
      | 1, 1 => (Real.cos (s * Ω) : ℂ)

theorem ceeeExpMat_def :
    ceeeExpMat = fun g ω₀ β Ω s ↦
      Complex.exp (Complex.I * ((β * ω₀ * s : ℝ) : ℂ)) •
        Matrix.of fun (i j : Fin 2) ↦ match i, j with
          | 0, 0 => (Real.cos (s * Ω) : ℂ)
          | 0, 1 => ((Ω / g * Real.sin (s * Ω) : ℝ) : ℂ)
          | 1, 0 => ((-(g / Ω) * Real.sin (s * Ω) : ℝ) : ℂ)
          | 1, 1 => (Real.cos (s * Ω) : ℂ) := by
  funext g ω₀ β Ω s; unfold ceeeExpMat; rfl

@[simp]
theorem ceeeExpMat_apply (g ω₀ β Ω s : ℝ) (i j : Fin 2) :
    ceeeExpMat g ω₀ β Ω s i j =
      Complex.exp (Complex.I * ((β * ω₀ * s : ℝ) : ℂ)) *
        match i, j with
        | 0, 0 => (Real.cos (s * Ω) : ℂ)
        | 0, 1 => ((Ω / g * Real.sin (s * Ω) : ℝ) : ℂ)
        | 1, 0 => ((-(g / Ω) * Real.sin (s * Ω) : ℝ) : ℂ)
        | 1, 1 => (Real.cos (s * Ω) : ℂ) := by
  rw [ceeeExpMat_def]; rfl

/-- Canonical normal-mode wave-action variable `â = √(g / (2 Ω)) Â + i √(Ω / (2 g)) B̂_s`. -/
noncomputable def waveActionVar (g Ω : ℝ) (aHat bHat : ℂ) : ℂ :=
  (Real.sqrt (g / (2 * Ω)) : ℂ) * aHat + Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * bHat

theorem waveActionVar_def :
    waveActionVar = fun g Ω aHat bHat ↦
      (Real.sqrt (g / (2 * Ω)) : ℂ) * aHat +
        Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * bHat := by
  funext g Ω aHat bHat; unfold waveActionVar; rfl

@[simp]
theorem waveActionVar_apply (g Ω : ℝ) (aHat bHat : ℂ) :
    waveActionVar g Ω aHat bHat =
      (Real.sqrt (g / (2 * Ω)) : ℂ) * aHat +
        Complex.I * (Real.sqrt (Ω / (2 * g)) : ℂ) * bHat := by
  rw [waveActionVar_def]

end

end Papers.arxiv_2303_09276
