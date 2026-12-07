module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Foundational Definitions for the Generalized Hughes Mean-Field Games System

This module sets up the canonical spatial, differential, and Fourier-analytic carriers on
$\mathbb{R}^2$ together with the Generalized Hughes (GH) non-separable Mean-Field Games (MFG)
partial differential equation systems and weighted forward-backward Fourier norms studied in
Ghattassi, Masmoudi, and Pacherie (`arXiv:2310.06449v2`).

## Main declarations

* `Papers.arxiv_2310_06449.Plane`: canonical Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2310_06449.partialX`, `Papers.arxiv_2310_06449.partialY`: coordinate partial
  derivatives on $\mathbb{R}^2$.
* `Papers.arxiv_2310_06449.fourierHat`, `Papers.arxiv_2310_06449.fourierHatReal`,
  `Papers.arxiv_2310_06449.fourierHatGrad`, `Papers.arxiv_2310_06449.fourierInvHat`,
  `Papers.arxiv_2310_06449.fourierInvHatReal`: angular-frequency two-dimensional Fourier
  transform $\hat{f}(\xi) = (2\pi)^{-2} \int_{\mathbb{R}^2} e^{-i \langle x, \xi \rangle} f(x)\,dx$
  and inverse $\check{F}(x) = \int_{\mathbb{R}^2} e^{i \langle x, \xi \rangle} F(\xi)\,d\xi$
  built directly from `Real.fourierIntegral`.
* `Papers.arxiv_2310_06449.saturation`, `Papers.arxiv_2310_06449.ghHamiltonian`: saturation
  function $f(\rho) = \rho_m - \rho$ and non-separable Hamiltonian $\mathcal{H}$.
* `Papers.arxiv_2310_06449.IsGHSystemSol`, `Papers.arxiv_2310_06449.IsGHBetaZeroSol`:
  classical solutions of the Generalized Hughes MFG systems for $\beta = 2$ and $\beta = 0$.
* `Papers.arxiv_2310_06449.nl1`, `Papers.arxiv_2310_06449.nl2`,
* `Papers.arxiv_2310_06449.IsPerturbationSol`: nonlinear perturbation operators and
  forward-backward perturbation system around $(\bar{\rho}, x / f(\bar{\rho}))$.
* `Papers.arxiv_2310_06449.IsLinearInviscidSol`, `Papers.arxiv_2310_06449.IsLinearBetaZeroSol`:
  linearized inviscid systems for $\beta = 2$ and $\beta = 0$.
* `Papers.arxiv_2310_06449.fbDecayWeight`, `Papers.arxiv_2310_06449.weightedFourierENorm`,
  `Papers.arxiv_2310_06449.weightedFourierNorm`: forward-backward weighted $L^\infty$ Fourier
  norms $\|\hat{f}\|_k$.

## Source correspondence

Corresponds to `PaperStabGMP.tex` (`arXiv:2310.06449v2`):
* Section 1.1 — `saturation`, `ghHamiltonian`, `IsGHSystemSol`, `IsGHBetaZeroSol`, `nl1`,
  `nl2`, `IsPerturbationSol`.
* Section 1.2.1 & Section 2 — `IsLinearInviscidSol`.
* Section 1.4 (`PaperStabGMP.tex:441-447`) — `IsLinearBetaZeroSol`.
* Section 3.2 & Section 4.2 (`PaperStabGMP.tex:886, 1369`) — `fbDecayWeight`,
  `weightedFourierENorm`, `weightedFourierNorm`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for downstream statement notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_06449

open Complex Filter FourierTransform Laplacian MeasureTheory Metric Real Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real Topology

/-! ### Spatial geometry and differential operators on $\mathbb{R}^2$ -/

/-- Canonical spatial domain $\mathbb{R}^2$ endowed with the Euclidean $L^2$ inner product. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Complexified two-component frequency-vector carrier endowed with the Hermitian $L^2$ norm. -/
abbrev ComplexPlane : Type := EuclideanSpace ℂ (Fin 2)

/-- Standard first unit basis vector $e_1 = (1, 0) \in \mathbb{R}^2$. -/
def e1Plane : Plane := EuclideanSpace.single 0 1

/-- Standard second unit basis vector $e_2 = (0, 1) \in \mathbb{R}^2$. -/
def e2Plane : Plane := EuclideanSpace.single 1 1

@[simp] theorem e1Plane_zero : e1Plane 0 = 1 := by simp [e1Plane]
@[simp] theorem e1Plane_one : e1Plane 1 = 0 := by simp [e1Plane]
@[simp] theorem e2Plane_zero : e2Plane 0 = 0 := by simp [e2Plane]
@[simp] theorem e2Plane_one : e2Plane 1 = 1 := by simp [e2Plane]

@[simp] theorem norm_e1Plane : ‖e1Plane‖ = 1 := by simp [e1Plane]
@[simp] theorem norm_e2Plane : ‖e2Plane‖ = 1 := by simp [e2Plane]

/-- First spatial partial derivative $\partial_x f(p)$ on $\mathbb{R}^2$. -/
def partialX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p : Plane) : E :=
  fderiv ℝ f p e1Plane

theorem partialX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) : partialX f = fun p ↦ fderiv ℝ f p e1Plane := by rfl

@[simp] theorem partialX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p : Plane) : partialX f p = fderiv ℝ f p e1Plane := by rfl

/-- Second spatial partial derivative $\partial_y f(p)$ on $\mathbb{R}^2$. -/
def partialY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p : Plane) : E :=
  fderiv ℝ f p e2Plane

theorem partialY_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) : partialY f = fun p ↦ fderiv ℝ f p e2Plane := by rfl

@[simp] theorem partialY_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p : Plane) : partialY f p = fderiv ℝ f p e2Plane := by rfl

theorem gradient_coord_zero (φ : Plane → ℝ) (p : Plane) :
    gradient φ p 0 = partialX φ p := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := φ) (x := p) (y := e1Plane)
  rw [e1Plane, EuclideanSpace.inner_single_right] at h
  simpa [partialX, e1Plane] using h

theorem gradient_coord_one (φ : Plane → ℝ) (p : Plane) :
    gradient φ p 1 = partialY φ p := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := φ) (x := p) (y := e2Plane)
  rw [e2Plane, EuclideanSpace.inner_single_right] at h
  simpa [partialY, e2Plane] using h

theorem plane_norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-! ### Spatial $L^2$, $L^\infty$, and $L^1 \cap L^\infty$ norm wrappers -/

/-- Real-valued $L^2(\mathbb{R}^2)$ norm $(\int_{\mathbb{R}^2} \|f(x)\|^2\,dx)^{1/2}$. -/
def lpTwoNorm {E : Type*} [NormedAddCommGroup E] (f : Plane → E) : ℝ :=
  (eLpNorm f 2 (volume : Measure Plane)).toReal

theorem lpTwoNorm_def {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    lpTwoNorm f = (eLpNorm f 2 (volume : Measure Plane)).toReal := by rfl

@[simp] theorem lpTwoNorm_nonneg {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    0 ≤ lpTwoNorm f := ENNReal.toReal_nonneg

/-- Real-valued $L^\infty(\mathbb{R}^2)$ essential-supremum norm. -/
def lpInfNorm {E : Type*} [NormedAddCommGroup E] (f : Plane → E) : ℝ :=
  (eLpNorm f ∞ (volume : Measure Plane)).toReal

theorem lpInfNorm_def {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    lpInfNorm f = (eLpNorm f ∞ (volume : Measure Plane)).toReal := by rfl

@[simp] theorem lpInfNorm_nonneg {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    0 ≤ lpInfNorm f := ENNReal.toReal_nonneg

/-- Combined $(L^2 \cap L^\infty)(\mathbb{R}^2)$ norm $\|f\|_{L^2} + \|f\|_{L^\infty}$. -/
def lpTwoCapInfNorm {E : Type*} [NormedAddCommGroup E] (f : Plane → E) : ℝ :=
  lpTwoNorm f + lpInfNorm f

theorem lpTwoCapInfNorm_def {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    lpTwoCapInfNorm f = lpTwoNorm f + lpInfNorm f := by rfl

/-- Combined $(L^1 \cap L^\infty)(\mathbb{R}^2)$ norm $\|F\|_{L^1} + \|F\|_{L^\infty}$. -/
def l1CapLinfNorm {E : Type*} [NormedAddCommGroup E] (F : Plane → E) : ℝ :=
  (eLpNorm F 1 (volume : Measure Plane)).toReal +
    (eLpNorm F ∞ (volume : Measure Plane)).toReal

theorem l1CapLinfNorm_def {E : Type*} [NormedAddCommGroup E] (F : Plane → E) :
    l1CapLinfNorm F =
      (eLpNorm F 1 (volume : Measure Plane)).toReal +
        (eLpNorm F ∞ (volume : Measure Plane)).toReal := by rfl

@[simp] theorem l1CapLinfNorm_nonneg {E : Type*} [NormedAddCommGroup E] (F : Plane → E) :
    0 ≤ l1CapLinfNorm F := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-! ### Angular-frequency Fourier transform on $\mathbb{R}^2$ -/

/-- Two-dimensional angular-frequency Fourier transform
$\hat{f}(\xi) = (2\pi)^{-2} \int_{\mathbb{R}^2} e^{-i \langle x, \xi \rangle} f(x)\,dx$,
matching both $\widehat{\partial_j f}(\xi) = i \xi_j \hat{f}(\xi)$ and
$\widehat{fg}(\xi) = (\hat{f} * \hat{g})(\xi)$. -/
def fourierHat (f : Plane → ℂ) (ξ : Plane) : ℂ :=
  ((2 * Real.pi : ℂ) ^ 2)⁻¹ * 𝓕 f ((2 * Real.pi)⁻¹ • ξ)

theorem fourierHat_def (f : Plane → ℂ) :
    fourierHat f = fun ξ ↦ ((2 * Real.pi : ℂ) ^ 2)⁻¹ * 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by rfl

@[simp] theorem fourierHat_apply (f : Plane → ℂ) (ξ : Plane) :
    fourierHat f ξ = ((2 * Real.pi : ℂ) ^ 2)⁻¹ * 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by rfl

/-- Angular-frequency Fourier transform of a real-valued function
$f : \mathbb{R}^2 \to \mathbb{R}$. -/
def fourierHatReal (f : Plane → ℝ) (ξ : Plane) : ℂ :=
  fourierHat (fun x ↦ (f x : ℂ)) ξ

theorem fourierHatReal_def (f : Plane → ℝ) :
    fourierHatReal f = fun ξ ↦ fourierHat (fun x ↦ (f x : ℂ)) ξ := by rfl

@[simp] theorem fourierHatReal_apply (f : Plane → ℝ) (ξ : Plane) :
    fourierHatReal f ξ = fourierHat (fun x ↦ (f x : ℂ)) ξ := by rfl

/-- Componentwise angular-frequency Fourier transform
$\widehat{\nabla \varphi}(\xi) \in \mathbb{C}^2$ of the spatial gradient of
$\varphi : \mathbb{R}^2 \to \mathbb{R}$. -/
def fourierHatGrad (φ : Plane → ℝ) (ξ : Plane) : ComplexPlane :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ fourierHatReal (fun x ↦ gradient φ x j) ξ)

theorem fourierHatGrad_def (φ : Plane → ℝ) :
    fourierHatGrad φ = fun ξ ↦
      WithLp.toLp 2 (fun j : Fin 2 ↦ fourierHatReal (fun x ↦ gradient φ x j) ξ) := by rfl

@[simp] theorem fourierHatGrad_apply_coord (φ : Plane → ℝ) (ξ : Plane) (j : Fin 2) :
    fourierHatGrad φ ξ j = fourierHatReal (fun x ↦ gradient φ x j) ξ := by rfl

/-- Inverse angular-frequency Fourier transform
$\check{F}(x) = \int_{\mathbb{R}^2} e^{i \langle x, \xi \rangle} F(\xi)\,d\xi$. -/
def fourierInvHat (F : Plane → ℂ) (x : Plane) : ℂ :=
  𝓕⁻ F ((2 * Real.pi)⁻¹ • x)

theorem fourierInvHat_def (F : Plane → ℂ) :
    fourierInvHat F = fun x ↦ 𝓕⁻ F ((2 * Real.pi)⁻¹ • x) := by rfl

@[simp] theorem fourierInvHat_apply (F : Plane → ℂ) (x : Plane) :
    fourierInvHat F x = 𝓕⁻ F ((2 * Real.pi)⁻¹ • x) := by rfl

/-- Real part of the inverse angular-frequency Fourier transform, reconstructing real-valued
spatial fields from conjugate-symmetric Fourier profiles. -/
def fourierInvHatReal (F : Plane → ℂ) (x : Plane) : ℝ :=
  (fourierInvHat F x).re

theorem fourierInvHatReal_def (F : Plane → ℂ) :
    fourierInvHatReal F = fun x ↦ (fourierInvHat F x).re := by rfl

@[simp] theorem fourierInvHatReal_apply (F : Plane → ℂ) (x : Plane) :
    fourierInvHatReal F x = (fourierInvHat F x).re := by rfl

/-! ### Basic properties of `fourierHat` and `fourierInvHat` -/

theorem fourierHat_eq_integral (f : Plane → ℂ) (ξ : Plane) :
    fourierHat f ξ =
      ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ x : Plane, cexp (-(⟪x, ξ⟫_ℝ * I)) * f x := by
  rw [fourierHat_apply, ← TauCeti.integral_exp_smul_eq_fourier]
  simp [smul_eq_mul]

theorem fourierInvHat_eq_integral (F : Plane → ℂ) (x : Plane) :
    fourierInvHat F x = ∫ ξ : Plane, cexp (⟪x, ξ⟫_ℝ * I) * F ξ := by
  rw [fourierInvHat_apply, Real.fourierInv_eq']
  congr 1
  ext ξ
  have hinner : 2 * Real.pi * ⟪ξ, (2 * Real.pi)⁻¹ • x⟫_ℝ = ⟪x, ξ⟫_ℝ := by
    rw [inner_smul_right, real_inner_comm]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  rw [hinner]
  simp [smul_eq_mul]

theorem fourierHat_add {f g : Plane → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (ξ : Plane) : fourierHat (f + g) ξ = fourierHat f ξ + fourierHat g ξ := by
  rw [fourierHat_apply, fourierHat_apply, fourierHat_apply, hf.fourier_add hg,
    Pi.add_apply, mul_add]

theorem fourierHat_const_mul (c : ℂ) (f : Plane → ℂ) (ξ : Plane) :
    fourierHat (fun x ↦ c * f x) ξ = c * fourierHat f ξ := by
  have heq : (fun x : Plane ↦ c * f x) = c • f := rfl
  rw [fourierHat_apply, heq, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourierHat_apply]
  ring

theorem fourierInvHat_add {F G : Plane → ℂ} (hF : Integrable F volume)
    (hG : Integrable G volume) (x : Plane) :
    fourierInvHat (F + G) x = fourierInvHat F x + fourierInvHat G x := by
  rw [fourierInvHat_apply, fourierInvHat_apply, fourierInvHat_apply,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, hF.fourier_add hG, Pi.add_apply]

theorem fourierInvHat_const_mul (c : ℂ) (F : Plane → ℂ) (x : Plane) :
    fourierInvHat (fun ξ ↦ c * F ξ) x = c * fourierInvHat F x := by
  rw [fourierInvHat_apply, fourierInvHat_apply, Real.fourierInv_eq_fourier_comp_neg,
    Real.fourierInv_eq_fourier_comp_neg]
  change 𝓕 (c • (F ∘ Neg.neg)) ((2 * Real.pi)⁻¹ • x) =
    c * 𝓕 (F ∘ Neg.neg) ((2 * Real.pi)⁻¹ • x)
  rw [Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul]

theorem continuous_fourierHat {f : Plane → ℂ} (hf : Integrable f volume) :
    Continuous (fourierHat f) := by
  unfold fourierHat
  exact continuous_const.mul ((VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf).comp
    (continuous_const_smul (2 * Real.pi)⁻¹))

theorem continuous_fourierHatReal {f : Plane → ℝ} (hf : Integrable f volume) :
    Continuous (fourierHatReal f) :=
  continuous_fourierHat (Complex.ofRealCLM.integrable_comp hf)

theorem continuous_fourierInvHat {F : Plane → ℂ} (hF : Integrable F volume) :
    Continuous (fourierInvHat F) := by
  have h1 : Continuous (𝓕⁻ F) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hF.comp_neg
  exact h1.comp (continuous_const_smul (2 * Real.pi)⁻¹)

theorem norm_fourierInvHat_le {F : Plane → ℂ} (x : Plane) :
    ‖fourierInvHat F x‖ ≤ ∫ ξ : Plane, ‖F ξ‖ := by
  rw [fourierInvHat_eq_integral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext ξ
  have hnorm : ‖cexp (⟪x, ξ⟫_ℝ * I)‖ = 1 := by
    simp [mul_comm]
  rw [norm_mul, hnorm, one_mul]

private theorem integrable_comp_inv_smul_plane {E : Type*} [NormedAddCommGroup E]
    {g : Plane → E} {r : ℝ} (hr : r ≠ 0) (hg : Integrable g volume) :
    Integrable (fun x : Plane ↦ g (r⁻¹ • x)) volume :=
  (integrable_comp_smul_iff (volume : Measure Plane) g (inv_ne_zero hr)).mpr hg

/-- Fourier inversion for `fourierInvHat ∘ fourierHat` on continuous integrable functions with
integrable Fourier transform. -/
theorem fourierInvHat_fourierHat {f : Plane → ℂ} (hcont : Continuous f)
    (hf : Integrable f volume) (hhat : Integrable (fourierHat f) volume) (x : Plane) :
    fourierInvHat (fourierHat f) x = f x := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hF_int : Integrable (𝓕 f) volume := by
    have hcomp : Integrable (fun w : Plane ↦ fourierHat f (((2 * Real.pi)⁻¹)⁻¹ • w)) volume :=
      integrable_comp_inv_smul_plane (inv_ne_zero hpi_ne) hhat
    have hscale : (fun w : Plane ↦
        ((2 * Real.pi : ℂ) ^ 2) * fourierHat f (((2 * Real.pi)⁻¹)⁻¹ • w)) = 𝓕 f := by
      ext w
      have hsmul_eq : (2 * Real.pi)⁻¹ • ((2 * Real.pi)⁻¹)⁻¹ • w = w := by
        rw [inv_inv, smul_smul, inv_mul_cancel₀ hpi_ne, one_smul]
      rw [fourierHat_apply, hsmul_eq]
      have hpiC : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 hpi_ne
      rw [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul]
    rw [← hscale]
    exact hcomp.const_mul _
  calc
    fourierInvHat (fourierHat f) x
        = ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
            𝓕⁻ (fun ξ : Plane ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) ((2 * Real.pi)⁻¹ • x) := by
          simpa [fourierHat_def] using
            fourierInvHat_const_mul (((2 * Real.pi : ℂ) ^ 2)⁻¹)
              (fun ξ : Plane ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) x
    _ = 𝓕⁻ (𝓕 f) x := by
          rw [TauCeti.fourierInv_comp_smul]
          have hfin : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
          rw [hfin, inv_inv, smul_smul, mul_inv_cancel₀ hpi_ne, one_smul]
          have habs : |((2 * Real.pi)⁻¹ : ℝ) ^ 2|⁻¹ = (2 * Real.pi) ^ 2 := by
            rw [abs_of_pos (by positivity), inv_pow, inv_inv]
          rw [habs, Complex.real_smul]
          push_cast
          have hpiC : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := by
            exact_mod_cast pow_ne_zero 2 hpi_ne
          rw [← mul_assoc, inv_mul_cancel₀ hpiC, one_mul]
    _ = f x := congr_fun (hcont.fourierInv_fourier_eq hf hF_int) x

/-- Forward Fourier inversion `fourierHat (fourierInvHat F) = F` for continuous integrable
frequency profiles with integrable inverse Fourier transform. -/
theorem fourierHat_fourierInvHat {F : Plane → ℂ} (hcont : Continuous F)
    (hF : Integrable F volume) (hinv : Integrable (fourierInvHat F) volume) (ξ : Plane) :
    fourierHat (fourierInvHat F) ξ = F ξ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hF_int : Integrable (𝓕 F) volume := by
    have hcomp : Integrable (fun y : Plane ↦ fourierInvHat F (((2 * Real.pi)⁻¹)⁻¹ • y)) volume :=
      integrable_comp_inv_smul_plane (inv_ne_zero hpi_ne) hinv
    have heq : (fun y : Plane ↦ fourierInvHat F (((2 * Real.pi)⁻¹)⁻¹ • y)) = 𝓕⁻ F := by
      ext y
      have hsmul_eq : (2 * Real.pi)⁻¹ • ((2 * Real.pi)⁻¹)⁻¹ • y = y := by
        rw [inv_inv, smul_smul, inv_mul_cancel₀ hpi_ne, one_smul]
      rw [fourierInvHat_apply, hsmul_eq]
    rw [heq] at hcomp
    have hneg := hcomp.comp_neg
    have hneg_eq : (fun y : Plane ↦ 𝓕⁻ F (-y)) = 𝓕 F := by
      ext y
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rwa [hneg_eq] at hneg
  calc
    fourierHat (fourierInvHat F) ξ
        = ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
            𝓕 (fun x : Plane ↦ 𝓕⁻ F ((2 * Real.pi)⁻¹ • x)) ((2 * Real.pi)⁻¹ • ξ) := by rfl
    _ = 𝓕 (𝓕⁻ F) ξ := by
          rw [TauCeti.fourier_comp_smul]
          have hfin : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
          rw [hfin, inv_inv, smul_smul, mul_inv_cancel₀ hpi_ne, one_smul]
          have habs : |((2 * Real.pi)⁻¹ : ℝ) ^ 2|⁻¹ = (2 * Real.pi) ^ 2 := by
            rw [abs_of_pos (by positivity), inv_pow, inv_inv]
          rw [habs, Complex.real_smul]
          push_cast
          have hpiC : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := by
            exact_mod_cast pow_ne_zero 2 hpi_ne
          rw [← mul_assoc, inv_mul_cancel₀ hpiC, one_mul]
    _ = F ξ := congr_fun (hcont.fourier_fourierInv_eq hF hF_int) ξ

/-- Product-to-convolution identity for inverse angular Fourier transforms:
$\check{F}(x) \check{G}(x) = (F * G)^{\vee}(x)$ for $F, G \in L^1(\mathbb{R}^2)$. -/
theorem fourierInvHat_mul_eq_conv {F G : Plane → ℂ} (hF : Integrable F volume)
    (hG : Integrable G volume) (x : Plane) :
    fourierInvHat F x * fourierInvHat G x =
      fourierInvHat (fun ξ ↦ ∫ ν : Plane, F ν * G (ξ - ν)) x := by
  have h := Real.fourierInv_mul_convolution_eq hF hG ((2 * Real.pi)⁻¹ • x)
  have hconv : convolution F G (ContinuousLinearMap.mul ℂ ℂ) volume =
      fun ξ : Plane ↦ ∫ ν : Plane, F ν * G (ξ - ν) := by
    ext ξ
    simp [MeasureTheory.convolution]
  rw [fourierInvHat_apply, fourierInvHat_apply, ← h, hconv, fourierInvHat_apply]

/-- Plancherel identity in $L^2(\mathbb{R}^2)$ for `fourierInvHat`:
$\|\check{F}\|_{L^2(\mathbb{R}^2)} = 2\pi \|F\|_{L^2(\mathbb{R}^2)}$ when $F \in L^1 \cap L^2$. -/
theorem eLpNorm_fourierInvHat_two {F : Plane → ℂ} (hF₁ : Integrable F volume)
    (hF₂ : MemLp F 2 volume) :
    eLpNorm (fourierInvHat F) 2 volume =
      ENNReal.ofReal (2 * Real.pi) * eLpNorm F 2 volume := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hneg₁ : Integrable (F ∘ Neg.neg) volume := hF₁.comp_neg
  have hneg₂ : MemLp (F ∘ Neg.neg) 2 volume :=
    hF₂.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure Plane))
  have heq : fourierInvHat F = fun x : Plane ↦ 𝓕 (F ∘ Neg.neg) ((2 * Real.pi)⁻¹ • x) := by
    ext x
    rw [fourierInvHat_apply, Real.fourierInv_eq_fourier_comp_neg]
    rfl
  rw [heq, Measure.eLpNorm_comp_inv_smul (volume : Measure Plane) (𝓕 (F ∘ Neg.neg)) hpi.ne' 2]
  have hfin : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [hfin]
  have hexp : |2 * Real.pi| ^ (((2 : ℕ) : ℝ) / (2 : ℝ≥0∞).toReal) = 2 * Real.pi := by
    norm_num [abs_of_pos hpi]
  rw [hexp, hneg₁.eLpNorm_fourier_two_eq hneg₂]
  have hnorm_neg : eLpNorm (F ∘ Neg.neg) 2 volume = eLpNorm F 2 volume :=
    eLpNorm_comp_measurePreserving hF₂.aestronglyMeasurable
      (Measure.measurePreserving_neg (volume : Measure Plane))
  rw [hnorm_neg]

/-! ### Fourier multipliers of spatial derivatives -/

theorem fourierHat_fderiv_apply {f : Plane → ℂ} (hf : Integrable f volume)
    (hdf : Differentiable ℝ f) (hf' : Integrable (fderiv ℝ f) volume) (v ξ : Plane) :
    fourierHat (fun x ↦ fderiv ℝ f x v) ξ = (I * (⟪ξ, v⟫_ℝ : ℂ)) * fourierHat f ξ := by
  rw [fourierHat_apply, TauCeti.fourier_fderiv_apply hf hdf hf', fourierHat_apply]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinner : 2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • ξ, v⟫_ℝ = ⟪ξ, v⟫_ℝ := by
    rw [inner_smul_left]
    change 2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪ξ, v⟫_ℝ) = ⟪ξ, v⟫_ℝ
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  have h1 : (2 * ↑Real.pi * I * ↑⟪(2 * Real.pi)⁻¹ • ξ, v⟫_ℝ : ℂ) = I * ↑⟪ξ, v⟫_ℝ := by
    calc
      (2 * ↑Real.pi * I * ↑⟪(2 * Real.pi)⁻¹ • ξ, v⟫_ℝ : ℂ)
          = I * ↑(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • ξ, v⟫_ℝ) := by push_cast; ring
      _ = I * ↑⟪ξ, v⟫_ℝ := by rw [hinner]
  rw [smul_eq_mul, h1]
  ring

theorem fourierHatReal_partialX {φ : Plane → ℝ} (hφ : Integrable φ volume)
    (hdφ : Differentiable ℝ φ) (hφ' : Integrable (fderiv ℝ φ) volume) (ξ : Plane) :
    fourierHatReal (partialX φ) ξ = I * (ξ 0 : ℂ) * fourierHatReal φ ξ := by
  have hc : Integrable (fun x : Plane ↦ (φ x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hφ
  have hdc : Differentiable ℝ (fun x : Plane ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hdφ
  have hfc' : Integrable (fderiv ℝ (fun x : Plane ↦ (φ x : ℂ))) volume := by
    have heq : fderiv ℝ (fun x : Plane ↦ (φ x : ℂ)) =
        fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ φ x) := by
      ext x v
      have hx := (Complex.ofRealCLM.hasFDerivAt.comp x (hdφ x).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hx v
    rw [heq]
    exact (ContinuousLinearMap.compL ℝ Plane ℝ ℂ Complex.ofRealCLM).integrable_comp hφ'
  have hfun : (fun x : Plane ↦ ((partialX φ x : ℝ) : ℂ)) =
      fun x ↦ fderiv ℝ (fun y : Plane ↦ (φ y : ℂ)) x e1Plane := by
    ext x
    have hx := (Complex.ofRealCLM.hasFDerivAt.comp x (hdφ x).hasFDerivAt).fderiv
    exact (DFunLike.congr_fun hx e1Plane).symm
  rw [fourierHatReal_apply, hfun, fourierHat_fderiv_apply hc hdc hfc', fourierHatReal_apply]
  have hinner : ⟪ξ, e1Plane⟫_ℝ = ξ 0 := by simp [e1Plane, EuclideanSpace.inner_single_right]
  rw [hinner, mul_assoc]

theorem fourierHatReal_partialY {φ : Plane → ℝ} (hφ : Integrable φ volume)
    (hdφ : Differentiable ℝ φ) (hφ' : Integrable (fderiv ℝ φ) volume) (ξ : Plane) :
    fourierHatReal (partialY φ) ξ = I * (ξ 1 : ℂ) * fourierHatReal φ ξ := by
  have hc : Integrable (fun x : Plane ↦ (φ x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hφ
  have hdc : Differentiable ℝ (fun x : Plane ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hdφ
  have hfc' : Integrable (fderiv ℝ (fun x : Plane ↦ (φ x : ℂ))) volume := by
    have heq : fderiv ℝ (fun x : Plane ↦ (φ x : ℂ)) =
        fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ φ x) := by
      ext x v
      have hx := (Complex.ofRealCLM.hasFDerivAt.comp x (hdφ x).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hx v
    rw [heq]
    exact (ContinuousLinearMap.compL ℝ Plane ℝ ℂ Complex.ofRealCLM).integrable_comp hφ'
  have hfun : (fun x : Plane ↦ ((partialY φ x : ℝ) : ℂ)) =
      fun x ↦ fderiv ℝ (fun y : Plane ↦ (φ y : ℂ)) x e2Plane := by
    ext x
    have hx := (Complex.ofRealCLM.hasFDerivAt.comp x (hdφ x).hasFDerivAt).fderiv
    exact (DFunLike.congr_fun hx e2Plane).symm
  rw [fourierHatReal_apply, hfun, fourierHat_fderiv_apply hc hdc hfc', fourierHatReal_apply]
  have hinner : ⟪ξ, e2Plane⟫_ℝ = ξ 1 := by simp [e2Plane, EuclideanSpace.inner_single_right]
  rw [hinner, mul_assoc]

/-- Exact Euclidean norm identity
$\|\widehat{\nabla \varphi}(\xi)\| = \|\xi\| \, |\hat{\varphi}(\xi)|$. -/
theorem norm_fourierHatGrad_eq {φ : Plane → ℝ} (hφ : Integrable φ volume)
    (hdφ : Differentiable ℝ φ) (hφ' : Integrable (fderiv ℝ φ) volume) (ξ : Plane) :
    ‖fourierHatGrad φ ξ‖ = ‖ξ‖ * ‖fourierHatReal φ ξ‖ := by
  have h0 : fourierHatGrad φ ξ 0 = I * (ξ 0 : ℂ) * fourierHatReal φ ξ := by
    rw [fourierHatGrad_apply_coord]
    have hfun : (fun x ↦ gradient φ x 0) = partialX φ := funext (gradient_coord_zero φ)
    rw [hfun, fourierHatReal_partialX hφ hdφ hφ']
  have h1 : fourierHatGrad φ ξ 1 = I * (ξ 1 : ℂ) * fourierHatReal φ ξ := by
    rw [fourierHatGrad_apply_coord]
    have hfun : (fun x ↦ gradient φ x 1) = partialY φ := funext (gradient_coord_one φ)
    rw [hfun, fourierHatReal_partialY hφ hdφ hφ']
  have hsq : ‖fourierHatGrad φ ξ‖ ^ 2 = (‖ξ‖ * ‖fourierHatReal φ ξ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1, mul_pow, plane_norm_sq]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Fourier multiplier of the coordinate divergence on $\mathbb{R}^2$:
$\widehat{\nabla \cdot F}(\xi) = i \xi_0 \widehat{F_0}(\xi) + i \xi_1 \widehat{F_1}(\xi)$. -/
theorem fourierHatReal_fderivDivergence {F : Plane → Plane}
    (hF0 : Integrable (fun x ↦ F x 0) volume) (hF1 : Integrable (fun x ↦ F x 1) volume)
    (hd0 : Differentiable ℝ (fun x ↦ F x 0)) (hd1 : Differentiable ℝ (fun x ↦ F x 1))
    (hf0' : Integrable (fderiv ℝ (fun x ↦ F x 0)) volume)
    (hf1' : Integrable (fderiv ℝ (fun x ↦ F x 1)) volume) (ξ : Plane) :
    fourierHatReal (fderivDivergence F) ξ =
      I * (ξ 0 : ℂ) * fourierHatReal (fun x ↦ F x 0) ξ +
        I * (ξ 1 : ℂ) * fourierHatReal (fun x ↦ F x 1) ξ := by
  have hdiv : fderivDivergence F = partialX (fun x ↦ F x 0) + partialY (fun x ↦ F x 1) := by
    ext x
    rw [fderivDivergence_apply, Fin.sum_univ_two, Pi.add_apply, partialX_apply, partialY_apply,
      e1Plane, e2Plane]
  have hp0 : Integrable (partialX (fun x ↦ F x 0)) volume :=
    (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp hf0'
  have hp1 : Integrable (partialY (fun x ↦ F x 1)) volume :=
    (ContinuousLinearMap.apply ℝ ℝ e2Plane).integrable_comp hf1'
  let g0 : Plane → ℂ := fun x ↦ ((partialX (fun y ↦ F y 0) x : ℝ) : ℂ)
  let g1 : Plane → ℂ := fun x ↦ ((partialY (fun y ↦ F y 1) x : ℝ) : ℂ)
  have hg0 : Integrable g0 volume := Complex.ofRealCLM.integrable_comp hp0
  have hg1 : Integrable g1 volume := Complex.ofRealCLM.integrable_comp hp1
  have hcast : (fun x : Plane ↦ (((partialX (fun y ↦ F y 0) +
      partialY (fun y ↦ F y 1)) x : ℝ) : ℂ)) = g0 + g1 := by
    ext x
    exact Complex.ofReal_add (partialX (fun y ↦ F y 0) x) (partialY (fun y ↦ F y 1) x)
  rw [hdiv, fourierHatReal_apply, hcast, fourierHat_add hg0 hg1]
  change fourierHatReal (partialX (fun y ↦ F y 0)) ξ +
      fourierHatReal (partialY (fun y ↦ F y 1)) ξ = _
  rw [fourierHatReal_partialX hF0 hd0 hf0', fourierHatReal_partialY hF1 hd1 hf1']

/-! ### Generalized Hughes Mean-Field Games PDE systems -/

/-- Pedestrian saturation speed factor $f(\rho) = \rho_m - \rho$. -/
def saturation (ρm ρ : ℝ) : ℝ := ρm - ρ

theorem saturation_def (ρm ρ : ℝ) : saturation ρm ρ = ρm - ρ := by rfl

@[simp] theorem saturation_apply (ρm ρ : ℝ) : saturation ρm ρ = ρm - ρ := by rfl

/-- Non-separable Generalized Hughes Hamiltonian
$\mathcal{H}(\rho, p) = \frac{1}{2} f(\rho)^\beta \|p\|^2 - \frac{1}{2} f(\rho)^{2 - \beta}$
for parameter $\beta \in [0, 2]$. -/
def ghHamiltonian (ρm β ρ : ℝ) (p : Plane) : ℝ :=
  (1 / 2) * saturation ρm ρ ^ β * ‖p‖ ^ 2 - (1 / 2) * saturation ρm ρ ^ (2 - β)

theorem ghHamiltonian_def (ρm β ρ : ℝ) (p : Plane) :
    ghHamiltonian ρm β ρ p =
      (1 / 2) * saturation ρm ρ ^ β * ‖p‖ ^ 2 - (1 / 2) * saturation ρm ρ ^ (2 - β) := by rfl

@[simp] theorem ghHamiltonian_beta_two (ρm ρ : ℝ) (p : Plane) :
    ghHamiltonian ρm 2 ρ p = (1 / 2) * saturation ρm ρ ^ 2 * ‖p‖ ^ 2 - 1 / 2 := by
  simp [ghHamiltonian, sub_self, Real.rpow_zero]

/-- Classical solution predicate on $\mathbb{R}^2 \times [0, T]$ for the Generalized Hughes
Mean-Field Games system with congestion-avoidance parameter $\beta = 2$ and viscosity $\sigma$. -/
structure IsGHSystemSol (ρm σ T : ℝ) (ρ₀ φT : Plane → ℝ) (ρ φ : Plane → ℝ → ℝ) : Prop where
  /-- Spatial $C^2$ regularity of the density $\rho(\cdot, t)$ on $(0, T)$. -/
  contDiff_ρ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ ρ x t)
  /-- Spatial $C^2$ regularity of the potential $\phi(\cdot, t)$ on $(0, T)$. -/
  contDiff_φ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)
  /-- Spatial differentiability of $\phi(\cdot, t)$ on the closed interval $[0, T]$. -/
  diff_φ : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ φ x t)
  /-- Continuity of $\rho(x, \cdot)$ on $[0, T]$. -/
  cont_t_ρ : ∀ x : Plane, ContinuousOn (ρ x) (Icc 0 T)
  /-- Continuity of $\phi(x, \cdot)$ on $[0, T]$. -/
  cont_t_φ : ∀ x : Plane, ContinuousOn (φ x) (Icc 0 T)
  /-- Time differentiability of $\rho(x, \cdot)$ on $(0, T)$. -/
  diff_t_ρ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (ρ x) t
  /-- Time differentiability of $\phi(x, \cdot)$ on $(0, T)$. -/
  diff_t_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (φ x) t
  /-- Forward Kolmogorov density evolution equation on $\mathbb{R}^2 \times (0, T)$. -/
  eq_ρ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (ρ x) t -
      fderivDivergence
        (fun y ↦ (ρ y t * saturation ρm (ρ y t) ^ 2) • gradient (fun z ↦ φ z t) y) x -
      σ * (Δ fun y ↦ ρ y t) x = 0
  /-- Backward Hamilton-Jacobi-Bellman equation on $\mathbb{R}^2 \times (0, T)$. -/
  eq_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (φ x) t - (1 / 2) * saturation ρm (ρ x t) ^ 2 * ‖gradient (fun y ↦ φ y t) x‖ ^ 2 +
      σ * (Δ fun y ↦ φ y t) x + 1 / 2 = 0
  /-- Initial density condition at $t = 0$. -/
  init_ρ : ∀ x : Plane, ρ x 0 = ρ₀ x
  /-- Terminal potential condition at $t = T$. -/
  term_φ : ∀ x : Plane, φ x T = φT x

/-- Classical solution predicate on $\mathbb{R}^2 \times [0, T]$ for the Generalized Hughes
Mean-Field Games system with concentration parameter $\beta = 0$ and viscosity $\sigma$. -/
structure IsGHBetaZeroSol (ρm σ T : ℝ) (ρ₀ φT : Plane → ℝ) (ρ φ : Plane → ℝ → ℝ) : Prop where
  /-- Spatial $C^2$ regularity of the density $\rho(\cdot, t)$ on $(0, T)$. -/
  contDiff_ρ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ ρ x t)
  /-- Spatial $C^2$ regularity of the potential $\phi(\cdot, t)$ on $(0, T)$. -/
  contDiff_φ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)
  /-- Spatial differentiability of $\phi(\cdot, t)$ on the closed interval $[0, T]$. -/
  diff_φ : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ φ x t)
  /-- Continuity of $\rho(x, \cdot)$ on $[0, T]$. -/
  cont_t_ρ : ∀ x : Plane, ContinuousOn (ρ x) (Icc 0 T)
  /-- Continuity of $\phi(x, \cdot)$ on $[0, T]$. -/
  cont_t_φ : ∀ x : Plane, ContinuousOn (φ x) (Icc 0 T)
  /-- Time differentiability of $\rho(x, \cdot)$ on $(0, T)$. -/
  diff_t_ρ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (ρ x) t
  /-- Time differentiability of $\phi(x, \cdot)$ on $(0, T)$. -/
  diff_t_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (φ x) t
  /-- Forward density evolution equation
  $\partial_t \rho - \nabla \cdot (\rho \nabla \phi) - \sigma \Delta \rho = 0$. -/
  eq_ρ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (ρ x) t -
      fderivDivergence (fun y ↦ ρ y t • gradient (fun z ↦ φ z t) y) x -
      σ * (Δ fun y ↦ ρ y t) x = 0
  /-- Backward HJB equation
  $\partial_t \phi - \frac{1}{2}\|\nabla \phi\|^2 + \sigma \Delta \phi +
  \frac{1}{2} f(\rho)^2 = 0$. -/
  eq_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (φ x) t - (1 / 2) * ‖gradient (fun y ↦ φ y t) x‖ ^ 2 +
      σ * (Δ fun y ↦ φ y t) x + (1 / 2) * saturation ρm (ρ x t) ^ 2 = 0
  /-- Initial density condition at $t = 0$. -/
  init_ρ : ∀ x : Plane, ρ x 0 = ρ₀ x
  /-- Terminal potential condition at $t = T$. -/
  term_φ : ∀ x : Plane, φ x T = φT x

/-! ### Perturbation nonlinearities and forward-backward PDE systems -/

/-- Nonlinear divergence-form perturbation operator $\mathrm{NL}_1(\psi, \varphi)$ in the density
perturbation equation around $(\bar{\rho}, x / f(\bar{\rho}))$. -/
def nl1 (ρm ρbar : ℝ) (ψ φ : Plane → ℝ) (x : Plane) : ℝ :=
  (ρbar / saturation ρm ρbar - 2) * partialX (fun y ↦ ψ y ^ 2) x +
    (1 / saturation ρm ρbar) * partialX (fun y ↦ ψ y ^ 3) x +
    fderivDivergence
      (fun y ↦
        (ψ y * saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * (ρbar + ψ y) * ψ y +
          (ρbar + ψ y) * ψ y ^ 2) • gradient φ y)
      x

theorem nl1_def (ρm ρbar : ℝ) (ψ φ : Plane → ℝ) :
    nl1 ρm ρbar ψ φ = fun x ↦
      (ρbar / saturation ρm ρbar - 2) * partialX (fun y ↦ ψ y ^ 2) x +
        (1 / saturation ρm ρbar) * partialX (fun y ↦ ψ y ^ 3) x +
        fderivDivergence
          (fun y ↦
            (ψ y * saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * (ρbar + ψ y) * ψ y +
              (ρbar + ψ y) * ψ y ^ 2) • gradient φ y)
          x := by rfl

/-- Nonlinear Hamilton-Jacobi perturbation operator $\mathrm{NL}_2(\psi, \varphi)$ in the potential
perturbation equation around $(\bar{\rho}, x / f(\bar{\rho}))$. -/
def nl2 (ρm ρbar : ℝ) (ψ φ : Plane → ℝ) (x : Plane) : ℝ :=
  (1 / 2) * saturation ρm ρbar ^ 2 * ‖gradient φ x‖ ^ 2 +
    (1 / 2) * (ψ x ^ 2 - 2 * saturation ρm ρbar * ψ x) * ‖gradient φ x‖ ^ 2 +
    (1 / (2 * saturation ρm ρbar)) * ψ x ^ 2 +
    partialX φ x * ((1 / saturation ρm ρbar) * ψ x ^ 2 - 2 * ψ x)

theorem nl2_def (ρm ρbar : ℝ) (ψ φ : Plane → ℝ) :
    nl2 ρm ρbar ψ φ = fun x ↦
      (1 / 2) * saturation ρm ρbar ^ 2 * ‖gradient φ x‖ ^ 2 +
        (1 / 2) * (ψ x ^ 2 - 2 * saturation ρm ρbar * ψ x) * ‖gradient φ x‖ ^ 2 +
        (1 / (2 * saturation ρm ρbar)) * ψ x ^ 2 +
        partialX φ x * ((1 / saturation ρm ρbar) * ψ x ^ 2 - 2 * ψ x) := by rfl

/-- Classical solution predicate on $\mathbb{R}^2 \times [0, T]$ for the nonlinear perturbation
system with viscosity $\sigma \ge 0$ (including the inviscid case $\sigma = 0$). -/
structure IsPerturbationSol (ρm ρbar σ T : ℝ) (ψ₀ φT : Plane → ℝ) (ψ φ : Plane → ℝ → ℝ) :
    Prop where
  /-- Spatial $C^2$ regularity of $\psi(\cdot, t)$ on $(0, T)$. -/
  contDiff_ψ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ ψ x t)
  /-- Spatial $C^2$ regularity of $\varphi(\cdot, t)$ on $(0, T)$. -/
  contDiff_φ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)
  /-- Spatial differentiability of $\varphi(\cdot, t)$ on the closed interval $[0, T]$. -/
  diff_φ : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ φ x t)
  /-- Continuity of $\psi(x, \cdot)$ on $[0, T]$. -/
  cont_t_ψ : ∀ x : Plane, ContinuousOn (ψ x) (Icc 0 T)
  /-- Continuity of $\varphi(x, \cdot)$ on $[0, T]$. -/
  cont_t_φ : ∀ x : Plane, ContinuousOn (φ x) (Icc 0 T)
  /-- Time differentiability of $\psi(x, \cdot)$ on $(0, T)$. -/
  diff_t_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (ψ x) t
  /-- Time differentiability of $\varphi(x, \cdot)$ on $(0, T)$. -/
  diff_t_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (φ x) t
  /-- Nonlinear density perturbation PDE on $\mathbb{R}^2 \times (0, T)$. -/
  eq_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (ψ x) t =
      (saturation ρm ρbar - 2 * ρbar) * partialX (fun y ↦ ψ y t) x +
        ρbar * saturation ρm ρbar ^ 2 * (Δ fun y ↦ φ y t) x +
        σ * (Δ fun y ↦ ψ y t) x +
        nl1 ρm ρbar (fun y ↦ ψ y t) (fun y ↦ φ y t) x
  /-- Nonlinear potential perturbation PDE on $\mathbb{R}^2 \times (0, T)$. -/
  eq_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (φ x) t =
      saturation ρm ρbar * partialX (fun y ↦ φ y t) x -
        (1 / saturation ρm ρbar) * ψ x t -
        σ * (Δ fun y ↦ φ y t) x +
        nl2 ρm ρbar (fun y ↦ ψ y t) (fun y ↦ φ y t) x
  /-- Initial condition $\psi(\cdot, 0) = \psi_0$. -/
  init_ψ : ∀ x : Plane, ψ x 0 = ψ₀ x
  /-- Terminal condition $\varphi(\cdot, T) = \varphi_T$. -/
  term_φ : ∀ x : Plane, φ x T = φT x

/-- Classical solution predicate on $\mathbb{R}^2 \times [0, T]$ for the linearized inviscid
perturbation system ($\beta = 2$, $\sigma = 0$). -/
structure IsLinearInviscidSol (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) (ψ φ : Plane → ℝ → ℝ) :
    Prop where
  /-- Spatial $C^2$ regularity of $\psi(\cdot, t)$ on $(0, T)$. -/
  contDiff_ψ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ ψ x t)
  /-- Spatial $C^2$ regularity of $\varphi(\cdot, t)$ on $(0, T)$. -/
  contDiff_φ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)
  /-- Spatial differentiability of $\varphi(\cdot, t)$ on $[0, T]$. -/
  diff_φ : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ φ x t)
  /-- Continuity of $\psi(x, \cdot)$ on $[0, T]$. -/
  cont_t_ψ : ∀ x : Plane, ContinuousOn (ψ x) (Icc 0 T)
  /-- Continuity of $\varphi(x, \cdot)$ on $[0, T]$. -/
  cont_t_φ : ∀ x : Plane, ContinuousOn (φ x) (Icc 0 T)
  /-- Time differentiability of $\psi(x, \cdot)$ on $(0, T)$. -/
  diff_t_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (ψ x) t
  /-- Time differentiability of $\varphi(x, \cdot)$ on $(0, T)$. -/
  diff_t_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (φ x) t
  /-- Linearized density evolution equation
  $\partial_t \psi = (f(\bar{\rho}) - 2\bar{\rho}) \partial_x \psi +
  \bar{\rho} f(\bar{\rho})^2 \Delta \varphi$. -/
  eq_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (ψ x) t =
      (saturation ρm ρbar - 2 * ρbar) * partialX (fun y ↦ ψ y t) x +
        ρbar * saturation ρm ρbar ^ 2 * (Δ fun y ↦ φ y t) x
  /-- Linearized potential equation
  $\partial_t \varphi = f(\bar{\rho}) \partial_x \varphi - \psi / f(\bar{\rho})$. -/
  eq_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (φ x) t =
      saturation ρm ρbar * partialX (fun y ↦ φ y t) x -
        (1 / saturation ρm ρbar) * ψ x t
  /-- Initial condition $\psi(\cdot, 0) = \psi_0$. -/
  init_ψ : ∀ x : Plane, ψ x 0 = ψ₀ x
  /-- Terminal condition $\varphi(\cdot, T) = \varphi_T$. -/
  term_φ : ∀ x : Plane, φ x T = φT x

/-- Classical solution predicate on $\mathbb{R}^2 \times [0, T]$ for the linearized inviscid
system in the high-density attraction case $\beta = 0$ around $(\bar{\rho}, x f(\bar{\rho}))$. -/
structure IsLinearBetaZeroSol (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) (ψ φ : Plane → ℝ → ℝ) :
    Prop where
  /-- Spatial $C^2$ regularity of $\psi(\cdot, t)$ on $(0, T)$. -/
  contDiff_ψ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ ψ x t)
  /-- Spatial $C^2$ regularity of $\varphi(\cdot, t)$ on $(0, T)$. -/
  contDiff_φ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)
  /-- Spatial differentiability of $\varphi(\cdot, t)$ on $[0, T]$. -/
  diff_φ : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ φ x t)
  /-- Continuity of $\psi(x, \cdot)$ on $[0, T]$. -/
  cont_t_ψ : ∀ x : Plane, ContinuousOn (ψ x) (Icc 0 T)
  /-- Continuity of $\varphi(x, \cdot)$ on $[0, T]$. -/
  cont_t_φ : ∀ x : Plane, ContinuousOn (φ x) (Icc 0 T)
  /-- Time differentiability of $\psi(x, \cdot)$ on $(0, T)$. -/
  diff_t_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (ψ x) t
  /-- Time differentiability of $\varphi(x, \cdot)$ on $(0, T)$. -/
  diff_t_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (φ x) t
  /-- Linearized $\beta = 0$ density equation
  $\partial_t \psi - f(\bar{\rho}) \partial_x \psi - \bar{\rho} \Delta \varphi = 0$. -/
  eq_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (ψ x) t - saturation ρm ρbar * partialX (fun y ↦ ψ y t) x -
      ρbar * (Δ fun y ↦ φ y t) x = 0
  /-- Linearized $\beta = 0$ potential equation
  $\partial_t \varphi - f(\bar{\rho}) \partial_x \varphi - f(\bar{\rho}) \psi = 0$. -/
  eq_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (φ x) t - saturation ρm ρbar * partialX (fun y ↦ φ y t) x -
      saturation ρm ρbar * ψ x t = 0
  /-- Initial condition $\psi(\cdot, 0) = \psi_0$. -/
  init_ψ : ∀ x : Plane, ψ x 0 = ψ₀ x
  /-- Terminal condition $\varphi(\cdot, T) = \varphi_T$. -/
  term_φ : ∀ x : Plane, φ x T = φT x

/-! ### Forward-backward weighted $L^\infty$ Fourier norms -/

/-- Forward-backward exponential Fourier decay weight
$w_{c, T}(\xi, t) = e^{-c \|\xi\| t} + e^{-c \|\xi\| (T - t)}$. -/
def fbDecayWeight (c T : ℝ) (ξ : Plane) (t : ℝ) : ℝ :=
  Real.exp (-c * ‖ξ‖ * t) + Real.exp (-c * ‖ξ‖ * (T - t))

theorem fbDecayWeight_def (c T : ℝ) (ξ : Plane) (t : ℝ) :
    fbDecayWeight c T ξ t =
      Real.exp (-c * ‖ξ‖ * t) + Real.exp (-c * ‖ξ‖ * (T - t)) := by rfl

@[simp] theorem fbDecayWeight_pos (c T : ℝ) (ξ : Plane) (t : ℝ) :
    0 < fbDecayWeight c T ξ t :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem fbDecayWeight_nonneg (c T : ℝ) (ξ : Plane) (t : ℝ) :
    0 ≤ fbDecayWeight c T ξ t :=
  (fbDecayWeight_pos c T ξ t).le

theorem fbDecayWeight_le_two {c T : ℝ} (hc : 0 ≤ c) (ξ : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
    fbDecayWeight c T ξ t ≤ 2 := by
  have hcξ : -c * ‖ξ‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (norm_nonneg _)
  have h1 : -c * ‖ξ‖ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcξ ht.1
  have h2 : -c * ‖ξ‖ * (T - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcξ (sub_nonneg.mpr ht.2)
  linarith [Real.exp_le_one_iff.mpr h1, Real.exp_le_one_iff.mpr h2, fbDecayWeight_def c T ξ t]

/-- Extended-real weighted $L^\infty(\mathbb{R}^2)$ Fourier norm on $[0, T]$:
$\|\hat{f}\|_k = \sup_{t \in [0, T]}
\left\| \frac{(1 + \|\xi\|)^k \hat{f}(\xi, t)}{e^{-c \|\xi\| t} + e^{-c \|\xi\| (T - t)}}
\right\|_{L^\infty(\mathbb{R}^2)}$. -/
def weightedFourierENorm (c T : ℝ) (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → ℝ → E) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (0 : ℝ) T,
    eLpNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) ∞ volume

theorem weightedFourierENorm_def (c T : ℝ) (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Plane → ℝ → E) :
    weightedFourierENorm c T k F =
      ⨆ t ∈ Icc (0 : ℝ) T,
        eLpNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ k / fbDecayWeight c T ξ t) • F ξ t) ∞ volume := by
  rfl

/-- Real-valued weighted $L^\infty(\mathbb{R}^2)$ Fourier norm $\|\hat{f}\|_k$ (for profiles with
`weightedFourierENorm c T k F < ⊤`). -/
def weightedFourierNorm (c T : ℝ) (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → ℝ → E) : ℝ :=
  (weightedFourierENorm c T k F).toReal

theorem weightedFourierNorm_def (c T : ℝ) (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Plane → ℝ → E) :
    weightedFourierNorm c T k F = (weightedFourierENorm c T k F).toReal := by rfl

@[simp] theorem weightedFourierNorm_nonneg (c T : ℝ) (k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Plane → ℝ → E) :
    0 ≤ weightedFourierNorm c T k F := ENNReal.toReal_nonneg

end Papers.arxiv_2310_06449
