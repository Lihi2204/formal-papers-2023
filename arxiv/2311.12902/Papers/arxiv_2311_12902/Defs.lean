module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanle Zhao, Yue Sun, Tielin Zhang, Bo Xu,
   "Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant
   Attention in Fourier Neural Operators", arXiv:2311.12902 (v2),
   https://arxiv.org/abs/2311.12902v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Definitions for Attentive Equivariant Fourier Neural Operators (`arXiv:2311.12902v2`)

Core definitions for the Attentive Equivariant Fourier Neural Operator (AE-FNO) framework of
Zhao, Sun, Zhang, and Xu (`arXiv:2311.12902v2`), built on canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib`:

1. **Group and translation actions** on `EuclideanSpace ℝ (Fin d)` (`transAct`, `orthEquiv`,
   `orthAct`, `affineAct`, corresponding to `main.tex:294-296, 329` and `appendix.tex:138`).
2. **Kernel integral operators, Fourier neural operator layers, and low-frequency truncation**
   (`kernelIntegralOp`, `convKernelIntegralOp`, `lowFreqMask`, `truncatedFourierMultiplier`,
   `fourierLayer`, `attentiveFourierLayer`, `fourierSeries1D`, corresponding to
   `main.tex:248-286, 332-335`).
3. **Continuous and multi-channel attentive convolution and factorized spatial-channel
   attention** (`attentiveConv`, `attentiveConvMulti`, `factorizedAttentiveConv`, corresponding
   to `main.tex:308, 323` and `appendix.tex:109`).
4. **Discrete 2D multi-channel circular convolution, pooling, CBAM channel/spatial attention,
   GELU activation, and hierarchical downsampling/upsampling** (`gelu`, `gridShift2D`,
   `conv2DCirc`, `gap2D`, `channelAttention2D`, `spatialAttention2D`, `cbamAttentionBlock`,
   `convResidualFourierBlock2D`, `maxPool2D`, `bilinearInterp2D`, `concatChannels2D`,
   `downsample2D`, `upsample2D`, `pointwiseMLP2D`, corresponding to `main.tex:350-403`,
   `appendix.tex:172-225`, and `figures/fig2.pdf`).
5. **Normalized MSE metric and benchmark PDE predicates** (`normalizedMSE`,
   `IsClassicalEllipticDarcyOn`, `trigMultiscaleCoeff`, `twoPhaseCoeff`,
   `IsClassicalVorticityNS2D`, `IsClassicalElastodynamicsOn`, `IsClassicalPipeFlowOn`,
   corresponding to `main.tex:408, 422-430, 442-498` and `appendix.tex:13-60`).

## Main declarations

* `transAct`, `orthEquiv`, `orthAct`, `affineAct`
* `kernelIntegralOp`, `convKernelIntegralOp`, `lowFreqMask`, `truncatedFourierMultiplier`,
  `fourierLayer`, `attentiveFourierLayer`, `fourierSeries1D`
* `attentiveConv`, `attentiveConvMulti`, `factorizedAttentiveConv`
* `gelu`, `gridShift2D`, `conv2DCirc`, `gap2D`, `channelAttention2D`, `spatialAttention2D`,
  `cbamAttentionBlock`, `convResidualFourierBlock2D`, `maxPool2D`, `bilinearInterp2D`,
  `concatChannels2D`, `downsample2D`, `upsample2D`, `pointwiseMLP2D`
* `normalizedMSE`, `IsClassicalEllipticDarcyOn`, `trigMultiscaleCoeff`, `twoPhaseCoeff`,
  `IsClassicalVorticityNS2D`, `IsClassicalElastodynamicsOn`, `IsClassicalPipeFlowOn`

## Source correspondence

* `main.tex:248-286` (Equations (1)-(3) and spectral truncation): `kernelIntegralOp`,
  `convKernelIntegralOp`, `lowFreqMask`, `truncatedFourierMultiplier`, `fourierLayer`,
  `fourierSeries1D`.
* `main.tex:294-335` and `appendix.tex:107-160` (Equations (4)-(8), (18), (21)): `transAct`,
  `orthEquiv`, `orthAct`, `affineAct`, `attentiveConv`, `attentiveConvMulti`,
  `factorizedAttentiveConv`, `attentiveFourierLayer`.
* `main.tex:350-410`, `appendix.tex:172-225`, and `figures/fig2.pdf` (Equations (9)-(11),
  (22)-(23), Table 6): `gelu`, `gridShift2D`, `conv2DCirc`, `gap2D`, `channelAttention2D`,
  `spatialAttention2D`, `cbamAttentionBlock`, `convResidualFourierBlock2D`, `maxPool2D`,
  `bilinearInterp2D`, `concatChannels2D`, `downsample2D`, `upsample2D`, `pointwiseMLP2D`,
  `normalizedMSE`.
* `main.tex:422-498` and `appendix.tex:13-60` (Equations (12)-(16) and benchmark PDEs):
  `IsClassicalEllipticDarcyOn`, `trigMultiscaleCoeff`, `twoPhaseCoeff`,
  `IsClassicalVorticityNS2D`, `IsClassicalElastodynamicsOn`, `IsClassicalPipeFlowOn`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for discrepancies in
source theorem/appendix statements proved in `AttentiveConvolution.lean` and
`FourierEquivariance.lean`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace Matrix

namespace Papers.arxiv_2311_12902

/-! ### Group and Translation Actions on Euclidean Space -/

section GroupActions

variable {d : ℕ} {α : Type*}

/-- Left translation action `(transAct y f) x = f (x - y)` on `EuclideanSpace ℝ (Fin d)`. -/
def transAct (y : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → α)
    (x : EuclideanSpace ℝ (Fin d)) : α :=
  f (x - y)

/-- Definitional unfolding of `transAct`. -/
theorem transAct_def (y : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → α) :
    transAct y f = fun x ↦ f (x - y) := by rfl

/-- Pointwise evaluation of `transAct`. -/
@[simp, grind =]
theorem transAct_apply (y : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → α)
    (x : EuclideanSpace ℝ (Fin d)) :
    transAct y f x = f (x - y) := by rfl

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin d)` induced by an orthogonal matrix
`O ∈ O(d)`. -/
def orthEquiv (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv O

/-- Definitional unfolding of `orthEquiv`. -/
theorem orthEquiv_def (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthEquiv O = Matrix.UnitaryGroup.toLinearIsometryEquiv O := by rfl

/-- Pointwise evaluation of `orthEquiv`. -/
@[simp, grind =]
theorem orthEquiv_apply (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthEquiv O x = Matrix.UnitaryGroup.toLinearIsometryEquiv O x := by rfl

/-- Left orthogonal group action `(orthAct O f) x = f (O⁻¹ x)` on `EuclideanSpace ℝ (Fin d)`
for `O ∈ O(d)`. -/
def orthAct (O : Matrix.orthogonalGroup (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → α)
    (x : EuclideanSpace ℝ (Fin d)) : α :=
  f (orthEquiv O⁻¹ x)

/-- Definitional unfolding of `orthAct`. -/
theorem orthAct_def (O : Matrix.orthogonalGroup (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → α) :
    orthAct O f = fun x ↦ f (orthEquiv O⁻¹ x) := by rfl

/-- Pointwise evaluation of `orthAct`. -/
@[simp, grind =]
theorem orthAct_apply (O : Matrix.orthogonalGroup (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → α)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthAct O f x = f (orthEquiv O⁻¹ x) := by rfl

/-- Affine coordinate pullback `(affineAct A b f) x = f (A x + b)` on `EuclideanSpace ℝ (Fin d)`. -/
def affineAct (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → α) (x : EuclideanSpace ℝ (Fin d)) : α :=
  f (A.toEuclideanLin x + b)

/-- Definitional unfolding of `affineAct`. -/
theorem affineAct_def (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → α) :
    affineAct A b f = fun x ↦ f (A.toEuclideanLin x + b) := by rfl

/-- Pointwise evaluation of `affineAct`. -/
@[simp, grind =]
theorem affineAct_apply (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → α) (x : EuclideanSpace ℝ (Fin d)) :
    affineAct A b f x = f (A.toEuclideanLin x + b) := by rfl

end GroupActions

/-! ### Kernel Integral Operators, FNO Layers, and Spectral Truncation -/

section KernelAndFourierLayers

variable {d : ℕ}

/-- Kernel integral operator `[kernelIntegralOp k a] x = ∫ y, k x y * a y` on
`EuclideanSpace ℝ (Fin d)` (`main.tex:248`, Eq. (1)). -/
def kernelIntegralOp (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin d), k x y * a y

/-- Definitional unfolding of `kernelIntegralOp`. -/
theorem kernelIntegralOp_def (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    kernelIntegralOp k a = fun x ↦ ∫ y : EuclideanSpace ℝ (Fin d), k x y * a y := by rfl

/-- Pointwise evaluation of `kernelIntegralOp`. -/
@[simp, grind =]
theorem kernelIntegralOp_apply (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelIntegralOp k a x = ∫ y : EuclideanSpace ℝ (Fin d), k x y * a y := by rfl

/-- Translation-invariant convolution kernel integral operator
`[convKernelIntegralOp κ a] x = ∫ y, κ (x - y) * a y` (`main.tex:255`, Eq. (2)). -/
def convKernelIntegralOp (κ a : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin d), κ (x - y) * a y

/-- Definitional unfolding of `convKernelIntegralOp`. -/
theorem convKernelIntegralOp_def (κ a : EuclideanSpace ℝ (Fin d) → ℂ) :
    convKernelIntegralOp κ a = fun x ↦ ∫ y : EuclideanSpace ℝ (Fin d), κ (x - y) * a y := by rfl

/-- Pointwise evaluation of `convKernelIntegralOp`. -/
@[simp, grind =]
theorem convKernelIntegralOp_apply (κ a : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    convKernelIntegralOp κ a x = ∫ y : EuclideanSpace ℝ (Fin d), κ (x - y) * a y := by rfl

/-- Low-frequency truncation mask retaining modes `‖ω‖ ≤ T_ω` and zeroing out `‖ω‖ > T_ω`
(`main.tex:272-277`). -/
def lowFreqMask (T_ω : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ‖ω‖ ≤ T_ω then R ω else 0

/-- Definitional unfolding of `lowFreqMask`. -/
theorem lowFreqMask_def (T_ω : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℂ) :
    lowFreqMask T_ω R = fun ω ↦ if ‖ω‖ ≤ T_ω then R ω else 0 := by rfl

/-- Pointwise evaluation of `lowFreqMask`. -/
@[simp, grind =]
theorem lowFreqMask_apply (T_ω : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    lowFreqMask T_ω R ω = if ‖ω‖ ≤ T_ω then R ω else 0 := by rfl

/-- Frequency-truncated Fourier multiplier `𝓕⁻¹ (lowFreqMask T_ω R * 𝓕 a)` (`main.tex:284`). -/
def truncatedFourierMultiplier (T_ω : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  𝓕⁻ (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω) x

/-- Definitional unfolding of `truncatedFourierMultiplier`. -/
theorem truncatedFourierMultiplier_def (T_ω : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    truncatedFourierMultiplier T_ω R a = 𝓕⁻ (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω) := by rfl

/-- Pointwise evaluation of `truncatedFourierMultiplier`. -/
@[simp, grind =]
theorem truncatedFourierMultiplier_apply (T_ω : ℝ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    truncatedFourierMultiplier T_ω R a x = 𝓕⁻ (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω) x := by rfl

/-- Single Fourier Neural Operator (FNO) layer
`uHat x = σ (W (a x) + 𝓕⁻¹ (R * 𝓕 a) x)` (`main.tex:264`, Eq. (3)). -/
def fourierLayer (σ : ℂ → ℂ) (W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  σ (W (a x) + 𝓕⁻ (fun ω ↦ R ω * 𝓕 a ω) x)

/-- Definitional unfolding of `fourierLayer`. -/
theorem fourierLayer_def (σ : ℂ → ℂ) (W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    fourierLayer σ W R a = fun x ↦ σ (W (a x) + 𝓕⁻ (fun ω ↦ R ω * 𝓕 a ω) x) := by rfl

/-- Pointwise evaluation of `fourierLayer`. -/
@[simp, grind =]
theorem fourierLayer_apply (σ : ℂ → ℂ) (W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierLayer σ W R a x = σ (W (a x) + 𝓕⁻ (fun ω ↦ R ω * 𝓕 a ω) x) := by rfl

/-- Attentive Equivariant Fourier Neural Operator (AE-FNO) layer (`main.tex:332-335`, Eq. (8)):
`uHat x = mlp (σ (W (a x) + 𝓕⁻¹ (R * 𝓕 (fun y ↦ αX a y * αC a * a y)) x))`. -/
def attentiveFourierLayer (mlp σ W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (αX : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (αC : (EuclideanSpace ℝ (Fin d) → ℂ) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  mlp (σ (W (a x) + 𝓕⁻ (fun ω ↦ R ω * 𝓕 (fun y ↦ αX a y * αC a * a y) ω) x))

/-- Definitional unfolding of `attentiveFourierLayer`. -/
theorem attentiveFourierLayer_def (mlp σ W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (αX : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (αC : (EuclideanSpace ℝ (Fin d) → ℂ) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    attentiveFourierLayer mlp σ W R αX αC a =
      fun x ↦ mlp (σ (W (a x) + 𝓕⁻ (fun ω ↦ R ω * 𝓕 (fun y ↦ αX a y * αC a * a y) ω) x)) := by rfl

/-- Pointwise evaluation of `attentiveFourierLayer`. -/
@[simp, grind =]
theorem attentiveFourierLayer_apply (mlp σ W : ℂ → ℂ) (R : EuclideanSpace ℝ (Fin d) → ℂ)
    (αX : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (αC : (EuclideanSpace ℝ (Fin d) → ℂ) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    attentiveFourierLayer mlp σ W R αX αC a x =
      mlp (σ (W (a x) + 𝓕⁻ (fun ω ↦ R ω * 𝓕 (fun y ↦ αX a y * αC a * a y) ω) x)) := by rfl

/-- One-dimensional truncated discrete Fourier series `∑_{|ω| ≤ T_ω} c ω * exp(i ω x)`
(`main.tex:284`). -/
def fourierSeries1D (T_ω : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ ω ∈ Finset.Icc (-(T_ω : ℤ)) (T_ω : ℤ), c ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))

/-- Definitional unfolding of `fourierSeries1D`. -/
theorem fourierSeries1D_def (T_ω : ℕ) (c : ℤ → ℂ) :
    fourierSeries1D T_ω c =
      fun x : ℝ ↦ ∑ ω ∈ Finset.Icc (-(T_ω : ℤ)) (T_ω : ℤ),
        c ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by rfl

/-- Pointwise evaluation of `fourierSeries1D`. -/
@[simp, grind =]
theorem fourierSeries1D_apply (T_ω : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    fourierSeries1D T_ω c x =
      ∑ ω ∈ Finset.Icc (-(T_ω : ℤ)) (T_ω : ℤ),
        c ω * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by rfl

end KernelAndFourierLayers

/-! ### Attentive Convolution and Factorized Spatial-Channel Attention -/

section AttentiveConvolutionDefs

variable {d : ℕ}

/-- Continuous single-channel attentive convolution on `EuclideanSpace ℝ (Fin d)`:
`[f ⋆^α ψ] x = ∫ x', α x x' * f x' * transAct x ψ x'` (`main.tex:308`, Eq. (5)). -/
def attentiveConv (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x' : EuclideanSpace ℝ (Fin d), α x x' * f x' * transAct x ψ x'

/-- Definitional unfolding of `attentiveConv`. -/
theorem attentiveConv_def (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) :
    attentiveConv α ψ f =
      fun x ↦ ∫ x' : EuclideanSpace ℝ (Fin d), α x x' * f x' * transAct x ψ x' := by rfl

/-- Pointwise evaluation of `attentiveConv`. -/
@[simp, grind =]
theorem attentiveConv_apply (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    attentiveConv α ψ f x =
      ∫ x' : EuclideanSpace ℝ (Fin d), α x x' * f x' * transAct x ψ x' := by rfl

/-- Multi-channel attentive convolution on `EuclideanSpace ℝ (Fin d)` (`appendix.tex:109`,
Eq. (18)):
`f_c^{out}(x) = ∑_{c'} ∫ α_{c, c'}(x, x') * ψ_{c, c'}(x' - x) * f_{c'}^{in}(x') dx'`. -/
def attentiveConvMulti {C_in C_out : ℕ}
    (α : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ψ : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (f : Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (c : Fin C_out) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ c' : Fin C_in,
    ∫ x' : EuclideanSpace ℝ (Fin d), α c c' x x' * ψ c c' (x' - x) * f c' x'

/-- Definitional unfolding of `attentiveConvMulti`. -/
theorem attentiveConvMulti_def {C_in C_out : ℕ}
    (α : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ψ : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (f : Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ) :
    attentiveConvMulti α ψ f = fun c x ↦
      ∑ c' : Fin C_in,
        ∫ x' : EuclideanSpace ℝ (Fin d), α c c' x x' * ψ c c' (x' - x) * f c' x' := by rfl

/-- Pointwise evaluation of `attentiveConvMulti`. -/
@[simp, grind =]
theorem attentiveConvMulti_apply {C_in C_out : ℕ}
    (α : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ψ : Fin C_out → Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (f : Fin C_in → EuclideanSpace ℝ (Fin d) → ℂ)
    (c : Fin C_out) (x : EuclideanSpace ℝ (Fin d)) :
    attentiveConvMulti α ψ f c x =
      ∑ c' : Fin C_in,
        ∫ x' : EuclideanSpace ℝ (Fin d), α c c' x x' * ψ c c' (x' - x) * f c' x' := by rfl

/-- Factorized spatial-channel attentive convolution
`[(α^X * α^C * f) ⋆ ψ]` (`main.tex:323`, Eq. (7)). -/
def factorizedAttentiveConv (αX : EuclideanSpace ℝ (Fin d) → ℂ) (αC : ℂ)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  MeasureTheory.convolution (fun x' ↦ αX x' * αC * f x') ψ
    (ContinuousLinearMap.mul ℂ ℂ) volume x

/-- Definitional unfolding of `factorizedAttentiveConv`. -/
theorem factorizedAttentiveConv_def (αX : EuclideanSpace ℝ (Fin d) → ℂ) (αC : ℂ)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) :
    factorizedAttentiveConv αX αC ψ f =
      MeasureTheory.convolution (fun x' ↦ αX x' * αC * f x') ψ
        (ContinuousLinearMap.mul ℂ ℂ) volume := by rfl

/-- Pointwise evaluation of `factorizedAttentiveConv`. -/
@[simp, grind =]
theorem factorizedAttentiveConv_apply (αX : EuclideanSpace ℝ (Fin d) → ℂ) (αC : ℂ)
    (ψ f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    factorizedAttentiveConv αX αC ψ f x =
      MeasureTheory.convolution (fun x' ↦ αX x' * αC * f x') ψ
        (ContinuousLinearMap.mul ℂ ℂ) volume x := by rfl

end AttentiveConvolutionDefs

/-! ### GELU Activation and 2D Discrete Hierarchical AE-FNO Operators -/

section DiscreteArchitecture

/-- Gaussian Error Linear Unit `GELU(x) = x * Φ(x)` where `Φ` is the standard normal CDF
(`main.tex:353`). -/
def gelu (x : ℝ) : ℝ :=
  x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional unfolding of `gelu`. -/
theorem gelu_def (x : ℝ) :
    gelu x = x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- Pointwise evaluation of `gelu`. -/
@[simp, grind =]
theorem gelu_apply (x : ℝ) :
    gelu x = x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- 2D periodic grid shift `(gridShift2D s X) i j c = X (i - s.1) (j - s.2) c` on
`Fin H → Fin W → Fin C → ℝ`. -/
def gridShift2D {H W C : ℕ} (s : Fin H × Fin W) (X : Fin H → Fin W → Fin C → ℝ) :
    Fin H → Fin W → Fin C → ℝ :=
  fun i j c ↦ X (i - s.1) (j - s.2) c

/-- Definitional unfolding of `gridShift2D`. -/
theorem gridShift2D_def {H W C : ℕ} (s : Fin H × Fin W) (X : Fin H → Fin W → Fin C → ℝ) :
    gridShift2D s X = fun i j c ↦ X (i - s.1) (j - s.2) c := by rfl

/-- Pointwise evaluation of `gridShift2D`. -/
@[simp, grind =]
theorem gridShift2D_apply {H W C : ℕ} (s : Fin H × Fin W) (X : Fin H → Fin W → Fin C → ℝ)
    (i : Fin H) (j : Fin W) (c : Fin C) :
    gridShift2D s X i j c = X (i - s.1) (j - s.2) c := by rfl

/-- 2D circular multi-channel convolution with kernel `W` (`C_out × C_in × K_h × K_w`) and bias
`b` (`C_out`) on `Fin H → Fin W → Fin C_in → ℝ` (`main.tex:351`, `appendix.tex:211, 220`). -/
def conv2DCirc {H W C_in C_out K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin C_out → Fin C_in → Fin K_h → Fin K_w → ℝ) (bias : Fin C_out → ℝ)
    (X : Fin H → Fin W → Fin C_in → ℝ) (i : Fin H) (j : Fin W) (c_out : Fin C_out) : ℝ :=
  (∑ c_in : Fin C_in, ∑ kh : Fin K_h, ∑ kw : Fin K_w,
    weight c_out c_in kh kw *
      X (i + Fin.ofNat H kh.1) (j + Fin.ofNat W kw.1) c_in) + bias c_out

/-- Definitional unfolding of `conv2DCirc`. -/
theorem conv2DCirc_def {H W C_in C_out K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin C_out → Fin C_in → Fin K_h → Fin K_w → ℝ) (bias : Fin C_out → ℝ)
    (X : Fin H → Fin W → Fin C_in → ℝ) :
    conv2DCirc weight bias X = fun i j c_out ↦
      (∑ c_in : Fin C_in, ∑ kh : Fin K_h, ∑ kw : Fin K_w,
        weight c_out c_in kh kw *
          X (i + Fin.ofNat H kh.1) (j + Fin.ofNat W kw.1) c_in) + bias c_out := by rfl

/-- Pointwise evaluation of `conv2DCirc`. -/
@[simp, grind =]
theorem conv2DCirc_apply {H W C_in C_out K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin C_out → Fin C_in → Fin K_h → Fin K_w → ℝ) (bias : Fin C_out → ℝ)
    (X : Fin H → Fin W → Fin C_in → ℝ) (i : Fin H) (j : Fin W) (c_out : Fin C_out) :
    conv2DCirc weight bias X i j c_out =
      (∑ c_in : Fin C_in, ∑ kh : Fin K_h, ∑ kw : Fin K_w,
        weight c_out c_in kh kw *
          X (i + Fin.ofNat H kh.1) (j + Fin.ofNat W kw.1) c_in) + bias c_out := by rfl

/-- 2D spatial Global Average Pooling (GAP) across `Fin H × Fin W` for each channel `c : Fin C`
(`main.tex:318`). -/
def gap2D {H W C : ℕ} (X : Fin H → Fin W → Fin C → ℝ) (c : Fin C) : ℝ :=
  (∑ i : Fin H, ∑ j : Fin W, X i j c) / ((H * W : ℕ) : ℝ)

/-- Definitional unfolding of `gap2D`. -/
theorem gap2D_def {H W C : ℕ} (X : Fin H → Fin W → Fin C → ℝ) :
    gap2D X = fun c ↦ (∑ i : Fin H, ∑ j : Fin W, X i j c) / ((H * W : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation of `gap2D`. -/
@[simp, grind =]
theorem gap2D_apply {H W C : ℕ} (X : Fin H → Fin W → Fin C → ℝ) (c : Fin C) :
    gap2D X c = (∑ i : Fin H, ∑ j : Fin W, X i j c) / ((H * W : ℕ) : ℝ) := by rfl

/-- Squeeze-and-Excitation (SE) channel attention map `𝒜^𝒞(X) ∈ ℝ^C` computed via `gap2D`
followed by a two-layer MLP and sigmoid activation (`main.tex:318, 361`). -/
def channelAttention2D {H W C C_hid : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (X : Fin H → Fin W → Fin C → ℝ) (c : Fin C) : ℝ :=
  Real.sigmoid ((∑ h : Fin C_hid,
    W2 c h * gelu ((∑ c' : Fin C, W1 h c' * gap2D X c') + b1 h)) + b2 c)

/-- Definitional unfolding of `channelAttention2D`. -/
theorem channelAttention2D_def {H W C C_hid : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (X : Fin H → Fin W → Fin C → ℝ) :
    channelAttention2D W1 b1 W2 b2 X = fun c ↦
      Real.sigmoid ((∑ h : Fin C_hid,
        W2 c h * gelu ((∑ c' : Fin C, W1 h c' * gap2D X c') + b1 h)) + b2 c) := by rfl

/-- Pointwise evaluation of `channelAttention2D`. -/
@[simp, grind =]
theorem channelAttention2D_apply {H W C C_hid : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (X : Fin H → Fin W → Fin C → ℝ) (c : Fin C) :
    channelAttention2D W1 b1 W2 b2 X c =
      Real.sigmoid ((∑ h : Fin C_hid,
        W2 c h * gelu ((∑ c' : Fin C, W1 h c' * gap2D X c') + b1 h)) + b2 c) := by rfl

/-- Spatial attention map `𝒜^𝒳(X) ∈ ℝ^{H × W}` computed via 2D circular convolution to 1 channel
and sigmoid activation (`main.tex:318, 362`). -/
def spatialAttention2D {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (bias : Fin 1 → ℝ)
    (X : Fin H → Fin W → Fin C → ℝ) (i : Fin H) (j : Fin W) : ℝ :=
  Real.sigmoid (conv2DCirc weight bias X i j 0)

/-- Definitional unfolding of `spatialAttention2D`. -/
theorem spatialAttention2D_def {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (bias : Fin 1 → ℝ)
    (X : Fin H → Fin W → Fin C → ℝ) :
    spatialAttention2D weight bias X =
      fun i j ↦ Real.sigmoid (conv2DCirc weight bias X i j 0) := by rfl

/-- Pointwise evaluation of `spatialAttention2D`. -/
@[simp, grind =]
theorem spatialAttention2D_apply {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (weight : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (bias : Fin 1 → ℝ)
    (X : Fin H → Fin W → Fin C → ℝ) (i : Fin H) (j : Fin W) :
    spatialAttention2D weight bias X i j = Real.sigmoid (conv2DCirc weight bias X i j 0) := by rfl

/-- Serial CBAM equivariant attention block (`main.tex:360-364`, Eq. (10), `figures/fig2.pdf`):
`a_c = 𝒜^𝒞(a) ⊗ a`, `a_{xc} = 𝒜^𝒳(a_c) ⊗ a_c`, `v = a_{xc} + a`. -/
def cbamAttentionBlock {H W C C_hid K_h K_w : ℕ} [NeZero H] [NeZero W]
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (spatialW : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (spatialB : Fin 1 → ℝ)
    (a : Fin H → Fin W → Fin C → ℝ) (i : Fin H) (j : Fin W) (c : Fin C) : ℝ :=
  let ac : Fin H → Fin W → Fin C → ℝ :=
    fun p q ch ↦ channelAttention2D W1 b1 W2 b2 a ch * a p q ch
  spatialAttention2D spatialW spatialB ac i j * ac i j c + a i j c

/-- Definitional unfolding of `cbamAttentionBlock`. -/
theorem cbamAttentionBlock_def {H W C C_hid K_h K_w : ℕ} [NeZero H] [NeZero W]
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (spatialW : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (spatialB : Fin 1 → ℝ)
    (a : Fin H → Fin W → Fin C → ℝ) :
    cbamAttentionBlock W1 b1 W2 b2 spatialW spatialB a = fun i j c ↦
      let ac : Fin H → Fin W → Fin C → ℝ :=
        fun p q ch ↦ channelAttention2D W1 b1 W2 b2 a ch * a p q ch
      spatialAttention2D spatialW spatialB ac i j * ac i j c + a i j c := by rfl

/-- Pointwise evaluation of `cbamAttentionBlock`. -/
@[simp, grind =]
theorem cbamAttentionBlock_apply {H W C C_hid K_h K_w : ℕ} [NeZero H] [NeZero W]
    (W1 : Matrix (Fin C_hid) (Fin C) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C) (Fin C_hid) ℝ) (b2 : Fin C → ℝ)
    (spatialW : Fin 1 → Fin C → Fin K_h → Fin K_w → ℝ) (spatialB : Fin 1 → ℝ)
    (a : Fin H → Fin W → Fin C → ℝ) (i : Fin H) (j : Fin W) (c : Fin C) :
    cbamAttentionBlock W1 b1 W2 b2 spatialW spatialB a i j c =
      spatialAttention2D spatialW spatialB
        (fun p q ch ↦ channelAttention2D W1 b1 W2 b2 a ch * a p q ch) i j *
        (channelAttention2D W1 b1 W2 b2 a c * a i j c) + a i j c := by rfl

/-- Convolutional-Residual 2D Fourier Layer (`main.tex:350-351`, Eq. (9), `figures/fig2.pdf`):
`ṽ = GELU(Conv2D(v) + Re(F_{2D}ᴴ (R * F_{2D}(v))))` with low-frequency spectral weights `R`. -/
def convResidualFourierBlock2D {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (convW : Fin C → Fin C → Fin K_h → Fin K_w → ℝ) (convB : Fin C → ℝ)
    (specR : Fin C → Fin C → Fin H × Fin W → ℂ)
    (v : Fin H → Fin W → Fin C → ℝ) (i : Fin H) (j : Fin W) (c_out : Fin C) : ℝ :=
  let convPart : ℝ := conv2DCirc convW convB v i j c_out
  let specSum : Fin H × Fin W → ℂ := fun k ↦
    ∑ c_in : Fin C, specR c_out c_in k *
      (Matrix.unitaryDFT2D H W *ᵥ (fun p : Fin H × Fin W ↦ (v p.1 p.2 c_in : ℂ))) k
  let fourierPart : ℝ := (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ specSum) (i, j)).re
  gelu (convPart + fourierPart)

/-- Definitional unfolding of `convResidualFourierBlock2D`. -/
theorem convResidualFourierBlock2D_def {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (convW : Fin C → Fin C → Fin K_h → Fin K_w → ℝ) (convB : Fin C → ℝ)
    (specR : Fin C → Fin C → Fin H × Fin W → ℂ)
    (v : Fin H → Fin W → Fin C → ℝ) :
    convResidualFourierBlock2D convW convB specR v = fun i j c_out ↦
      let convPart : ℝ := conv2DCirc convW convB v i j c_out
      let specSum : Fin H × Fin W → ℂ := fun k ↦
        ∑ c_in : Fin C, specR c_out c_in k *
          (Matrix.unitaryDFT2D H W *ᵥ (fun p : Fin H × Fin W ↦ (v p.1 p.2 c_in : ℂ))) k
      let fourierPart : ℝ := (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ specSum) (i, j)).re
      gelu (convPart + fourierPart) := by rfl

/-- Pointwise evaluation of `convResidualFourierBlock2D`. -/
@[simp, grind =]
theorem convResidualFourierBlock2D_apply {H W C K_h K_w : ℕ} [NeZero H] [NeZero W]
    (convW : Fin C → Fin C → Fin K_h → Fin K_w → ℝ) (convB : Fin C → ℝ)
    (specR : Fin C → Fin C → Fin H × Fin W → ℂ)
    (v : Fin H → Fin W → Fin C → ℝ) (i : Fin H) (j : Fin W) (c_out : Fin C) :
    convResidualFourierBlock2D convW convB specR v i j c_out =
      gelu (conv2DCirc convW convB v i j c_out +
        (((Matrix.unitaryDFT2D H W)ᴴ *ᵥ (fun k ↦ ∑ c_in : Fin C, specR c_out c_in k *
          (Matrix.unitaryDFT2D H W *ᵥ
            (fun p : Fin H × Fin W ↦ (v p.1 p.2 c_in : ℂ))) k)) (i, j)).re) := by rfl

/-- `2 × 2` stride-2 max pooling mapping `Fin (2 * H) → Fin (2 * W) → Fin C → ℝ` to
`Fin H → Fin W → Fin C → ℝ` (`appendix.tex:195, 211`). -/
def maxPool2D {H W C : ℕ} (X : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ)
    (i : Fin H) (j : Fin W) (c : Fin C) : ℝ :=
  let i0 : Fin (2 * H) := ⟨2 * i.1, by omega⟩
  let i1 : Fin (2 * H) := ⟨2 * i.1 + 1, by omega⟩
  let j0 : Fin (2 * W) := ⟨2 * j.1, by omega⟩
  let j1 : Fin (2 * W) := ⟨2 * j.1 + 1, by omega⟩
  max (max (X i0 j0 c) (X i0 j1 c)) (max (X i1 j0 c) (X i1 j1 c))

/-- Definitional unfolding of `maxPool2D`. -/
theorem maxPool2D_def {H W C : ℕ} (X : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ) :
    maxPool2D X = fun i j c ↦
      let i0 : Fin (2 * H) := ⟨2 * i.1, by omega⟩
      let i1 : Fin (2 * H) := ⟨2 * i.1 + 1, by omega⟩
      let j0 : Fin (2 * W) := ⟨2 * j.1, by omega⟩
      let j1 : Fin (2 * W) := ⟨2 * j.1 + 1, by omega⟩
      max (max (X i0 j0 c) (X i0 j1 c)) (max (X i1 j0 c) (X i1 j1 c)) := by rfl

/-- Pointwise evaluation of `maxPool2D`. -/
@[simp, grind =]
theorem maxPool2D_apply {H W C : ℕ} (X : Fin (2 * H) → Fin (2 * W) → Fin C → ℝ)
    (i : Fin H) (j : Fin W) (c : Fin C) :
    maxPool2D X i j c =
      max (max (X ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ c)
               (X ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ c))
          (max (X ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ c)
               (X ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ c)) := by rfl

/-- `2×` bilinear upsampling interpolation mapping `Fin H → Fin W → Fin C → ℝ` to
`Fin (2 * H) → Fin (2 * W) → Fin C → ℝ` (`appendix.tex:220, 225`). -/
def bilinearInterp2D {H W C : ℕ} (X : Fin H → Fin W → Fin C → ℝ)
    (i : Fin (2 * H)) (j : Fin (2 * W)) (c : Fin C) : ℝ :=
  let i0 : Fin H := ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩
  let i1 : Fin H := ⟨min (i.1 / 2 + 1) (H - 1), by have := i0.2; omega⟩
  let j0 : Fin W := ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩
  let j1 : Fin W := ⟨min (j.1 / 2 + 1) (W - 1), by have := j0.2; omega⟩
  let wy : ℝ := if i.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  let wx : ℝ := if j.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  (1 - wy) * ((1 - wx) * X i0 j0 c + wx * X i0 j1 c) +
    wy * ((1 - wx) * X i1 j0 c + wx * X i1 j1 c)

/-- Definitional unfolding of `bilinearInterp2D`. -/
theorem bilinearInterp2D_def {H W C : ℕ} (X : Fin H → Fin W → Fin C → ℝ) :
    bilinearInterp2D X = fun i j c ↦
      let i0 : Fin H := ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩
      let i1 : Fin H := ⟨min (i.1 / 2 + 1) (H - 1), by have := i0.2; omega⟩
      let j0 : Fin W := ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩
      let j1 : Fin W := ⟨min (j.1 / 2 + 1) (W - 1), by have := j0.2; omega⟩
      let wy : ℝ := if i.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
      let wx : ℝ := if j.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
      (1 - wy) * ((1 - wx) * X i0 j0 c + wx * X i0 j1 c) +
        wy * ((1 - wx) * X i1 j0 c + wx * X i1 j1 c) := by rfl

/-- Pointwise evaluation of `bilinearInterp2D`. -/
@[simp, grind =]
theorem bilinearInterp2D_apply {H W C : ℕ} (X : Fin H → Fin W → Fin C → ℝ)
    (i : Fin (2 * H)) (j : Fin (2 * W)) (c : Fin C) :
    bilinearInterp2D X i j c =
      (1 - (if i.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ))) *
        ((1 - (if j.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ))) *
            X ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩ ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩ c +
          (if j.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)) *
            X ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩
              ⟨min (j.1 / 2 + 1) (W - 1), by have := Nat.div_lt_of_lt_mul j.2; omega⟩ c) +
      (if i.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)) *
        ((1 - (if j.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ))) *
            X ⟨min (i.1 / 2 + 1) (H - 1), by have := Nat.div_lt_of_lt_mul i.2; omega⟩
              ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩ c +
          (if j.1 % 2 = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)) *
            X ⟨min (i.1 / 2 + 1) (H - 1), by have := Nat.div_lt_of_lt_mul i.2; omega⟩
              ⟨min (j.1 / 2 + 1) (W - 1), by have := Nat.div_lt_of_lt_mul j.2; omega⟩ c) := by rfl

/-- Channel concatenation `Fin (C₁ + C₂)` of two 2D feature maps (`appendix.tex:220`). -/
def concatChannels2D {H W C₁ C₂ : ℕ}
    (X₁ : Fin H → Fin W → Fin C₁ → ℝ) (X₂ : Fin H → Fin W → Fin C₂ → ℝ)
    (i : Fin H) (j : Fin W) (c : Fin (C₁ + C₂)) : ℝ :=
  Fin.addCases (fun c₁ ↦ X₁ i j c₁) (fun c₂ ↦ X₂ i j c₂) c

/-- Definitional unfolding of `concatChannels2D`. -/
theorem concatChannels2D_def {H W C₁ C₂ : ℕ}
    (X₁ : Fin H → Fin W → Fin C₁ → ℝ) (X₂ : Fin H → Fin W → Fin C₂ → ℝ) :
    concatChannels2D X₁ X₂ = fun i j c ↦
      Fin.addCases (fun c₁ ↦ X₁ i j c₁) (fun c₂ ↦ X₂ i j c₂) c := by rfl

/-- Pointwise evaluation of `concatChannels2D`. -/
@[simp, grind =]
theorem concatChannels2D_apply {H W C₁ C₂ : ℕ}
    (X₁ : Fin H → Fin W → Fin C₁ → ℝ) (X₂ : Fin H → Fin W → Fin C₂ → ℝ)
    (i : Fin H) (j : Fin W) (c : Fin (C₁ + C₂)) :
    concatChannels2D X₁ X₂ i j c =
      Fin.addCases (fun c₁ ↦ X₁ i j c₁) (fun c₂ ↦ X₂ i j c₂) c := by rfl

/-- Hierarchical downsampling step `a^{k+1} = Conv(MaxPool(a^k))` (`appendix.tex:211`, Eq. (22)). -/
def downsample2D {H W C_in C_out K_h K_w : ℕ} [NeZero H] [NeZero W]
    (convW : Fin C_out → Fin C_in → Fin K_h → Fin K_w → ℝ) (convB : Fin C_out → ℝ)
    (a : Fin (2 * H) → Fin (2 * W) → Fin C_in → ℝ) :
    Fin H → Fin W → Fin C_out → ℝ :=
  conv2DCirc convW convB (maxPool2D a)

/-- Definitional unfolding of `downsample2D`. -/
theorem downsample2D_def {H W C_in C_out K_h K_w : ℕ} [NeZero H] [NeZero W]
    (convW : Fin C_out → Fin C_in → Fin K_h → Fin K_w → ℝ) (convB : Fin C_out → ℝ)
    (a : Fin (2 * H) → Fin (2 * W) → Fin C_in → ℝ) :
    downsample2D convW convB a = conv2DCirc convW convB (maxPool2D a) := by rfl

/-- Pointwise evaluation of `downsample2D`. -/
@[simp, grind =]
theorem downsample2D_apply {H W C_in C_out K_h K_w : ℕ} [NeZero H] [NeZero W]
    (convW : Fin C_out → Fin C_in → Fin K_h → Fin K_w → ℝ) (convB : Fin C_out → ℝ)
    (a : Fin (2 * H) → Fin (2 * W) → Fin C_in → ℝ)
    (i : Fin H) (j : Fin W) (c : Fin C_out) :
    downsample2D convW convB a i j c = conv2DCirc convW convB (maxPool2D a) i j c := by rfl

/-- Hierarchical upsampling fusion step `uHat^k = Conv(Concat([Interp(uHat^{k+1}), ũ^k]))`
(`appendix.tex:219-221`, Eq. (23), `figures/fig2.pdf`). -/
def upsample2D {H W C_hi C_lo C_out K_h K_w : ℕ} [NeZero (2 * H)] [NeZero (2 * W)]
    (convW : Fin C_out → Fin (C_hi + C_lo) → Fin K_h → Fin K_w → ℝ) (convB : Fin C_out → ℝ)
    (uNext : Fin H → Fin W → Fin C_hi → ℝ) (uCurr : Fin (2 * H) → Fin (2 * W) → Fin C_lo → ℝ) :
    Fin (2 * H) → Fin (2 * W) → Fin C_out → ℝ :=
  conv2DCirc convW convB (concatChannels2D (bilinearInterp2D uNext) uCurr)

/-- Definitional unfolding of `upsample2D`. -/
theorem upsample2D_def {H W C_hi C_lo C_out K_h K_w : ℕ} [NeZero (2 * H)] [NeZero (2 * W)]
    (convW : Fin C_out → Fin (C_hi + C_lo) → Fin K_h → Fin K_w → ℝ) (convB : Fin C_out → ℝ)
    (uNext : Fin H → Fin W → Fin C_hi → ℝ) (uCurr : Fin (2 * H) → Fin (2 * W) → Fin C_lo → ℝ) :
    upsample2D convW convB uNext uCurr =
      conv2DCirc convW convB (concatChannels2D (bilinearInterp2D uNext) uCurr) := by rfl

/-- Pointwise evaluation of `upsample2D`. -/
@[simp, grind =]
theorem upsample2D_apply {H W C_hi C_lo C_out K_h K_w : ℕ} [NeZero (2 * H)] [NeZero (2 * W)]
    (convW : Fin C_out → Fin (C_hi + C_lo) → Fin K_h → Fin K_w → ℝ) (convB : Fin C_out → ℝ)
    (uNext : Fin H → Fin W → Fin C_hi → ℝ) (uCurr : Fin (2 * H) → Fin (2 * W) → Fin C_lo → ℝ)
    (i : Fin (2 * H)) (j : Fin (2 * W)) (c : Fin C_out) :
    upsample2D convW convB uNext uCurr i j c =
      conv2DCirc convW convB (concatChannels2D (bilinearInterp2D uNext) uCurr) i j c := by rfl

/-- Pointwise channel-mixing MLP applied at each spatial grid site `(i, j)` (`figures/fig2.pdf`,
`main.tex:334`). -/
def pointwiseMLP2D {H W C_in C_hid C_out : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C_in) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C_out) (Fin C_hid) ℝ) (b2 : Fin C_out → ℝ)
    (X : Fin H → Fin W → Fin C_in → ℝ) (i : Fin H) (j : Fin W) (c : Fin C_out) : ℝ :=
  (∑ h : Fin C_hid, W2 c h * gelu ((∑ c' : Fin C_in, W1 h c' * X i j c') + b1 h)) + b2 c

/-- Definitional unfolding of `pointwiseMLP2D`. -/
theorem pointwiseMLP2D_def {H W C_in C_hid C_out : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C_in) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C_out) (Fin C_hid) ℝ) (b2 : Fin C_out → ℝ)
    (X : Fin H → Fin W → Fin C_in → ℝ) :
    pointwiseMLP2D W1 b1 W2 b2 X = fun i j c ↦
      (∑ h : Fin C_hid,
        W2 c h * gelu ((∑ c' : Fin C_in, W1 h c' * X i j c') + b1 h)) + b2 c := by rfl

/-- Pointwise evaluation of `pointwiseMLP2D`. -/
@[simp, grind =]
theorem pointwiseMLP2D_apply {H W C_in C_hid C_out : ℕ}
    (W1 : Matrix (Fin C_hid) (Fin C_in) ℝ) (b1 : Fin C_hid → ℝ)
    (W2 : Matrix (Fin C_out) (Fin C_hid) ℝ) (b2 : Fin C_out → ℝ)
    (X : Fin H → Fin W → Fin C_in → ℝ) (i : Fin H) (j : Fin W) (c : Fin C_out) :
    pointwiseMLP2D W1 b1 W2 b2 X i j c =
      (∑ h : Fin C_hid,
        W2 c h * gelu ((∑ c' : Fin C_in, W1 h c' * X i j c') + b1 h)) + b2 c := by rfl

end DiscreteArchitecture

/-! ### Evaluation Metric and Benchmark PDE Formulations -/

section MetricsAndPDEs

/-- Normalized Mean Squared Error (`N-MSE`) over a batch of `B` predictions `uHat` and ground
truths `u` (`main.tex:407-409`, Eq. (11)):
`N-MSE = (1 / B) ∑_{i=1}^B ‖uHat_i - u_i‖_2 / ‖uHat_i‖_2`. -/
def normalizedMSE {B n : ℕ} (uHat u : Fin B → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin B, ‖uHat i - u i‖ / ‖uHat i‖) / (B : ℝ)

/-- Definitional unfolding of `normalizedMSE`. -/
theorem normalizedMSE_def {B n : ℕ} (uHat u : Fin B → EuclideanSpace ℝ (Fin n)) :
    normalizedMSE uHat u = (∑ i : Fin B, ‖uHat i - u i‖ / ‖uHat i‖) / (B : ℝ) := by rfl

/-- Evaluation formula for `normalizedMSE`. -/
@[simp, grind =]
theorem normalizedMSE_apply {B n : ℕ} (uHat u : Fin B → EuclideanSpace ℝ (Fin n)) :
    normalizedMSE uHat u = (∑ i : Fin B, ‖uHat i - u i‖ / ‖uHat i‖) / (B : ℝ) := by rfl

/-- Classical second-order elliptic Darcy flow PDE on an open domain `D ⊆ ℝ^d` with homogeneous
Dirichlet boundary condition (`main.tex:422-430`, Eq. (12), `appendix.tex:13-22`, Eq. (13)):
`-∇ · (a(x) ∇ u(x)) = f(x)` on `D`, `u(x) = 0` on `frontier D`, and `0 < a_min ≤ a(x) ≤ a_max`. -/
def IsClassicalEllipticDarcyOn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (a_min a_max : ℝ) (a u f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < a_min ∧
  (∀ x ∈ D, a_min ≤ a x ∧ a x ≤ a_max) ∧
  DifferentiableOn ℝ a D ∧
  ContDiffOn ℝ 2 u D ∧
  (∀ x ∈ D, -TauCeti.PDE.pointwiseDiv (fun y ↦ a y • gradient u y) x = f x) ∧
  (∀ x ∈ frontier D, u x = 0)

/-- Unfolding characterization of `IsClassicalEllipticDarcyOn`. -/
@[grind =]
theorem isClassicalEllipticDarcyOn_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {a_min a_max : ℝ} {a u f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalEllipticDarcyOn D a_min a_max a u f ↔
      0 < a_min ∧
      (∀ x ∈ D, a_min ≤ a x ∧ a x ≤ a_max) ∧
      DifferentiableOn ℝ a D ∧
      ContDiffOn ℝ 2 u D ∧
      (∀ x ∈ D, -TauCeti.PDE.pointwiseDiv (fun y ↦ a y • gradient u y) x = f x) ∧
      (∀ x ∈ frontier D, u x = 0) := by rfl

/-- Multiscale trigonometric permeability coefficient (`appendix.tex:26`):
`a(x) = ∏_{k=1}^6 (1 + (1/2) cos(a_k π (x_1 + x_2))) (1 + (1/2) sin(a_k π (x_2 - 3 x_1)))`. -/
def trigMultiscaleCoeff (freq : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∏ k : Fin 6,
    (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
      (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0)))

/-- Definitional unfolding of `trigMultiscaleCoeff`. -/
theorem trigMultiscaleCoeff_def (freq : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigMultiscaleCoeff freq x =
      ∏ k : Fin 6,
        (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
          (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0))) := by rfl

/-- Pointwise evaluation of `trigMultiscaleCoeff`. -/
@[simp, grind =]
theorem trigMultiscaleCoeff_apply (freq : Fin 6 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    trigMultiscaleCoeff freq x =
      ∏ k : Fin 6,
        (1 + (1 / 2 : ℝ) * Real.cos (freq k * Real.pi * (x 0 + x 1))) *
          (1 + (1 / 2 : ℝ) * Real.sin (freq k * Real.pi * (x 1 - 3 * x 0))) := by rfl

/-- Two-phase piecewise-constant permeability coefficient (`appendix.tex:31`):
`a(x) = a_max` when `g(x) > 0` and `a_min` otherwise. -/
def twoPhaseCoeff {d : ℕ} (a_min a_max : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < g x then a_max else a_min

/-- Definitional unfolding of `twoPhaseCoeff`. -/
theorem twoPhaseCoeff_def {d : ℕ} (a_min a_max : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    twoPhaseCoeff a_min a_max g = fun x ↦ if 0 < g x then a_max else a_min := by rfl

/-- Pointwise evaluation of `twoPhaseCoeff`. -/
@[simp, grind =]
theorem twoPhaseCoeff_apply {d : ℕ} (a_min a_max : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoPhaseCoeff a_min a_max g x = if 0 < g x then a_max else a_min := by rfl

/-- 2D incompressible Navier-Stokes vorticity-stream formulation on `I × Ω ⊆ ℝ × ℝ^2`
(`appendix.tex:36-41`, Eq. (14)):
`∇ · u = 0`, `w = ∂_0 u_1 - ∂_1 u_0`, `∂_t w + (u · ∇) w = ν Δ w + f`, and `w(0, x) = w_0(x)`. -/
def IsClassicalVorticityNS2D (ν : ℝ) (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (w : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t ∈ I,
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
    ContDiffOn ℝ 2 (fun x ↦ w (t, x)) Ω ∧
    ∀ x ∈ Ω,
      w (t, x) =
        fderiv ℝ (fun y ↦ u (t, y) 1) x (EuclideanSpace.single 0 1) -
          fderiv ℝ (fun y ↦ u (t, y) 0) x (EuclideanSpace.single 1 1) ∧
      DifferentiableAt ℝ (fun s ↦ w (s, x)) t ∧
      deriv (fun s ↦ w (s, x)) t +
        ⟪u (t, x), gradient (fun y ↦ w (t, y)) x⟫_ℝ =
          ν * TauCeti.PDE.pointwiseDiv (gradient (fun y ↦ w (t, y))) x + f (t, x)) ∧
  (0 ∈ I → ∀ x ∈ Ω, w (0, x) = w₀ x)

/-- Unfolding characterization of `IsClassicalVorticityNS2D`. -/
@[grind =]
theorem isClassicalVorticityNS2D_iff {ν : ℝ} {f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {w : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsClassicalVorticityNS2D ν f w₀ I Ω u w ↔
      (∀ t ∈ I,
        TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        ContDiffOn ℝ 2 (fun x ↦ w (t, x)) Ω ∧
        ∀ x ∈ Ω,
          w (t, x) =
            fderiv ℝ (fun y ↦ u (t, y) 1) x (EuclideanSpace.single 0 1) -
              fderiv ℝ (fun y ↦ u (t, y) 0) x (EuclideanSpace.single 1 1) ∧
          DifferentiableAt ℝ (fun s ↦ w (s, x)) t ∧
          deriv (fun s ↦ w (s, x)) t +
            ⟪u (t, x), gradient (fun y ↦ w (t, y)) x⟫_ℝ =
              ν * TauCeti.PDE.pointwiseDiv (gradient (fun y ↦ w (t, y))) x + f (t, x)) ∧
      (0 ∈ I → ∀ x ∈ Ω, w (0, x) = w₀ x) := by rfl

/-- Classical 2D linear elastodynamics equation `ρ^s ∂_t^2 u + ∇ · σ(u) = 0` on `I × Ω`
(`appendix.tex:48`, Eq. (15)), using `Elasticity.cauchyStress` and `Elasticity.planarPartial`. -/
def IsClassicalElastodynamicsOn (ρ_s lam mu : ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
    ∀ x ∈ Ω,
      ContDiffAt ℝ 2 (fun s ↦ u (s, x)) t ∧
      ∀ i : Fin 2,
        (ρ_s : ℂ) * deriv (deriv (fun s ↦ u (s, x) i)) t +
          ∑ j : Fin 2,
            Elasticity.planarPartial j
              (fun y ↦ Elasticity.cauchyStress lam mu (fun z ↦ u (t, z)) y i j) x = 0

/-- Unfolding characterization of `IsClassicalElastodynamicsOn`. -/
@[grind =]
theorem isClassicalElastodynamicsOn_iff {ρ_s lam mu : ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} :
    IsClassicalElastodynamicsOn ρ_s lam mu I Ω u ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
        ∀ x ∈ Ω,
          ContDiffAt ℝ 2 (fun s ↦ u (s, x)) t ∧
          ∀ i : Fin 2,
            (ρ_s : ℂ) * deriv (deriv (fun s ↦ u (s, x) i)) t +
              ∑ j : Fin 2,
                Elasticity.planarPartial j
                  (fun y ↦ Elasticity.cauchyStress lam mu (fun z ↦ u (t, z)) y i j) x = 0 := by
  rfl

/-- Classical incompressible pipe Navier-Stokes equations with fluid density `ρ ≠ 0`, kinematic
viscosity `ν`, and body force `f` on `I × Ω ⊆ ℝ × ℝ^d` (`main.tex:492-494`, `appendix.tex:54-59`,
Eq. (16)): `∇ · U = 0` and `∂_t U + (U · ∇) U = f - (1 / ρ) ∇ p + ν Δ U`. -/
def IsClassicalPipeFlowOn {d : ℕ} (ρ ν : ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ρ ≠ 0 ∧
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (fun x ↦ U (t, x)) Ω ∧
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ U (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
    ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ U (s, x)) t ∧
      deriv (fun s ↦ U (s, x)) t +
        TauCeti.PDE.directionalConvection (fun y ↦ U (t, y)) (fun y ↦ U (t, y)) x =
          f (t, x) - ρ⁻¹ • gradient (fun y ↦ p (t, y)) x +
            ν • Laplacian.laplacian (fun y ↦ U (t, y)) x

/-- Unfolding characterization of `IsClassicalPipeFlowOn`. -/
@[grind =]
theorem isClassicalPipeFlowOn_iff {d : ℕ} {ρ ν : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {U : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalPipeFlowOn ρ ν f I Ω U p ↔
      ρ ≠ 0 ∧
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (fun x ↦ U (t, x)) Ω ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ U (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
        ∀ x ∈ Ω,
          DifferentiableAt ℝ (fun s ↦ U (s, x)) t ∧
          deriv (fun s ↦ U (s, x)) t +
            TauCeti.PDE.directionalConvection (fun y ↦ U (t, y)) (fun y ↦ U (t, y)) x =
              f (t, x) - ρ⁻¹ • gradient (fun y ↦ p (t, y)) x +
                ν • Laplacian.laplacian (fun y ↦ U (t, y)) x := by rfl

end MetricsAndPDEs

end Papers.arxiv_2311_12902
