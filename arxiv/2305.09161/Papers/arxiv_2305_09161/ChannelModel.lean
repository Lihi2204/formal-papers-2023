module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Communications", arXiv:2305.09161 (v1), https://arxiv.org/abs/2305.09161. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Complex.Norm
import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Wireless Channel Model, MMSE Equalization, and Conditional Noise Laws

This module formalizes Section II.A of Tong Wu, Zhiyong Chen, Dazhi He, Liang Qian, Yin Xu,
Meixia Tao, and Wenjun Zhang, *CDDM: Channel Denoising Diffusion Models for Wireless
Communications* (`arXiv:2305.09161v1`), establishing the complex-to-real symbol representation,
Rayleigh fading and AWGN channel models, minimum mean square error (MMSE) equalization and its
MSE optimality, the normalization-reshape operator, circular symmetry of complex AWGN, and the
exact conditional Gaussian laws of the received real signal vector under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_09161.toComplexSymbol` / `ofComplexSymbol`: isometric real-complex symbol
  conversion between `EuclideanSpace ℝ (ι ⊕ ι)` and `ι → ℂ`.
* `Papers.arxiv_2305_09161.rayleighChannel` / `awgnChannel`: complex wireless channel models.
* `Papers.arxiv_2305_09161.signalWeightMatrix` / `noiseWeightMatrix`: diagonal MMSE signal and
  noise gain matrices $\mathbf{W_s}$ and $\mathbf{W_n}$.
* `Papers.arxiv_2305_09161.mmseEqualize` / `mmseEqualize_weight_minimizes_mse` /
  `normalizeReshape`: MMSE equalizer, exact MSE-optimality excess identity, and receiver
  normalization-reshape operator.
* `Papers.arxiv_2305_09161.complexGaussianRealCovariance_rayleighFading` /
  `map_ofComplexSymbol_rayleighFadingLaw`: real-imaginary split covariance `(1/2) I` for i.i.d.
  Rayleigh fading gains.
* `Papers.arxiv_2305_09161.rayleigh_mmse_conditional_law`: Proposition 1 (`\label{thm1}`), the
  exact multivariate Gaussian conditional law of $\mathbf{y_r}$ given $(\mathbf{x}, \mathbf{h_c})$
  under Rayleigh fading with MMSE equalization.
* `Papers.arxiv_2305_09161.awgn_conditional_law`: Proposition 2 (`\label{thm2}`), the exact
  multivariate Gaussian conditional law of $\mathbf{y_r}$ given $\mathbf{x}$ under an AWGN channel.
* `Papers.arxiv_2305_09161.map_phaseAligned_stdGaussian_eq_complexAWGNLaw` /
  `map_reparameterizedReceived_stdGaussian`: circular symmetry of phase-aligned complex AWGN and
  reparameterization of the post-equalization signal using standard multivariate Gaussian noise.

## Source correspondence

* `CDESC-v6.tex`, Section II.A (`\label{receive signal}`,
  `\label{thm1}`, `\label{zfyr}`, `\label{WsMMSE}`, `\label{Wselement}`, `\label{zfeq}`,
  `\label{renoise}`, `\label{imnoise}`, `\label{zfyr_final}`, `\label{thm2}`).

## Source Discrepancies

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_09161

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder NNReal

section SymbolConversions

variable {ι : Type*} [Fintype ι]

/-- Convert a real symbol vector `x ∈ ℝ^{2k}` (indexed by `ι ⊕ ι`, with real components on `Sum.inl`
and imaginary components on `Sum.inr`) into a complex symbol vector `x_c ∈ ℂ^k`. -/
def toComplexSymbol (x : EuclideanSpace ℝ (ι ⊕ ι)) : ι → ℂ :=
  (TauCeti.complexToRealEuclidean ι).symm x

theorem toComplexSymbol_def (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    toComplexSymbol x = (TauCeti.complexToRealEuclidean ι).symm x := by rfl

/-- Convert a complex symbol vector `z ∈ ℂ^k` into a real symbol vector `ℝ^{2k}` by stacking
real and imaginary components. -/
def ofComplexSymbol (z : ι → ℂ) : EuclideanSpace ℝ (ι ⊕ ι) :=
  TauCeti.complexToRealEuclidean ι z

theorem ofComplexSymbol_def (z : ι → ℂ) :
    ofComplexSymbol z = TauCeti.complexToRealEuclidean ι z := by rfl

@[simp]
theorem toComplexSymbol_apply (x : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    toComplexSymbol x i = (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I :=
  TauCeti.complexToRealEuclidean_symm_apply ι x i

@[simp]
theorem ofComplexSymbol_apply_inl (z : ι → ℂ) (i : ι) :
    ofComplexSymbol z (Sum.inl i) = (z i).re :=
  TauCeti.complexToRealEuclidean_apply ι z (Sum.inl i)

@[simp]
theorem ofComplexSymbol_apply_inr (z : ι → ℂ) (i : ι) :
    ofComplexSymbol z (Sum.inr i) = (z i).im :=
  TauCeti.complexToRealEuclidean_apply ι z (Sum.inr i)

@[simp]
theorem toComplexSymbol_ofComplexSymbol (z : ι → ℂ) :
    toComplexSymbol (ofComplexSymbol z) = z :=
  (TauCeti.complexToRealEuclidean ι).symm_apply_apply z

@[simp]
theorem ofComplexSymbol_toComplexSymbol (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    ofComplexSymbol (toComplexSymbol x) = x :=
  (TauCeti.complexToRealEuclidean ι).apply_symm_apply x

/-- Receiver normalization-reshape module outputting `\mathbf{y_r} ∈ ℝ^{2k}`. -/
def normalizeReshape (σ : ℝ) (y_eq : ι → ℂ) : EuclideanSpace ℝ (ι ⊕ ι) :=
  (Real.sqrt (1 + σ ^ 2))⁻¹ • ofComplexSymbol y_eq

theorem normalizeReshape_def (σ : ℝ) (y_eq : ι → ℂ) :
    normalizeReshape σ y_eq = (Real.sqrt (1 + σ ^ 2))⁻¹ • ofComplexSymbol y_eq := by rfl

end SymbolConversions

section PointwiseChannels

variable {ι : Type*}

/-- Complex Rayleigh fading channel `y_{c,i} = h_{c,i} x_{c,i} + n_{c,i}`. -/
def rayleighChannel (h_c x_c n_c : ι → ℂ) : ι → ℂ :=
  fun i ↦ h_c i * x_c i + n_c i

theorem rayleighChannel_def (h_c x_c n_c : ι → ℂ) :
    rayleighChannel h_c x_c n_c = fun i ↦ h_c i * x_c i + n_c i := by rfl

@[simp]
theorem rayleighChannel_apply (h_c x_c n_c : ι → ℂ) (i : ι) :
    rayleighChannel h_c x_c n_c i = h_c i * x_c i + n_c i := by rfl

/-- Complex additive white Gaussian noise (AWGN) channel `y_{c,i} = x_{c,i} + n_{c,i}`. -/
def awgnChannel (x_c n_c : ι → ℂ) : ι → ℂ :=
  fun i ↦ x_c i + n_c i

theorem awgnChannel_def (x_c n_c : ι → ℂ) :
    awgnChannel x_c n_c = fun i ↦ x_c i + n_c i := by rfl

@[simp]
theorem awgnChannel_apply (x_c n_c : ι → ℂ) (i : ι) :
    awgnChannel x_c n_c i = x_c i + n_c i := by rfl

@[simp]
theorem rayleighChannel_one (x_c n_c : ι → ℂ) :
    rayleighChannel 1 x_c n_c = awgnChannel x_c n_c := by
  ext i; simp [rayleighChannel, awgnChannel]

/-- Stacked channel magnitude vector `\mathbf{h_r} = [|\mathbf{h_c}|; |\mathbf{h_c}|]`. -/
def channelModulusVec (h_c : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ ‖h_c i‖) (fun i ↦ ‖h_c i‖)

theorem channelModulusVec_def (h_c : ι → ℂ) :
    channelModulusVec h_c = Sum.elim (fun i ↦ ‖h_c i‖) (fun i ↦ ‖h_c i‖) := by rfl

@[simp]
theorem channelModulusVec_inl (h_c : ι → ℂ) (i : ι) :
    channelModulusVec h_c (Sum.inl i) = ‖h_c i‖ := by rfl

@[simp]
theorem channelModulusVec_inr (h_c : ι → ℂ) (i : ι) :
    channelModulusVec h_c (Sum.inr i) = ‖h_c i‖ := by rfl

/-- Diagonal entries of the MMSE signal weight matrix `\mathbf{W_s}`. -/
def signalWeightVec (h_c : ι → ℂ) (σ : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ ‖h_c i‖ ^ 2 / (‖h_c i‖ ^ 2 + 2 * σ ^ 2))
    (fun i ↦ ‖h_c i‖ ^ 2 / (‖h_c i‖ ^ 2 + 2 * σ ^ 2))

theorem signalWeightVec_def (h_c : ι → ℂ) (σ : ℝ) :
    signalWeightVec h_c σ = Sum.elim (fun i ↦ ‖h_c i‖ ^ 2 / (‖h_c i‖ ^ 2 + 2 * σ ^ 2))
      (fun i ↦ ‖h_c i‖ ^ 2 / (‖h_c i‖ ^ 2 + 2 * σ ^ 2)) := by rfl

@[simp]
theorem signalWeightVec_inl (h_c : ι → ℂ) (σ : ℝ) (i : ι) :
    signalWeightVec h_c σ (Sum.inl i) = ‖h_c i‖ ^ 2 / (‖h_c i‖ ^ 2 + 2 * σ ^ 2) := by rfl

@[simp]
theorem signalWeightVec_inr (h_c : ι → ℂ) (σ : ℝ) (i : ι) :
    signalWeightVec h_c σ (Sum.inr i) = ‖h_c i‖ ^ 2 / (‖h_c i‖ ^ 2 + 2 * σ ^ 2) := by rfl

/-- Diagonal entries of the MMSE noise weight matrix `\mathbf{W_n}`. -/
def noiseWeightVec (h_c : ι → ℂ) (σ : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ ‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2))
    (fun i ↦ ‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2))

theorem noiseWeightVec_def (h_c : ι → ℂ) (σ : ℝ) :
    noiseWeightVec h_c σ = Sum.elim (fun i ↦ ‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2))
      (fun i ↦ ‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2)) := by rfl

@[simp]
theorem noiseWeightVec_inl (h_c : ι → ℂ) (σ : ℝ) (i : ι) :
    noiseWeightVec h_c σ (Sum.inl i) = ‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2) := by rfl

@[simp]
theorem noiseWeightVec_inr (h_c : ι → ℂ) (σ : ℝ) (i : ι) :
    noiseWeightVec h_c σ (Sum.inr i) = ‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2) := by rfl

/-- Linear MMSE equalizer `y_{eq,i} = \frac{h_{c,i}^H}{|h_{c,i}|^2 + 2\sigma^2} y_{c,i}`. -/
def mmseEqualize (h_c : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) : ι → ℂ :=
  fun i ↦ (star (h_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)) * y_c i

theorem mmseEqualize_def (h_c : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) :
    mmseEqualize h_c σ y_c =
      fun i ↦ (star (h_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)) * y_c i := by rfl

@[simp]
theorem mmseEqualize_apply (h_c : ι → ℂ) (σ : ℝ) (y_c : ι → ℂ) (i : ι) :
    mmseEqualize h_c σ y_c i =
      (star (h_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)) * y_c i := by rfl

private lemma mmseEqualize_mse_quad (h : ℂ) (σ : ℝ) (w : ℂ) (hd : 0 < ‖h‖ ^ 2 + 2 * σ ^ 2) :
    ‖w * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w‖ ^ 2 =
      2 * σ ^ 2 / (‖h‖ ^ 2 + 2 * σ ^ 2) +
        (‖h‖ ^ 2 + 2 * σ ^ 2) * ‖w - star h / ((‖h‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  let w_opt : ℂ := star h / ((‖h‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)
  have hw_re : w_opt.re = h.re / (‖h‖ ^ 2 + 2 * σ ^ 2) := by
    rw [Complex.div_ofReal_re, Complex.star_def, Complex.conj_re]
  have hw_im : w_opt.im = -h.im / (‖h‖ ^ 2 + 2 * σ ^ 2) := by
    rw [Complex.div_ofReal_im, Complex.star_def, Complex.conj_im]
  rw [hnorm (w * h - 1), hnorm w, hnorm (w - w_opt)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, hw_re, hw_im]
  have hd_ne : h.re ^ 2 + h.im ^ 2 + 2 * σ ^ 2 ≠ 0 := by rw [← hnorm h]; exact hd.ne'
  rw [hnorm h]; field_simp [hd_ne]; ring

/-- Minimum linear-equalizer MSE value achieved at `w* = star h / (‖h‖ ^ 2 + 2 * σ ^ 2)`. -/
theorem mmseEqualize_weight_min_mse (h : ℂ) (σ : ℝ) (hd : 0 < ‖h‖ ^ 2 + 2 * σ ^ 2) :
    let w_opt : ℂ := star h / ((‖h‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)
    ‖w_opt * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w_opt‖ ^ 2 = 2 * σ ^ 2 / (‖h‖ ^ 2 + 2 * σ ^ 2) := by
  intro w_opt; rw [mmseEqualize_mse_quad h σ w_opt hd]; simp [w_opt]

/-- Exact quadratic excess of the linear-equalizer MSE objective
`‖w * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w‖ ^ 2` (the exact MSE `\mathbb{E}[|w(h x + n) - x|^2]` for a
unit-power signal `\mathbb{E}[|x|^2] = 1` and independent `\mathbb{CN}(0, 2\sigma^2)` noise)
around the MMSE weight `w* = star h / (‖h‖ ^ 2 + 2 * σ ^ 2)`: the objective achieves its unique
global minimum at `w*` with exact excess `(‖h‖ ^ 2 + 2 * σ ^ 2) * ‖w - w*‖ ^ 2`. -/
theorem mmseEqualize_weight_minimizes_mse (h : ℂ) (σ : ℝ) (w : ℂ)
    (hd : 0 < ‖h‖ ^ 2 + 2 * σ ^ 2) :
    let w_opt : ℂ := star h / ((‖h‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)
    ‖w * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w‖ ^ 2 =
      (‖w_opt * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w_opt‖ ^ 2) +
        (‖h‖ ^ 2 + 2 * σ ^ 2) * ‖w - w_opt‖ ^ 2 := by
  intro w_opt; rw [mmseEqualize_mse_quad h σ w hd, mmseEqualize_weight_min_mse h σ hd]

/-- Global minimality of the MMSE equalizer weight `w* = star h / (‖h‖ ^ 2 + 2 * σ ^ 2)`. -/
theorem mmseEqualize_weight_mse_le (h : ℂ) (σ : ℝ) (w : ℂ) (hd : 0 < ‖h‖ ^ 2 + 2 * σ ^ 2) :
    let w_opt : ℂ := star h / ((‖h‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)
    ‖w_opt * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w_opt‖ ^ 2 ≤ ‖w * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w‖ ^ 2 := by
  intro w_opt; rw [mmseEqualize_weight_minimizes_mse h σ w hd]
  exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))

/-- Uniqueness of the MMSE equalizer weight `w* = star h / (‖h‖ ^ 2 + 2 * σ ^ 2)`. -/
theorem mmseEqualize_weight_mse_eq_iff (h : ℂ) (σ : ℝ) (w : ℂ) (hd : 0 < ‖h‖ ^ 2 + 2 * σ ^ 2) :
    let w_opt : ℂ := star h / ((‖h‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)
    ‖w * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w‖ ^ 2 =
      ‖w_opt * h - 1‖ ^ 2 + 2 * σ ^ 2 * ‖w_opt‖ ^ 2 ↔ w = w_opt := by
  intro w_opt
  rw [mmseEqualize_weight_minimizes_mse h σ w hd, add_eq_left, mul_eq_zero,
    or_iff_right hd.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Expansion of the MMSE equalizer output on a Rayleigh fading channel (`\label{zfeq}`). -/
theorem mmseEqualize_rayleighChannel (h_c x_c n_c : ι → ℂ) (σ : ℝ) (i : ι) :
    mmseEqualize h_c σ (rayleighChannel h_c x_c n_c) i =
      (((‖h_c i‖ ^ 2 : ℝ) : ℂ) * x_c i + star (h_c i) * n_c i) /
        ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ) := by
  have hconj : star (h_c i) * h_c i = ((‖h_c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [mmseEqualize_apply, rayleighChannel_apply]
  rw [div_mul_eq_mul_div, mul_add, ← mul_assoc, hconj]

end PointwiseChannels

section MatrixDefs

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal channel magnitude matrix `\mathbf{H_r} = \mathrm{diag}(\mathbf{h_r})`. -/
def channelModulusMatrix (h_c : ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.diagonal (channelModulusVec h_c)

theorem channelModulusMatrix_def (h_c : ι → ℂ) :
    channelModulusMatrix h_c = Matrix.diagonal (channelModulusVec h_c) := by rfl

/-- MMSE signal coefficient matrix `\mathbf{W_s}`. -/
def signalWeightMatrix (h_c : ι → ℂ) (σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.diagonal (signalWeightVec h_c σ)

theorem signalWeightMatrix_def (h_c : ι → ℂ) (σ : ℝ) :
    signalWeightMatrix h_c σ = Matrix.diagonal (signalWeightVec h_c σ) := by rfl

/-- MMSE noise coefficient matrix `\mathbf{W_n}`. -/
def noiseWeightMatrix (h_c : ι → ℂ) (σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.diagonal (noiseWeightVec h_c σ)

theorem noiseWeightMatrix_def (h_c : ι → ℂ) (σ : ℝ) :
    noiseWeightMatrix h_c σ = Matrix.diagonal (noiseWeightVec h_c σ) := by rfl

@[simp]
theorem signalWeightMatrix_apply_eq (h_c : ι → ℂ) (σ : ℝ) (s : ι ⊕ ι) :
    signalWeightMatrix h_c σ s s = signalWeightVec h_c σ s := by simp [signalWeightMatrix]

@[simp]
theorem signalWeightMatrix_apply_ne (h_c : ι → ℂ) (σ : ℝ) {a b : ι ⊕ ι} (hab : a ≠ b) :
    signalWeightMatrix h_c σ a b = 0 := by simp [signalWeightMatrix, hab]

@[simp]
theorem noiseWeightMatrix_apply_eq (h_c : ι → ℂ) (σ : ℝ) (s : ι ⊕ ι) :
    noiseWeightMatrix h_c σ s s = noiseWeightVec h_c σ s := by simp [noiseWeightMatrix]

@[simp]
theorem noiseWeightMatrix_apply_ne (h_c : ι → ℂ) (σ : ℝ) {a b : ι ⊕ ι} (hab : a ≠ b) :
    noiseWeightMatrix h_c σ a b = 0 := by simp [noiseWeightMatrix, hab]

theorem signalWeightMatrix_isSymm (h_c : ι → ℂ) (σ : ℝ) :
    (signalWeightMatrix h_c σ).IsSymm := Matrix.isSymm_diagonal _

theorem noiseWeightMatrix_isSymm (h_c : ι → ℂ) (σ : ℝ) :
    (noiseWeightMatrix h_c σ).IsSymm := Matrix.isSymm_diagonal _

/-- Real linear operator representing `n_c ↦ ofComplexSymbol (fun i ↦ (star (h_c i) * n_c i) /
(|h_{c,i}|^2 + 2σ^2))` on `EuclideanSpace ℝ (ι ⊕ ι)`. -/
def mmseNoiseMatrix (h_c : ι → ℂ) (σ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.of fun a b ↦
    let d := fun i : ι ↦ (‖h_c i‖ ^ 2 + 2 * σ ^ 2)⁻¹
    match a, b with
    | Sum.inl i, Sum.inl j => if i = j then d i * (h_c i).re else 0
    | Sum.inl i, Sum.inr j => if i = j then d i * (h_c i).im else 0
    | Sum.inr i, Sum.inl j => if i = j then -(d i * (h_c i).im) else 0
    | Sum.inr i, Sum.inr j => if i = j then d i * (h_c i).re else 0

theorem mmseNoiseMatrix_def (h_c : ι → ℂ) (σ : ℝ) :
    mmseNoiseMatrix h_c σ =
      Matrix.of fun a b ↦
        let d := fun i : ι ↦ (‖h_c i‖ ^ 2 + 2 * σ ^ 2)⁻¹
        match a, b with
        | Sum.inl i, Sum.inl j => if i = j then d i * (h_c i).re else 0
        | Sum.inl i, Sum.inr j => if i = j then d i * (h_c i).im else 0
        | Sum.inr i, Sum.inl j => if i = j then -(d i * (h_c i).im) else 0
        | Sum.inr i, Sum.inr j => if i = j then d i * (h_c i).re else 0 := by rfl

private lemma mmseNoiseMatrix_eq_diagonal_realify (h_c : ι → ℂ) (σ : ℝ) :
    mmseNoiseMatrix h_c σ =
      (Matrix.diagonal (fun i ↦ star (h_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ))).realify := by
  ext a b; cases a <;> cases b <;>
    simp only [mmseNoiseMatrix, Matrix.of_apply, Matrix.realify_apply_inl_inl,
      Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
      Matrix.diagonal_apply, RCLike.re_to_complex, RCLike.im_to_complex] <;>
    split_ifs <;>
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.zero_re, Complex.zero_im, neg_zero] <;> ring

end MatrixDefs

section FiniteDimChannel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem noiseWeightMatrix_sq_posSemidef (h_c : ι → ℂ) (σ : ℝ) :
    (noiseWeightMatrix h_c σ ^ 2).PosSemidef := by
  have h : (noiseWeightMatrix h_c σ).conjTranspose * noiseWeightMatrix h_c σ =
      noiseWeightMatrix h_c σ ^ 2 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (noiseWeightMatrix_isSymm h_c σ).eq, sq]
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self (noiseWeightMatrix h_c σ)

/-- Proper complex AWGN law `ℂ𝒩(0, 2σ² I)` on `ι → ℂ`, whose real and imaginary components are
independent `𝒩(0, σ²)` random variables. -/
def complexAWGNLaw (σ : ℝ) : Measure (ι → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 ((2 * σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))

theorem complexAWGNLaw_def (σ : ℝ) :
    complexAWGNLaw (ι := ι) σ =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((2 * σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by rfl

/-- Proper complex i.i.d. Rayleigh fading law `ℂ𝒩(0, I)` on `ι → ℂ`. -/
def rayleighFadingLaw : Measure (ι → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)

theorem rayleighFadingLaw_def :
    rayleighFadingLaw (ι := ι) =
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) := by rfl

omit [Fintype ι] in
/-- The real split-coordinate covariance of `ℂ𝒩(0, 2σ² I)` is `σ² I`. -/
theorem complexGaussianRealCovariance_complexAWGN (σ : ℝ) :
    TauCeti.Probability.complexGaussianRealCovariance
      ((2 * σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) = σ ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  have hsmul : ((2 * σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) = (2 * σ ^ 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul, TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_smul,
    Matrix.realify_one, smul_smul]
  congr 1; ring

omit [Fintype ι] in
/-- The real split-coordinate covariance of `ℂ𝒩(0, I)` is `(1 / 2) I`, so the real and imaginary
parts of i.i.d. Rayleigh fading gains are independent `𝒩(0, 1/2)` random variables. -/
theorem complexGaussianRealCovariance_rayleighFading :
    TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  rw [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_one]

/-- Pushing forward the Rayleigh fading law `ℂ𝒩(0, I)` into real-imaginary coordinates yields
`𝒩(0, (1 / 2) I_{2k})`. -/
theorem map_ofComplexSymbol_rayleighFadingLaw :
    (rayleighFadingLaw (ι := ι)).map ofComplexSymbol =
      multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by
  rw [rayleighFadingLaw,
    show (ofComplexSymbol : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) =
      TauCeti.complexToRealEuclidean ι from rfl,
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero,
    complexGaussianRealCovariance_rayleighFading]

private lemma inv_diagonal_channelModulus_add (h_c : ι → ℂ) (σ : ℝ)
    (hden : ∀ i, ‖h_c i‖ ^ 2 + 2 * σ ^ 2 ≠ 0) :
    (channelModulusMatrix h_c ^ 2 + (2 * σ ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹ =
      Matrix.diagonal (fun s ↦ (channelModulusVec h_c s ^ 2 + 2 * σ ^ 2)⁻¹) := by
  have hdiag : channelModulusMatrix h_c ^ 2 + (2 * σ ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      Matrix.diagonal (fun s ↦ channelModulusVec h_c s ^ 2 + 2 * σ ^ 2) := by
    ext a b; by_cases hab : a = b <;> simp [channelModulusMatrix, sq, hab]
  rw [hdiag]; apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; cases a <;> simp [mul_inv_cancel₀ (hden _)]
  · simp [hab]

/-- Matrix formula `\mathbf{W_s} = \mathbf{H_r}^2 (\mathbf{H_r}^2 + 2\sigma^2 \mathbf{I})^{-1}`. -/
theorem signalWeightMatrix_eq_mul_inv (h_c : ι → ℂ) (σ : ℝ)
    (hden : ∀ i, ‖h_c i‖ ^ 2 + 2 * σ ^ 2 ≠ 0) :
    signalWeightMatrix h_c σ =
      channelModulusMatrix h_c ^ 2 * (channelModulusMatrix h_c ^ 2 + (2 * σ ^ 2) • 1)⁻¹ := by
  rw [signalWeightMatrix, inv_diagonal_channelModulus_add h_c σ hden, channelModulusMatrix, sq,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext s; cases s <;> simp [sq, div_eq_mul_inv]

/-- Matrix formula `\mathbf{W_n} = \mathbf{H_r} (\mathbf{H_r}^2 + 2\sigma^2 \mathbf{I})^{-1}`. -/
theorem noiseWeightMatrix_eq_mul_inv (h_c : ι → ℂ) (σ : ℝ)
    (hden : ∀ i, ‖h_c i‖ ^ 2 + 2 * σ ^ 2 ≠ 0) :
    noiseWeightMatrix h_c σ =
      channelModulusMatrix h_c * (channelModulusMatrix h_c ^ 2 + (2 * σ ^ 2) • 1)⁻¹ := by
  rw [noiseWeightMatrix, inv_diagonal_channelModulus_add h_c σ hden, channelModulusMatrix,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext s; cases s <;> simp [div_eq_mul_inv]

private lemma diagonal_realify_toEuclideanLin (d : ι → ℂ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (Matrix.diagonal d).realify.toEuclideanLin x =
      ofComplexSymbol (fun i ↦ d i * toComplexSymbol x i) := by
  ext s; cases s <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
      Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
      Matrix.diagonal_apply, apply_ite Complex.re, apply_ite Complex.im,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem mmseNoiseMatrix_toEuclideanLin_apply (h_c : ι → ℂ) (σ : ℝ) (n_c : ι → ℂ) :
    (mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c) =
      ofComplexSymbol (fun i ↦ (star (h_c i) * n_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)) := by
  rw [mmseNoiseMatrix_eq_diagonal_realify, diagonal_realify_toEuclideanLin,
    toComplexSymbol_ofComplexSymbol]
  congr 1; ext i; ring

private lemma noiseWeightMatrix_sq_eq_diagonal (h_c : ι → ℂ) (σ : ℝ) :
    noiseWeightMatrix h_c σ ^ 2 = Matrix.diagonal (fun s ↦ noiseWeightVec h_c σ s ^ 2) := by
  simp [noiseWeightMatrix, sq, Matrix.diagonal_mul_diagonal]

private theorem mmseNoiseMatrix_mul_smul_one_mul_transpose (h_c : ι → ℂ) (σ : ℝ) :
    mmseNoiseMatrix h_c σ * (σ ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) *
      (mmseNoiseMatrix h_c σ).transpose =
      (σ ^ 2) • noiseWeightMatrix h_c σ ^ 2 := by
  let d : ι → ℂ := fun i ↦ star (h_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)
  have hmul : Matrix.diagonal d * (Matrix.diagonal d).conjTranspose =
      Matrix.diagonal (fun i ↦ (((‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2)) ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; congr 1; ext i
    dsimp only [d]
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    congr 1; rw [norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [mmseNoiseMatrix_eq_diagonal_realify, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← Matrix.realify_conjTranspose, ← Matrix.realify_mul, hmul, noiseWeightMatrix_sq_eq_diagonal]
  congr 1; ext a b; cases a <;> cases b <;>
    simp only [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, Matrix.diagonal_apply,
      RCLike.re_to_complex, RCLike.im_to_complex, noiseWeightVec_inl, noiseWeightVec_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] <;> split_ifs <;>
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, neg_zero]

/-- Deterministic + noise decomposition of `\mathbf{y_r}` after MMSE equalization on a Rayleigh
fading channel. -/
theorem normalizeReshape_mmseEqualize_rayleighChannel (h_c : ι → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ) :
    normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c)) =
      (Real.sqrt (1 + σ ^ 2))⁻¹ •
        ((signalWeightMatrix h_c σ).toEuclideanLin x +
          (mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c)) := by
  rw [mmseNoiseMatrix_toEuclideanLin_apply]; dsimp [normalizeReshape]; congr 1; ext s
  cases s with
  | inl i =>
    rw [ofComplexSymbol_apply_inl, PiLp.add_apply, ofComplexSymbol_apply_inl,
      mmseEqualize_rayleighChannel, Complex.div_ofReal_re, Complex.div_ofReal_re]
    simp [Matrix.mulVec, dotProduct, signalWeightMatrix, Matrix.diagonal_apply, div_eq_mul_inv,
      -Complex.ofReal_pow]; ring
  | inr i =>
    rw [ofComplexSymbol_apply_inr, PiLp.add_apply, ofComplexSymbol_apply_inr,
      mmseEqualize_rayleighChannel, Complex.div_ofReal_im, Complex.div_ofReal_im]
    simp [Matrix.mulVec, dotProduct, signalWeightMatrix, Matrix.diagonal_apply, div_eq_mul_inv,
      -Complex.ofReal_pow]; ring

omit [DecidableEq ι] in
private lemma measurable_ofComplexSymbol :
    Measurable (ofComplexSymbol : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) :=
  (TauCeti.complexToRealEuclidean ι).continuous.measurable

private lemma map_ofComplexSymbol_complexAWGNLaw (σ : ℝ) :
    (complexAWGNLaw σ).map (ofComplexSymbol : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) =
      multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by
  rw [complexAWGNLaw,
    show (ofComplexSymbol : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) =
      TauCeti.complexToRealEuclidean ι from rfl,
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero,
    complexGaussianRealCovariance_complexAWGN]

/-- Conditional Gaussian distribution of the equalized real noise vector `\mathbf{n_r}` given
channel state `\mathbf{h_c}`. -/
theorem rayleigh_mmse_noise_law (h_c : ι → ℂ) (σ : ℝ) :
    (complexAWGNLaw σ).map
        (fun n_c ↦ (mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c)) =
      multivariateGaussian 0 ((σ ^ 2) • noiseWeightMatrix h_c σ ^ 2) := by
  have hmeas : Measurable (mmseNoiseMatrix h_c σ).toEuclideanLin :=
    (mmseNoiseMatrix h_c σ).toEuclideanLin.continuous_of_finiteDimensional.measurable
  change (complexAWGNLaw σ).map ((mmseNoiseMatrix h_c σ).toEuclideanLin ∘ ofComplexSymbol) = _
  rw [← Measure.map_map hmeas measurable_ofComplexSymbol, map_ofComplexSymbol_complexAWGNLaw]
  have hpsd : (σ ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  simpa only [map_zero, add_zero, mmseNoiseMatrix_mul_smul_one_mul_transpose] using
    TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) hpsd (mmseNoiseMatrix h_c σ) 0

private lemma rayleigh_mmse_noise_coord_law (h_c : ι → ℂ) (σ : ℝ) (s : ι ⊕ ι) :
    (complexAWGNLaw σ).map
        (fun n_c ↦ ((mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c)) s) =
      gaussianReal 0 (NNReal.mk (σ ^ 2 * noiseWeightVec h_c σ s ^ 2) (by positivity)) := by
  have hpsd : ((σ ^ 2) • noiseWeightMatrix h_c σ ^ 2).PosSemidef :=
    (noiseWeightMatrix_sq_posSemidef h_c σ).smul (sq_nonneg σ)
  have hmeas : Measurable (fun n_c : ι → ℂ ↦
      (mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c)) :=
    ((mmseNoiseMatrix h_c σ).toEuclideanLin.continuous_of_finiteDimensional.measurable).comp
      measurable_ofComplexSymbol
  change (complexAWGNLaw σ).map ((fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ y s) ∘
    (fun n_c ↦ (mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c))) = _
  rw [← Measure.map_map (by fun_prop) hmeas, rayleigh_mmse_noise_law,
    (measurePreserving_eval_multivariateGaussian hpsd (i := s)).map_eq]
  congr 1; apply NNReal.coe_injective
  simp only [Matrix.smul_apply, smul_eq_mul, Real.coe_toNNReal', NNReal.coe_mk,
    noiseWeightMatrix_sq_eq_diagonal, Matrix.diagonal_apply_eq]
  exact max_eq_left (mul_nonneg (sq_nonneg σ) (sq_nonneg _))

/-- Coordinatewise real noise marginal (`\label{renoise}`):
`\mathrm{Re}(h_{c,i}^H n_{c,i} / (|h_{c,i}|^2 + 2\sigma^2)) \mid h_{c,i} \sim
\mathcal{N}(0, \sigma^2 W_{n,i}^2)`. -/
theorem rayleigh_mmse_noise_re_law (h_c : ι → ℂ) (σ : ℝ) (i : ι) :
    (complexAWGNLaw σ).map
        (fun n_c ↦ ((star (h_c i) * n_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)).re) =
      gaussianReal 0
        (NNReal.mk (σ ^ 2 * noiseWeightVec h_c σ (Sum.inl i) ^ 2) (by positivity)) := by
  simpa [mmseNoiseMatrix_toEuclideanLin_apply] using rayleigh_mmse_noise_coord_law h_c σ (Sum.inl i)

/-- Coordinatewise imaginary noise marginal (`\label{imnoise}`):
`\mathrm{Im}(h_{c,i}^H n_{c,i} / (|h_{c,i}|^2 + 2\sigma^2)) \mid h_{c,i} \sim
\mathcal{N}(0, \sigma^2 W_{n,i}^2)`. -/
theorem rayleigh_mmse_noise_im_law (h_c : ι → ℂ) (σ : ℝ) (i : ι) :
    (complexAWGNLaw σ).map
        (fun n_c ↦ ((star (h_c i) * n_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)).im) =
      gaussianReal 0
        (NNReal.mk (σ ^ 2 * noiseWeightVec h_c σ (Sum.inr i) ^ 2) (by positivity)) := by
  simpa [mmseNoiseMatrix_toEuclideanLin_apply] using rayleigh_mmse_noise_coord_law h_c σ (Sum.inr i)

/-- Target conditional multivariate Gaussian law of `\mathbf{y_r}` given
`(\mathbf{x}, \mathbf{h_c})` under Rayleigh fading with MMSE equalization (`\label{zfyr}`). -/
def rayleighReceivedLaw (h_c : ι → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) : Measure (EuclideanSpace ℝ (ι ⊕ ι)) :=
  multivariateGaussian
    ((Real.sqrt (1 + σ ^ 2))⁻¹ • (signalWeightMatrix h_c σ).toEuclideanLin x)
    ((σ ^ 2 / (1 + σ ^ 2)) • noiseWeightMatrix h_c σ ^ 2)

theorem rayleighReceivedLaw_def (h_c : ι → ℂ) (σ : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    rayleighReceivedLaw h_c σ x =
      multivariateGaussian
        ((Real.sqrt (1 + σ ^ 2))⁻¹ • (signalWeightMatrix h_c σ).toEuclideanLin x)
        ((σ ^ 2 / (1 + σ ^ 2)) • noiseWeightMatrix h_c σ ^ 2) := by rfl

/-- **Proposition 1** (`\label{thm1}`, `\label{zfyr_final}`): With MMSE equalization under a
Rayleigh fading channel, the conditional distribution of `\mathbf{y_r}` given `\mathbf{x}` and
`\mathbf{h_c}` is `\mathcal{N}(\frac{1}{\sqrt{1+\sigma^2}}\mathbf{W_s}\mathbf{x},
\frac{\sigma^2}{1+\sigma^2}\mathbf{W_n}^2)`. -/
theorem rayleigh_mmse_conditional_law (h_c : ι → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (complexAWGNLaw σ).map
        (fun n_c ↦
          normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c))) =
      rayleighReceivedLaw h_c σ x := by
  have hdecomp :
      (fun n_c ↦
          normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c))) =
        (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦
            (Real.sqrt (1 + σ ^ 2))⁻¹ • (signalWeightMatrix h_c σ).toEuclideanLin x +
              (Real.sqrt (1 + σ ^ 2))⁻¹ • z) ∘
          (fun n_c ↦ (mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c)) := by
    ext n_c; simp [normalizeReshape_mmseEqualize_rayleighChannel, smul_add]
  have hmeas : Measurable (fun n_c : ι → ℂ ↦
      (mmseNoiseMatrix h_c σ).toEuclideanLin (ofComplexSymbol n_c)) :=
    ((mmseNoiseMatrix h_c σ).toEuclideanLin.continuous_of_finiteDimensional.measurable).comp
      measurable_ofComplexSymbol
  have hpsd : ((σ ^ 2) • noiseWeightMatrix h_c σ ^ 2).PosSemidef :=
    (noiseWeightMatrix_sq_posSemidef h_c σ).smul (sq_nonneg σ)
  have hscale : ((Real.sqrt (1 + σ ^ 2))⁻¹) ^ 2 • ((σ ^ 2) • noiseWeightMatrix h_c σ ^ 2) =
      (σ ^ 2 / (1 + σ ^ 2)) • noiseWeightMatrix h_c σ ^ 2 := by
    rw [smul_smul, inv_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]
  rw [hdecomp, ← Measure.map_map (by fun_prop) hmeas, rayleigh_mmse_noise_law,
    TauCeti.Probability.map_add_smul_multivariateGaussian _ hpsd]
  simp only [smul_zero, add_zero, hscale, rayleighReceivedLaw]

/-- Target conditional multivariate Gaussian law of `\mathbf{y_r}` given `\mathbf{x}` under an
AWGN channel (`\mathbf{W_s} = \mathbf{I}_{2k}`, `\mathbf{W_n} = \mathbf{I}_{2k}`). -/
def awgnReceivedLaw (σ : ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) : Measure (EuclideanSpace ℝ (ι ⊕ ι)) :=
  multivariateGaussian
    ((Real.sqrt (1 + σ ^ 2))⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin x)
    ((σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ^ 2)

theorem awgnReceivedLaw_def (σ : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    awgnReceivedLaw σ x =
      multivariateGaussian
        ((Real.sqrt (1 + σ ^ 2))⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin x)
        ((σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ^ 2) := by rfl

theorem awgnReceivedLaw_eq_simplified (σ : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    awgnReceivedLaw σ x =
      multivariateGaussian ((Real.sqrt (1 + σ ^ 2))⁻¹ • x)
        ((σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by simp [awgnReceivedLaw]

/-- **Proposition 2** (`\label{thm2}`): Under an AWGN channel (`\mathbf{y_c} = \mathbf{x_c} +
\mathbf{n_c}` without equalization), the conditional distribution of `\mathbf{y_r}` given
`\mathbf{x}` is `\mathcal{N}(\frac{1}{\sqrt{1+\sigma^2}}\mathbf{W_s}\mathbf{x},
\frac{\sigma^2}{1+\sigma^2}\mathbf{W_n}^2)` with `\mathbf{W_s} = \mathbf{I}_{2k}` and
`\mathbf{W_n} = \mathbf{I}_{2k}`. -/
theorem awgn_conditional_law (σ : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (complexAWGNLaw σ).map
        (fun n_c ↦ normalizeReshape σ (awgnChannel (toComplexSymbol x) n_c)) =
      awgnReceivedLaw σ x := by
  have hdecomp :
      (fun n_c ↦ normalizeReshape σ (awgnChannel (toComplexSymbol x) n_c)) =
        (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦
            (Real.sqrt (1 + σ ^ 2))⁻¹ • x + (Real.sqrt (1 + σ ^ 2))⁻¹ • z) ∘
          (ofComplexSymbol : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) := by
    ext n_c
    have hlin : ofComplexSymbol (awgnChannel (toComplexSymbol x) n_c) =
        x + ofComplexSymbol n_c := by
      ext s; cases s <;> simp [awgnChannel_apply, toComplexSymbol_apply]
    simp [normalizeReshape, hlin, smul_add]
  have hpsd : (σ ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [hdecomp, ← Measure.map_map (by fun_prop) measurable_ofComplexSymbol,
    map_ofComplexSymbol_complexAWGNLaw,
    TauCeti.Probability.map_add_smul_multivariateGaussian _ hpsd]
  simp only [smul_zero, add_zero, awgnReceivedLaw, one_pow, smul_smul]
  congr 1
  · simp
  · congr 1; rw [inv_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]

/-- Noise reparameterization of the post-equalization signal (`eq. (14)`):
`\mathbf{y_r} = \frac{1}{\sqrt{1+\sigma^2}}\mathbf{W_s}\mathbf{x} +
\frac{\sigma}{\sqrt{1+\sigma^2}}\mathbf{W_n}\epsilon`. -/
def reparameterizedReceived {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W_s W_n : Matrix κ κ ℝ) (σ : ℝ) (x ε : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (Real.sqrt (1 + σ ^ 2))⁻¹ • W_s.toEuclideanLin x +
    (σ / Real.sqrt (1 + σ ^ 2)) • W_n.toEuclideanLin ε

theorem reparameterizedReceived_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W_s W_n : Matrix κ κ ℝ) (σ : ℝ) (x ε : EuclideanSpace ℝ κ) :
    reparameterizedReceived W_s W_n σ x ε =
      (Real.sqrt (1 + σ ^ 2))⁻¹ • W_s.toEuclideanLin x +
        (σ / Real.sqrt (1 + σ ^ 2)) • W_n.toEuclideanLin ε := by rfl

/-- Exact pathwise realization of the noise reparameterization (`eq. (14)`): for phase-aligned
complex noise `n_{c,i} = \sigma (h_{c,i} / |h_{c,i}|) (\epsilon_{\mathrm{re},i} +
j\epsilon_{\mathrm{im},i})` (`h_{c,i} \neq 0`), `normalizeReshape σ (mmseEqualize h_c σ
(rayleighChannel h_c x_c n_c))` equals `reparameterizedReceived (signalWeightMatrix h_c σ)
(noiseWeightMatrix h_c σ) σ x ε`. -/
theorem normalizeReshape_mmseEqualize_rayleighChannel_reparam
    (h_c : ι → ℂ) (hh : ∀ i, h_c i ≠ 0) (σ : ℝ)
    (x ε : EuclideanSpace ℝ (ι ⊕ ι)) :
    let n_c : ι → ℂ := fun i ↦ (σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i
    normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c)) =
      reparameterizedReceived (signalWeightMatrix h_c σ) (noiseWeightMatrix h_c σ) σ x ε := by
  intro n_c
  have hprod (i : ι) : star (h_c i) * n_c i = ((σ * ‖h_c i‖ : ℝ) : ℂ) * toComplexSymbol ε i := by
    have hne : (‖h_c i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hh i))
    dsimp only [n_c]
    rw [show star (h_c i) * ((σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i) =
        (σ : ℂ) * ((h_c i * star (h_c i)) / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i by ring,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ hne, Complex.ofReal_mul]
  rw [normalizeReshape_mmseEqualize_rayleighChannel, reparameterizedReceived_def,
    mmseNoiseMatrix_toEuclideanLin_apply]
  simp_rw [hprod]
  ext s
  cases s with
  | inl i =>
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, ofComplexSymbol_apply_inl,
      Complex.div_ofReal_re]
    simp [Matrix.mulVec, dotProduct, noiseWeightMatrix, Matrix.diagonal_apply, div_eq_mul_inv]; ring
  | inr i =>
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, ofComplexSymbol_apply_inr,
      Complex.div_ofReal_im]
    simp [Matrix.mulVec, dotProduct, noiseWeightMatrix, Matrix.diagonal_apply, div_eq_mul_inv]; ring

/-- Circular symmetry of complex AWGN: pushing forward standard real Gaussian noise
`\epsilon \sim \mathcal{N}(0, \mathbf{I}_{2k})` along the phase-aligned map
`n_{c,i} = \sigma (h_{c,i} / |h_{c,i}|) (\epsilon_{\mathrm{re},i} + j\epsilon_{\mathrm{im},i})`
(`h_{c,i} \neq 0`) yields `complexAWGNLaw σ` (`\mathbb{CN}(0, 2\sigma^2 \mathbf{I})`), closing
the distributional equivalence with `normalizeReshape_mmseEqualize_rayleighChannel_reparam`. -/
theorem map_phaseAligned_stdGaussian_eq_complexAWGNLaw
    (h_c : ι → ℂ) (hh : ∀ i, h_c i ≠ 0) (σ : ℝ) :
    (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).map
        (fun ε ↦ (fun i ↦ (σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i)) =
      complexAWGNLaw σ := by
  let d : ι → ℂ := fun i ↦ (σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ))
  let D : Matrix ι ι ℂ := Matrix.diagonal d
  have hcomp :
      (fun ε : EuclideanSpace ℝ (ι ⊕ ι) ↦
          (fun i ↦ (σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i)) =
        (TauCeti.complexToRealEuclidean ι).symm ∘ D.realify.toEuclideanLin := by
    ext ε i
    change d i * toComplexSymbol ε i = toComplexSymbol (D.realify.toEuclideanLin ε) i
    rw [diagonal_realify_toEuclideanLin, toComplexSymbol_ofComplexSymbol]
  have hnorm_d (i : ι) : d i * star (d i) = ((σ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    congr 1; simp [d, div_self (norm_ne_zero_iff.mpr (hh i))]
  have hDD : D * D.conjTranspose = (σ ^ 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Pi.star_apply, hnorm_d]; simp [Complex.real_smul]
    · simp [hij]
  have hcov : D.realify * (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * D.realify.transpose =
      TauCeti.Probability.complexGaussianRealCovariance
        ((2 * σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
    rw [Matrix.mul_one, ← Matrix.realify_conjTranspose, ← Matrix.realify_mul, hDD,
      Matrix.realify_smul, Matrix.realify_one, complexGaussianRealCovariance_complexAWGN]
  have haff : (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).map D.realify.toEuclideanLin =
      multivariateGaussian 0 (D.realify * 1 * D.realify.transpose) := by
    simpa only [map_zero, add_zero] using
      TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (ι ⊕ ι)) Matrix.PosSemidef.one D.realify 0
  rw [hcomp,
    ← Measure.map_map (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable
      D.realify.toEuclideanLin.continuous_of_finiteDimensional.measurable,
    haff, hcov, complexAWGNLaw, TauCeti.Probability.properComplexGaussianMeasure_def, map_zero]

/-- Pushing forward standard Gaussian noise `\epsilon \sim \mathcal{N}(0, \mathbf{I})` under
`reparameterizedReceived` yields `\mathcal{N}(\frac{1}{\sqrt{1+\sigma^2}}\mathbf{W_s}\mathbf{x},
\frac{\sigma^2}{1+\sigma^2}\mathbf{W_n}^2)` when `\mathbf{W_n}` is symmetric. -/
theorem map_reparameterizedReceived_stdGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W_s W_n : Matrix κ κ ℝ) (hWn : W_n.IsSymm) (σ : ℝ) (x : EuclideanSpace ℝ κ) :
    (multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map (reparameterizedReceived W_s W_n σ x) =
      multivariateGaussian
        ((Real.sqrt (1 + σ ^ 2))⁻¹ • W_s.toEuclideanLin x)
        ((σ ^ 2 / (1 + σ ^ 2)) • W_n ^ 2) := by
  let L : Matrix κ κ ℝ := (σ / Real.sqrt (1 + σ ^ 2)) • W_n
  have hfun : reparameterizedReceived W_s W_n σ x =
      fun ε ↦ L.toEuclideanLin ε + (Real.sqrt (1 + σ ^ 2))⁻¹ • W_s.toEuclideanLin x := by
    ext ε; simp [reparameterizedReceived, L, add_comm]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one]
  simp only [map_zero, zero_add]
  congr 1
  simp only [L, Matrix.mul_one, Matrix.transpose_smul, hWn.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rw [← sq, div_pow, Real.sq_sqrt (by positivity), ← sq W_n]

theorem map_reparameterizedReceived_rayleigh_eq_receivedLaw
    (h_c : ι → ℂ) (σ : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).map
        (reparameterizedReceived (signalWeightMatrix h_c σ) (noiseWeightMatrix h_c σ) σ x) =
      rayleighReceivedLaw h_c σ x :=
  (map_reparameterizedReceived_stdGaussian _ _ (noiseWeightMatrix_isSymm h_c σ) σ x).trans
    (rayleighReceivedLaw_def h_c σ x).symm

theorem map_reparameterizedReceived_awgn_eq_receivedLaw
    (σ : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).map
        (reparameterizedReceived 1 1 σ x) = awgnReceivedLaw σ x :=
  (map_reparameterizedReceived_stdGaussian 1 1 Matrix.isSymm_one σ x).trans
    (awgnReceivedLaw_def σ x).symm

end FiniteDimChannel

end Papers.arxiv_2305_09161
