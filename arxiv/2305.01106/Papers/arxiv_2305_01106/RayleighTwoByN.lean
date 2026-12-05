module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Khojastehnia, Ioannis Lambadaris,
   Ramy H Gohary, Sergey Loyka, "Optimal Power Assignment for MIMO Channels Under Joint Total
   and Per-Group Power Constraints", arXiv:2305.01106 (v1), https://arxiv.org/abs/2305.01106v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2305_01106.RayleighMatrix
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# $2 \times n$ Rayleigh Fading Lemmas 3–4 and Section V Analytical Rate Formulas

This module formalizes Appendix D Lemmas 3 and 4 for $2 \times n$ i.i.d. Rayleigh fading MIMO
channels, together with the Section V exponential-integral rate identity (`\eqref{eq.Ei}`) on
canonical `Real.expIntegralE1` / `Real.cauchyExpIntegral` and the Jensen upper bound
(`\eqref{eq.uppC}`), from Khojastehnia, Lambadaris, Gohary, and Loyka (`arXiv:2305.01106v1`),
under standard Lean axioms.

## Main declarations

* **Appendix D $2 \times n$ Rayleigh Fading Lemmas 3 & 4**:
  `gramMatrix2`, `w₁`, `w₂`, `w₃`, `colSignFlip2`, `map_neg_w₃_rayleighMimoMeasure`,
  `map_w₁_w₂_neg_w₃_rayleighMimoMeasure`,
  `det_one_add_mul_conjTranspose_eq_det_one_add_gram_mul`, `det_one_add_gram_mul_re_fin2`,
  `det_one_add_diag_fin2_eq`, `det_re_one_add_le_of_posSemidef_fin2`,
  `log_det_add_log_det_colSignFlip2_le_two_mul_log_diag`,
  `ergodicMimoRate_fin2_le_integral_log_diag`, `integral_log_diag_fin2_eq_ergodicMimoDiagRate`,
  `ergodicMimoRate_fin2_le_diagonal`.
* **Section V Exponential-Integral Identity (`\eqref{eq.Ei}`) & Jensen Bound (`\eqref{eq.uppC}`)**:
  `cauchyExpIntegral_eq_integral_Iio`, `integral_log_one_add_mul_exp_neg_Ioi`,
  `integral_log_one_add_mul_exp_neg_Ioi_eq_neg_cauchyExpIntegral`,
  `integral_log_one_add_mul_expMeasure_one`,
  `integral_log_one_add_norm_sq_mul_rayleighRowMeasure`,
  `integrable_log_one_add_mul_of_integrable_log`, `integrable_log_one_add_mul_of_nonneg`,
  `integral_log_one_add_mul_le`, `integral_sum_log_one_add_mul_le`.

## Source correspondence

- Appendix D Lemmas 3 & 4 (`\label{lemma.w3}`, lines 672–743): `w₃_eq_sum`,
  `map_neg_w₃_rayleighMimoMeasure`,
  `map_w₁_w₂_neg_w₃_rayleighMimoMeasure`, `det_one_add_gram_mul_re_fin2`,
  `ergodicMimoRate_fin2_le_integral_log_diag`, `ergodicMimoRate_fin2_le_diagonal`.
- Section V (`\label{eq.Ei}`, lines 421–432):
  `cauchyExpIntegral_eq_integral_Iio`, `integral_log_one_add_mul_exp_neg_Ioi`,
  `integral_log_one_add_mul_exp_neg_Ioi_eq_neg_cauchyExpIntegral`,
  `integral_log_one_add_norm_sq_mul_rayleighRowMeasure`, `integral_sum_log_one_add_mul_le`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III errata.
-/

public section

noncomputable section

open Finset Function Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped ComplexOrder Matrix MatrixOrder Topology ENNReal

namespace Papers.arxiv_2305_01106

/-! ### 1. Appendix D: $2 \times n$ Rayleigh Fading Lemmas 3 & 4 -/

section TwoByNRayleighFading

variable {n : ℕ}

private theorem MeasurePreserving.map_comp' {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → γ} (hg : Measurable g) :
    μ.map (g ∘ f) = ν.map g := by
  rw [← Measure.map_map hg hf.measurable, hf.map_eq]

private theorem MeasurePreserving.integral_comp'' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := hf.map_eq.symm ▸ hg
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg']

private theorem MeasurePreserving.integrable_comp_of_integrable' {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (g ∘ f) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hf)

/-- The $2 \times 2$ channel Gram matrix `W = Hᴴ * H` of an $n \times 2$ MIMO channel `H`. -/
def gramMatrix2 (H : Matrix (Fin n) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Hᴴ * H

theorem gramMatrix2_def (H : Matrix (Fin n) (Fin 2) ℂ) : gramMatrix2 H = Hᴴ * H := by rfl

/-- First diagonal entry `w₁(H) = Re((Hᴴ H)_{00})` of the $2 \times 2$ channel Gram matrix. -/
def w₁ (H : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  (gramMatrix2 H 0 0).re

/-- Second diagonal entry `w₂(H) = Re((Hᴴ H)_{11})` of the $2 \times 2$ channel Gram matrix. -/
def w₂ (H : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  (gramMatrix2 H 1 1).re

/-- Off-diagonal entry `w₃(H) = (Hᴴ H)_{01}` of the $2 \times 2$ channel Gram matrix. -/
def w₃ (H : Matrix (Fin n) (Fin 2) ℂ) : ℂ :=
  gramMatrix2 H 0 1

theorem w₁_eq_sum_norm_sq (H : Matrix (Fin n) (Fin 2) ℂ) :
    w₁ H = ∑ i : Fin n, ‖H i 0‖ ^ 2 := by
  simp only [w₁, gramMatrix2, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem w₂_eq_sum_norm_sq (H : Matrix (Fin n) (Fin 2) ℂ) :
    w₂ H = ∑ i : Fin n, ‖H i 1‖ ^ 2 := by
  simp only [w₂, gramMatrix2, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Explicit inner-product expansion `w₃(H) = ∑ i, conj(H_{i,0}) H_{i,1}` (equation (57)). -/
theorem w₃_eq_sum (H : Matrix (Fin n) (Fin 2) ℂ) :
    w₃ H = ∑ i : Fin n, star (H i 0) * H i 1 := by
  simp [w₃, gramMatrix2, Matrix.mul_apply]

theorem posSemidef_gramMatrix2 (H : Matrix (Fin n) (Fin 2) ℂ) :
    (gramMatrix2 H).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self H

theorem norm_sq_w₃_le_w₁_mul_w₂ (H : Matrix (Fin n) (Fin 2) ℂ) :
    ‖w₃ H‖ ^ 2 ≤ w₁ H * w₂ H := by
  simpa only [w₁, w₂, w₃, RCLike.normSq_eq_def', RCLike.re_eq_complex_re] using
    (posSemidef_gramMatrix2 H).normSq_le 0 1

/-- The $2 \times 2$ unitary column-sign-flip matrix `diag(1, -1)`. -/
def colSignFlip2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, (-1 : ℂ)]

theorem colSignFlip2_mem_unitaryGroup :
    colSignFlip2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colSignFlip2, Matrix.mul_apply, Matrix.diagonal_apply]

theorem measurePreserving_mul_colSignFlip2 (n : ℕ) :
    MeasurePreserving (fun H : Matrix (Fin n) (Fin 2) ℂ ↦ H * colSignFlip2)
      (rayleighMimoMeasure n 2) (rayleighMimoMeasure n 2) :=
  measurePreserving_mul_unitary_rayleighMimoMeasure colSignFlip2_mem_unitaryGroup

@[simp]
theorem w₁_mul_colSignFlip2 (H : Matrix (Fin n) (Fin 2) ℂ) :
    w₁ (H * colSignFlip2) = w₁ H := by
  simp [w₁_eq_sum_norm_sq, colSignFlip2, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem w₂_mul_colSignFlip2 (H : Matrix (Fin n) (Fin 2) ℂ) :
    w₂ (H * colSignFlip2) = w₂ H := by
  simp [w₂_eq_sum_norm_sq, colSignFlip2, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem w₃_mul_colSignFlip2 (H : Matrix (Fin n) (Fin 2) ℂ) :
    w₃ (H * colSignFlip2) = -w₃ H := by
  simp [w₃_eq_sum, colSignFlip2, Matrix.mul_apply, Fin.sum_univ_two, ← Finset.sum_neg_distrib]

/-- **Lemma 3**: under the i.i.d. Rayleigh fading law
`rayleighMimoMeasure n 2`, the off-diagonal Gram entry `w₃` has a negation-invariant
distribution. -/
theorem map_neg_w₃_rayleighMimoMeasure (n : ℕ) :
    (rayleighMimoMeasure n 2).map (fun H ↦ -w₃ H) = (rayleighMimoMeasure n 2).map w₃ := by
  have hw₃ : Measurable (w₃ : Matrix (Fin n) (Fin 2) ℂ → ℂ) :=
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_elem 0 1).measurable
  have hcomp : (fun H : Matrix (Fin n) (Fin 2) ℂ ↦ -w₃ H) =
      w₃ ∘ fun H : Matrix (Fin n) (Fin 2) ℂ ↦ H * colSignFlip2 := by
    ext H; simp
  rw [hcomp]
  exact MeasurePreserving.map_comp' (measurePreserving_mul_colSignFlip2 n) hw₃

/-- **Joint law invariance of `(w₁, w₂, w₃)` under sign reversal of `w₃` (Lemma 3)**:
`(w₁, w₂, -w₃)` has the same joint distribution as `(w₁, w₂, w₃)` under
`rayleighMimoMeasure n 2`. -/
theorem map_w₁_w₂_neg_w₃_rayleighMimoMeasure (n : ℕ) :
    (rayleighMimoMeasure n 2).map (fun H ↦ (w₁ H, w₂ H, -w₃ H)) =
      (rayleighMimoMeasure n 2).map (fun H ↦ (w₁ H, w₂ H, w₃ H)) := by
  have hW : Continuous (gramMatrix2 : Matrix (Fin n) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_id
  have hmeas : Measurable (fun H : Matrix (Fin n) (Fin 2) ℂ ↦ (w₁ H, w₂ H, w₃ H)) :=
    Measurable.prodMk (Complex.continuous_re.comp (hW.matrix_elem 0 0)).measurable
      (Measurable.prodMk (Complex.continuous_re.comp (hW.matrix_elem 1 1)).measurable
        (hW.matrix_elem 0 1).measurable)
  have hcomp : (fun H : Matrix (Fin n) (Fin 2) ℂ ↦ (w₁ H, w₂ H, -w₃ H)) =
      (fun H ↦ (w₁ H, w₂ H, w₃ H)) ∘ fun H : Matrix (Fin n) (Fin 2) ℂ ↦ H * colSignFlip2 := by
    ext H <;> simp
  rw [hcomp]
  exact MeasurePreserving.map_comp' (measurePreserving_mul_colSignFlip2 n) hmeas

/-- Weinstein–Aronszajn determinant identity `(1 + H * R * Hᴴ).det = (1 + (Hᴴ * H) * R).det`
(Appendix D step `(a)`, line 727). -/
theorem det_one_add_mul_conjTranspose_eq_det_one_add_gram_mul {m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :
    (1 + H * R * Hᴴ).det = (1 + (Hᴴ * H) * R).det := by
  rw [Matrix.det_one_add_mul_comm (H * R) Hᴴ, Matrix.mul_assoc]

/-- **Explicit $2 \times 2$ determinant expansion (Appendix D line 728)** for Hermitian `R`:
`Re det(I + W R) = (r₁ r₂ - |r₃|²)(w₁ w₂ - |w₃|²) + w₁ r₁ + w₂ r₂ + 1 + 2 Re(w₃ r₃*)`. -/
theorem det_one_add_gram_mul_re_fin2 (H : Matrix (Fin n) (Fin 2) ℂ)
    {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R.IsHermitian) :
    (1 + (Hᴴ * H) * R).det.re =
      ((R 0 0).re * (R 1 1).re - ‖R 0 1‖ ^ 2) * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) +
        w₁ H * (R 0 0).re + w₂ H * (R 1 1).re + 1 + 2 * (w₃ H * star (R 0 1)).re := by
  have hW : (gramMatrix2 H).IsHermitian := (posSemidef_gramMatrix2 H).isHermitian
  have hW00 : (gramMatrix2 H 0 0).im = 0 := by
    have h := congrArg Complex.im (hW.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hW11 : (gramMatrix2 H 1 1).im = 0 := by
    have h := congrArg Complex.im (hW.apply 1 1)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hW10 : gramMatrix2 H 1 0 = star (w₃ H) := (hW.apply 1 0).symm
  have hR00 : (R 0 0).im = 0 := by
    have h := congrArg Complex.im (hR.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hR11 : (R 1 1).im = 0 := by
    have h := congrArg Complex.im (hR.apply 1 1)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hR10 : R 1 0 = star (R 0 1) := (hR.apply 1 0).symm
  change (1 + gramMatrix2 H * R).det.re = _
  rw [Matrix.det_one_add_fin_two, Matrix.det_mul, Matrix.trace_fin_two,
    Matrix.det_fin_two (gramMatrix2 H), Matrix.det_fin_two R]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, w₁, w₂, w₃, hW10, hR10,
    Complex.add_re, Complex.one_re, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hW00, hW11, hR00, hR11,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The diagonalized $2 \times 2$ determinant polynomial
`r₁ r₂ (w₁(H) w₂(H) - |w₃(H)|²) + w₁(H) r₁ + w₂(H) r₂ + 1` equals
`Re det(1 + H * diag(r₁, r₂) * Hᴴ)`. -/
theorem det_one_add_diag_fin2_eq (H : Matrix (Fin n) (Fin 2) ℂ) (r₁ r₂ : ℝ) :
    (1 + H * diagComplex ![r₁, r₂] * Hᴴ).det.re =
      r₁ * r₂ * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) + w₁ H * r₁ + w₂ H * r₂ + 1 := by
  have hR : (diagComplex ![r₁, r₂]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagComplex_def]
  rw [det_one_add_mul_conjTranspose_eq_det_one_add_gram_mul,
    det_one_add_gram_mul_re_fin2 H hR]
  simp

/-- Pointwise step `(b)` of Appendix D Lemma 4 (line 729):
`Re det(1 + H R Hᴴ) ≤ r₁ r₂ (w₁ w₂ - |w₃|²) + w₁ r₁ + w₂ r₂ + 1 + 2 Re(w₃ r₃*)`. -/
theorem det_re_one_add_le_of_posSemidef_fin2 (H : Matrix (Fin n) (Fin 2) ℂ)
    {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R.PosSemidef) :
    (1 + H * R * Hᴴ).det.re ≤
      (R 0 0).re * (R 1 1).re * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) +
        w₁ H * (R 0 0).re + w₂ H * (R 1 1).re + 1 + 2 * (w₃ H * star (R 0 1)).re := by
  rw [det_one_add_mul_conjTranspose_eq_det_one_add_gram_mul,
    det_one_add_gram_mul_re_fin2 H hR.isHermitian]
  have hw : 0 ≤ w₁ H * w₂ H - ‖w₃ H‖ ^ 2 := sub_nonneg.mpr (norm_sq_w₃_le_w₁_mul_w₂ H)
  have hr : 0 ≤ ‖R 0 1‖ ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hr hw]

/-- Pointwise steps `(b)`–`(d)` of Appendix D Lemma 4 (lines 728–734), averaging over `H` and
`H * colSignFlip2`. -/
theorem log_det_add_log_det_colSignFlip2_le_two_mul_log_diag (H : Matrix (Fin n) (Fin 2) ℂ)
    {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R.PosSemidef) :
    Real.log (1 + H * R * Hᴴ).det.re +
        Real.log (1 + (H * colSignFlip2) * R * (H * colSignFlip2)ᴴ).det.re ≤
      2 * Real.log ((R 0 0).re * (R 1 1).re * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) +
        w₁ H * (R 0 0).re + w₂ H * (R 1 1).re + 1) := by
  set A := (R 0 0).re * (R 1 1).re * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) +
    w₁ H * (R 0 0).re + w₂ H * (R 1 1).re + 1
  set B := 2 * (w₃ H * star (R 0 1)).re
  have h1 : 1 ≤ (1 + H * R * Hᴴ).det.re := one_le_det_re_one_add_mul_conjTranspose H hR
  have h2 : 1 ≤ (1 + (H * colSignFlip2) * R * (H * colSignFlip2)ᴴ).det.re :=
    one_le_det_re_one_add_mul_conjTranspose (H * colSignFlip2) hR
  have hle1 : (1 + H * R * Hᴴ).det.re ≤ A + B := det_re_one_add_le_of_posSemidef_fin2 H hR
  have hle2 : (1 + (H * colSignFlip2) * R * (H * colSignFlip2)ᴴ).det.re ≤ A - B := by
    have h := det_re_one_add_le_of_posSemidef_fin2 (H * colSignFlip2) hR
    simp only [w₁_mul_colSignFlip2, w₂_mul_colSignFlip2, w₃_mul_colSignFlip2, norm_neg,
      neg_mul, Complex.neg_re] at h
    linarith
  have hApB : 0 < A + B := by linarith
  have hAmB : 0 < A - B := by linarith
  have hA_pos : 0 < A := by linarith
  calc Real.log (1 + H * R * Hᴴ).det.re +
        Real.log (1 + (H * colSignFlip2) * R * (H * colSignFlip2)ᴴ).det.re
      ≤ Real.log (A + B) + Real.log (A - B) :=
        add_le_add (Real.log_le_log (by linarith) hle1) (Real.log_le_log (by linarith) hle2)
    _ = Real.log ((A + B) * (A - B)) := (Real.log_mul hApB.ne' hAmB.ne').symm
    _ ≤ Real.log (A ^ 2) :=
        Real.log_le_log (mul_pos hApB hAmB) (by nlinarith [sq_nonneg B])
    _ = 2 * Real.log A := by rw [Real.log_pow, Nat.cast_ofNat]

/-- **Lemma 4 (`\label{lemma.diagonalR}`, equation `\eqref{eq.upper.C*}`, lines 717–737)**:
for any $2 \times 2$ positive semidefinite transmit covariance `R` with diagonal entries
`r₁ = Re(R_{00})`, `r₂ = Re(R_{11})`,
`ergodicMimoRate n 2 R ≤ ∫ H, Real.log (r₁ r₂ (w₁ w₂ - |w₃|²) + w₁ r₁ + w₂ r₂ + 1)`. -/
theorem ergodicMimoRate_fin2_le_integral_log_diag {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hR : R.PosSemidef) :
    ergodicMimoRate n 2 R ≤
      ∫ H, Real.log ((R 0 0).re * (R 1 1).re * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) +
        w₁ H * (R 0 0).re + w₂ H * (R 1 1).re + 1) ∂(rayleighMimoMeasure n 2) := by
  set r₁ := (R 0 0).re
  set r₂ := (R 1 1).re
  have hr : ∀ i : Fin 2, 0 ≤ (![r₁, r₂] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simpa [diagVec_apply] using diagVec_nonneg_of_posSemidef hR _
  have hint_R := integrable_log_det_rayleighMimoMeasure (n := n) hR
  have hmp := measurePreserving_mul_colSignFlip2 n
  have hint_flip : Integrable
      (fun H : Matrix (Fin n) (Fin 2) ℂ ↦
        Real.log (1 + (H * colSignFlip2) * R * (H * colSignFlip2)ᴴ).det.re)
      (rayleighMimoMeasure n 2) :=
    MeasurePreserving.integrable_comp_of_integrable' hmp hint_R
  have hint_diag : Integrable
      (fun H : Matrix (Fin n) (Fin 2) ℂ ↦
        Real.log (r₁ * r₂ * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) + w₁ H * r₁ + w₂ H * r₂ + 1))
      (rayleighMimoMeasure n 2) := by
    refine (integrable_log_det_diagComplex_rayleighMimoMeasure (n := n) hr).congr
      (ae_of_all _ fun H ↦ ?_)
    dsimp only
    rw [det_one_add_diag_fin2_eq]
  have heq_flip : (∫ H, Real.log (1 + (H * colSignFlip2) * R * (H * colSignFlip2)ᴴ).det.re
      ∂(rayleighMimoMeasure n 2)) = ergodicMimoRate n 2 R := by
    rw [ergodicMimoRate_def]
    exact MeasurePreserving.integral_comp'' hmp hint_R.aestronglyMeasurable
  have hsum_le := integral_mono (hint_R.add hint_flip) (hint_diag.const_mul 2)
    fun H ↦ log_det_add_log_det_colSignFlip2_le_two_mul_log_diag H hR
  rw [Pi.add_def, integral_add hint_R hint_flip, heq_flip, integral_const_mul,
    ← ergodicMimoRate_def] at hsum_le
  linarith

/-- **Achievement of the Lemma 4 upper bound at `r₃ = 0`**: the right-hand side of
`ergodicMimoRate_fin2_le_integral_log_diag` equals `ergodicMimoDiagRate n 2 ![r₁, r₂]`. -/
theorem integral_log_diag_fin2_eq_ergodicMimoDiagRate (r₁ r₂ : ℝ) :
    (∫ H, Real.log (r₁ * r₂ * (w₁ H * w₂ H - ‖w₃ H‖ ^ 2) + w₁ H * r₁ + w₂ H * r₂ + 1)
      ∂(rayleighMimoMeasure n 2)) = ergodicMimoDiagRate n 2 ![r₁, r₂] := by
  rw [ergodicMimoDiagRate_def, ergodicMimoRate_def]
  refine integral_congr_ae (ae_of_all _ fun H ↦ ?_)
  dsimp only
  rw [det_one_add_diag_fin2_eq]

/-- Corollary of Lemma 4: for any $2 \times 2$ positive semidefinite
covariance `R`, `ergodicMimoRate n 2 R ≤ ergodicMimoDiagRate n 2 ![(R 0 0).re, (R 1 1).re]`. -/
theorem ergodicMimoRate_fin2_le_diagonal {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R.PosSemidef) :
    ergodicMimoRate n 2 R ≤ ergodicMimoDiagRate n 2 ![(R 0 0).re, (R 1 1).re] := by
  rw [← integral_log_diag_fin2_eq_ergodicMimoDiagRate]
  exact ergodicMimoRate_fin2_le_integral_log_diag hR

end TwoByNRayleighFading

/-! ### 2. Section V Analytical Formulas: Exponential Integral (`\eqref{eq.Ei}`) & Jensen Bound -/

section SectionVFormulas

variable {m : ℕ}

/-- Integral representation of the canonical exponential integral `Real.cauchyExpIntegral` on
`(-∞, 0)` matching Section V line 427:
$\mathrm{Ei}(y) = \int_{-\infty}^y \frac{e^t}{t}\,dt$ for $y < 0$. -/
theorem cauchyExpIntegral_eq_integral_Iio {y : ℝ} (hy : y < 0) :
    Real.cauchyExpIntegral y = ∫ t in Iio y, Real.exp t / t := by
  rw [Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg hy, Real.expIntegralE1_apply]
  have hneg : (∫ t in Iio y, Real.exp t / t) =
      ∫ u in Ioi (-y), Real.exp (-u) / (-u) := by
    simp_rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.integral_neg_eq_self]
    congr 1; funext u
    simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi]
    split_ifs with h1 h2 h2 <;> [rfl; linarith; linarith; rfl]
  rw [hneg]
  simp_rw [div_neg, integral_neg]

private theorem integral_comp_add_right_Ioi_zero (f : ℝ → ℝ) (d : ℝ) :
    (∫ x in Ioi (0 : ℝ), f (x + d)) = ∫ t in Ioi d, f t := by
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  have key : ∀ t, Set.indicator (Ioi (0 : ℝ)) (fun t ↦ f (t + d)) t =
      Set.indicator (Ioi d) f (t + d) := by
    intro t
    simp only [Set.indicator, Set.mem_Ioi]
    split_ifs with h1 h2 h2 <;> [rfl; linarith; linarith; rfl]
  simp_rw [key]
  exact MeasureTheory.integral_add_right_eq_self _ d

private theorem integrableOn_log_one_add_mul_exp_neg_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun g : ℝ ↦ Real.log (1 + g * p) * Real.exp (-g)) (Ioi 0) := by
  have hdom : IntegrableOn (fun g : ℝ ↦ p * (g ^ (1 : ℕ) * Real.exp (-(1 * g)))) (Ioi 0) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one).const_mul p
  have hmeas : AEStronglyMeasurable (fun g : ℝ ↦ Real.log (1 + g * p) * Real.exp (-g))
      (volume.restrict (Ioi 0)) := by
    have hm : Measurable (fun g : ℝ ↦ Real.log (1 + g * p) * Real.exp (-g)) := by fun_prop
    exact hm.aestronglyMeasurable
  refine hdom.mono' hmeas
    (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun g (hg : 0 < g) ↦ ?_)
  have hgp : 0 < g * p := mul_pos hg hp
  have hlog0 : 0 ≤ Real.log (1 + g * p) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + g * p) ≤ g * p := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + g * p)
  rw [Real.norm_of_nonneg (mul_nonneg hlog0 (Real.exp_pos _).le)]
  simp only [pow_one, one_mul]
  nlinarith [Real.exp_pos (-g)]

private theorem integrableOn_div_one_add_mul_exp_neg_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun g : ℝ ↦ p / (1 + g * p) * -Real.exp (-g)) (Ioi 0) := by
  have hdom : IntegrableOn (fun g : ℝ ↦ p * Real.exp (-g)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul p
  have hmeas : AEStronglyMeasurable (fun g : ℝ ↦ p / (1 + g * p) * -Real.exp (-g))
      (volume.restrict (Ioi 0)) := by
    have hm : Measurable (fun g : ℝ ↦ p / (1 + g * p) * -Real.exp (-g)) := by fun_prop
    exact hm.aestronglyMeasurable
  refine hdom.mono' hmeas
    (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun g (hg : 0 < g) ↦ ?_)
  have h1 : 1 ≤ 1 + g * p := by linarith [mul_pos hg hp]
  have hdiv : p / (1 + g * p) ≤ p := div_le_self hp.le h1
  have hdiv0 : 0 ≤ p / (1 + g * p) := div_nonneg hp.le (by linarith)
  rw [norm_mul, Real.norm_of_nonneg hdiv0, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

/-- **Section V exponential-integral rate formula (`\label{eq.Ei}`, lines 424–425)** on canonical
`Real.expIntegralE1`: for `p > 0`,
`∫_{0}^{∞} ln(1 + g p) e^{-g} dg = e^{1/p} E₁(1/p)`. -/
theorem integral_log_one_add_mul_exp_neg_Ioi {p : ℝ} (hp : 0 < p) :
    (∫ g in Ioi (0 : ℝ), Real.log (1 + g * p) * Real.exp (-g)) =
      Real.exp (1 / p) * Real.expIntegralE1 (1 / p) := by
  let u : ℝ → ℝ := fun g ↦ Real.log (1 + g * p)
  let u' : ℝ → ℝ := fun g ↦ p / (1 + g * p)
  let v : ℝ → ℝ := fun g ↦ -Real.exp (-g)
  let v' : ℝ → ℝ := fun g ↦ Real.exp (-g)
  have hu : ∀ g ∈ Ioi (0 : ℝ), HasDerivAt u (u' g) g := fun g (hg : 0 < g) ↦ by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x * p) p g := by
      simpa using (hasDerivAt_id g).mul_const p |>.const_add 1
    exact hinner.log (by linarith [mul_pos hg hp])
  have hv : ∀ g ∈ Ioi (0 : ℝ), HasDerivAt v (v' g) g := fun g _ ↦ by
    have h := (hasDerivAt_neg g).exp.neg
    rwa [mul_neg, mul_one, neg_neg] at h
  have h_zero : Tendsto (fun x : ℝ ↦ u x * v x) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ u x * v x) 0 := by
      refine ContinuousAt.mul ?_ ((Real.continuous_exp.comp continuous_neg).neg.continuousAt)
      exact ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt).log
        (by norm_num)
    have h0 : u 0 * v 0 = 0 := by simp [u, v]
    have hcont' : Tendsto (fun x : ℝ ↦ u x * v x) (𝓝 0) (𝓝 0) := by
      simpa [h0] using hcont.tendsto
    exact hcont'.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    have hlim : Tendsto (fun g : ℝ ↦ p * (g ^ (1 : ℕ) * Real.exp (-g))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul p
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with g (hg : 0 < g)
    have hgp : 0 < g * p := mul_pos hg hp
    have hlog0 : 0 ≤ Real.log (1 + g * p) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + g * p) ≤ g * p := by
      simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + g * p)
    simp only [Pi.mul_apply, u, v, norm_mul, norm_neg, Real.norm_of_nonneg hlog0,
      Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]
    nlinarith [Real.exp_pos (-g)]
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
    (integrableOn_log_one_add_mul_exp_neg_Ioi hp)
    (integrableOn_div_one_add_mul_exp_neg_Ioi hp) h_zero h_infty
  dsimp only [u, u', v, v'] at hibp
  rw [hibp, sub_zero, zero_sub, ← integral_neg]
  have hpoint : ∀ g ∈ Ioi (0 : ℝ),
      -(p / (1 + g * p) * -Real.exp (-g)) =
        Real.exp (1 / p) * (Real.exp (-(g + 1 / p)) / (g + 1 / p)) := by
    intro g (hg : 0 < g)
    have hpos : 0 < 1 + g * p := by linarith [mul_pos hg hp]
    have hpos2 : 0 < g + 1 / p := by positivity
    have hexp : Real.exp (-g) = Real.exp (1 / p) * Real.exp (-(g + 1 / p)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    field_simp [hp.ne', hpos.ne', hpos2.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_comp_add_right_Ioi_zero (fun t ↦ Real.exp (-t) / t) (1 / p),
    Real.expIntegralE1_apply]

/-- Section V `\eqref{eq.Ei}` expressed in terms of canonical `Real.cauchyExpIntegral (-1 / p)`:
$\int_0^\infty \ln(1 + g p) e^{-g}\,dg = -e^{1/p}\mathrm{Ei}(-1/p)$. -/
theorem integral_log_one_add_mul_exp_neg_Ioi_eq_neg_cauchyExpIntegral {p : ℝ} (hp : 0 < p) :
    (∫ g in Ioi (0 : ℝ), Real.log (1 + g * p) * Real.exp (-g)) =
      -Real.exp (1 / p) * Real.cauchyExpIntegral (-1 / p) := by
  have hpos : 0 < 1 / p := one_div_pos.mpr hp
  rw [integral_log_one_add_mul_exp_neg_Ioi hp, neg_div,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hpos]
  ring

/-- Expectation of `ln(1 + g p)` under the unit-mean exponential law `expMeasure 1`
equals `e^{1/p} E₁(1/p) = -e^{1/p} Ei(-1/p)`. -/
theorem integral_log_one_add_mul_expMeasure_one {p : ℝ} (hp : 0 < p) :
    (∫ g, Real.log (1 + g * p) ∂(expMeasure 1)) =
      Real.exp (1 / p) * Real.expIntegralE1 (1 / p) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos,
    ← integral_log_one_add_mul_exp_neg_Ioi hp]
  refine setIntegral_congr_fun measurableSet_Ioi fun g _ ↦ ?_
  simp [mul_comm]

/-- First equality of `\eqref{eq.Ei}` (lines 423–427): for a standard proper complex Gaussian
channel vector `h ~ rayleighRowMeasure m` and `g = ‖h i‖²`,
`E_h[ln(1 + ‖h i‖² p)] = ∫_{0}^{∞} ln(1 + g p) e^{-g} dg = e^{1/p} E₁(1/p) = -e^{1/p} Ei(-1/p)`. -/
theorem integral_log_one_add_norm_sq_mul_rayleighRowMeasure (i : Fin m) {p : ℝ} (hp : 0 < p) :
    (∫ h, Real.log (1 + ‖h i‖ ^ 2 * p) ∂(rayleighRowMeasure m)) =
      -Real.exp (1 / p) * Real.cauchyExpIntegral (-1 / p) := by
  have hlaw : (rayleighRowMeasure m).map (fun h : Fin m → ℂ ↦ ‖h i‖ ^ 2) = expMeasure 1 := by
    have h := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin m → ℂ) Matrix.PosSemidef.one i
    simpa [rayleighRowMeasure_def] using h
  have hmeas_g : Measurable (fun g : ℝ ↦ Real.log (1 + g * p)) := by fun_prop
  have hmeas_h : Measurable (fun h : Fin m → ℂ ↦ ‖h i‖ ^ 2) := by fun_prop
  have hmeas_ae : AEStronglyMeasurable (fun g : ℝ ↦ Real.log (1 + g * p))
      ((rayleighRowMeasure m).map (fun h : Fin m → ℂ ↦ ‖h i‖ ^ 2)) :=
    hmeas_g.aestronglyMeasurable
  rw [← integral_log_one_add_mul_exp_neg_Ioi_eq_neg_cauchyExpIntegral hp,
    integral_log_one_add_mul_exp_neg_Ioi hp, ← integral_log_one_add_mul_expMeasure_one hp, ← hlaw,
    integral_map hmeas_h.aemeasurable hmeas_ae]

/-- Sharp logarithmic integrability transfer: on a finite measure space, if `g ≥ 0` is measurable
and `ω ↦ Real.log (1 + g ω)` is integrable, then `ω ↦ Real.log (1 + g ω * p)` is integrable for
every `p ≥ 0`. -/
theorem integrable_log_one_add_mul_of_integrable_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} {p : ℝ}
    (hg_meas : AEMeasurable g μ) (hg_log : Integrable (fun ω ↦ Real.log (1 + g ω)) μ)
    (hg_nn : ∀ ω, 0 ≤ g ω) (hp : 0 ≤ p) :
    Integrable (fun ω ↦ Real.log (1 + g ω * p)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (1 + g ω * p)) μ :=
    (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add (hg_meas.mul_const p))).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ Real.log (max 1 p) + Real.log (1 + g ω)) μ :=
    (integrable_const (Real.log (max 1 p))).add hg_log
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  have hgp : 0 ≤ g ω * p := mul_nonneg (hg_nn ω) hp
  have h1p : 0 < max 1 p := lt_of_lt_of_le zero_lt_one (le_max_left 1 p)
  have h1g : 0 < 1 + g ω := by linarith [hg_nn ω]
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    ← Real.log_mul h1p.ne' h1g.ne']
  refine Real.log_le_log (by linarith) ?_
  have hle1 : 1 ≤ max 1 p := le_max_left 1 p
  have hlep : p ≤ max 1 p := le_max_right 1 p
  nlinarith [hg_nn ω]

/-- Integrability of `ω ↦ Real.log (1 + g ω * p)` for any nonnegative integrable random variable
`g` and nonnegative power `p ≥ 0`. -/
theorem integrable_log_one_add_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {p : ℝ} (hg_int : Integrable g μ) (hg_nn : ∀ ω, 0 ≤ g ω) (hp : 0 ≤ p) :
    Integrable (fun ω ↦ Real.log (1 + g ω * p)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (1 + g ω * p)) μ :=
    (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add (hg_int.aestronglyMeasurable.aemeasurable.mul_const p)))
      |>.aestronglyMeasurable
  refine (hg_int.mul_const p).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  have hgp : 0 ≤ g ω * p := mul_nonneg (hg_nn ω) hp
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + g ω * p)

/-- Single-stream Jensen inequality `E[ln(1 + g p)] ≤ ln(1 + E[g] p)` for a nonnegative
integrable random variable `g` on a probability space and `p ≥ 0`. -/
theorem integral_log_one_add_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {p : ℝ} (hg_int : Integrable g μ)
    (hg_nn : ∀ ω, 0 ≤ g ω) (hp : 0 ≤ p) :
    (∫ ω, Real.log (1 + g ω * p) ∂μ) ≤ Real.log (1 + (∫ ω, g ω ∂μ) * p) := by
  set c := ∫ ω, g ω ∂μ
  have hc : 0 ≤ c := integral_nonneg hg_nn
  have hcp : 0 < 1 + c * p := by linarith [mul_nonneg hc hp]
  have hint_log := integrable_log_one_add_mul_of_nonneg hg_int hg_nn hp
  have hsub : Integrable (fun ω ↦ g ω - c) μ := hg_int.sub (integrable_const c)
  have hint_rhs : Integrable
      (fun ω ↦ Real.log (1 + c * p) + (p / (1 + c * p)) * (g ω - c)) μ :=
    (integrable_const (Real.log (1 + c * p))).add (hsub.const_mul (p / (1 + c * p)))
  have hle : (∫ ω, Real.log (1 + g ω * p) ∂μ) ≤
      ∫ ω, (Real.log (1 + c * p) + (p / (1 + c * p)) * (g ω - c)) ∂μ := by
    refine integral_mono hint_log hint_rhs fun ω ↦ ?_
    have hω : 0 < 1 + g ω * p := by linarith [mul_nonneg (hg_nn ω) hp]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hω hcp)
    rw [Real.log_div hω.ne' hcp.ne'] at hlog
    have hquot : (1 + g ω * p) / (1 + c * p) - 1 = (p / (1 + c * p)) * (g ω - c) := by
      field_simp [hcp.ne']
      ring
    linarith
  have hrhs : (∫ ω, (Real.log (1 + c * p) + (p / (1 + c * p)) * (g ω - c)) ∂μ) =
      Real.log (1 + c * p) := by
    rw [integral_add (integrable_const (Real.log (1 + c * p))) (hsub.const_mul (p / (1 + c * p))),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_sub hg_int (integrable_const c), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self, mul_zero, add_zero]
  exact hle.trans_eq hrhs

/-- **Section V Jensen upper bound on the ergodic orthogonal rate (`\label{eq.uppC}`, line 430)**:
`E[∑_{i=1}^m ln(1 + g_i p_i)] ≤ ∑_{i=1}^m ln(1 + E[g_i] p_i)`. -/
theorem integral_sum_log_one_add_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Fin m → Ω → ℝ} {p : Fin m → ℝ}
    (hg_int : ∀ i, Integrable (g i) μ) (hg_nn : ∀ i ω, 0 ≤ g i ω) (hp : ∀ i, 0 ≤ p i) :
    (∫ ω, (∑ i : Fin m, Real.log (1 + g i ω * p i)) ∂μ) ≤
      ∑ i : Fin m, Real.log (1 + (∫ ω, g i ω ∂μ) * p i) := by
  rw [integral_finsetSum _ fun i _ ↦
    integrable_log_one_add_mul_of_nonneg (hg_int i) (hg_nn i) (hp i)]
  exact Finset.sum_le_sum fun i _ ↦ integral_log_one_add_mul_le (hg_int i) (hg_nn i) (hp i)

end SectionVFormulas

end Papers.arxiv_2305_01106
