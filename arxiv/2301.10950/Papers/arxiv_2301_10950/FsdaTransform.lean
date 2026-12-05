module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ish Kumar Jain, Rohith Reddy Vennam, Raghav
   Subbaraman, Dinesh Bharadia, "mmFlexible: Flexible Directional Frequency Multiplexing for
   Multi-user mmWave Networks", arXiv:2301.10950 (v1), https://arxiv.org/abs/2301.10950v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2301_10950.ArrayModel
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# 2D FSDA Transform, Least-Squares Estimation, Peak Extraction, and Quantization

This module formalizes the Frequency-Space to Delay-Antenna (FSDA) algorithm from Section 4.3
(`sec:design-est`) and the uniform $b$-bit delay/phase quantization model from Sections 3.2, 4.3,
and Appendix B of `arXiv:2301.10950v1`.

## Main declarations

* `Papers.arxiv_2301_10950.fsdaForwardTransform`,
  `Papers.arxiv_2301_10950.fsdaInverseTransform`: discrete 2D transform
  $\mathbf{G} = \mathbf{U}\mathbf{W}\mathbf{V}$ and Moore-Penrose pseudoinverse estimator
  $\hat{\mathbf{W}} = \mathbf{U}^\dagger \mathbf{G}_{\mathrm{desired}} \mathbf{V}^\dagger$ stated
  directly on canonical `Matrix.pinv` from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`.
* `Papers.arxiv_2301_10950.binaryDesiredGainMatrix`: binary desired frequency-space gain
  matrix $\mathbf{G}_{\mathrm{desired}}$.
* `Papers.arxiv_2301_10950.frobenius_norm_sq_sub_fsdaForwardTransform_eq`,
  `Papers.arxiv_2301_10950.frobenius_norm_sq_fsdaInverseTransform_le`,
  `Papers.arxiv_2301_10950.frobenius_norm_sq_fsdaInverseTransform_eq_iff`: exact Pythagorean
  Frobenius-norm decomposition (stated on Mathlib's canonical `Matrix.Norms.Frobenius` norm),
  global least-squares optimality, and uniqueness of $\hat{\mathbf{W}} =
  \mathbf{U}^\dagger \mathbf{G}_{\mathrm{desired}} \mathbf{V}^\dagger$ assuming only
  $\mathbf{U}^\dagger \mathbf{U} = \mathbf{I}_K$ and $\mathbf{V}\mathbf{V}^\dagger = \mathbf{I}_N$,
  together with the isometric specialization $\mathbf{U}^H \mathbf{U} = \mathbf{I}_K$,
  $\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$.
* `Papers.arxiv_2301_10950.normalizedDftMatrix`,
  `Papers.arxiv_2301_10950.normalizedSteeringMatrix`: concrete normalized DFT matrix and
  uniform-$\sin\theta$ steering matrix satisfying $\mathbf{U}^H \mathbf{U} = \mathbf{I}_K$ and
  $\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$ whenever $K \le M$ and $N \le D$, witnessing
  intended-domain non-vacuity of the FSDA recovery and optimality theorems.
* `Papers.arxiv_2301_10950.singleTapWeightMatrix`,
  `Papers.arxiv_2301_10950.norm_singleTapWeightMatrix_lt_peak_of_ne`,
  `Papers.arxiv_2301_10950.exp_arg_singleTapWeightMatrix_tap`: single-tap time-antenna weight
  matrix $\mathbf{W}(k, n) = e^{j\Phi_n}\delta_{k, k_n}$, strict peak uniqueness at $k_n$, and
  phase recovery at the peak.
* `Papers.arxiv_2301_10950.uniformQuantizeStep`, `Papers.arxiv_2301_10950.uniformQuantize`,
  `Papers.arxiv_2301_10950.uniformQuantize_mem_Ico`,
  `Papers.arxiv_2301_10950.abs_sub_uniformQuantize_le`: uniform $b$-bit quantizer over $[0, R)$
  with step $R / 2^b$ and quantization error bounds.

## Source correspondence

* `sec:design-est`, `eq:gain` (`4_software_design.tex:94-136`): `fsdaForwardTransform`,
  `fsdaForwardTransform_apply`, `binaryDesiredGainMatrix`, `fsdaInverseTransform`,
  `fsdaInverseTransform_fsdaForwardTransform`, `frobenius_norm_sq_sub_fsdaForwardTransform_eq`,
  `frobenius_norm_sq_fsdaInverseTransform_le`, `frobenius_norm_sq_fsdaInverseTransform_eq_iff`,
  `frobenius_norm_sq_sub_fsdaForwardTransform_isometric_eq`, `normalizedDftMatrix`,
  `normalizedDftMatrix_conjTranspose_mul_self`, `normalizedSteeringMatrix`,
  `normalizedSteeringMatrix_mul_conjTranspose_self`, `fsda_dft_steering_leastSquares_decomp`,
  `singleTapWeightMatrix`, `norm_singleTapWeightMatrix_le_peak`,
  `norm_singleTapWeightMatrix_lt_peak_of_ne`, `exp_arg_singleTapWeightMatrix_tap`,
  `uniformQuantize`, `uniformQuantize_mem_Ico`, `abs_sub_uniformQuantize_le`,
  `uniformQuantizeStep_six_bit_delay`, `uniformQuantizeStep_six_bit_phase`.
* Appendix B quantization trade-off (`9_appendix.tex:679-683`): `uniformQuantizeStep_anti`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10950

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Frobenius ComplexOrder

/-! ### 2D FSDA Forward and Inverse Transforms -/

/-- Forward 2D Frequency-Space to Delay-Antenna (FSDA) matrix transform
$\mathbf{G} = \mathbf{U}\mathbf{W}\mathbf{V}$ mapping a $K \times N$ time-antenna weight matrix
$\mathbf{W}$ to an $M \times D$ frequency-space gain matrix via time-to-frequency transform
$\mathbf{U} \in \mathbb{C}^{M \times K}$ and antenna-to-space steering matrix
$\mathbf{V} \in \mathbb{C}^{N \times D}$. -/
def fsdaForwardTransform {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ) : Matrix (Fin M) (Fin D) ℂ :=
  U * W * V

theorem fsdaForwardTransform_def {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ) :
    fsdaForwardTransform U W V = U * W * V :=
  rfl

/-- Entrywise expansion of the 2D FSDA transform:
$\mathbf{G}(m, d) = \sum_{k=0}^{K-1} \sum_{n=0}^{N-1}
\mathbf{U}(m, k) \mathbf{W}(k, n) \mathbf{V}(n, d)$. -/
theorem fsdaForwardTransform_apply {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (m : Fin M) (d : Fin D) :
    fsdaForwardTransform U W V m d =
      ∑ k : Fin K, ∑ n : Fin N, U m k * W k n * V n d := by
  simp only [fsdaForwardTransform, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Binary desired frequency-space gain matrix
$\mathbf{G}_{\mathrm{desired}} \in \mathbb{C}^{M \times D}$
having entry $1$ at active user frequency-direction cells and $0$ elsewhere. -/
def binaryDesiredGainMatrix {M D : ℕ} (active : Fin M → Fin D → Bool) :
    Matrix (Fin M) (Fin D) ℂ :=
  Matrix.of fun m d ↦ if active m d then (1 : ℂ) else 0

@[simp]
theorem binaryDesiredGainMatrix_apply {M D : ℕ} (active : Fin M → Fin D → Bool)
    (m : Fin M) (d : Fin D) :
    binaryDesiredGainMatrix active m d = if active m d then (1 : ℂ) else 0 :=
  rfl

/-- Inverse 2D FSDA transform $\hat{\mathbf{W}} = \mathbf{U}^\dagger \mathbf{G}_{\mathrm{desired}}
\mathbf{V}^\dagger$ estimating the $K \times N$ delay-phase profile matrix from a desired
$M \times D$ frequency-space response via the canonical Moore-Penrose pseudoinverse
`Matrix.pinv`. -/
noncomputable def fsdaInverseTransform {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (G_des : Matrix (Fin M) (Fin D) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ) : Matrix (Fin K) (Fin N) ℂ :=
  U.pinv * G_des * V.pinv

theorem fsdaInverseTransform_def {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (G_des : Matrix (Fin M) (Fin D) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ) :
    fsdaInverseTransform U G_des V = U.pinv * G_des * V.pinv :=
  rfl

/-- Exact recovery of the time-antenna weight matrix $\mathbf{W}$ by the 2D FSDA inverse transform
under the pseudoinverse conditions $\mathbf{U}^\dagger \mathbf{U} = \mathbf{I}_K$ and
$\mathbf{V}\mathbf{V}^\dagger = \mathbf{I}_N$. -/
@[simp]
theorem fsdaInverseTransform_fsdaForwardTransform {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (hU : U.pinv * U = 1) (hV : V * V.pinv = 1) :
    fsdaInverseTransform U (fsdaForwardTransform U W V) V = W := by
  unfold fsdaInverseTransform fsdaForwardTransform
  have hassoc : U.pinv * (U * W * V) * V.pinv = (U.pinv * U) * W * (V * V.pinv) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hU, hV, Matrix.one_mul, Matrix.mul_one]

/-! ### Frobenius-Norm Least-Squares Optimality -/

/-- Squared Mathlib Frobenius norm equals the sum of squared entry magnitudes
$\|\mathbf{A}\|_F^2 = \sum_{i,j} \|\mathbf{A}_{i,j}\|^2$. -/
theorem frobenius_norm_sq_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Expression of the squared Frobenius norm as the real trace
$\|\mathbf{A}\|_F^2 = \mathrm{Re}\,\mathrm{Tr}(\mathbf{A}^H \mathbf{A})$. -/
theorem frobenius_norm_sq_eq_re_trace_conjTranspose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  rw [frobenius_norm_sq_eq_sum]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Exact Pythagorean Frobenius-norm decomposition for the relaxed 2D FSDA optimization problem
$\min_{\mathbf{W}} \|\mathbf{G}_{\mathrm{desired}} - \mathbf{U}\mathbf{W}\mathbf{V}\|_F^2$
under the source conditions $\mathbf{U}^\dagger \mathbf{U} = \mathbf{I}_K$ and
$\mathbf{V}\mathbf{V}^\dagger = \mathbf{I}_N$. -/
theorem frobenius_norm_sq_sub_fsdaForwardTransform_eq {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (G_des : Matrix (Fin M) (Fin D) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (hU : U.pinv * U = 1) (hV : V * V.pinv = 1) :
    let W_hat := fsdaInverseTransform U G_des V
    ‖G_des - fsdaForwardTransform U W V‖ ^ 2 =
      ‖G_des - fsdaForwardTransform U W_hat V‖ ^ 2 +
        ‖fsdaForwardTransform U (W - W_hat) V‖ ^ 2 := by
  intro W_hat
  have hPU : (U * U.pinv)ᴴ = U * U.pinv := (Matrix.isHermitian_mul_pinv U).eq
  have hPV : (V.pinv * V)ᴴ = V.pinv * V := (Matrix.isHermitian_pinv_mul V).eq
  let R := G_des - fsdaForwardTransform U W_hat V
  let E := W_hat - W
  let F := fsdaForwardTransform U E V
  have hFE : F = fsdaForwardTransform U W_hat V - fsdaForwardTransform U W V := by
    dsimp [F, E, fsdaForwardTransform]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hsplit : G_des - fsdaForwardTransform U W V = R + F := by
    dsimp [R]
    rw [hFE]
    abel
  have hPU_U : (U * U.pinv) * U = U := by
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have hV_PV : V * (V.pinv * V) = V := by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hR_adj : Rᴴ = G_desᴴ - (V.pinv * V) * G_desᴴ * (U * U.pinv) := by
    dsimp [R, W_hat, fsdaForwardTransform, fsdaInverseTransform]
    have hUWV : U * (U.pinv * G_des * V.pinv) * V = (U * U.pinv) * G_des * (V.pinv * V) := by
      simp only [Matrix.mul_assoc]
    rw [hUWV, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPV, Matrix.conjTranspose_mul,
      hPU]
    simp only [Matrix.mul_assoc]
  have htr1 : Matrix.trace (Rᴴ * F) = 0 := by
    have hRF : Rᴴ * F = (G_desᴴ - (V.pinv * V) * G_desᴴ) * U * E * V := by
      rw [hR_adj]
      dsimp [F, fsdaForwardTransform]
      have h1 : (V.pinv * V) * G_desᴴ * (U * U.pinv) * (U * E * V) =
          (V.pinv * V) * G_desᴴ * ((U * U.pinv) * U) * E * V := by
        simp only [Matrix.mul_assoc]
      rw [Matrix.sub_mul, h1, hPU_U]
      simp only [Matrix.sub_mul, Matrix.mul_assoc]
    rw [hRF, Matrix.trace_mul_comm]
    have hvanish : V * ((G_desᴴ - (V.pinv * V) * G_desᴴ) * U * E) = 0 := by
      have h2 : V * ((G_desᴴ - (V.pinv * V) * G_desᴴ) * U * E) =
          (V * G_desᴴ - (V * (V.pinv * V)) * G_desᴴ) * U * E := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      rw [h2, hV_PV, sub_self, Matrix.zero_mul, Matrix.zero_mul]
    rw [hvanish, Matrix.trace_zero]
  have htr2 : Matrix.trace (Fᴴ * R) = 0 := by
    have hconj : Fᴴ * R = (Rᴴ * F)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hconj, Matrix.trace_conjTranspose, htr1, star_zero]
  have hF_neg : ‖F‖ ^ 2 = ‖fsdaForwardTransform U (W - W_hat) V‖ ^ 2 := by
    have hneg : F = -(fsdaForwardTransform U (W - W_hat) V) := by
      dsimp [F, E, fsdaForwardTransform]
      rw [show W_hat - W = -(W - W_hat) by abel, Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg, norm_neg]
  rw [hsplit, ← hF_neg, frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul R,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul F]
  have hexpand : (R + F)ᴴ * (R + F) = Rᴴ * R + Rᴴ * F + Fᴴ * R + Fᴴ * F := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [hexpand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr1, htr2,
    add_zero, add_zero, Complex.add_re]

/-- Global Frobenius-norm least-squares optimality of the FSDA pseudoinverse estimator
$\hat{\mathbf{W}} = \mathbf{U}^\dagger \mathbf{G}_{\mathrm{desired}} \mathbf{V}^\dagger$. -/
theorem frobenius_norm_sq_fsdaInverseTransform_le {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (G_des : Matrix (Fin M) (Fin D) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (hU : U.pinv * U = 1) (hV : V * V.pinv = 1) :
    let W_hat := fsdaInverseTransform U G_des V
    ‖G_des - fsdaForwardTransform U W_hat V‖ ^ 2 ≤
      ‖G_des - fsdaForwardTransform U W V‖ ^ 2 := by
  intro W_hat
  rw [frobenius_norm_sq_sub_fsdaForwardTransform_eq U V G_des W hU hV]
  linarith [sq_nonneg ‖fsdaForwardTransform U (W - W_hat) V‖]

/-- Uniqueness of the FSDA least-squares minimizer under Moore-Penrose pseudoinverses:
$\|\mathbf{G}_{\mathrm{desired}} - \mathbf{U}\mathbf{W}\mathbf{V}\|_F^2 =
\|\mathbf{G}_{\mathrm{desired}} - \mathbf{U}\hat{\mathbf{W}}\mathbf{V}\|_F^2$ if and only if
$\mathbf{W} = \hat{\mathbf{W}} = \mathbf{U}^\dagger \mathbf{G}_{\mathrm{desired}}
\mathbf{V}^\dagger$. -/
theorem frobenius_norm_sq_fsdaInverseTransform_eq_iff {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (G_des : Matrix (Fin M) (Fin D) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (hU : U.pinv * U = 1) (hV : V * V.pinv = 1) :
    let W_hat := fsdaInverseTransform U G_des V
    ‖G_des - fsdaForwardTransform U W V‖ ^ 2 =
      ‖G_des - fsdaForwardTransform U W_hat V‖ ^ 2 ↔ W = W_hat := by
  intro W_hat
  rw [frobenius_norm_sq_sub_fsdaForwardTransform_eq U V G_des W hU hV]
  rw [add_eq_left, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro hzero
    have hrec := fsdaInverseTransform_fsdaForwardTransform U (W - W_hat) V hU hV
    rw [hzero] at hrec
    have h0 : W - W_hat = 0 := by
      simpa [fsdaInverseTransform] using hrec.symm
    exact sub_eq_zero.mp h0
  · rintro rfl
    simp [W_hat, fsdaForwardTransform]

/-- For a matrix with orthonormal columns ($\mathbf{U}^H \mathbf{U} = \mathbf{I}_K$), the canonical
Moore-Penrose pseudoinverse equals its conjugate transpose: $\mathbf{U}^\dagger = \mathbf{U}^H$. -/
theorem pinv_eq_conjTranspose_of_conjTranspose_mul_self {M K : ℕ}
    {U : Matrix (Fin M) (Fin K) ℂ} (hU : Uᴴ * U = 1) :
    U.pinv = Uᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  · rw [hU, Matrix.one_mul]
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]
  · rw [hU]
    exact Matrix.isHermitian_one

/-- For a matrix with orthonormal rows ($\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$), the canonical
Moore-Penrose pseudoinverse equals its conjugate transpose: $\mathbf{V}^\dagger = \mathbf{V}^H$. -/
theorem pinv_eq_conjTranspose_of_mul_conjTranspose_self {N D : ℕ}
    {V : Matrix (Fin N) (Fin D) ℂ} (hV : V * Vᴴ = 1) :
    V.pinv = Vᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hV, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  · rw [hV]
    exact Matrix.isHermitian_one
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]

/-- Isometric simplification of `fsdaInverseTransform`: when $\mathbf{U}^H \mathbf{U} =
\mathbf{I}_K$ and $\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$, the pseudoinverse estimator simplifies
to $\hat{\mathbf{W}} = \mathbf{U}^H \mathbf{G}_{\mathrm{desired}} \mathbf{V}^H$. -/
theorem fsdaInverseTransform_eq_conjTranspose_of_isometric {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (G_des : Matrix (Fin M) (Fin D) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    fsdaInverseTransform U G_des V = Uᴴ * G_des * Vᴴ := by
  rw [fsdaInverseTransform_def, pinv_eq_conjTranspose_of_conjTranspose_mul_self hU,
    pinv_eq_conjTranspose_of_mul_conjTranspose_self hV]

/-- Isometric preservation of the Frobenius norm under left multiplication by $\mathbf{U}$ with
$\mathbf{U}^H \mathbf{U} = \mathbf{I}_K$ and right multiplication by $\mathbf{V}$ with
$\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$. -/
theorem frobenius_norm_sq_fsdaForwardTransform {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    ‖fsdaForwardTransform U W V‖ ^ 2 = ‖W‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul]
  congr 1
  unfold fsdaForwardTransform
  have h1 : Matrix.trace ((U * W * V)ᴴ * (U * W * V)) =
      Matrix.trace (Vᴴ * (Wᴴ * (Uᴴ * U) * W * V)) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, hU, Matrix.mul_one, Matrix.trace_mul_comm]
  have h2 : Matrix.trace (Wᴴ * W * V * Vᴴ) = Matrix.trace (Wᴴ * W * (V * Vᴴ)) := by
    simp only [Matrix.mul_assoc]
  rw [h2, hV, Matrix.mul_one]

/-- Isometric specialization of the FSDA Pythagorean identity when $\mathbf{U}^H\mathbf{U} =
\mathbf{I}_K$ and $\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$:
$\|\mathbf{G}_{\mathrm{desired}} - \mathbf{U}\mathbf{W}\mathbf{V}\|_F^2 =
\|\mathbf{G}_{\mathrm{desired}} - \mathbf{U}\hat{\mathbf{W}}\mathbf{V}\|_F^2 +
\|\mathbf{W} - \hat{\mathbf{W}}\|_F^2$ for
$\hat{\mathbf{W}} = \mathbf{U}^\dagger \mathbf{G}_{\mathrm{desired}} \mathbf{V}^\dagger =
\mathbf{U}^H \mathbf{G}_{\mathrm{desired}} \mathbf{V}^H$. -/
theorem frobenius_norm_sq_sub_fsdaForwardTransform_isometric_eq {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ)
    (V : Matrix (Fin N) (Fin D) ℂ)
    (G_des : Matrix (Fin M) (Fin D) ℂ)
    (W : Matrix (Fin K) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    let W_hat := fsdaInverseTransform U G_des V
    ‖G_des - fsdaForwardTransform U W V‖ ^ 2 =
      ‖G_des - fsdaForwardTransform U W_hat V‖ ^ 2 + ‖W - W_hat‖ ^ 2 := by
  intro W_hat
  have hUp : U.pinv * U = 1 := by
    rw [pinv_eq_conjTranspose_of_conjTranspose_mul_self hU, hU]
  have hVp : V * V.pinv = 1 := by
    rw [pinv_eq_conjTranspose_of_mul_conjTranspose_self hV, hV]
  rw [frobenius_norm_sq_sub_fsdaForwardTransform_eq U V G_des W hUp hVp,
    frobenius_norm_sq_fsdaForwardTransform U (W - W_hat) V hU hV]

/-! ### Concrete Normalized DFT and Steering Matrices (Intended-Domain Non-Vacuity) -/

private theorem sum_exp_fourier_eq_zero {L : ℕ} (hL : 0 < L) {q : ℤ}
    (hq0 : q ≠ 0) (hqL : |q| < (L : ℤ)) :
    (∑ m : Fin L,
        Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (q : ℂ) / (L : ℂ))) = 0 := by
  let z : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (q : ℂ) / (L : ℂ))
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hpow : ∀ m : ℕ,
      Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (q : ℂ) / (L : ℂ)) = z ^ m := by
    intro m
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum :
      (∑ m : Fin L,
          Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (q : ℂ) / (L : ℂ))) =
        ∑ m ∈ Finset.range L, z ^ m := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (q : ℂ) / (L : ℂ)))]
    exact Finset.sum_congr rfl fun m _ ↦ hpow m
  have hzL : z ^ L = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have hexp : (L : ℂ) * (2 * ↑Real.pi * Complex.I * (q : ℂ) / (L : ℂ)) =
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hLne]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hzne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨r, hr⟩ := hz1
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hq_eq : (q : ℂ) = (r : ℂ) * (L : ℂ) := by
      have h1 : (2 * ↑Real.pi * Complex.I) * ((q : ℂ) / (L : ℂ)) =
          (2 * ↑Real.pi * Complex.I) * (r : ℂ) := by
        calc
          (2 * ↑Real.pi * Complex.I) * ((q : ℂ) / (L : ℂ)) =
              2 * ↑Real.pi * Complex.I * (q : ℂ) / (L : ℂ) := by ring
          _ = (r : ℂ) * (2 * ↑Real.pi * Complex.I) := hr
          _ = (2 * ↑Real.pi * Complex.I) * (r : ℂ) := by ring
      have hdiv : (q : ℂ) / (L : ℂ) = (r : ℂ) := mul_left_cancel₀ h2piI h1
      exact (div_eq_iff hLne).mp hdiv
    have hq_int : q = r * (L : ℤ) := by
      exact_mod_cast hq_eq
    have hr0 : r ≠ 0 := by
      intro hrz
      rw [hrz, zero_mul] at hq_int
      exact hq0 hq_int
    have habs_r : (1 : ℤ) ≤ |r| := Int.one_le_abs hr0
    have habs_q : (L : ℤ) ≤ |q| := by
      rw [hq_int, abs_mul, abs_of_pos (Int.natCast_pos.mpr hL)]
      nlinarith
    omega
  rw [hsum, geom_sum_eq hzne, hzL, sub_self, zero_div]

/-- Normalized $M \times K$ discrete Fourier transform (DFT) matrix
$\mathbf{U}(m, k) = M^{-1/2} e^{-j 2\pi m k / M}$. -/
noncomputable def normalizedDftMatrix (M K : ℕ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦
    (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (M : ℂ))

/-- The normalized DFT matrix $\mathbf{U} \in \mathbb{C}^{M \times K}$ has orthonormal columns
($\mathbf{U}^H \mathbf{U} = \mathbf{I}_K$) whenever $0 < M$ and $K \le M$. -/
theorem normalizedDftMatrix_conjTranspose_mul_self {M K : ℕ} (hM : 0 < M) (hKM : K ≤ M) :
    (normalizedDftMatrix M K)ᴴ * normalizedDftMatrix M K = 1 := by
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsqrt_sq : (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) =
      ((M : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hMreal.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hterm : ∀ m : Fin M,
      (normalizedDftMatrix M K)ᴴ k₁ m * normalizedDftMatrix M K m k₂ =
        ((M : ℂ))⁻¹ *
          Complex.exp
            (2 * ↑Real.pi * Complex.I * (m : ℂ) * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℂ) / (M : ℂ)) := by
    intro m
    simp only [Matrix.conjTranspose_apply, normalizedDftMatrix, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (k₁ : ℂ) / (M : ℂ)) =
          2 * ↑Real.pi * Complex.I * (m : ℂ) * (k₁ : ℂ) / (M : ℂ) := by
      simp [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    calc
      ↑(Real.sqrt ↑M)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (k₁ : ℂ) / (M : ℂ)) *
          (↑(Real.sqrt ↑M)⁻¹ *
            Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (k₂ : ℂ) / (M : ℂ))) =
          (↑(Real.sqrt ↑M)⁻¹ * ↑(Real.sqrt ↑M)⁻¹) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (k₁ : ℂ) / (M : ℂ)) *
              Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (k₂ : ℂ) / (M : ℂ))) := by
        ring
      _ = ((M : ℂ))⁻¹ *
            Complex.exp
              (2 * ↑Real.pi * Complex.I * (m : ℂ) * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℂ) / (M : ℂ)) := by
        rw [hsqrt_sq, ← Complex.exp_add]
        congr 2
        push_cast
        ring
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum]
  split_ifs with hk
  · subst hk
    simp [Nat.cast_ne_zero.mpr hM.ne']
  · have hq0 : ((k₁ : ℤ) - (k₂ : ℤ)) ≠ 0 := by
      intro h
      exact hk (Fin.ext (by omega))
    have hqL : |(k₁ : ℤ) - (k₂ : ℤ)| < (M : ℤ) := by
      have hk1 : (k₁ : ℕ) < M := lt_of_lt_of_le k₁.isLt hKM
      have hk2 : (k₂ : ℕ) < M := lt_of_lt_of_le k₂.isLt hKM
      exact abs_lt.mpr ⟨by omega, by omega⟩
    rw [sum_exp_fourier_eq_zero hM hq0 hqL, mul_zero]

/-- Normalized $N \times D$ half-wavelength steering matrix
$\mathbf{V}(n, d) = D^{-1/2} V(n, \theta_d)$ sampled on the uniform sine-space grid
$\sin(\theta_d) = 2 d / D - 1$. -/
noncomputable def normalizedSteeringMatrix (N D : ℕ) : Matrix (Fin N) (Fin D) ℂ :=
  Matrix.of fun n d ↦
    (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
      steeringVector (Real.arcsin (2 * (d : ℝ) / (D : ℝ) - 1)) n

/-- The normalized uniform-$\sin\theta$ steering matrix $\mathbf{V} \in \mathbb{C}^{N \times D}$
has orthonormal rows ($\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$) whenever $0 < D$ and $N \le D$. -/
theorem normalizedSteeringMatrix_mul_conjTranspose_self {N D : ℕ} (hD : 0 < D) (hND : N ≤ D) :
    normalizedSteeringMatrix N D * (normalizedSteeringMatrix N D)ᴴ = 1 := by
  ext n₁ n₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hDreal : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrt_sq : (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) =
      ((D : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hDreal.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hsin : ∀ d : Fin D, Real.sin (Real.arcsin (2 * (d : ℝ) / (D : ℝ) - 1)) =
      2 * (d : ℝ) / (D : ℝ) - 1 := by
    intro d
    refine Real.sin_arcsin ?_ ?_
    · have h0 : (0 : ℝ) ≤ 2 * (d : ℝ) / (D : ℝ) := by positivity
      linarith
    · have hdlt : (d : ℝ) < (D : ℝ) := Nat.cast_lt.mpr d.isLt
      have hdiv : (d : ℝ) / (D : ℝ) < 1 := (div_lt_one hDreal).mpr hdlt
      have h2 : 2 * (d : ℝ) / (D : ℝ) = 2 * ((d : ℝ) / (D : ℝ)) := by ring
      linarith
  have hterm : ∀ d : Fin D,
      normalizedSteeringMatrix N D n₁ d * (normalizedSteeringMatrix N D)ᴴ d n₂ =
        (((D : ℂ))⁻¹ * Complex.exp (↑Real.pi * Complex.I * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℂ))) *
          Complex.exp
            (2 * ↑Real.pi * Complex.I * (d : ℂ) * (((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℂ) / (D : ℂ)) := by
    intro d
    simp only [Matrix.conjTranspose_apply, normalizedSteeringMatrix, Matrix.of_apply,
      steeringVector_def, hsin d, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ
            (-Complex.I * (((n₂ : ℝ) * Real.pi * (2 * (d : ℝ) / (D : ℝ) - 1) : ℝ) : ℂ)) =
          Complex.I * (((n₂ : ℝ) * Real.pi * (2 * (d : ℝ) / (D : ℝ) - 1) : ℝ) : ℂ) := by
      simp [map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    calc
      ↑(Real.sqrt ↑D)⁻¹ *
            Complex.exp
              (-Complex.I * (((n₁ : ℝ) * Real.pi * (2 * (d : ℝ) / (D : ℝ) - 1) : ℝ) : ℂ)) *
          (↑(Real.sqrt ↑D)⁻¹ *
            Complex.exp
              (Complex.I * (((n₂ : ℝ) * Real.pi * (2 * (d : ℝ) / (D : ℝ) - 1) : ℝ) : ℂ))) =
          (↑(Real.sqrt ↑D)⁻¹ * ↑(Real.sqrt ↑D)⁻¹) *
            (Complex.exp
                (-Complex.I * (((n₁ : ℝ) * Real.pi * (2 * (d : ℝ) / (D : ℝ) - 1) : ℝ) : ℂ)) *
              Complex.exp
                (Complex.I * (((n₂ : ℝ) * Real.pi * (2 * (d : ℝ) / (D : ℝ) - 1) : ℝ) : ℂ))) := by
        ring
      _ = (((D : ℂ))⁻¹ * Complex.exp (↑Real.pi * Complex.I * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℂ))) *
            Complex.exp
              (2 * ↑Real.pi * Complex.I * (d : ℂ) * (((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℂ) /
                (D : ℂ)) := by
        rw [hsqrt_sq, ← Complex.exp_add, mul_assoc ((D : ℂ)⁻¹), ← Complex.exp_add]
        congr 2
        push_cast
        have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
        field_simp [hDne]
        ring
  rw [Finset.sum_congr rfl fun d _ ↦ hterm d, ← Finset.mul_sum]
  split_ifs with hn
  · subst hn
    simp [Nat.cast_ne_zero.mpr hD.ne']
  · have hq0 : ((n₂ : ℤ) - (n₁ : ℤ)) ≠ 0 := by
      intro h
      exact hn (Fin.ext (by omega))
    have hqD : |(n₂ : ℤ) - (n₁ : ℤ)| < (D : ℤ) := by
      have hn1 : (n₁ : ℕ) < D := lt_of_lt_of_le n₁.isLt hND
      have hn2 : (n₂ : ℕ) < D := lt_of_lt_of_le n₂.isLt hND
      exact abs_lt.mpr ⟨by omega, by omega⟩
    rw [sum_exp_fourier_eq_zero hD hq0 hqD, mul_zero]

/-- Concrete intended-domain specialization of the 2D FSDA inverse recovery and Pythagorean
least-squares decomposition to the normalized DFT matrix `normalizedDftMatrix M K` and uniform
sine-space steering matrix `normalizedSteeringMatrix N D` whenever $0 < M$, $K \le M$, $0 < D$,
and $N \le D$. -/
theorem fsda_dft_steering_leastSquares_decomp {M K N D : ℕ}
    (hM : 0 < M) (hKM : K ≤ M) (hD : 0 < D) (hND : N ≤ D)
    (G_des : Matrix (Fin M) (Fin D) ℂ) (W : Matrix (Fin K) (Fin N) ℂ) :
    let U := normalizedDftMatrix M K
    let V := normalizedSteeringMatrix N D
    let W_hat := fsdaInverseTransform U G_des V
    W_hat = Uᴴ * G_des * Vᴴ ∧
      fsdaInverseTransform U (fsdaForwardTransform U W V) V = W ∧
      ‖G_des - fsdaForwardTransform U W V‖ ^ 2 =
        ‖G_des - fsdaForwardTransform U W_hat V‖ ^ 2 + ‖W - W_hat‖ ^ 2 := by
  have hU := normalizedDftMatrix_conjTranspose_mul_self hM hKM
  have hV := normalizedSteeringMatrix_mul_conjTranspose_self hD hND
  have hUp : (normalizedDftMatrix M K).pinv * normalizedDftMatrix M K = 1 := by
    rw [pinv_eq_conjTranspose_of_conjTranspose_mul_self hU, hU]
  have hVp : normalizedSteeringMatrix N D * (normalizedSteeringMatrix N D).pinv = 1 := by
    rw [pinv_eq_conjTranspose_of_mul_conjTranspose_self hV, hV]
  exact ⟨fsdaInverseTransform_eq_conjTranspose_of_isometric _ G_des _ hU hV,
    fsdaInverseTransform_fsdaForwardTransform _ W _ hUp hVp,
    frobenius_norm_sq_sub_fsdaForwardTransform_isometric_eq _ _ G_des W hU hV⟩

/-! ### Single-Tap Weight Matrix, Unique Peak Extraction & $b$-Bit Quantization -/

/-- Single-tap discrete time-antenna weight matrix $\mathbf{W}(k, n) = e^{j\Phi_n}\delta_{k, k_n}$
representing the delta constraint $\mathbf{W}(k, n) = e^{j\Phi_n}\delta(k T_s - \tau_n)$. -/
noncomputable def singleTapWeightMatrix {K N : ℕ}
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) : Matrix (Fin K) (Fin N) ℂ :=
  Matrix.of fun k n ↦ if k = tap n then Complex.exp (Complex.I * (Φ n : ℂ)) else 0

@[simp]
theorem singleTapWeightMatrix_apply {K N : ℕ}
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) (k : Fin K) (n : Fin N) :
    singleTapWeightMatrix Φ tap k n =
      if k = tap n then Complex.exp (Complex.I * (Φ n : ℂ)) else 0 :=
  rfl

/-- Applying the 2D FSDA forward transform $\mathbf{U}\mathbf{W}\mathbf{V}$ to a single-tap weight
matrix $\mathbf{W}(k, n) = e^{j\Phi_n}\delta_{k, k_n}$ collapses the delay-tap sum to the active
tap $k = k_n$ at each antenna. -/
theorem fsdaForwardTransform_singleTapWeightMatrix_apply {M K N D : ℕ}
    (U : Matrix (Fin M) (Fin K) ℂ) (V : Matrix (Fin N) (Fin D) ℂ)
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) (m : Fin M) (d : Fin D) :
    fsdaForwardTransform U (singleTapWeightMatrix Φ tap) V m d =
      ∑ n : Fin N, U m (tap n) * Complex.exp (Complex.I * (Φ n : ℂ)) * V n d := by
  rw [fsdaForwardTransform_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [singleTapWeightMatrix]

/-- Bridge between the 2D FSDA matrix model and the continuous DPA beamforming gain: when
$\mathbf{U}(m, k) = e^{j 2\pi f_m (k T_s)}$ and $\mathbf{V}(n, d) = V(n, \theta_d)$, the forward
transform of `singleTapWeightMatrix Φ tap` equals `dpaBeamformingGain` evaluated at delays
$\tau_n = k_n T_s$. -/
theorem fsdaForwardTransform_singleTap_eq_dpaBeamformingGain {M K N D : ℕ}
    (freq : Fin M → ℝ) (ang : Fin D → ℝ) (Ts : ℝ)
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) (m : Fin M) (d : Fin D) :
    let U : Matrix (Fin M) (Fin K) ℂ :=
      Matrix.of fun m' k ↦
        Complex.exp (Complex.I * ((2 * Real.pi * freq m' * ((k : ℝ) * Ts) : ℝ) : ℂ))
    let V : Matrix (Fin N) (Fin D) ℂ :=
      Matrix.of fun n d' ↦ steeringVector (ang d') n
    let Φ_ext : ℕ → ℝ := fun n ↦ if h : n < N then Φ ⟨n, h⟩ else 0
    let τ_ext : ℕ → ℝ := fun n ↦ if h : n < N then ((tap ⟨n, h⟩ : ℕ) : ℝ) * Ts else 0
    fsdaForwardTransform U (singleTapWeightMatrix Φ tap) V m d =
      dpaBeamformingGain N Φ_ext τ_ext (freq m) (ang d) := by
  intro U V Φ_ext τ_ext
  rw [fsdaForwardTransform_singleTapWeightMatrix_apply, dpaBeamformingGain_def,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dpaFreqWeight_eq_phasedArrayWeight_mul, phasedArrayWeight_def]
  have hΦ : Φ_ext n = Φ n := by simp [Φ_ext]
  have hτ : τ_ext n = ((tap n : ℕ) : ℝ) * Ts := by simp [τ_ext]
  rw [hΦ, hτ]
  dsimp only [U, V, Matrix.of_apply]
  ring

/-- At the active delay tap $k = k_n$, the single-tap weight entry has unit magnitude $1$. -/
theorem norm_singleTapWeightMatrix_tap {K N : ℕ}
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) (n : Fin N) :
    ‖singleTapWeightMatrix Φ tap (tap n) n‖ = 1 := by
  simp [singleTapWeightMatrix, Complex.norm_exp_I_mul_ofReal]

/-- At every inactive delay index $k \neq k_n$, the single-tap weight entry has magnitude $0$. -/
theorem norm_singleTapWeightMatrix_ne {K N : ℕ}
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) {k : Fin K} {n : Fin N} (hk : k ≠ tap n) :
    ‖singleTapWeightMatrix Φ tap k n‖ = 0 := by
  simp [singleTapWeightMatrix, hk]

/-- The active delay tap $k_n$ maximizes the column magnitude profile
$k \mapsto \|\mathbf{W}(k, n)\|$ of `singleTapWeightMatrix Φ tap`. -/
theorem norm_singleTapWeightMatrix_le_peak {K N : ℕ}
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) (k : Fin K) (n : Fin N) :
    ‖singleTapWeightMatrix Φ tap k n‖ ≤ ‖singleTapWeightMatrix Φ tap (tap n) n‖ := by
  by_cases hk : k = tap n
  · subst hk
    exact le_rfl
  · rw [norm_singleTapWeightMatrix_ne Φ tap hk, norm_singleTapWeightMatrix_tap]
    exact zero_le_one

/-- Strict peak uniqueness: every delay index $k \neq k_n$ has strictly smaller column magnitude
than the active delay tap $k_n$. -/
theorem norm_singleTapWeightMatrix_lt_peak_of_ne {K N : ℕ}
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) {k : Fin K} {n : Fin N} (hk : k ≠ tap n) :
    ‖singleTapWeightMatrix Φ tap k n‖ < ‖singleTapWeightMatrix Φ tap (tap n) n‖ := by
  rw [norm_singleTapWeightMatrix_ne Φ tap hk, norm_singleTapWeightMatrix_tap]
  exact zero_lt_one

/-- Phase recovery from the peak entry: taking the complex argument at the active delay tap
$k = k_n$ recovers the exact unit-modulus phase weight $e^{j\Phi_n}$. -/
theorem exp_arg_singleTapWeightMatrix_tap {K N : ℕ}
    (Φ : Fin N → ℝ) (tap : Fin N → Fin K) (n : Fin N) :
    Complex.exp (Complex.I * ((Complex.arg (singleTapWeightMatrix Φ tap (tap n) n) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Φ n : ℂ)) := by
  have hnorm : ‖singleTapWeightMatrix Φ tap (tap n) n‖ = 1 :=
    norm_singleTapWeightMatrix_tap Φ tap n
  have hpolar := Complex.norm_mul_exp_arg_mul_I (singleTapWeightMatrix Φ tap (tap n) n)
  rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at hpolar
  simpa [singleTapWeightMatrix] using hpolar

/-- Quantization step size $\Delta = R / 2^b$ of a uniform $b$-bit quantizer over range $[0, R)$. -/
noncomputable def uniformQuantizeStep (R : ℝ) (b : ℕ) : ℝ :=
  R / (2 : ℝ) ^ b

theorem uniformQuantizeStep_def (R : ℝ) (b : ℕ) :
    uniformQuantizeStep R b = R / (2 : ℝ) ^ b :=
  rfl

theorem uniformQuantizeStep_pos {R : ℝ} (hR : 0 < R) (b : ℕ) :
    0 < uniformQuantizeStep R b :=
  div_pos hR (pow_pos (by norm_num) b)

/-- Increasing the number of quantization bits $b$ monotonically refines the quantization step size
$R / 2^b$. -/
theorem uniformQuantizeStep_anti {R : ℝ} (hR : 0 ≤ R) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    uniformQuantizeStep R b₂ ≤ uniformQuantizeStep R b₁ := by
  unfold uniformQuantizeStep
  have hpow : (2 : ℝ) ^ b₁ ≤ (2 : ℝ) ^ b₂ := pow_le_pow_right₀ (by norm_num) hb
  exact div_le_div_of_nonneg_left hR (pow_pos (by norm_num) b₁) hpow

/-- Uniform $b$-bit floor quantizer mapping $x \in [0, R)$ to the discrete level
$\lfloor x / \Delta \rfloor \Delta$ with step $\Delta = R / 2^b$. -/
noncomputable def uniformQuantize (R : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  (⌊x / uniformQuantizeStep R b⌋ : ℝ) * uniformQuantizeStep R b

theorem uniformQuantize_def (R : ℝ) (b : ℕ) (x : ℝ) :
    uniformQuantize R b x =
      (⌊x / uniformQuantizeStep R b⌋ : ℝ) * uniformQuantizeStep R b :=
  rfl

/-- For any $x \in [0, R)$ with $R > 0$, the $b$-bit quantized value `uniformQuantize R b x` lies
in $[0, R)$. -/
theorem uniformQuantize_mem_Ico {R : ℝ} (hR : 0 < R) (b : ℕ)
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R) :
    uniformQuantize R b x ∈ Set.Ico 0 R := by
  have hstep : 0 < uniformQuantizeStep R b := uniformQuantizeStep_pos hR b
  refine ⟨?_, ?_⟩
  · unfold uniformQuantize
    have hfl : (0 : ℤ) ≤ ⌊x / uniformQuantizeStep R b⌋ :=
      Int.floor_nonneg.mpr (div_nonneg hx0 hstep.le)
    have hfl' : (0 : ℝ) ≤ (⌊x / uniformQuantizeStep R b⌋ : ℝ) := by
      exact_mod_cast hfl
    exact mul_nonneg hfl' hstep.le
  · unfold uniformQuantize
    have hle : (⌊x / uniformQuantizeStep R b⌋ : ℝ) * uniformQuantizeStep R b ≤ x :=
      (le_div_iff₀ hstep).mp (Int.floor_le _)
    exact hle.trans_lt hxR

/-- Quantization error bound for the $b$-bit uniform quantizer:
$0 \le x - q_b(x) < R / 2^b$, and in particular $|x - q_b(x)| \le R / 2^b$. -/
theorem abs_sub_uniformQuantize_le {R : ℝ} (hR : 0 < R) (b : ℕ) (x : ℝ) :
    |x - uniformQuantize R b x| ≤ uniformQuantizeStep R b := by
  have hstep : 0 < uniformQuantizeStep R b := uniformQuantizeStep_pos hR b
  have hlow : uniformQuantize R b x ≤ x := by
    unfold uniformQuantize
    exact (le_div_iff₀ hstep).mp (Int.floor_le _)
  have hhigh : x < uniformQuantize R b x + uniformQuantizeStep R b := by
    unfold uniformQuantize
    have hlt := Int.lt_floor_add_one (x / uniformQuantizeStep R b)
    have hmul := (div_lt_iff₀ hstep).mp hlt
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Over range $R = 6.4\text{ ns}$ with $b = 6$ bits ($2^6 = 64$ levels), the uniform delay
quantization step size is $0.1\text{ ns}$. -/
theorem uniformQuantizeStep_six_bit_delay :
    uniformQuantizeStep (64 / 10 : ℝ) 6 = (1 / 10 : ℝ) := by
  unfold uniformQuantizeStep
  norm_num

/-- Over phase range $R = 2\pi$ with $b = 6$ bits ($2^6 = 64$ levels), the uniform phase
quantization step size is $\pi / 32$. -/
theorem uniformQuantizeStep_six_bit_phase :
    uniformQuantizeStep (2 * Real.pi) 6 = Real.pi / 32 := by
  unfold uniformQuantizeStep
  ring

end Papers.arxiv_2301_10950
