module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01341.Defs
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# WMMSE Reformulation and Optimal Receiver / Weight Matrices

Weighted minimum mean-square error (WMMSE) reformulation of the multi-cell full-duplex
RIS-empowered sum-rate maximization problem, stochastic MSE expectation derivation from zero-mean
uncorrelated / proper complex Gaussian signals and AWGN, closed-form optimal linear receive
decoders and auxiliary weight matrices, and exact equivalence of global optima between the
original sum-rate problem and the WMMSE problem.

## Main declarations

* `Papers.arxiv_2305_01341.DecoderMatrices`, `Papers.arxiv_2305_01341.WeightMatrices`,
  `Papers.arxiv_2305_01341.IsPosDefWeights`: linear decoding and WMMSE auxiliary weight
  matrices.
* `Papers.arxiv_2305_01341.ulMseMatrix`, `Papers.arxiv_2305_01341.dlMseMatrix`,
  `Papers.arxiv_2305_01341.ulMseMatrix_posDef`, `Papers.arxiv_2305_01341.dlMseMatrix_posDef`:
  uplink and downlink MSE covariance matrices and their strict positive-definiteness.
* `Papers.arxiv_2305_01341.IsZeroMeanUnitCovSignalsAndAwgn`,
  `Papers.arxiv_2305_01341.IsIndependentProperComplexGaussianSystem`,
  `Papers.arxiv_2305_01341.ulMseMatrix_eq_integral_of_uncorrelated`,
  `Papers.arxiv_2305_01341.dlMseMatrix_eq_integral_of_uncorrelated`,
  `Papers.arxiv_2305_01341.ulMseMatrix_eq_integral_of_properComplexGaussian`,
  `Papers.arxiv_2305_01341.dlMseMatrix_eq_integral_of_properComplexGaussian`: stochastic
  derivation of the UL/DL MSE covariance matrices as expectations
  $\mathbb{E}[(\hat{\mathbf{s}} - \mathbf{s})(\hat{\mathbf{s}} - \mathbf{s})^H]$ for general
  zero-mean uncorrelated signals/AWGN and for independent proper complex Gaussian vectors.
* `Papers.arxiv_2305_01341.ulAuxRate`, `Papers.arxiv_2305_01341.dlAuxRate`,
  `Papers.arxiv_2305_01341.wmmseObjective`, `Papers.arxiv_2305_01341.IsOptimalWmmse`:
  auxiliary WMMSE rates and global optimality predicate.
* `Papers.arxiv_2305_01341.optUlDec`, `Papers.arxiv_2305_01341.optDlDec`,
  `Papers.arxiv_2305_01341.optDecoders`, `Papers.arxiv_2305_01341.optWeights`: closed-form
  optimal MMSE decoding matrices and inverse-MSE weighting matrices.
* `Papers.arxiv_2305_01341.ulMseMatrix_opt_woodbury`,
  `Papers.arxiv_2305_01341.dlMseMatrix_opt_woodbury`,
  `Papers.arxiv_2305_01341.ulMseMatrix_sub_opt_posSemidef`,
  `Papers.arxiv_2305_01341.dlMseMatrix_sub_opt_posSemidef`: Loewner optimality of the MMSE
  decoders and exact Woodbury inverse-MSE matrix identities.
* `Papers.arxiv_2305_01341.wmmseObjective_le_sumRate`,
  `Papers.arxiv_2305_01341.wmmseObjective_opt_eq_sumRate`,
  `Papers.arxiv_2305_01341.isOptimalSumRate_iff_isOptimalWmmse`: exact WMMSE lower bound,
  tightness at optimal decoders and weights, and equivalence of the original sum-rate problem and
  the WMMSE reformulation.

## Source correspondence

Formalized from `arXiv:2305.01341v1` (`TWC.tex`):

* Section II-B (`TWC.tex`, lines 358–414, equations (14)–(22)): `DecoderMatrices`,
  `WeightMatrices`, `ulMseMatrix`, `dlMseMatrix`,
  `ulMseMatrix_eq_integral_of_uncorrelated`, `dlMseMatrix_eq_integral_of_uncorrelated`,
  `ulMseMatrix_eq_integral_of_properComplexGaussian`,
  `dlMseMatrix_eq_integral_of_properComplexGaussian`, `ulAuxRate`, `dlAuxRate`, `wmmseObjective`,
  `IsOptimalWmmse`, `optUlDec`, `optDlDec`, `optDecoders`, `optWeights`,
  `wmmseObjective_le_sumRate`, `wmmseObjective_opt_eq_sumRate`,
  `isOptimalSumRate_iff_isOptimalWmmse`.
-/

public section

open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2305_01341

/-! ### 1. Complex Matrix Log-Det-Trace Inequality and MMSE Completing-the-Square -/

section MatrixWmmseCore

private lemma complex_re_trace_mul_posSemidef_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  classical
  have hspec : A = ∑ i : n, ((hA.1.eigenvalues i : ℝ) : ℂ) •
      Matrix.vecMulVec (hA.1.eigenvectorBasis i : n → ℂ)
        (star (hA.1.eigenvectorBasis i : n → ℂ)) := by
    ext r c
    have hrc := congrFun (congrFun hA.1.spectral_theorem r) c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Unitary.conjStarAlgAut_apply] at hrc ⊢
    rw [hrc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply, RCLike.star_def, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Complex.coe_algebraMap]
    ring
  rw [hspec, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have htr : (((hA.1.eigenvalues i : ℝ) : ℂ) •
      Matrix.vecMulVec (hA.1.eigenvectorBasis i : n → ℂ)
        (star (hA.1.eigenvectorBasis i : n → ℂ)) * B).trace =
      ((hA.1.eigenvalues i : ℝ) : ℂ) *
        (star (hA.1.eigenvectorBasis i : n → ℂ) ⬝ᵥ
          B *ᵥ (hA.1.eigenvectorBasis i : n → ℂ)) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htr]
  have hq := Complex.nonneg_iff.mp
    (hB.dotProduct_mulVec_nonneg (hA.1.eigenvectorBasis i : n → ℂ))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← hq.2, mul_zero, sub_zero]
  exact mul_nonneg (hA.eigenvalues_nonneg i) hq.1

/-- For any complex positive-definite matrix `M`, $\log \det(M) - \mathrm{Re}\,\mathrm{Tr}(M) +
|n| \le 0$. -/
theorem re_log_det_sub_trace_add_card_le_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) :
    Real.log (Complex.re M.det) - Complex.re M.trace + Fintype.card n ≤ 0 := by
  classical
  have hdet_re : Complex.re M.det = ∏ i : n, hM.1.eigenvalues i := by
    simp only [hM.1.det_eq_prod_eigenvalues, Complex.coe_algebraMap, ← Complex.ofReal_prod,
      Complex.ofReal_re]
  have htr_re : Complex.re M.trace = ∑ i : n, hM.1.eigenvalues i := by
    simp only [hM.1.trace_eq_sum_eigenvalues, Complex.coe_algebraMap, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  have hlog : Real.log (∏ i : n, hM.1.eigenvalues i) =
      ∑ i : n, Real.log (hM.1.eigenvalues i) :=
    Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne'
  rw [hdet_re, htr_re, hlog]
  have hle : ∑ i : n, Real.log (hM.1.eigenvalues i) ≤ ∑ i : n, (hM.1.eigenvalues i - 1) :=
    Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
  linarith

private lemma posDef_re_det_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) : 0 < Complex.re M.det := by
  classical
  simp only [hM.1.det_eq_prod_eigenvalues, Complex.coe_algebraMap, ← Complex.ofReal_prod,
    Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i

private lemma posDef_im_det_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) : Complex.im M.det = 0 := by
  classical
  simp only [hM.1.det_eq_prod_eigenvalues, Complex.coe_algebraMap, ← Complex.ofReal_prod,
    Complex.ofReal_im]

private lemma posDef_re_det_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Complex.re (A * B).det = Complex.re A.det * Complex.re B.det := by
  rw [Matrix.det_mul, Complex.mul_re, posDef_im_det_eq_zero hA, posDef_im_det_eq_zero hB,
    mul_zero, sub_zero]

private lemma posDef_re_det_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    Complex.re A⁻¹.det = (Complex.re A.det)⁻¹ := by
  have h1 : Complex.re (A * A⁻¹).det = 1 := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.det_one,
      Complex.one_re]
  rw [posDef_re_det_mul hA hA.inv] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- For complex positive-definite matrices `W` and `E`, the WMMSE weight bound
$\log \det(W) - \mathrm{Re}\,\mathrm{Tr}(W E) + |n| \le -\log \det(E)$ holds, with equality
at $W = E^{-1}$. -/
theorem re_log_det_sub_trace_mul_add_card_le_neg_log_det {n : Type*} [Fintype n] [DecidableEq n]
    {W E : Matrix n n ℂ} (hW : W.PosDef) (hE : E.PosDef) :
    Real.log (Complex.re W.det) - Complex.re (W * E).trace + Fintype.card n ≤
      -Real.log (Complex.re E.det) := by
  classical
  let U : Matrix n n ℂ := hE.1.eigenvectorUnitary
  let Dhalf : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (hE.1.eigenvalues i) : ℝ) : ℂ)
  let S : Matrix n n ℂ := U * Dhalf * Uᴴ
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hE.1.eigenvectorUnitary
  have hD_herm : Dhalf.IsHermitian := by
    ext i j; simp only [Dhalf, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hS_herm : S.IsHermitian := by
    change Sᴴ = S
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm.eq,
      Matrix.mul_assoc]
  have hSS : S * S = E := by
    have hD2 : Dhalf * Dhalf = Matrix.diagonal (Complex.ofReal ∘ hE.1.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
      simp only [Function.comp_apply]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hE.eigenvalues_pos i).le]
    calc
      S * S = U * Dhalf * (Uᴴ * U) * Dhalf * Uᴴ := by simp only [S, Matrix.mul_assoc]
      _ = U * (Dhalf * Dhalf) * Uᴴ := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (Complex.ofReal ∘ hE.1.eigenvalues)) * Uᴴ := by rw [hD2]
      _ = E := by
        simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
          Matrix.mul_assoc] using hE.1.spectral_theorem.symm
  have hS_det_ne : S.det ≠ 0 :=
    fun h0 ↦ hE.det_pos.ne' (by rw [← hSS, Matrix.det_mul, h0, mul_zero])
  have hM_pd : (S * W * S).PosDef := by
    have hS_inj : Function.Injective S.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS_det_ne))
    simpa [hS_herm.eq] using hW.conjTranspose_mul_mul_same hS_inj
  have htr : (S * W * S).trace = (W * E).trace := by
    rw [Matrix.trace_mul_comm (S * W) S, ← Matrix.mul_assoc, hSS, Matrix.trace_mul_comm]
  have hdet : (S * W * S).det = W.det * E.det := by
    calc (S * W * S).det = W.det * (S * S).det := by simp only [Matrix.det_mul]; ring
      _ = W.det * E.det := by rw [hSS]
  have hdet_re : Complex.re (S * W * S).det = Complex.re W.det * Complex.re E.det := by
    rw [hdet, Complex.mul_re, posDef_im_det_eq_zero hW, posDef_im_det_eq_zero hE,
      mul_zero, sub_zero]
  have hlog : Real.log (Complex.re (S * W * S).det) =
      Real.log (Complex.re W.det) + Real.log (Complex.re E.det) := by
    rw [hdet_re, Real.log_mul (posDef_re_det_pos hW).ne' (posDef_re_det_pos hE).ne']
  have hineq := re_log_det_sub_trace_add_card_le_zero hM_pd
  rw [hlog, htr] at hineq
  linarith

/-- Completing the square for the MSE matrix: for `V ≻ 0`, `B : Matrix m b ℂ`, and any linear
decoder `U : Matrix b m ℂ`, letting `U* = Bᴴ * (B * Bᴴ + V)⁻¹`, the MSE matrix decomposes as
`E(U) = E(U*) + (U - U*) * (B * Bᴴ + V) * (U - U*)ᴴ`. -/
theorem mse_matrix_eq_opt_add_quad {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    [DecidableEq b] (U : Matrix b m ℂ) (B : Matrix m b ℂ) {V : Matrix m m ℂ} (hV : V.PosDef) :
    let J := B * Bᴴ + V
    let Ustar := Bᴴ * J⁻¹
    (U * B - 1) * (U * B - 1)ᴴ + U * V * Uᴴ =
      ((Ustar * B - 1) * (Ustar * B - 1)ᴴ + Ustar * V * Ustarᴴ) +
        (U - Ustar) * J * (U - Ustar)ᴴ := by
  intro J Ustar
  have hJ_pd : J.PosDef := by
    change (B * Bᴴ + V).PosDef; rw [add_comm]
    exact hV.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B)
  have hJ_det : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ_pd.det_pos.ne'
  have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_det
  have hJ_mul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_det
  have hJinv_herm : (J⁻¹)ᴴ = J⁻¹ := hJ_pd.inv.isHermitian.eq
  have hUstar_J : Ustar * J = Bᴴ := by
    simp only [Ustar, Matrix.mul_assoc, hJ_inv_mul, Matrix.mul_one]
  have hJ_UstarH : J * Ustarᴴ = B := by
    simp only [Ustar, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hJinv_herm, hJ_mul_inv, Matrix.one_mul]
  have hexp : ∀ X : Matrix b m ℂ,
      (X * B - 1) * (X * B - 1)ᴴ + X * V * Xᴴ = X * J * Xᴴ - X * B - Bᴴ * Xᴴ + 1 := by
    intro X
    simp only [J, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hexp U, hexp Ustar]
  have hsym : Bᴴ * Ustarᴴ = Ustar * B := by
    simp only [Ustar, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hJinv_herm, Matrix.mul_assoc]
  have hq : (U - Ustar) * J * (U - Ustar)ᴴ = U * J * Uᴴ - U * B - Bᴴ * Uᴴ + Ustar * B := by
    calc (U - Ustar) * J * (U - Ustar)ᴴ
        = U * J * Uᴴ - U * (J * Ustarᴴ) - (Ustar * J) * Uᴴ + (Ustar * J) * Ustarᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.mul_assoc]
          abel
      _ = U * J * Uᴴ - U * B - Bᴴ * Uᴴ + Ustar * B := by rw [hJ_UstarH, hUstar_J, hsym]
  have hopt : Ustar * J * Ustarᴴ - Ustar * B - Bᴴ * Ustarᴴ + 1 = 1 - Ustar * B := by
    rw [show Ustar * J * Ustarᴴ = Bᴴ * Ustarᴴ from by rw [hUstar_J]]; abel
  rw [hopt, hq]; abel

/-- Woodbury identity for the optimal MMSE covariance matrix:
`E(U*) = (1 + Bᴴ * V⁻¹ * B)⁻¹`. -/
theorem mse_matrix_opt_eq_inv_woodbury {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    [DecidableEq b] (B : Matrix m b ℂ) {V : Matrix m m ℂ} (hV : V.PosDef) :
    let J := B * Bᴴ + V
    let Ustar := Bᴴ * J⁻¹
    (Ustar * B - 1) * (Ustar * B - 1)ᴴ + Ustar * V * Ustarᴴ =
      (1 + Bᴴ * V⁻¹ * B)⁻¹ := by
  intro J Ustar
  have hJ_pd : J.PosDef := by
    change (B * Bᴴ + V).PosDef
    rw [add_comm]
    exact hV.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B)
  have hJ_det : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ_pd.det_pos.ne'
  have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_det
  have hopt : (Ustar * B - 1) * (Ustar * B - 1)ᴴ + Ustar * V * Ustarᴴ = 1 - Ustar * B := by
    have hexp : (Ustar * B - 1) * (Ustar * B - 1)ᴴ + Ustar * V * Ustarᴴ =
        Ustar * J * Ustarᴴ - Ustar * B - Bᴴ * Ustarᴴ + 1 := by
      simp only [J, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have h1 : Ustar * J * Ustarᴴ = Bᴴ * Ustarᴴ := by
      simp only [Ustar, Matrix.mul_assoc, hJ_inv_mul, Matrix.mul_one]
    rw [hexp, h1]
    abel
  have hwood := Matrix.PosDef.woodbury_inv_eq_sub'
    (Matrix.PosDef.one : (1 : Matrix b b ℂ).PosDef) hV.inv Bᴴ
  have hV_inv_inv : V⁻¹⁻¹ = V :=
    Matrix.nonsing_inv_nonsing_inv V (isUnit_iff_ne_zero.mpr hV.det_pos.ne')
  simp only [Matrix.conjTranspose_conjTranspose, inv_one, hV_inv_inv, Matrix.one_mul,
    Matrix.mul_one] at hwood
  rw [add_comm V (B * Bᴴ)] at hwood
  rw [hopt, hwood]

/-- Optimal MMSE log-det identity: `-log det E(U*) = log det (1 + B * Bᴴ * V⁻¹)`. -/
theorem neg_log_det_mse_opt_eq_log_det_rate {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    [DecidableEq b] (B : Matrix m b ℂ) {V : Matrix m m ℂ} (hV : V.PosDef) :
    let J := B * Bᴴ + V;
    let Ustar := Bᴴ * J⁻¹;
    -Real.log (Complex.re ((Ustar * B - 1) * (Ustar * B - 1)ᴴ + Ustar * V * Ustarᴴ).det) =
      Real.log (Complex.re (1 + B * Bᴴ * V⁻¹).det) := by
  intro J Ustar
  rw [mse_matrix_opt_eq_inv_woodbury B hV]
  have hN : (1 + Bᴴ * V⁻¹ * B).PosDef :=
    Matrix.PosDef.one.add_conjTranspose_mul_posSemidef_mul hV.inv.posSemidef B
  rw [posDef_re_det_inv hN, Real.log_inv, neg_neg]
  have hsylv : (1 + B * Bᴴ * V⁻¹).det = (1 + Bᴴ * V⁻¹ * B).det := by
    rw [Matrix.mul_assoc B Bᴴ V⁻¹, Matrix.det_one_add_mul_comm]
  rw [hsylv]

end MatrixWmmseCore

/-! ### 2. Decoders, Weights, MSE Matrices, and WMMSE Objective -/

/-- Linear receive decoding matrices $\mathbf{U} = \{\mathbf{U}_{k_l^d}, \mathbf{U}_{k_l^u}\}$. -/
@[ext]
structure DecoderMatrices (d : NetworkDimensions) where
  /-- Downlink receive decoding matrix $\mathbf{U}_{k_l^d} \in \mathbb{C}^{b_d \times M_U^r}$. -/
  dlDec : ∀ l, Fin (d.dlUsers l) → Matrix (Fin d.dlStreams) (Fin d.userRxAntennas) ℂ
  /-- Uplink receive decoding matrix $\mathbf{U}_{k_l^u} \in \mathbb{C}^{b_u \times M_B^r}$. -/
  ulDec : ∀ l, Fin (d.ulUsers l) → Matrix (Fin d.ulStreams) (Fin d.bsRxAntennas) ℂ

/-- WMMSE auxiliary weighting matrices $\mathbf{W} = \{\mathbf{W}_{k_l^d}, \mathbf{W}_{k_l^u}\}$. -/
@[ext]
structure WeightMatrices (d : NetworkDimensions) where
  /-- Downlink auxiliary weight matrix $\mathbf{W}_{k_l^d} \in \mathbb{C}^{b_d \times b_d}$. -/
  dlWeight : ∀ l, Fin (d.dlUsers l) → Matrix (Fin d.dlStreams) (Fin d.dlStreams) ℂ
  /-- Uplink auxiliary weight matrix $\mathbf{W}_{k_l^u} \in \mathbb{C}^{b_u \times b_u}$. -/
  ulWeight : ∀ l, Fin (d.ulUsers l) → Matrix (Fin d.ulStreams) (Fin d.ulStreams) ℂ

section WmmseDefinitions

variable {d : NetworkDimensions}

/-- Positive-definiteness predicate on all WMMSE auxiliary weight matrices. -/
def IsPosDefWeights (W : WeightMatrices d) : Prop :=
  (∀ l k, (W.dlWeight l k).PosDef) ∧ (∀ l k, (W.ulWeight l k).PosDef)

theorem isPosDefWeights_def (W : WeightMatrices d) :
    IsPosDefWeights W =
      ((∀ l k, (W.dlWeight l k).PosDef) ∧ (∀ l k, (W.ulWeight l k).PosDef)) := by rfl

@[simp, grind =]
theorem isPosDefWeights_iff (W : WeightMatrices d) :
    IsPosDefWeights W ↔
      (∀ l k, (W.dlWeight l k).PosDef) ∧ (∀ l k, (W.ulWeight l k).PosDef) := by rfl

/-- Estimated uplink signal $\hat{\mathbf{s}}_{k_l^u} = \mathbf{U}_{k_l^u} \mathbf{y}_l$. -/
def ulEstimatedSignal (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (y : Fin d.bsRxAntennas → ℂ) : Fin d.ulStreams → ℂ :=
  (U.ulDec l k) *ᵥ y

theorem ulEstimatedSignal_def (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (y : Fin d.bsRxAntennas → ℂ) : ulEstimatedSignal U l k y = (U.ulDec l k) *ᵥ y := by rfl

/-- Estimated downlink signal $\hat{\mathbf{s}}_{k_l^d} = \mathbf{U}_{k_l^d}
\mathbf{y}_{k_l^d}$. -/
def dlEstimatedSignal (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l))
    (y : Fin d.userRxAntennas → ℂ) : Fin d.dlStreams → ℂ :=
  (U.dlDec l k) *ᵥ y

theorem dlEstimatedSignal_def (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l))
    (y : Fin d.userRxAntennas → ℂ) : dlEstimatedSignal U l k y = (U.dlDec l k) *ᵥ y := by rfl

/-- Uplink mean-square error (MSE) matrix $\mathbf{E}_{k_l^u}$. -/
noncomputable def ulMseMatrix (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Matrix (Fin d.ulStreams) (Fin d.ulStreams) ℂ :=
  (U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k - 1) *
    (U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k - 1)ᴴ +
    U.ulDec l k * ulInterferenceCov ch p F φ l k * (U.ulDec l k)ᴴ

theorem ulMseMatrix_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulMseMatrix ch p F φ U l k =
      (U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k - 1) *
        (U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k - 1)ᴴ +
        U.ulDec l k * ulInterferenceCov ch p F φ l k * (U.ulDec l k)ᴴ := by rfl

/-- Downlink mean-square error (MSE) matrix $\mathbf{E}_{k_l^d}$. -/
noncomputable def dlMseMatrix (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Matrix (Fin d.dlStreams) (Fin d.dlStreams) ℂ :=
  (U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k - 1) *
    (U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k - 1)ᴴ +
    U.dlDec l k * dlInterferenceCov ch p F φ l k * (U.dlDec l k)ᴴ

theorem dlMseMatrix_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlMseMatrix ch p F φ U l k =
      (U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k - 1) *
        (U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k - 1)ᴴ +
        U.dlDec l k * dlInterferenceCov ch p F φ l k * (U.dlDec l k)ᴴ := by rfl

theorem ulMseMatrix_posDef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (ulMseMatrix ch p F φ U l k).PosDef := by
  rw [ulMseMatrix_def, Matrix.mul_assoc (U.ulDec l k) (effChanBsUl ch φ l l k)]
  exact posDef_mse_matrix (U.ulDec l k) (effChanBsUl ch φ l l k * F.ulTpc l k)
    (ulInterferenceCov_posDef ch hp F φ l k)

theorem dlMseMatrix_posDef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    (dlMseMatrix ch p F φ U l k).PosDef := by
  rw [dlMseMatrix_def, Matrix.mul_assoc (U.dlDec l k) (effChanDlBs ch φ l k l)]
  exact posDef_mse_matrix (U.dlDec l k) (effChanDlBs ch φ l k l * F.dlTpc l k)
    (dlInterferenceCov_posDef ch hp F φ l k)

/-- Uplink WMMSE auxiliary rate $r_{k_l^u} = \log \det(\mathbf{W}_{k_l^u}) -
\mathrm{Tr}(\mathbf{W}_{k_l^u} \mathbf{E}_{k_l^u}) + b_u$. -/
noncomputable def ulAuxRate (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l)) : ℝ :=
  Real.log (Complex.re (W.ulWeight l k).det) -
    Complex.re (W.ulWeight l k * ulMseMatrix ch p F φ U l k).trace + d.ulStreams

theorem ulAuxRate_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulAuxRate ch p F φ U W l k =
      Real.log (Complex.re (W.ulWeight l k).det) -
        Complex.re (W.ulWeight l k * ulMseMatrix ch p F φ U l k).trace + d.ulStreams := by rfl

/-- Downlink WMMSE auxiliary rate $r_{k_l^d} = \log \det(\mathbf{W}_{k_l^d}) -
\mathrm{Tr}(\mathbf{W}_{k_l^d} \mathbf{E}_{k_l^d}) + b_d$. -/
noncomputable def dlAuxRate (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) : ℝ :=
  Real.log (Complex.re (W.dlWeight l k).det) -
    Complex.re (W.dlWeight l k * dlMseMatrix ch p F φ U l k).trace + d.dlStreams

theorem dlAuxRate_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlAuxRate ch p F φ U W l k =
      Real.log (Complex.re (W.dlWeight l k).det) -
        Complex.re (W.dlWeight l k * dlMseMatrix ch p F φ U l k).trace + d.dlStreams := by rfl

/-- Total WMMSE objective $\sum_{l=1}^L \sum_{k=1}^{K_l^d} r_{k_l^d} +
\sum_{l=1}^L \sum_{k=1}^{K_l^u} r_{k_l^u}$. -/
noncomputable def wmmseObjective (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) : ℝ :=
  (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), dlAuxRate ch p F φ U W l k) +
    (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), ulAuxRate ch p F φ U W l k)

theorem wmmseObjective_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) :
    wmmseObjective ch p F φ U W =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l), dlAuxRate ch p F φ U W l k) +
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), ulAuxRate ch p F φ U W l k) := by rfl

/-- Global optimality predicate for the WMMSE auxiliary optimization problem. -/
def IsOptimalWmmse (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) : Prop :=
  IsFeasiblePrecoder p F ∧ IsUnitModulusPhase φ ∧ IsPosDefWeights W ∧
    ∀ F' φ' U' W', IsFeasiblePrecoder p F' → IsUnitModulusPhase φ' → IsPosDefWeights W' →
      wmmseObjective ch p F' φ' U' W' ≤ wmmseObjective ch p F φ U W

theorem isOptimalWmmse_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) :
    IsOptimalWmmse ch p F φ U W =
      (IsFeasiblePrecoder p F ∧ IsUnitModulusPhase φ ∧ IsPosDefWeights W ∧
        ∀ F' φ' U' W', IsFeasiblePrecoder p F' → IsUnitModulusPhase φ' → IsPosDefWeights W' →
          wmmseObjective ch p F' φ' U' W' ≤ wmmseObjective ch p F φ U W) := by rfl

@[simp, grind =]
theorem isOptimalWmmse_iff (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) :
    IsOptimalWmmse ch p F φ U W ↔
      IsFeasiblePrecoder p F ∧ IsUnitModulusPhase φ ∧ IsPosDefWeights W ∧
        ∀ F' φ' U' W', IsFeasiblePrecoder p F' → IsUnitModulusPhase φ' → IsPosDefWeights W' →
          wmmseObjective ch p F' φ' U' W' ≤ wmmseObjective ch p F φ U W := by rfl

end WmmseDefinitions

/-! ### 3. Closed-Form Optimal Decoders, Weights, and WMMSE Equivalence -/

section WmmseEquivalence

variable {d : NetworkDimensions}

/-- Optimal uplink MMSE decoding matrix $\mathbf{U}_{k_l^u}^* = \mathbf{F}_{k_l^u}^H
\overline{\mathbf{H}}_{l, k_l^u}^H (\overline{\mathbf{H}}_{l, k_l^u} \mathbf{F}_{k_l^u}
\mathbf{F}_{k_l^u}^H \overline{\mathbf{H}}_{l, k_l^u}^H + \mathbf{V}_{k_l^u})^{-1}$. -/
noncomputable def optUlDec (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Matrix (Fin d.ulStreams) (Fin d.bsRxAntennas) ℂ :=
  (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ *
    ((effChanBsUl ch φ l l k * F.ulTpc l k) * (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ +
      ulInterferenceCov ch p F φ l k)⁻¹

theorem optUlDec_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    optUlDec ch p F φ l k =
      (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ *
        ((effChanBsUl ch φ l l k * F.ulTpc l k) * (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ +
          ulInterferenceCov ch p F φ l k)⁻¹ := by rfl

/-- Optimal downlink MMSE decoding matrix $\mathbf{U}_{k_l^d}^* = \mathbf{F}_{k_l^d}^H
\overline{\mathbf{H}}_{k_l^d, l}^H (\overline{\mathbf{H}}_{k_l^d, l} \mathbf{F}_{k_l^d}
\mathbf{F}_{k_l^d}^H \overline{\mathbf{H}}_{k_l^d, l}^H + \mathbf{V}_{k_l^d})^{-1}$. -/
noncomputable def optDlDec (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Matrix (Fin d.dlStreams) (Fin d.userRxAntennas) ℂ :=
  (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ *
    ((effChanDlBs ch φ l k l * F.dlTpc l k) * (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ +
      dlInterferenceCov ch p F φ l k)⁻¹

theorem optDlDec_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    optDlDec ch p F φ l k =
      (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ *
        ((effChanDlBs ch φ l k l * F.dlTpc l k) * (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ +
          dlInterferenceCov ch p F φ l k)⁻¹ := by rfl

/-- Bundled optimal MMSE receiver decoding matrices $\mathbf{U}^*(\mathbf{F}, \mathbf{\Phi})$. -/
noncomputable def optDecoders (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) : DecoderMatrices d where
  dlDec := optDlDec ch p F φ
  ulDec := optUlDec ch p F φ

@[simp]
theorem optDecoders_dlDec (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    (optDecoders ch p F φ).dlDec l k = optDlDec ch p F φ l k := by rfl

@[simp]
theorem optDecoders_ulDec (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (optDecoders ch p F φ).ulDec l k = optUlDec ch p F φ l k := by rfl

/-- Bundled optimal WMMSE weight matrices $\mathbf{W}^*(\mathbf{F}, \mathbf{\Phi}, \mathbf{U})$
given by $\mathbf{W}_{k_l^d} = \mathbf{E}_{k_l^d}^{-1}$ and
$\mathbf{W}_{k_l^u} = \mathbf{E}_{k_l^u}^{-1}$. -/
noncomputable def optWeights (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) :
    WeightMatrices d where
  dlWeight := fun l k ↦ (dlMseMatrix ch p F φ U l k)⁻¹
  ulWeight := fun l k ↦ (ulMseMatrix ch p F φ U l k)⁻¹

@[simp]
theorem optWeights_dlWeight (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    (optWeights ch p F φ U).dlWeight l k = (dlMseMatrix ch p F φ U l k)⁻¹ := by rfl

@[simp]
theorem optWeights_ulWeight (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (optWeights ch p F φ U).ulWeight l k = (ulMseMatrix ch p F φ U l k)⁻¹ := by rfl

/-- Optimal WMMSE weight matrices are strictly positive definite. -/
theorem isPosDefWeights_optWeights (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) : IsPosDefWeights (optWeights ch p F φ U) :=
  ⟨fun l k ↦ (dlMseMatrix_posDef ch hp F φ U l k).inv,
   fun l k ↦ (ulMseMatrix_posDef ch hp F φ U l k).inv⟩

/-- Woodbury inverse identity for the UL MSE matrix at the optimal MMSE decoder. -/
theorem ulMseMatrix_opt_woodbury (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulMseMatrix ch p F φ (optDecoders ch p F φ) l k =
      (1 + (effChanBsUl ch φ l l k * F.ulTpc l k)ᴴ *
        (ulInterferenceCov ch p F φ l k)⁻¹ * (effChanBsUl ch φ l l k * F.ulTpc l k))⁻¹ := by
  rw [ulMseMatrix_def, optDecoders_ulDec, optUlDec_def,
    Matrix.mul_assoc _ (effChanBsUl ch φ l l k)]
  exact mse_matrix_opt_eq_inv_woodbury (effChanBsUl ch φ l l k * F.ulTpc l k)
    (ulInterferenceCov_posDef ch hp F φ l k)

/-- Woodbury inverse identity for the DL MSE matrix at the optimal MMSE decoder. -/
theorem dlMseMatrix_opt_woodbury (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlMseMatrix ch p F φ (optDecoders ch p F φ) l k =
      (1 + (effChanDlBs ch φ l k l * F.dlTpc l k)ᴴ *
        (dlInterferenceCov ch p F φ l k)⁻¹ * (effChanDlBs ch φ l k l * F.dlTpc l k))⁻¹ := by
  rw [dlMseMatrix_def, optDecoders_dlDec, optDlDec_def,
    Matrix.mul_assoc _ (effChanDlBs ch φ l k l)]
  exact mse_matrix_opt_eq_inv_woodbury (effChanDlBs ch φ l k l * F.dlTpc l k)
    (dlInterferenceCov_posDef ch hp F φ l k)

/-- Loewner optimality of the uplink MMSE decoder:
$\mathbf{E}_{k_l^u}(\mathbf{U}) - \mathbf{E}_{k_l^u}(\mathbf{U}^*) \succeq 0$. -/
theorem ulMseMatrix_sub_opt_posSemidef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (ulMseMatrix ch p F φ U l k - ulMseMatrix ch p F φ (optDecoders ch p F φ) l k).PosSemidef := by
  have hV := ulInterferenceCov_posDef ch hp F φ l k
  let B := effChanBsUl ch φ l l k * F.ulTpc l k
  have hJ : (B * Bᴴ + ulInterferenceCov ch p F φ l k).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose B).add hV.posSemidef
  have hdec := mse_matrix_eq_opt_add_quad (U.ulDec l k) B hV
  have hsub : ulMseMatrix ch p F φ U l k - ulMseMatrix ch p F φ (optDecoders ch p F φ) l k =
      (U.ulDec l k - optUlDec ch p F φ l k) * (B * Bᴴ + ulInterferenceCov ch p F φ l k) *
        (U.ulDec l k - optUlDec ch p F φ l k)ᴴ := by
    rw [ulMseMatrix_def, ulMseMatrix_def, optDecoders_ulDec,
      Matrix.mul_assoc (U.ulDec l k) (effChanBsUl ch φ l l k),
      Matrix.mul_assoc (optUlDec ch p F φ l k) (effChanBsUl ch φ l l k), optUlDec_def]
    dsimp only at hdec; rw [hdec]; abel
  rw [hsub]; exact hJ.mul_mul_conjTranspose_same _

/-- Loewner optimality of the downlink MMSE decoder:
$\mathbf{E}_{k_l^d}(\mathbf{U}) - \mathbf{E}_{k_l^d}(\mathbf{U}^*) \succeq 0$. -/
theorem dlMseMatrix_sub_opt_posSemidef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    (dlMseMatrix ch p F φ U l k - dlMseMatrix ch p F φ (optDecoders ch p F φ) l k).PosSemidef := by
  have hV := dlInterferenceCov_posDef ch hp F φ l k
  let B := effChanDlBs ch φ l k l * F.dlTpc l k
  have hJ : (B * Bᴴ + dlInterferenceCov ch p F φ l k).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose B).add hV.posSemidef
  have hdec := mse_matrix_eq_opt_add_quad (U.dlDec l k) B hV
  have hsub : dlMseMatrix ch p F φ U l k - dlMseMatrix ch p F φ (optDecoders ch p F φ) l k =
      (U.dlDec l k - optDlDec ch p F φ l k) * (B * Bᴴ + dlInterferenceCov ch p F φ l k) *
        (U.dlDec l k - optDlDec ch p F φ l k)ᴴ := by
    rw [dlMseMatrix_def, dlMseMatrix_def, optDecoders_dlDec,
      Matrix.mul_assoc (U.dlDec l k) (effChanDlBs ch φ l k l),
      Matrix.mul_assoc (optDlDec ch p F φ l k) (effChanDlBs ch φ l k l), optDlDec_def]
    dsimp only at hdec; rw [hdec]; abel
  rw [hsub]; exact hJ.mul_mul_conjTranspose_same _

/-- Block optimality of `optDecoders` for the uplink WMMSE auxiliary rate with fixed
positive-definite weights. -/
theorem ulAuxRate_le_optDecoders (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulAuxRate ch p F φ U W l k ≤ ulAuxRate ch p F φ (optDecoders ch p F φ) W l k := by
  rw [ulAuxRate_def, ulAuxRate_def]
  have hdiff := complex_re_trace_mul_posSemidef_nonneg (hW.2 l k).posSemidef
    (ulMseMatrix_sub_opt_posSemidef ch hp F φ U l k)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hdiff; linarith

/-- Block optimality of `optDecoders` for the downlink WMMSE auxiliary rate with fixed
positive-definite weights. -/
theorem dlAuxRate_le_optDecoders (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlAuxRate ch p F φ U W l k ≤ dlAuxRate ch p F φ (optDecoders ch p F φ) W l k := by
  rw [dlAuxRate_def, dlAuxRate_def]
  have hdiff := complex_re_trace_mul_posSemidef_nonneg (hW.1 l k).posSemidef
    (dlMseMatrix_sub_opt_posSemidef ch hp F φ U l k)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hdiff; linarith

/-- Block optimality of `optDecoders` for the total WMMSE objective. -/
theorem wmmseObjective_le_optDecoders (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    wmmseObjective ch p F φ U W ≤ wmmseObjective ch p F φ (optDecoders ch p F φ) W := by
  rw [wmmseObjective_def, wmmseObjective_def]
  exact add_le_add
    (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦
      dlAuxRate_le_optDecoders ch hp F φ U hW l k)
    (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦
      ulAuxRate_le_optDecoders ch hp F φ U hW l k)

/-- Block optimality of `optWeights` for the uplink WMMSE auxiliary rate. -/
theorem ulAuxRate_le_optWeights (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulAuxRate ch p F φ U W l k ≤ ulAuxRate ch p F φ U (optWeights ch p F φ U) l k := by
  rw [ulAuxRate_def, ulAuxRate_def, optWeights_ulWeight]
  have hE := ulMseMatrix_posDef ch hp F φ U l k
  have h1 := re_log_det_sub_trace_mul_add_card_le_neg_log_det (hW.2 l k) hE
  rw [Fintype.card_fin] at h1
  have hinv_mul : (ulMseMatrix ch p F φ U l k)⁻¹ * ulMseMatrix ch p F φ U l k = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE.det_pos.ne')
  rw [posDef_re_det_inv hE, Real.log_inv, hinv_mul, Matrix.trace_one, Fintype.card_fin]
  simp only [Complex.natCast_re]; linarith

/-- Block optimality of `optWeights` for the downlink WMMSE auxiliary rate. -/
theorem dlAuxRate_le_optWeights (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlAuxRate ch p F φ U W l k ≤ dlAuxRate ch p F φ U (optWeights ch p F φ U) l k := by
  rw [dlAuxRate_def, dlAuxRate_def, optWeights_dlWeight]
  have hE := dlMseMatrix_posDef ch hp F φ U l k
  have h1 := re_log_det_sub_trace_mul_add_card_le_neg_log_det (hW.1 l k) hE
  rw [Fintype.card_fin] at h1
  have hinv_mul : (dlMseMatrix ch p F φ U l k)⁻¹ * dlMseMatrix ch p F φ U l k = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE.det_pos.ne')
  rw [posDef_re_det_inv hE, Real.log_inv, hinv_mul, Matrix.trace_one, Fintype.card_fin]
  simp only [Complex.natCast_re]; linarith

/-- Block optimality of `optWeights` for the total WMMSE objective. -/
theorem wmmseObjective_le_optWeights (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    wmmseObjective ch p F φ U W ≤ wmmseObjective ch p F φ U (optWeights ch p F φ U) := by
  rw [wmmseObjective_def, wmmseObjective_def]
  exact add_le_add
    (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦
      dlAuxRate_le_optWeights ch hp F φ U hW l k)
    (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦
      ulAuxRate_le_optWeights ch hp F φ U hW l k)

/-- Exact equality between the uplink auxiliary rate at `(optDecoders, optWeights)` and the
achievable uplink data rate `ulRate`. -/
theorem ulAuxRate_opt_eq_ulRate (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulAuxRate ch p F φ (optDecoders ch p F φ) (optWeights ch p F φ (optDecoders ch p F φ)) l k =
      ulRate ch p F φ l k := by
  rw [ulAuxRate_def, ulRate_def, optWeights_ulWeight]
  have hE := ulMseMatrix_posDef ch hp F φ (optDecoders ch p F φ) l k
  have hinv_mul : (ulMseMatrix ch p F φ (optDecoders ch p F φ) l k)⁻¹ *
      ulMseMatrix ch p F φ (optDecoders ch p F φ) l k = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE.det_pos.ne')
  rw [posDef_re_det_inv hE, Real.log_inv, hinv_mul, Matrix.trace_one, Fintype.card_fin]
  simp only [Complex.natCast_re, sub_add_cancel]
  rw [ulMseMatrix_def, optDecoders_ulDec, optUlDec_def,
    Matrix.mul_assoc _ (effChanBsUl ch φ l l k)]
  exact neg_log_det_mse_opt_eq_log_det_rate (effChanBsUl ch φ l l k * F.ulTpc l k)
    (ulInterferenceCov_posDef ch hp F φ l k)

/-- Exact equality between the downlink auxiliary rate at `(optDecoders, optWeights)` and the
achievable downlink data rate `dlRate`. -/
theorem dlAuxRate_opt_eq_dlRate (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    dlAuxRate ch p F φ (optDecoders ch p F φ) (optWeights ch p F φ (optDecoders ch p F φ)) l k =
      dlRate ch p F φ l k := by
  rw [dlAuxRate_def, dlRate_def, optWeights_dlWeight]
  have hE := dlMseMatrix_posDef ch hp F φ (optDecoders ch p F φ) l k
  have hinv_mul : (dlMseMatrix ch p F φ (optDecoders ch p F φ) l k)⁻¹ *
      dlMseMatrix ch p F φ (optDecoders ch p F φ) l k = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE.det_pos.ne')
  rw [posDef_re_det_inv hE, Real.log_inv, hinv_mul, Matrix.trace_one, Fintype.card_fin]
  simp only [Complex.natCast_re, sub_add_cancel]
  rw [dlMseMatrix_def, optDecoders_dlDec, optDlDec_def,
    Matrix.mul_assoc _ (effChanDlBs ch φ l k l)]
  exact neg_log_det_mse_opt_eq_log_det_rate (effChanDlBs ch φ l k l * F.dlTpc l k)
    (dlInterferenceCov_posDef ch hp F φ l k)

/-- Exact equality of the total WMMSE objective at `(optDecoders, optWeights)` and `sumRate`. -/
theorem wmmseObjective_opt_eq_sumRate (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) :
    wmmseObjective ch p F φ (optDecoders ch p F φ) (optWeights ch p F φ (optDecoders ch p F φ)) =
      sumRate ch p F φ := by
  rw [wmmseObjective_def, sumRate_def]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      dlAuxRate_opt_eq_dlRate ch hp F φ l k)
    (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      ulAuxRate_opt_eq_ulRate ch hp F φ l k)

/-- Global WMMSE lower bound: for any decoders `U` and positive-definite weights `W`,
`wmmseObjective ch p F φ U W ≤ sumRate ch p F φ`. -/
theorem wmmseObjective_le_sumRate (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    wmmseObjective ch p F φ U W ≤ sumRate ch p F φ :=
  le_trans (wmmseObjective_le_optDecoders ch hp F φ U hW)
    (le_trans (wmmseObjective_le_optWeights ch hp F φ (optDecoders ch p F φ) hW)
      (wmmseObjective_opt_eq_sumRate ch hp F φ).le)

/-- Exact equivalence between global solutions of the original sum-rate maximization problem and
global solutions of the WMMSE auxiliary optimization problem. -/
theorem isOptimalSumRate_iff_isOptimalWmmse (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) :
    IsOptimalSumRate ch p F φ ↔ ∃ U W, IsOptimalWmmse ch p F φ U W := by
  rw [isOptimalSumRate_iff]
  refine ⟨fun ⟨hF, hφ, hmax⟩ ↦ ⟨optDecoders ch p F φ,
    optWeights ch p F φ (optDecoders ch p F φ), hF, hφ,
    isPosDefWeights_optWeights ch hp F φ (optDecoders ch p F φ), fun F' φ' U' W' hF' hφ' hW' ↦ ?_⟩,
    fun ⟨U, W, hF, hφ, hW, hmax⟩ ↦ ⟨hF, hφ, fun F' φ' hF' hφ' ↦ ?_⟩⟩
  · calc wmmseObjective ch p F' φ' U' W'
        ≤ sumRate ch p F' φ' := wmmseObjective_le_sumRate ch hp F' φ' U' hW'
      _ ≤ sumRate ch p F φ := hmax F' φ' hF' hφ'
      _ = wmmseObjective ch p F φ (optDecoders ch p F φ)
            (optWeights ch p F φ (optDecoders ch p F φ)) :=
        (wmmseObjective_opt_eq_sumRate ch hp F φ).symm
  · calc sumRate ch p F' φ'
        = wmmseObjective ch p F' φ' (optDecoders ch p F' φ')
            (optWeights ch p F' φ' (optDecoders ch p F' φ')) :=
        (wmmseObjective_opt_eq_sumRate ch hp F' φ').symm
      _ ≤ wmmseObjective ch p F φ U W :=
        hmax F' φ' (optDecoders ch p F' φ') (optWeights ch p F' φ' (optDecoders ch p F' φ'))
          hF' hφ' (isPosDefWeights_optWeights ch hp F' φ' (optDecoders ch p F' φ'))
      _ ≤ sumRate ch p F φ := wmmseObjective_le_sumRate ch hp F φ U hW

end WmmseEquivalence

/-! ### 4. Stochastic Signal Model and MSE Expectation Derivation -/

section StochasticMseDerivation

open MeasureTheory ProbabilityTheory

variable {d : NetworkDimensions}

/-- Tagged index set for all independent data-symbol and receiver-AWGN random vectors in the
multi-cell full-duplex network. -/
inductive NetworkRandomSourceIdx (d : NetworkDimensions) : Type
  | dlSym (l : Fin d.numCells) (k : Fin (d.dlUsers l))
  | ulSym (l : Fin d.numCells) (k : Fin (d.ulUsers l))
  | bsNoise (l : Fin d.numCells)
  | dlNoise (l : Fin d.numCells) (k : Fin (d.dlUsers l))
  deriving DecidableEq

instance instFintypeNetworkRandomSourceIdx (d : NetworkDimensions) :
    Fintype (NetworkRandomSourceIdx d) :=
  Fintype.ofEquiv
    (((Σ l, Fin (d.dlUsers l)) ⊕ (Σ l, Fin (d.ulUsers l))) ⊕
      (Fin d.numCells ⊕ (Σ l, Fin (d.dlUsers l))))
    { toFun := Sum.elim (Sum.elim (fun p ↦ .dlSym p.1 p.2) (fun p ↦ .ulSym p.1 p.2))
        (Sum.elim .bsNoise (fun p ↦ .dlNoise p.1 p.2))
      invFun
        | .dlSym l k => Sum.inl (Sum.inl ⟨l, k⟩)
        | .ulSym l k => Sum.inl (Sum.inr ⟨l, k⟩)
        | .bsNoise l => Sum.inr (Sum.inl l)
        | .dlNoise l k => Sum.inr (Sum.inr ⟨l, k⟩)
      left_inv x := by rcases x with (⟨l, k⟩ | ⟨l, k⟩) | (l | ⟨l, k⟩) <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Vector dimension associated with each random source index in `NetworkRandomSourceIdx d`. -/
@[expose] def networkRandomSourceDim (d : NetworkDimensions) :
    NetworkRandomSourceIdx d → ℕ
  | .dlSym _ _ => d.dlStreams
  | .ulSym _ _ => d.ulStreams
  | .bsNoise _ => d.bsRxAntennas
  | .dlNoise _ _ => d.userRxAntennas

@[simp] theorem networkRandomSourceDim_dlSym (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    networkRandomSourceDim d (.dlSym l k) = d.dlStreams := rfl

@[simp] theorem networkRandomSourceDim_ulSym (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    networkRandomSourceDim d (.ulSym l k) = d.ulStreams := rfl

@[simp] theorem networkRandomSourceDim_bsNoise (l : Fin d.numCells) :
    networkRandomSourceDim d (.bsNoise l) = d.bsRxAntennas := rfl

@[simp] theorem networkRandomSourceDim_dlNoise (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    networkRandomSourceDim d (.dlNoise l k) = d.userRxAntennas := rfl

/-- Bundled indexed family of all data-symbol and AWGN random vectors on `(Ω, P)`. -/
@[expose] def networkRandomVector {Ω : Type*} {d : NetworkDimensions}
    (sDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.dlStreams → ℂ)
    (sUl : Ω → ∀ l, Fin (d.ulUsers l) → Fin d.ulStreams → ℂ)
    (nBs : Ω → Fin d.numCells → Fin d.bsRxAntennas → ℂ)
    (nDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.userRxAntennas → ℂ)
    (idx : NetworkRandomSourceIdx d) (ω : Ω) : Fin (networkRandomSourceDim d idx) → ℂ :=
  match idx with
  | .dlSym l k => sDl ω l k
  | .ulSym l k => sUl ω l k
  | .bsNoise l => nBs ω l
  | .dlNoise l k => nDl ω l k

section NetworkRandomVectorSimp

variable {Ω : Type*}
  (sDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.dlStreams → ℂ)
  (sUl : Ω → ∀ l, Fin (d.ulUsers l) → Fin d.ulStreams → ℂ)
  (nBs : Ω → Fin d.numCells → Fin d.bsRxAntennas → ℂ)
  (nDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.userRxAntennas → ℂ)

@[simp] theorem networkRandomVector_dlSym (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    networkRandomVector sDl sUl nBs nDl (.dlSym l k) = fun ω ↦ sDl ω l k := rfl

@[simp] theorem networkRandomVector_ulSym (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    networkRandomVector sDl sUl nBs nDl (.ulSym l k) = fun ω ↦ sUl ω l k := rfl

@[simp] theorem networkRandomVector_bsNoise (l : Fin d.numCells) :
    networkRandomVector sDl sUl nBs nDl (.bsNoise l) = fun ω ↦ nBs ω l := rfl

@[simp] theorem networkRandomVector_dlNoise (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    networkRandomVector sDl sUl nBs nDl (.dlNoise l k) = fun ω ↦ nDl ω l k := rfl

end NetworkRandomVectorSimp

/-- Second-order stochastic assumptions for the multi-cell full-duplex RIS-aided network:
all downlink/uplink data-symbol vectors and receiver AWGN vectors on `(Ω, P)` are
square-integrable, zero-mean, mutually uncorrelated across distinct sources, with unit
covariance $\mathbb{E}[\mathbf{s}\mathbf{s}^H] = \mathbf{I}$ for all data symbols and
isotropic covariances $\sigma_B^2 \mathbf{I}$ (resp. $\sigma_U^2 \mathbf{I}$) for BS (resp. DL
user) AWGN. -/
structure IsZeroMeanUnitCovSignalsAndAwgn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : NetworkNoiseAndSic d)
    (sDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.dlStreams → ℂ)
    (sUl : Ω → ∀ l, Fin (d.ulUsers l) → Fin d.ulStreams → ℂ)
    (nBs : Ω → Fin d.numCells → Fin d.bsRxAntennas → ℂ)
    (nDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.userRxAntennas → ℂ) : Prop where
  prob : IsProbabilityMeasure P
  dlSym_memLp : ∀ l k i, MemLp (fun ω ↦ sDl ω l k i) 2 P
  ulSym_memLp : ∀ l k i, MemLp (fun ω ↦ sUl ω l k i) 2 P
  bsNoise_memLp : ∀ l r, MemLp (fun ω ↦ nBs ω l r) 2 P
  dlNoise_memLp : ∀ l k r, MemLp (fun ω ↦ nDl ω l k r) 2 P
  dlSym_mean_zero : ∀ l k i, ∫ ω, sDl ω l k i ∂P = 0
  ulSym_mean_zero : ∀ l k i, ∫ ω, sUl ω l k i ∂P = 0
  bsNoise_mean_zero : ∀ l r, ∫ ω, nBs ω l r ∂P = 0
  dlNoise_mean_zero : ∀ l k r, ∫ ω, nDl ω l k r ∂P = 0
  dlSym_cov_eq_one : ∀ l k i j,
    ∫ ω, sDl ω l k i * star (sDl ω l k j) ∂P =
      (1 : Matrix (Fin d.dlStreams) (Fin d.dlStreams) ℂ) i j
  ulSym_cov_eq_one : ∀ l k i j,
    ∫ ω, sUl ω l k i * star (sUl ω l k j) ∂P =
      (1 : Matrix (Fin d.ulStreams) (Fin d.ulStreams) ℂ) i j
  bsNoise_cov_eq : ∀ l r c,
    ∫ ω, nBs ω l r * star (nBs ω l c) ∂P =
      ((p.bsNoiseVar : ℂ) • (1 : Matrix (Fin d.bsRxAntennas) (Fin d.bsRxAntennas) ℂ)) r c
  dlNoise_cov_eq : ∀ l k r c,
    ∫ ω, nDl ω l k r * star (nDl ω l k c) ∂P =
      ((p.userNoiseVar : ℂ) • (1 : Matrix (Fin d.userRxAntennas) (Fin d.userRxAntennas) ℂ)) r c
  cross_uncorrelated : ∀ a b : NetworkRandomSourceIdx d, a ≠ b →
    ∀ i j, ∫ ω, networkRandomVector sDl sUl nBs nDl a ω i *
      star (networkRandomVector sDl sUl nBs nDl b ω j) ∂P = 0

/-- Jointly independent proper complex Gaussian signal and AWGN model: all data symbols obey
$\mathcal{CN}(0, \mathbf{I})$, BS noise obeys $\mathcal{CN}(0, \sigma_B^2 \mathbf{I})$, and
downlink user noise obeys $\mathcal{CN}(0, \sigma_U^2 \mathbf{I})$. -/
structure IsIndependentProperComplexGaussianSystem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : NetworkNoiseAndSic d)
    (sDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.dlStreams → ℂ)
    (sUl : Ω → ∀ l, Fin (d.ulUsers l) → Fin d.ulStreams → ℂ)
    (nBs : Ω → Fin d.numCells → Fin d.bsRxAntennas → ℂ)
    (nDl : Ω → ∀ l, Fin (d.dlUsers l) → Fin d.userRxAntennas → ℂ) : Prop where
  indep : iIndepFun (networkRandomVector sDl sUl nBs nDl) P
  dlSym_hasLaw : ∀ l k,
    HasLaw (fun ω ↦ sDl ω l k) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P
  ulSym_hasLaw : ∀ l k,
    HasLaw (fun ω ↦ sUl ω l k) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P
  bsNoise_hasLaw : ∀ l,
    HasLaw (fun ω ↦ nBs ω l)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((p.bsNoiseVar : ℂ) • 1)) P
  dlNoise_hasLaw : ∀ l k,
    HasLaw (fun ω ↦ nDl ω l k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((p.userNoiseVar : ℂ) • 1)) P

private abbrev SignalIdx (d : NetworkDimensions) : Type :=
  (Σ j : Fin d.numCells, Fin (d.dlUsers j)) ⊕ (Σ j : Fin d.numCells, Fin (d.ulUsers j))

private abbrev activeDim (d : NetworkDimensions) (nDim : ℕ) : Option (SignalIdx d) → ℕ
  | none => nDim
  | some (Sum.inl _) => d.dlStreams
  | some (Sum.inr _) => d.ulStreams

private abbrev activeVec {Ω : Type*} {d : NetworkDimensions} {nDim : ℕ}
    (sDl : Ω → ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : Ω → ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ) (noise : Ω → Fin nDim → ℂ) :
    ∀ a : Option (SignalIdx d), Ω → Fin (activeDim d nDim a) → ℂ
  | none, ω => noise ω
  | some (Sum.inl ⟨j, i⟩), ω => sDl ω j i
  | some (Sum.inr ⟨j, i⟩), ω => sUl ω j i

private abbrev activeCov (d : NetworkDimensions) (nDim : ℕ) (σ : ℝ) :
    ∀ a : Option (SignalIdx d), Matrix (Fin (activeDim d nDim a)) (Fin (activeDim d nDim a)) ℂ
  | none => (σ : ℂ) • 1
  | some (Sum.inl _) => 1
  | some (Sum.inr _) => 1

private def sourceCov (p : NetworkNoiseAndSic d) :
    ∀ idx : NetworkRandomSourceIdx d,
      Matrix (Fin (networkRandomSourceDim d idx)) (Fin (networkRandomSourceDim d idx)) ℂ
  | .dlSym _ _ => 1
  | .ulSym _ _ => 1
  | .bsNoise _ => (p.bsNoiseVar : ℂ) • 1
  | .dlNoise _ _ => (p.userNoiseVar : ℂ) • 1

private lemma mulVec_sum {α m n R : Type*} [Fintype n] [CommSemiring R]
    (M : Matrix m n R) (s : Finset α) (f : α → n → R) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a :=
  map_sum (Matrix.mulVecLin M) f s

private lemma integral_sum_mulVec_mul_conj
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {m : ℕ} {dim : ι → ℕ} (M : ∀ a : ι, Matrix (Fin m) (Fin (dim a)) ℂ)
    (Z : ∀ a : ι, Ω → Fin (dim a) → ℂ) (C : ∀ a : ι, Matrix (Fin (dim a)) (Fin (dim a)) ℂ)
    (hL2 : ∀ a i, MemLp (fun ω ↦ Z a ω i) 2 P)
    (hSame : ∀ a i j, ∫ ω, Z a ω i * star (Z a ω j) ∂P = C a i j)
    (hCross : ∀ a b, a ≠ b → ∀ i j, ∫ ω, Z a ω i * star (Z b ω j) ∂P = 0) (r c : Fin m) :
    ∫ ω, (∑ a : ι, M a *ᵥ Z a ω) r * star ((∑ b : ι, M b *ᵥ Z b ω) c) ∂P =
      (∑ a : ι, M a * C a * (M a)ᴴ) r c := by
  classical
  have hfun : (fun ω ↦ (∑ a : ι, M a *ᵥ Z a ω) r * star ((∑ b : ι, M b *ᵥ Z b ω) c)) =
      fun ω ↦ ∑ a : ι, ∑ b : ι, ∑ i : Fin (dim a), ∑ j : Fin (dim b),
        (M a r i * star (M b c j)) * (Z a ω i * star (Z b ω j)) := by
    funext ω; simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ a b i j,
      Integrable (fun ω ↦ (M a r i * star (M b c j)) * (Z a ω i * star (Z b ω j))) P :=
    fun a b i j ↦ ((hL2 a i).integrable_mul (hL2 b j).star).const_mul _
  rw [hfun, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint a b i j]
  have hrow : ∀ a : ι,
      (∫ ω, ∑ b : ι, ∑ i : Fin (dim a), ∑ j : Fin (dim b),
          (M a r i * star (M b c j)) * (Z a ω i * star (Z b ω j)) ∂P) =
        ∑ i : Fin (dim a), ∑ j : Fin (dim a), (M a r i * star (M a c j)) * C a i j := by
    intro a
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint a b i j, Finset.sum_eq_single a]
    · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint a a i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint a a i j]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hSame a i j]
    · intro b _ hba
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint a b i j]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint a b i j]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, hCross a b hba.symm i j, mul_zero]
    · simp
  simp only [hrow, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_err_pair_split {α : Type*} {β : α → Type*} {m : Type*} {s : ℕ}
    [Fintype α] [DecidableEq α] [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)] [Fintype m]
    (U : Matrix (Fin s) m ℂ) (B : ∀ j : α, β j → Matrix m (Fin s) ℂ)
    (x : ∀ j : α, β j → (Fin s → ℂ)) (l : α) (k : β l) :
    (∑ j : α, ∑ i : β j,
      (if (⟨j, i⟩ : Σ c, β c) = ⟨l, k⟩ then U * B l k - 1 else U * B j i) *ᵥ x j i) =
    (U *ᵥ ∑ j : α, ∑ i : β j, B j i *ᵥ x j i) - x l k := by
  rw [← Fintype.sum_sigma (fun p : Σ c : α, β c ↦
    (if p = ⟨l, k⟩ then U * B l k - 1 else U * B p.1 p.2) *ᵥ x p.1 p.2)]
  have hsplit : (∑ p : Σ c : α, β c,
      (if p = ⟨l, k⟩ then U * B l k - 1 else U * B p.1 p.2) *ᵥ x p.1 p.2) =
      ∑ p : Σ c : α, β c, ((U * B p.1 p.2) *ᵥ x p.1 p.2 - if p = ⟨l, k⟩ then x l k else 0) :=
    Finset.sum_congr rfl fun p _ ↦ by
      split_ifs with hp
      · subst hp; rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      · rw [sub_zero]
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; congr 1
  rw [Fintype.sum_sigma, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mulVec_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_mulVec _ _ _).symm

private lemma sum_cov_pair_split {α : Type*} {β : α → Type*} {m : Type*} {s : ℕ}
    [Fintype α] [DecidableEq α] [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)] [Fintype m]
    (U : Matrix (Fin s) m ℂ) (B : ∀ j : α, β j → Matrix m (Fin s) ℂ) (l : α) (k : β l) :
    (∑ j : α, ∑ i : β j,
      (if (⟨j, i⟩ : Σ c, β c) = ⟨l, k⟩ then U * B l k - 1 else U * B j i) *
        (1 : Matrix (Fin s) (Fin s) ℂ) *
      (if (⟨j, i⟩ : Σ c, β c) = ⟨l, k⟩ then U * B l k - 1 else U * B j i)ᴴ) =
    (U * B l k - 1) * (U * B l k - 1)ᴴ +
      U * (∑ j : α, ∑ i : β j,
        if (⟨j, i⟩ : Σ c, β c) = ⟨l, k⟩ then 0 else B j i * (B j i)ᴴ) * Uᴴ := by
  let g : (Σ c : α, β c) → Matrix (Fin s) (Fin s) ℂ := fun p ↦
    (if p = ⟨l, k⟩ then U * B l k - 1 else U * B p.1 p.2) *
      (if p = ⟨l, k⟩ then U * B l k - 1 else U * B p.1 p.2)ᴴ
  let h : (Σ c : α, β c) → Matrix m m ℂ := fun p ↦
    if p = ⟨l, k⟩ then 0 else B p.1 p.2 * (B p.1 p.2)ᴴ
  have hsig : (∑ j : α, ∑ i : β j,
      (if (⟨j, i⟩ : Σ c, β c) = ⟨l, k⟩ then U * B l k - 1 else U * B j i) *
        (1 : Matrix (Fin s) (Fin s) ℂ) *
      (if (⟨j, i⟩ : Σ c, β c) = ⟨l, k⟩ then U * B l k - 1 else U * B j i)ᴴ) =
      ∑ p : Σ c : α, β c, g p := by
    rw [← Fintype.sum_sigma (fun p : Σ c : α, β c ↦
      (if p = ⟨l, k⟩ then U * B l k - 1 else U * B p.1 p.2) *
        (1 : Matrix (Fin s) (Fin s) ℂ) *
      (if p = ⟨l, k⟩ then U * B l k - 1 else U * B p.1 p.2)ᴴ)]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [g, Matrix.mul_one]
  rw [hsig, ← Fintype.sum_sigma h,
    ← Finset.add_sum_erase _ g (Finset.mem_univ (⟨l, k⟩ : Σ c, β c)),
    ← Finset.add_sum_erase _ h (Finset.mem_univ (⟨l, k⟩ : Σ c, β c))]
  dsimp only [g, h]
  simp only [↓reduceIte, zero_add, Matrix.mul_sum, Matrix.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne := Finset.ne_of_mem_erase hp
  simp only [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne),
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

private noncomputable def ulErrMat (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ∀ a : Option (SignalIdx d), Matrix (Fin d.ulStreams) (Fin (activeDim d d.bsRxAntennas a)) ℂ
  | none => U.ulDec l k
  | some (Sum.inl ⟨j, i⟩) => ((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
      (U.ulDec l k * effChanBsBs ch φ l j * F.dlTpc j i)
  | some (Sum.inr ⟨j, i⟩) => if (⟨j, i⟩ : Σ c, Fin (d.ulUsers c)) = ⟨l, k⟩ then
      U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k - 1
    else U.ulDec l k * effChanBsUl ch φ l j i * F.ulTpc j i

private lemma ulErr_eq_sum_mulVec (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ) (nBs : Fin d.bsRxAntennas → ℂ) :
    ulEstimatedSignal U l k (bsReceivedSignal ch p F φ sDl sUl nBs l) - sUl l k =
      ∑ a : Option (SignalIdx d), ulErrMat ch p F φ U l k a *ᵥ
        activeVec (fun _ ↦ sDl) (fun _ ↦ sUl) (fun _ ↦ nBs) a () := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [ulErrMat, activeVec]
  have hdl : (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
      (((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
        (U.ulDec l k * effChanBsBs ch φ l j * F.dlTpc j i)) *ᵥ sDl j i) =
      U.ulDec l k *ᵥ ∑ j : Fin d.numCells, ((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
        (effChanBsBs ch φ l j *ᵥ ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i)) := by
    rw [mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, mulVec_sum, mulVec_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.smul_mulVec, dlTransmitSignal_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hul : (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      (if (⟨j, i⟩ : Σ c, Fin (d.ulUsers c)) = ⟨l, k⟩ then
        U.ulDec l k * effChanBsUl ch φ l l k * F.ulTpc l k - 1
      else U.ulDec l k * effChanBsUl ch φ l j i * F.ulTpc j i) *ᵥ sUl j i) =
      (U.ulDec l k *ᵥ ∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        effChanBsUl ch φ l j i *ᵥ ulTransmitSignal F j i (sUl j i)) - sUl l k := by
    simpa [Matrix.mul_assoc, ulTransmitSignal_def, Matrix.mulVec_mulVec] using
      sum_err_pair_split (U.ulDec l k) (fun j i ↦ effChanBsUl ch φ l j i * F.ulTpc j i) sUl l k
  rw [hdl, hul, ulEstimatedSignal_def, bsReceivedSignal_def, Matrix.mulVec_add, Matrix.mulVec_add]
  abel

private lemma ulMseMatrix_eq_sum_cov (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (∑ a : Option (SignalIdx d), ulErrMat ch p F φ U l k a *
      activeCov d d.bsRxAntennas p.bsNoiseVar a * (ulErrMat ch p F φ U l k a)ᴴ) =
      ulMseMatrix ch p F φ U l k := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [ulErrMat]
  have hdl : (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
      (((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
        (U.ulDec l k * effChanBsBs ch φ l j * F.dlTpc j i)) *
        (1 : Matrix (Fin d.dlStreams) (Fin d.dlStreams) ℂ) *
        (((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) •
          (U.ulDec l k * effChanBsBs ch φ l j * F.dlTpc j i))ᴴ) =
      U.ulDec l k * (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (sicAttenuation p l j : ℂ) • ((effChanBsBs ch φ l j * F.dlTpc j i) *
          (effChanBsBs ch φ l j * F.dlTpc j i)ᴴ)) * (U.ulDec l k)ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : ((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) *
        star ((Real.sqrt (sicAttenuation p l j) : ℝ) : ℂ) = (sicAttenuation p l j : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (sicAttenuation_pos hp l j).le]
    rw [Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  have hul := sum_cov_pair_split (U.ulDec l k)
    (fun j i ↦ effChanBsUl ch φ l j i * F.ulTpc j i) l k
  simp only [ulMseMatrix_def, ulInterferenceCov_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc] at hdl hul ⊢
  rw [hdl, hul]; abel

private noncomputable def dlErrMat (ch : NetworkChannels d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    ∀ a : Option (SignalIdx d), Matrix (Fin d.dlStreams) (Fin (activeDim d d.userRxAntennas a)) ℂ
  | none => U.dlDec l k
  | some (Sum.inl ⟨j, i⟩) => if (⟨j, i⟩ : Σ c, Fin (d.dlUsers c)) = ⟨l, k⟩ then
      U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k - 1
    else U.dlDec l k * effChanDlBs ch φ l k j * F.dlTpc j i
  | some (Sum.inr ⟨j, i⟩) => U.dlDec l k * effChanDlUl ch φ l k j i * F.ulTpc j i

private lemma dlErr_eq_sum_mulVec (ch : NetworkChannels d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l))
    (sDl : ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ)
    (sUl : ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ) (nDl : Fin d.userRxAntennas → ℂ) :
    dlEstimatedSignal U l k (dlReceivedSignal ch F φ sDl sUl nDl l k) - sDl l k =
      ∑ a : Option (SignalIdx d), dlErrMat ch F φ U l k a *ᵥ
        activeVec (fun _ ↦ sDl) (fun _ ↦ sUl) (fun _ ↦ nDl) a () := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [dlErrMat, activeVec]
  have hdl : (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
      (if (⟨j, i⟩ : Σ c, Fin (d.dlUsers c)) = ⟨l, k⟩ then
        U.dlDec l k * effChanDlBs ch φ l k l * F.dlTpc l k - 1
      else U.dlDec l k * effChanDlBs ch φ l k j * F.dlTpc j i) *ᵥ sDl j i) =
      (U.dlDec l k *ᵥ ∑ j : Fin d.numCells, effChanDlBs ch φ l k j *ᵥ
        ∑ i : Fin (d.dlUsers j), dlTransmitSignal F j i (sDl j i)) - sDl l k := by
    simpa only [Matrix.mul_assoc, mulVec_sum, dlTransmitSignal_def, Matrix.mulVec_mulVec] using
      sum_err_pair_split (U.dlDec l k) (fun j i ↦ effChanDlBs ch φ l k j * F.dlTpc j i) sDl l k
  have hul : (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      (U.dlDec l k * effChanDlUl ch φ l k j i * F.ulTpc j i) *ᵥ sUl j i) =
      U.dlDec l k *ᵥ ∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        effChanDlUl ch φ l k j i *ᵥ ulTransmitSignal F j i (sUl j i) := by
    rw [mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ulTransmitSignal_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hdl, hul, dlEstimatedSignal_def, dlReceivedSignal_def, Matrix.mulVec_add, Matrix.mulVec_add]
  abel

private lemma dlMseMatrix_eq_sum_cov (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    (∑ a : Option (SignalIdx d), dlErrMat ch F φ U l k a *
      activeCov d d.userRxAntennas p.userNoiseVar a * (dlErrMat ch F φ U l k a)ᴴ) =
      dlMseMatrix ch p F φ U l k := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [dlErrMat]
  have hdl := sum_cov_pair_split (U.dlDec l k)
    (fun j i ↦ effChanDlBs ch φ l k j * F.dlTpc j i) l k
  have hul : (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
      (U.dlDec l k * effChanDlUl ch φ l k j i * F.ulTpc j i) *
        (1 : Matrix (Fin d.ulStreams) (Fin d.ulStreams) ℂ) *
        (U.dlDec l k * effChanDlUl ch φ l k j i * F.ulTpc j i)ᴴ) =
      U.dlDec l k * (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (effChanDlUl ch φ l k j i * F.ulTpc j i) *
          (effChanDlUl ch φ l k j i * F.ulTpc j i)ᴴ) * (U.dlDec l k)ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [dlMseMatrix_def, dlInterferenceCov_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc] at hdl hul ⊢
  rw [hdl, hul]; abel

section StochasticMseTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {sDl : Ω → ∀ j, Fin (d.dlUsers j) → Fin d.dlStreams → ℂ}
  {sUl : Ω → ∀ j, Fin (d.ulUsers j) → Fin d.ulStreams → ℂ}
  {nBs : Ω → Fin d.numCells → Fin d.bsRxAntennas → ℂ}
  {nDl : Ω → ∀ j, Fin (d.dlUsers j) → Fin d.userRxAntennas → ℂ}

private def injUl (l : Fin d.numCells) : Option (SignalIdx d) → NetworkRandomSourceIdx d
  | none => .bsNoise l
  | some (Sum.inl ⟨j, i⟩) => .dlSym j i
  | some (Sum.inr ⟨j, i⟩) => .ulSym j i

private def injDl (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Option (SignalIdx d) → NetworkRandomSourceIdx d
  | none => .dlNoise l k
  | some (Sum.inl ⟨j, i⟩) => .dlSym j i
  | some (Sum.inr ⟨j, i⟩) => .ulSym j i

private lemma injUl_inj (l : Fin d.numCells) : Function.Injective (injUl l) := by
  intro a b h; rcases a with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rcases b with _ | (⟨_, _⟩ | ⟨_, _⟩) <;>
    simp_all [injUl]

private lemma injDl_inj (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    Function.Injective (injDl l k) := by
  intro a b h; rcases a with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rcases b with _ | (⟨_, _⟩ | ⟨_, _⟩) <;>
    simp_all [injDl]

/-- Equation (15): under zero-mean pairwise uncorrelated unit-covariance data
symbols and AWGN with covariance $\sigma_B^2 \mathbf{I}$, the uplink MSE covariance matrix
`ulMseMatrix` equals the Bochner expectation
$\mathbb{E}[(\hat{\mathbf{s}}_{k_l^u} - \mathbf{s}_{k_l^u})(\hat{\mathbf{s}}_{k_l^u} -
\mathbf{s}_{k_l^u})^H]$. -/
theorem ulMseMatrix_eq_integral_of_uncorrelated
    (ch : NetworkChannels d) {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (hstat : IsZeroMeanUnitCovSignalsAndAwgn P p sDl sUl nBs nDl)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (r c : Fin d.ulStreams) :
    ∫ ω, (ulEstimatedSignal U l k
          (bsReceivedSignal ch p F φ (sDl ω) (sUl ω) (nBs ω l) l) - sUl ω l k) r *
        star ((ulEstimatedSignal U l k
          (bsReceivedSignal ch p F φ (sDl ω) (sUl ω) (nBs ω l) l) - sUl ω l k) c) ∂P =
      ulMseMatrix ch p F φ U l k r c := by
  have hfun : (fun ω ↦ (ulEstimatedSignal U l k
        (bsReceivedSignal ch p F φ (sDl ω) (sUl ω) (nBs ω l) l) - sUl ω l k) r *
      star ((ulEstimatedSignal U l k
        (bsReceivedSignal ch p F φ (sDl ω) (sUl ω) (nBs ω l) l) - sUl ω l k) c)) =
      fun ω ↦ (∑ a : Option (SignalIdx d), ulErrMat ch p F φ U l k a *ᵥ
          activeVec sDl sUl (fun ω ↦ nBs ω l) a ω) r *
        star ((∑ b : Option (SignalIdx d), ulErrMat ch p F φ U l k b *ᵥ
          activeVec sDl sUl (fun ω ↦ nBs ω l) b ω) c) := by
    funext ω
    rw [ulErr_eq_sum_mulVec ch p F φ U l k (sDl ω) (sUl ω) (nBs ω l)]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma, activeVec]
  rw [hfun, integral_sum_mulVec_mul_conj (ulErrMat ch p F φ U l k)
    (activeVec sDl sUl (fun ω ↦ nBs ω l)) (activeCov d d.bsRxAntennas p.bsNoiseVar)
    (fun | none, i => hstat.bsNoise_memLp l i
         | some (Sum.inl ⟨j, u⟩), i => hstat.dlSym_memLp j u i
         | some (Sum.inr ⟨j, u⟩), i => hstat.ulSym_memLp j u i)
    (fun | none, i, j => hstat.bsNoise_cov_eq l i j
         | some (Sum.inl ⟨u, v⟩), i, j => hstat.dlSym_cov_eq_one u v i j
         | some (Sum.inr ⟨u, v⟩), i, j => hstat.ulSym_cov_eq_one u v i j)
    (fun a b hab i j ↦ by
      have hne : injUl l a ≠ injUl l b := fun h ↦ hab (injUl_inj l h)
      rcases a with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rcases b with _ | (⟨_, _⟩ | ⟨_, _⟩) <;>
        exact hstat.cross_uncorrelated _ _ hne i j),
    ulMseMatrix_eq_sum_cov ch hp F φ U l k]

/-- Equation (16): under zero-mean pairwise uncorrelated unit-covariance data
symbols and AWGN with covariance $\sigma_U^2 \mathbf{I}$, the downlink MSE covariance matrix
`dlMseMatrix` equals the Bochner expectation
$\mathbb{E}[(\hat{\mathbf{s}}_{k_l^d} - \mathbf{s}_{k_l^d})(\hat{\mathbf{s}}_{k_l^d} -
\mathbf{s}_{k_l^d})^H]$. -/
theorem dlMseMatrix_eq_integral_of_uncorrelated
    (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (hstat : IsZeroMeanUnitCovSignalsAndAwgn P p sDl sUl nBs nDl)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (r c : Fin d.dlStreams) :
    ∫ ω, (dlEstimatedSignal U l k
          (dlReceivedSignal ch F φ (sDl ω) (sUl ω) (nDl ω l k) l k) - sDl ω l k) r *
        star ((dlEstimatedSignal U l k
          (dlReceivedSignal ch F φ (sDl ω) (sUl ω) (nDl ω l k) l k) - sDl ω l k) c) ∂P =
      dlMseMatrix ch p F φ U l k r c := by
  have hfun : (fun ω ↦ (dlEstimatedSignal U l k
        (dlReceivedSignal ch F φ (sDl ω) (sUl ω) (nDl ω l k) l k) - sDl ω l k) r *
      star ((dlEstimatedSignal U l k
        (dlReceivedSignal ch F φ (sDl ω) (sUl ω) (nDl ω l k) l k) - sDl ω l k) c)) =
      fun ω ↦ (∑ a : Option (SignalIdx d), dlErrMat ch F φ U l k a *ᵥ
          activeVec sDl sUl (fun ω ↦ nDl ω l k) a ω) r *
        star ((∑ b : Option (SignalIdx d), dlErrMat ch F φ U l k b *ᵥ
          activeVec sDl sUl (fun ω ↦ nDl ω l k) b ω) c) := by
    funext ω
    rw [dlErr_eq_sum_mulVec ch F φ U l k (sDl ω) (sUl ω) (nDl ω l k)]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sigma, activeVec]
  rw [hfun, integral_sum_mulVec_mul_conj (dlErrMat ch F φ U l k)
    (activeVec sDl sUl (fun ω ↦ nDl ω l k)) (activeCov d d.userRxAntennas p.userNoiseVar)
    (fun | none, i => hstat.dlNoise_memLp l k i
         | some (Sum.inl ⟨j, u⟩), i => hstat.dlSym_memLp j u i
         | some (Sum.inr ⟨j, u⟩), i => hstat.ulSym_memLp j u i)
    (fun | none, i, j => hstat.dlNoise_cov_eq l k i j
         | some (Sum.inl ⟨u, v⟩), i, j => hstat.dlSym_cov_eq_one u v i j
         | some (Sum.inr ⟨u, v⟩), i, j => hstat.ulSym_cov_eq_one u v i j)
    (fun a b hab i j ↦ by
      have hne : injDl l k a ≠ injDl l k b := fun h ↦ hab (injDl_inj l k h)
      rcases a with _ | (⟨_, _⟩ | ⟨_, _⟩) <;> rcases b with _ | (⟨_, _⟩ | ⟨_, _⟩) <;>
        exact hstat.cross_uncorrelated _ _ hne i j),
    dlMseMatrix_eq_sum_cov ch p F φ U l k]

private lemma hasLaw_properComplexGaussian_memLp {n : ℕ} {X : Ω → Fin n → ℂ}
    {C : Matrix (Fin n) (Fin n) ℂ}
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 C) P) (i : Fin n) :
    MemLp (fun ω ↦ X ω i) 2 P :=
  hX.memLp_fun_comp (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C i 2 (by simp))

private lemma hasLaw_properComplexGaussian_mean_zero {n : ℕ} {X : Ω → Fin n → ℂ}
    {C : Matrix (Fin n) (Fin n) ℂ}
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 C) P) (i : Fin n) :
    ∫ ω, X ω i ∂P = 0 := by
  rw [show (fun ω ↦ X ω i) = (fun z : Fin n → ℂ ↦ z i) ∘ X from rfl,
    hX.integral_comp (continuous_apply i).aestronglyMeasurable]
  have hint : Integrable id (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ) C) :=
    memLp_one_iff_integrable.mp (IsGaussian.memLp_id _ 1 (by simp))
  simpa [TauCeti.Probability.integral_id_properComplexGaussianMeasure] using
    (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℂ) →L[ℝ] ℂ).integral_comp_comm hint

private lemma hasLaw_properComplexGaussian_cov {n : ℕ} {X : Ω → Fin n → ℂ}
    {C : Matrix (Fin n) (Fin n) ℂ}
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) (i j : Fin n) :
    ∫ ω, X ω i * star (X ω j) ∂P = C i j := by
  rw [show (fun ω ↦ X ω i * star (X ω j)) = (fun z : Fin n → ℂ ↦ z i * star (z j)) ∘ X from rfl,
    hX.integral_comp (f := fun z : Fin n → ℂ ↦ z i * star (z j)) (by fun_prop)]
  simpa only [Pi.zero_apply, sub_zero] using
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j

private lemma hasLaw_source {p : NetworkNoiseAndSic d}
    (hsys : IsIndependentProperComplexGaussianSystem P p sDl sUl nBs nDl)
    (a : NetworkRandomSourceIdx d) :
    HasLaw (networkRandomVector sDl sUl nBs nDl a)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (sourceCov p a)) P := by
  cases a with
  | dlSym l k => exact hsys.dlSym_hasLaw l k | ulSym l k => exact hsys.ulSym_hasLaw l k
  | bsNoise l => exact hsys.bsNoise_hasLaw l | dlNoise l k => exact hsys.dlNoise_hasLaw l k

/-- Jointly independent zero-mean proper complex Gaussian signals and AWGN satisfy all second-order
uncorrelated unit-covariance and AWGN hypotheses of `IsZeroMeanUnitCovSignalsAndAwgn`. -/
theorem IsIndependentProperComplexGaussianSystem.to_isZeroMeanUnitCovSignalsAndAwgn
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (hsys : IsIndependentProperComplexGaussianSystem P p sDl sUl nBs nDl) :
    IsZeroMeanUnitCovSignalsAndAwgn P p sDl sUl nBs nDl where
  prob := hsys.indep.isProbabilityMeasure
  dlSym_memLp l k i := hasLaw_properComplexGaussian_memLp (hsys.dlSym_hasLaw l k) i
  ulSym_memLp l k i := hasLaw_properComplexGaussian_memLp (hsys.ulSym_hasLaw l k) i
  bsNoise_memLp l r := hasLaw_properComplexGaussian_memLp (hsys.bsNoise_hasLaw l) r
  dlNoise_memLp l k r := hasLaw_properComplexGaussian_memLp (hsys.dlNoise_hasLaw l k) r
  dlSym_mean_zero l k i := hasLaw_properComplexGaussian_mean_zero (hsys.dlSym_hasLaw l k) i
  ulSym_mean_zero l k i := hasLaw_properComplexGaussian_mean_zero (hsys.ulSym_hasLaw l k) i
  bsNoise_mean_zero l r := hasLaw_properComplexGaussian_mean_zero (hsys.bsNoise_hasLaw l) r
  dlNoise_mean_zero l k r := hasLaw_properComplexGaussian_mean_zero (hsys.dlNoise_hasLaw l k) r
  dlSym_cov_eq_one l k :=
    hasLaw_properComplexGaussian_cov (hsys.dlSym_hasLaw l k) Matrix.PosSemidef.one
  ulSym_cov_eq_one l k :=
    hasLaw_properComplexGaussian_cov (hsys.ulSym_hasLaw l k) Matrix.PosSemidef.one
  bsNoise_cov_eq l := hasLaw_properComplexGaussian_cov (hsys.bsNoise_hasLaw l)
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hp.bsNoiseVar_pos.le))
  dlNoise_cov_eq l k := hasLaw_properComplexGaussian_cov (hsys.dlNoise_hasLaw l k)
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hp.userNoiseVar_pos.le))
  cross_uncorrelated a b hab i j := by
    have ha := hasLaw_source hsys a; have hb := hasLaw_source hsys b
    have hind : (fun ω ↦ networkRandomVector sDl sUl nBs nDl a ω i) ⟂ᵢ[P]
        (fun ω ↦ star (networkRandomVector sDl sUl nBs nDl b ω j)) :=
      (hsys.indep.indepFun hab).comp (measurable_pi_apply i)
        (continuous_star.measurable.comp (measurable_pi_apply j))
    rw [hind.integral_fun_mul_eq_mul_integral
      (hasLaw_properComplexGaussian_memLp ha i).aestronglyMeasurable
      (hasLaw_properComplexGaussian_memLp hb j).star.aestronglyMeasurable,
      hasLaw_properComplexGaussian_mean_zero ha i, zero_mul]

/-- Equation (15) for independent proper complex Gaussian data symbols
$\mathcal{CN}(0, \mathbf{I})$ and BS AWGN $\mathcal{CN}(0, \sigma_B^2 \mathbf{I})$. -/
theorem ulMseMatrix_eq_integral_of_properComplexGaussian
    (ch : NetworkChannels d) {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (hsys : IsIndependentProperComplexGaussianSystem P p sDl sUl nBs nDl)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (r c : Fin d.ulStreams) :
    ∫ ω, (ulEstimatedSignal U l k
          (bsReceivedSignal ch p F φ (sDl ω) (sUl ω) (nBs ω l) l) - sUl ω l k) r *
        star ((ulEstimatedSignal U l k
          (bsReceivedSignal ch p F φ (sDl ω) (sUl ω) (nBs ω l) l) - sUl ω l k) c) ∂P =
      ulMseMatrix ch p F φ U l k r c :=
  ulMseMatrix_eq_integral_of_uncorrelated ch hp F φ U
    (hsys.to_isZeroMeanUnitCovSignalsAndAwgn hp) l k r c

/-- Equation (16) for independent proper complex Gaussian data symbols
$\mathcal{CN}(0, \mathbf{I})$ and user AWGN $\mathcal{CN}(0, \sigma_U^2 \mathbf{I})$. -/
theorem dlMseMatrix_eq_integral_of_properComplexGaussian
    (ch : NetworkChannels d) {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (hsys : IsIndependentProperComplexGaussianSystem P p sDl sUl nBs nDl)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (r c : Fin d.dlStreams) :
    ∫ ω, (dlEstimatedSignal U l k
          (dlReceivedSignal ch F φ (sDl ω) (sUl ω) (nDl ω l k) l k) - sDl ω l k) r *
        star ((dlEstimatedSignal U l k
          (dlReceivedSignal ch F φ (sDl ω) (sUl ω) (nDl ω l k) l k) - sDl ω l k) c) ∂P =
      dlMseMatrix ch p F φ U l k r c :=
  dlMseMatrix_eq_integral_of_uncorrelated ch p F φ U
    (hsys.to_isZeroMeanUnitCovSignalsAndAwgn hp) l k r c

end StochasticMseTheorems

/-- Unconditional product-measure construction witnessing that
`IsIndependentProperComplexGaussianSystem` is inhabited for arbitrary network dimensions and
noise/SIC parameters. -/
theorem exists_isIndependentProperComplexGaussianSystem (d : NetworkDimensions)
    (p : NetworkNoiseAndSic d) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ sDl sUl nBs nDl, IsIndependentProperComplexGaussianSystem P p sDl sUl nBs nDl := by
  let Ω := ∀ idx : NetworkRandomSourceIdx d, Fin (networkRandomSourceDim d idx) → ℂ
  let μ : ∀ idx : NetworkRandomSourceIdx d, Measure (Fin (networkRandomSourceDim d idx) → ℂ) :=
    fun idx ↦ TauCeti.Probability.properComplexGaussianMeasure 0 (sourceCov p idx)
  refine ⟨Ω, inferInstance, Measure.pi μ, inferInstance,
    (fun (ω : Ω) l k ↦ ω (.dlSym l k)), (fun (ω : Ω) l k ↦ ω (.ulSym l k)),
    (fun (ω : Ω) l ↦ ω (.bsNoise l)), (fun (ω : Ω) l k ↦ ω (.dlNoise l k)), ?_⟩
  have hnet : networkRandomVector (fun (ω : Ω) l k ↦ ω (.dlSym l k))
      (fun (ω : Ω) l k ↦ ω (.ulSym l k)) (fun (ω : Ω) l ↦ ω (.bsNoise l))
      (fun (ω : Ω) l k ↦ ω (.dlNoise l k)) = fun idx (ω : Ω) ↦ ω idx :=
    funext fun idx ↦ funext fun ω ↦ by cases idx <;> rfl
  refine ⟨?_, fun l k ↦ (measurePreserving_eval μ (.dlSym l k)).hasLaw,
    fun l k ↦ (measurePreserving_eval μ (.ulSym l k)).hasLaw,
    fun l ↦ (measurePreserving_eval μ (.bsNoise l)).hasLaw,
    fun l k ↦ (measurePreserving_eval μ (.dlNoise l k)).hasLaw⟩
  rw [hnet]; exact iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id

/-- Unconditional non-vacuity witness showing that `IsPhysicalNoiseAndSic` and
`IsZeroMeanUnitCovSignalsAndAwgn` are jointly satisfiable for any network dimensions. -/
theorem exists_isZeroMeanUnitCovSignalsAndAwgn (d : NetworkDimensions)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ sDl sUl nBs nDl, IsZeroMeanUnitCovSignalsAndAwgn P p sDl sUl nBs nDl :=
  have ⟨Ω, _, P, hP, sDl, sUl, nBs, nDl, hsys⟩ :=
    exists_isIndependentProperComplexGaussianSystem d p
  ⟨Ω, _, P, hP, sDl, sUl, nBs, nDl, hsys.to_isZeroMeanUnitCovSignalsAndAwgn hp⟩

end StochasticMseDerivation

end Papers.arxiv_2305_01341
