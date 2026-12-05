module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoya Miyashita, Shuhei Kudo, Yusaku
   Yamamoto, "Roundoff error analysis of the double exponential formula-based method for the
   matrix sign function", arXiv:2309.17228, https://arxiv.org/abs/2309.17228. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.SpecialFunctions.EllipticLogBound
public import PaperLib.NumericalAnalysis.FloatingPoint.GammaFactor
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2309_17228.DEQuadrature

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Termwise Resolvent Roundoff Error and Spectral Integral Upper Bound

This module formalizes Section 3.2 (Eqs. (9)–(16)) and Section 3.3 (Eqs. (17)–(32)) of Miyashita,
Kudo, and Yamamoto on the double-exponential (DE) formula-based method for the matrix sign
function, proved under standard Lean axioms.

## Main definitions and results

- **Mixed Frobenius–spectral product bounds and real-to-complex embedding**:
  `Papers.arxiv_2309_17228.frobenius_mul_le_l2_opNorm_mul_frobenius`,
  `Papers.arxiv_2309_17228.frobenius_mul_le_frobenius_mul_l2_opNorm`,
  `Papers.arxiv_2309_17228.frobenius_map_ofReal`,
  `Papers.arxiv_2309_17228.l2_opNorm_map_ofReal`, and
  `Papers.arxiv_2309_17228.map_ofReal_nonsing_inv`.
- **Pointwise resolvent roundoff error analysis** (Section 3.2, Eqs. (9)–(16)):
  `Papers.arxiv_2309_17228.termwisePointwiseBound`,
  `Papers.arxiv_2309_17228.frobenius_formationError_le` (Eq. (9)),
  `Papers.arxiv_2309_17228.frobenius_unitLowerTri_le`,
  `Papers.arxiv_2309_17228.frobenius_upperTri_le_of_growthFactor`,
  `Papers.arxiv_2309_17228.frobenius_luBackwardError_exact_le` (Eq. (12)),
  `Papers.arxiv_2309_17228.frobenius_luBackwardError_firstOrder_le` (Eq. (13)),
  `Papers.arxiv_2309_17228.norm_col_sub_le` (Eq. (15)), and
  `Papers.arxiv_2309_17228.frobenius_resolventError_le` (Eq. (16)).
- **Diagonalizability similarity bounds and improper integral bound for $E_1$**
  (Section 3.3, Eqs. (17)–(32)):
  `Papers.arxiv_2309_17228.frobenius_sq_le_l2CondNumber_sq_mul` (Eq. (17)),
  `Papers.arxiv_2309_17228.l2_opNorm_resolvent_poly_le` (Eq. (18)),
  `Papers.arxiv_2309_17228.l2_opNorm_resolvent_inv_le` (Eq. (19)),
  `Papers.arxiv_2309_17228.frobenius_resolventIntegrand_le` (Eq. (20)),
  `Papers.arxiv_2309_17228.termwiseIntegrand`,
  `Papers.arxiv_2309_17228.termwiseConst`,
  `Papers.arxiv_2309_17228.termwisePointwiseBound_le_two_mul_termwiseIntegrand` (Eq. (21)),
  `Papers.arxiv_2309_17228.integral_Ioi_split_termwiseIntegrand_le` (Eqs. (23)–(28)),
  `Papers.arxiv_2309_17228.integral_Ioo_split_termwiseIntegrand_le` (Eqs. (29)–(31)), and
  `Papers.arxiv_2309_17228.two_div_pi_mul_integral_Ioi_termwiseBound_le` (Eq. (32)).
-/

public section

namespace Papers.arxiv_2309_17228

open scoped Matrix

private noncomputable def frobNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) : ℝ :=
  open scoped Matrix.Norms.Frobenius in ‖M‖

private noncomputable def l2Norm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖M‖

private lemma frobNorm_nonneg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) : 0 ≤ frobNorm M := by
  unfold frobNorm; open scoped Matrix.Norms.Frobenius in exact norm_nonneg M

private lemma l2Norm_nonneg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) : 0 ≤ l2Norm M := by
  unfold l2Norm; open scoped Matrix.Norms.L2Operator in exact norm_nonneg M

/-! ### Mixed Frobenius–spectral bounds and real-to-complex embedding -/

section MixedNormsAndEmbedding

private lemma frobenius_norm_sq_eq_sum_col_norm_sq {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (M : Matrix m n 𝕜) :
    frobNorm M ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i ↦ M i j)‖ ^ 2 := by
  unfold frobNorm
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [Finset.sum_comm]

/-- Submultiplicativity of the Frobenius norm under left multiplication by a matrix measured in
the Euclidean spectral norm: `‖A * B‖_F ≤ ‖A‖_{2→2} * ‖B‖_F`. -/
theorem frobenius_mul_le_l2_opNorm_mul_frobenius {m n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    (open scoped Matrix.Norms.Frobenius in ‖A * B‖) ≤
      (open scoped Matrix.Norms.L2Operator in ‖A‖) *
        (open scoped Matrix.Norms.Frobenius in ‖B‖) := by
  change frobNorm (A * B) ≤ l2Norm A * frobNorm B
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (l2Norm_nonneg A) (frobNorm_nonneg B))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_col_norm_sq (A * B),
    frobenius_norm_sq_eq_sum_col_norm_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : WithLp.toLp 2 (fun i ↦ (A * B) i j) =
      (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun r ↦ B r j)).ofLp) := by
    apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hvec : ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun r ↦ B r j)).ofLp)‖ ≤
      l2Norm A * ‖WithLp.toLp 2 (fun r ↦ B r j)‖ := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in exact A.l2_opNorm_mulVec _
  rw [← hcol] at hvec
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (l2Norm_nonneg A) (norm_nonneg _))).mpr hvec

private lemma frobNorm_conjTranspose {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) : frobNorm Mᴴ = frobNorm M := by
  unfold frobNorm
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

/-- Submultiplicativity of the Frobenius norm under right multiplication by a matrix measured in
the Euclidean spectral norm: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_{2→2}`. -/
theorem frobenius_mul_le_frobenius_mul_l2_opNorm {m n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    (open scoped Matrix.Norms.Frobenius in ‖A * B‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖A‖) *
        (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
  classical
  change frobNorm (A * B) ≤ frobNorm A * l2Norm B
  have hct_l2 : l2Norm Bᴴ = l2Norm B := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose B
  calc
    frobNorm (A * B) = frobNorm (A * B)ᴴ := (frobNorm_conjTranspose (A * B)).symm
    _ = frobNorm (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ l2Norm Bᴴ * frobNorm Aᴴ := frobenius_mul_le_l2_opNorm_mul_frobenius Bᴴ Aᴴ
    _ = frobNorm A * l2Norm B := by
      rw [hct_l2, frobNorm_conjTranspose A, mul_comm]

/-- Mapping a real matrix into `ℂ` via `Complex.ofReal` preserves the Frobenius norm. -/
theorem frobenius_map_ofReal {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A.map Complex.ofReal‖) =
      (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_map_eq A Complex.ofReal Complex.norm_real

/-- Mapping a real matrix into `ℂ` via `Complex.ofReal` preserves the Euclidean spectral norm. -/
theorem l2_opNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖A.map Complex.ofReal‖) =
      (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  refine le_antisymm ?_ ?_
  · let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap (A.map Complex.ofReal)
    refine T.opNorm_le_bound (norm_nonneg A) fun z ↦ ?_
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        x, y, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hTz_sq : ‖T z‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 + ‖A.toEuclideanLin y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((T z).ofLp i).re = ((A.toEuclideanLin x).ofLp i) := by
        simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, x, Complex.re_sum]
      have him : ((T z).ofLp i).im = ((A.toEuclideanLin y).ofLp i) := by
        simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, y, Complex.im_sum]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
    have hAx_sq : ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.l2_opNorm_mulVec x)
    have hAy_sq : ‖A.toEuclideanLin y‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.l2_opNorm_mulVec y)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hTz_sq, mul_pow, hz_sq]; linarith
  · let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A
    refine T.opNorm_le_bound (norm_nonneg (A.map Complex.ofReal)) fun x ↦ ?_
    let z : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ (x.ofLp j : ℂ)
    have hz_norm : ‖z‖ = ‖x‖ := by simp [EuclideanSpace.norm_eq, z, Complex.norm_real]
    have hTz_norm : ‖(A.map Complex.ofReal).toEuclideanLin z‖ = ‖T x‖ := by
      simp only [EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ((A.map Complex.ofReal).toEuclideanLin z).ofLp i =
          (((T x).ofLp i : ℝ) : ℂ) := by
        simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, z, Complex.ofReal_sum]
      rw [hcoord, Complex.norm_real]
    have hz := (A.map Complex.ofReal).l2_opNorm_mulVec z
    change ‖(A.map Complex.ofReal).toEuclideanLin z‖ ≤ ‖A.map Complex.ofReal‖ * ‖z‖ at hz
    rwa [hTz_norm, hz_norm] at hz

/-- Nonsingular matrix inversion commutes unconditionally with entrywise `Complex.ofReal`. -/
theorem map_ofReal_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    have hmul : A.map Complex.ofReal * A⁻¹.map Complex.ofReal = (A * A⁻¹).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]
    rw [hmul, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hdet0 : A.det = 0 := by by_contra hne; exact hnotA (Ne.isUnit hne)
    have hdetC : (A.map Complex.ofReal).det = 0 := by
      have hdet_eq : (A.map Complex.ofReal).det = (A.det : ℂ) := by
        simp [Matrix.det_apply', Complex.ofReal_sum, Complex.ofReal_prod]
      rw [hdet_eq, hdet0, Complex.ofReal_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit A hnotA,
      Matrix.nonsing_inv_apply_not_isUnit (A.map Complex.ofReal) (by simp [hdetC])]
    ext i j; simp

end MixedNormsAndEmbedding

/-! ### Section 3.2: Pointwise resolvent roundoff error analysis (Eqs. (9)–(16)) -/

section PointwiseResolventError

/-- The pointwise upper bound on `‖Yhat(t) - Y(t)‖_F` in Eq. (16) / Eq. (21). -/
noncomputable def termwisePointwiseBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u rhoHat : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) : ℝ :=
  2 * (open scoped Matrix.Norms.L2Operator in
      ‖((t : 𝕜) ^ 2 • (1 : Matrix (Fin n) (Fin n) 𝕜) + A ^ 2)⁻¹‖) *
    (FloatingPoint.gammaFactor n u *
        (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
        (open scoped Matrix.Norms.L2Operator in
          ‖(t : 𝕜) ^ 2 • (1 : Matrix (Fin n) (Fin n) 𝕜) + A ^ 2‖)) *
    (open scoped Matrix.Norms.Frobenius in
      ‖((t : 𝕜) ^ 2 • (1 : Matrix (Fin n) (Fin n) 𝕜) + A ^ 2)⁻¹ * A‖)

/-- Definitional expansion of `termwisePointwiseBound`. -/
theorem termwisePointwiseBound_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u rhoHat : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) :
    termwisePointwiseBound u rhoHat A t =
      2 * (open scoped Matrix.Norms.L2Operator in
          ‖((t : 𝕜) ^ 2 • (1 : Matrix (Fin n) (Fin n) 𝕜) + A ^ 2)⁻¹‖) *
        (FloatingPoint.gammaFactor n u *
            (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 +
          (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
            (open scoped Matrix.Norms.L2Operator in
              ‖(t : 𝕜) ^ 2 • (1 : Matrix (Fin n) (Fin n) 𝕜) + A ^ 2‖)) *
        (open scoped Matrix.Norms.Frobenius in
          ‖((t : 𝕜) ^ 2 • (1 : Matrix (Fin n) (Fin n) 𝕜) + A ^ 2)⁻¹ * A‖) := by
  rw [termwisePointwiseBound]

/-- For a real matrix `A`, `termwisePointwiseBound` is unchanged when passing to
`A.map Complex.ofReal`. -/
theorem termwisePointwiseBound_map_ofReal {n : ℕ} (u rhoHat : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    termwisePointwiseBound u rhoHat (A.map Complex.ofReal) t =
      termwisePointwiseBound u rhoHat A t := by
  have hpoly : (t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + (A.map Complex.ofReal) ^ 2 =
      (t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2).map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [hij, sq, Matrix.mul_apply, Complex.ofReal_sum]
  have hres : ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + (A.map Complex.ofReal) ^ 2)⁻¹ *
      A.map Complex.ofReal =
      ((t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2)⁻¹ * A).map Complex.ofReal := by
    rw [hpoly, map_ofReal_nonsing_inv]
    ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]
  have hn1 : l2Norm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (A.map Complex.ofReal) ^ 2)⁻¹) =
      l2Norm ((t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2)⁻¹) := by
    rw [congrArg l2Norm (congrArg Inv.inv hpoly), congrArg l2Norm (map_ofReal_nonsing_inv _)]
    exact l2_opNorm_map_ofReal _
  have hn2 : frobNorm (A.map Complex.ofReal) = frobNorm A := frobenius_map_ofReal A
  have hn3 : l2Norm ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (A.map Complex.ofReal) ^ 2) =
      l2Norm (t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2) := by
    rw [congrArg l2Norm hpoly]; exact l2_opNorm_map_ofReal _
  have hn4 : frobNorm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (A.map Complex.ofReal) ^ 2)⁻¹ * A.map Complex.ofReal) =
      frobNorm ((t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2)⁻¹ * A) := by
    rw [congrArg frobNorm hres]; exact frobenius_map_ofReal _
  change 2 * l2Norm (((t : ℂ) ^ 2 • 1 + (A.map Complex.ofReal) ^ 2)⁻¹) *
      (FloatingPoint.gammaFactor n u * frobNorm (A.map Complex.ofReal) ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
          l2Norm ((t : ℂ) ^ 2 • 1 + (A.map Complex.ofReal) ^ 2)) *
      frobNorm (((t : ℂ) ^ 2 • 1 + (A.map Complex.ofReal) ^ 2)⁻¹ * A.map Complex.ofReal) =
    2 * l2Norm ((t ^ 2 • 1 + A ^ 2)⁻¹) *
      (FloatingPoint.gammaFactor n u * frobNorm A ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
          l2Norm (t ^ 2 • 1 + A ^ 2)) *
      frobNorm ((t ^ 2 • 1 + A ^ 2)⁻¹ * A)
  rw [hn1, hn2, hn3, hn4]

private lemma frobenius_norm_mono_of_entryAbs_le {I J : Type*} [Fintype I] [Fintype J]
    {A B : Matrix I J ℝ} (h : ∀ i j, Matrix.entryAbs A i j ≤ B i j) :
    frobNorm A ≤ frobNorm B := by
  unfold frobNorm
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def A, Matrix.frobenius_norm_def B]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hij : |A i j| ≤ B i j := by simpa only [Matrix.entryAbs_apply] using h i j
  have hB_nn : 0 ≤ B i j := le_trans (abs_nonneg _) hij
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB_nn]

private lemma frobenius_norm_entryAbs {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    frobNorm (Matrix.entryAbs M) = frobNorm M := by
  have heq : Matrix.entryAbs M = M.map abs := by ext i j; simp [Matrix.entryAbs_apply]
  unfold frobNorm
  open scoped Matrix.Norms.Frobenius in
  rw [heq]; exact Matrix.frobenius_norm_map_eq M abs abs_abs

private lemma frobenius_norm_le_natCast_mul_of_entry_abs_le {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) (hM : ∀ i j, |M i j| ≤ c) :
    frobNorm M ≤ (n : ℝ) * c := by
  refine (sq_le_sq₀ (frobNorm_nonneg M) (by positivity)).mp ?_
  unfold frobNorm
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  calc
    ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, c ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
    _ = ((n : ℝ) * c) ^ 2 := by simp; ring

/-- **Matrix-product formation error bound** (Eq. (9)): if `ΔB' = flMatMul A A δ η - A ^ 2` with
`0 ≤ u`, `n * u < 1`, and entrywise rounding errors bounded by `u`, then
`‖ΔB'‖_F ≤ γ_n(u) * ‖A‖_F ^ 2`. -/
theorem frobenius_formationError_le {n : ℕ}
    (A ΔB' : Matrix (Fin n) (Fin n) ℝ) (δ η : Fin n → Fin n → Fin n → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hδ : ∀ i j k, |δ i j k| ≤ u) (hη : ∀ i j k, |η i j k| ≤ u)
    (hΔB' : ΔB' = FloatingPoint.flMatMul A A δ η - A ^ 2) :
    (open scoped Matrix.Norms.Frobenius in ‖ΔB'‖) ≤
      FloatingPoint.gammaFactor n u *
        (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [hΔB', norm_sub_rev, sq A, sq ‖A‖, ← mul_assoc]
  exact FloatingPoint.frobenius_mul_sub_flMatMul_le A A δ η hu hnu hδ hη

/-- **Frobenius bound on the unit lower triangular LU factor**: if `|L i j| ≤ 1` for all `i, j`,
then `‖L‖_F ≤ n`. -/
theorem frobenius_unitLowerTri_le {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j, |L i j| ≤ 1) :
    (open scoped Matrix.Norms.Frobenius in ‖L‖) ≤ (n : ℝ) := by
  change frobNorm L ≤ (n : ℝ)
  simpa using frobenius_norm_le_natCast_mul_of_entry_abs_le L zero_le_one hL

/-- **Frobenius bound on the upper triangular LU factor via the growth factor**: if `0 ≤ rhoHat`
and `|U i j| ≤ rhoHat * ‖Btilde‖_{2→2}` for all `i, j`, then
`‖U‖_F ≤ n * rhoHat * ‖Btilde‖_{2→2}`. -/
theorem frobenius_upperTri_le_of_growthFactor {n : ℕ} (U Btilde : Matrix (Fin n) (Fin n) ℝ)
    {rhoHat : ℝ} (hrho : 0 ≤ rhoHat)
    (hU : ∀ i j, |U i j| ≤ rhoHat * (open scoped Matrix.Norms.L2Operator in ‖Btilde‖)) :
    (open scoped Matrix.Norms.Frobenius in ‖U‖) ≤
      (n : ℝ) * rhoHat * (open scoped Matrix.Norms.L2Operator in ‖Btilde‖) := by
  change frobNorm U ≤ (n : ℝ) * rhoHat * l2Norm Btilde
  rw [mul_assoc]
  exact frobenius_norm_le_natCast_mul_of_entry_abs_le U (mul_nonneg hrho (l2Norm_nonneg Btilde)) hU

/-- **Exact LU backward error bound** (Eq. (12)): if `|ΔB'' i j| ≤ γ_{3n}(u) * (|L| * |U|) i j`
with `|L i j| ≤ 1` and `|U i j| ≤ rhoHat * ‖Btilde‖_{2→2}`, then
`‖ΔB''‖_F ≤ n ^ 2 * γ_{3n}(u) * rhoHat * ‖Btilde‖_{2→2}`. -/
theorem frobenius_luBackwardError_exact_le {n : ℕ}
    (ΔB'' L U Btilde : Matrix (Fin n) (Fin n) ℝ) {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (hΔB'' : ∀ i j, |ΔB'' i j| ≤
      FloatingPoint.gammaFactor (3 * n) u * (Matrix.entryAbs L * Matrix.entryAbs U) i j)
    (hL : ∀ i j, |L i j| ≤ 1)
    (hU : ∀ i j, |U i j| ≤ rhoHat * (open scoped Matrix.Norms.L2Operator in ‖Btilde‖)) :
    (open scoped Matrix.Norms.Frobenius in ‖ΔB''‖) ≤
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
        (open scoped Matrix.Norms.L2Operator in ‖Btilde‖) := by
  change frobNorm ΔB'' ≤ (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * l2Norm Btilde
  have hγ_nn : 0 ≤ FloatingPoint.gammaFactor (3 * n) u :=
    FloatingPoint.gammaFactor_nonneg hu h3nu
  have hentry : ∀ i j, Matrix.entryAbs ΔB'' i j ≤
      (FloatingPoint.gammaFactor (3 * n) u • (Matrix.entryAbs L * Matrix.entryAbs U)) i j :=
    fun i j ↦ by simpa [Matrix.entryAbs_apply, Matrix.smul_apply, smul_eq_mul] using hΔB'' i j
  have hL_le : frobNorm (Matrix.entryAbs L) ≤ (n : ℝ) := by
    rw [frobenius_norm_entryAbs]; exact frobenius_unitLowerTri_le L hL
  have hU_le : frobNorm (Matrix.entryAbs U) ≤ (n : ℝ) * rhoHat * l2Norm Btilde := by
    rw [frobenius_norm_entryAbs]; exact frobenius_upperTri_le_of_growthFactor U Btilde hrho hU
  have hsmul : frobNorm (FloatingPoint.gammaFactor (3 * n) u •
      (Matrix.entryAbs L * Matrix.entryAbs U)) =
      FloatingPoint.gammaFactor (3 * n) u * frobNorm (Matrix.entryAbs L * Matrix.entryAbs U) := by
    unfold frobNorm; open scoped Matrix.Norms.Frobenius in
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nn]
  have hmul : frobNorm (Matrix.entryAbs L * Matrix.entryAbs U) ≤
      frobNorm (Matrix.entryAbs L) * frobNorm (Matrix.entryAbs U) := by
    unfold frobNorm; open scoped Matrix.Norms.Frobenius in exact Matrix.frobenius_norm_mul _ _
  calc
    frobNorm ΔB'' ≤ frobNorm (FloatingPoint.gammaFactor (3 * n) u •
        (Matrix.entryAbs L * Matrix.entryAbs U)) :=
      frobenius_norm_mono_of_entryAbs_le hentry
    _ = FloatingPoint.gammaFactor (3 * n) u * frobNorm (Matrix.entryAbs L * Matrix.entryAbs U) :=
      hsmul
    _ ≤ FloatingPoint.gammaFactor (3 * n) u *
        (frobNorm (Matrix.entryAbs L) * frobNorm (Matrix.entryAbs U)) :=
      mul_le_mul_of_nonneg_left hmul hγ_nn
    _ ≤ FloatingPoint.gammaFactor (3 * n) u * ((n : ℝ) * ((n : ℝ) * rhoHat * l2Norm Btilde)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hL_le hU_le (frobNorm_nonneg _) (Nat.cast_nonneg n)) hγ_nn
    _ = (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * l2Norm Btilde := by ring

/-- **First-order LU backward error bound** (Eq. (13)): substituting
`‖Btilde‖_{2→2} ≤ ‖B‖_{2→2} + γ_n(u) * ‖A‖_F ^ 2` into `frobenius_luBackwardError_exact_le`. -/
theorem frobenius_luBackwardError_firstOrder_le {n : ℕ}
    (A B Btilde ΔB'' L U : Matrix (Fin n) (Fin n) ℝ) {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (hΔB'' : ∀ i j, |ΔB'' i j| ≤
      FloatingPoint.gammaFactor (3 * n) u * (Matrix.entryAbs L * Matrix.entryAbs U) i j)
    (hL : ∀ i j, |L i j| ≤ 1)
    (hU : ∀ i j, |U i j| ≤ rhoHat * (open scoped Matrix.Norms.L2Operator in ‖Btilde‖))
    (hBtilde : (open scoped Matrix.Norms.Frobenius in ‖Btilde - B‖) ≤
      FloatingPoint.gammaFactor n u * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2) :
    (open scoped Matrix.Norms.Frobenius in ‖ΔB''‖) ≤
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
        ((open scoped Matrix.Norms.L2Operator in ‖B‖) +
          FloatingPoint.gammaFactor n u * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2) := by
  change frobNorm ΔB'' ≤ (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
    (l2Norm B + FloatingPoint.gammaFactor n u * frobNorm A ^ 2)
  have hγ_nn : 0 ≤ FloatingPoint.gammaFactor (3 * n) u :=
    FloatingPoint.gammaFactor_nonneg hu h3nu
  have hsub_l2 : l2Norm (Btilde - B) ≤ frobNorm (Btilde - B) :=
    Matrix.opNorm_toEuclideanLin_le_frobenius_norm (Btilde - B)
  have htri : l2Norm Btilde ≤ l2Norm B + l2Norm (Btilde - B) := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in
    calc ‖Btilde‖ = ‖B + (Btilde - B)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B‖ + ‖Btilde - B‖ := norm_add_le B (Btilde - B)
  have hBtilde_l2 : l2Norm Btilde ≤ l2Norm B + FloatingPoint.gammaFactor n u * frobNorm A ^ 2 :=
    htri.trans (add_le_add_right (hsub_l2.trans hBtilde) (l2Norm B))
  exact (frobenius_luBackwardError_exact_le ΔB'' L U Btilde hu h3nu hrho hΔB'' hL hU).trans
    (mul_le_mul_of_nonneg_left hBtilde_l2 (by positivity))

/-- **Columnwise forward perturbation bound** (Eq. (15)): when `IsUnit B`,
`‖B⁻¹‖_{2→2} * ‖ΔBj‖_{2→2} ≤ 1 / 2`, `B *ᵥ y = a`, and `(B + ΔBj) *ᵥ yhat = a`,
`‖yhat - y‖_2 ≤ 2 * ‖B⁻¹‖_{2→2} * ‖ΔBj‖_{2→2} * ‖y‖_2`. -/
theorem norm_col_sub_le {n : ℕ}
    {B ΔBj : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B)
    {a y yhat : Fin n → ℝ}
    (hy : B *ᵥ y = a) (hyhat : (B + ΔBj) *ᵥ yhat = a)
    (hsmall : (open scoped Matrix.Norms.L2Operator in ‖B⁻¹‖ * ‖ΔBj‖) ≤ 1 / 2) :
    ‖WithLp.toLp 2 yhat - WithLp.toLp 2 y‖ ≤
      2 * (open scoped Matrix.Norms.L2Operator in ‖B⁻¹‖ * ‖ΔBj‖) *
        ‖WithLp.toLp 2 y‖ := by
  open scoped Matrix.Norms.L2Operator in
  let ye : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  let yhate : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 yhat
  let ae : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hBye : B.toEuclideanLin ye = ae := WithLp.ofLp_injective 2 hy
  have hBpert : (B + ΔBj).toEuclideanLin (ye + (yhate - ye)) = ae + 0 := by
    rw [add_sub_cancel, add_zero]; exact WithLp.ofLp_injective 2 hyhat
  have hsmall_lt : ‖B⁻¹‖ * ‖ΔBj‖ < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hpert := Matrix.norm_perturbation_le_of_add_toEuclideanLin_eq hB hsmall_lt hBye hBpert
  rw [norm_zero, zero_add] at hpert
  have hfrac : ‖B⁻¹‖ / (1 - ‖B⁻¹‖ * ‖ΔBj‖) ≤ 2 * ‖B⁻¹‖ := by
    rw [div_le_iff₀ (sub_pos.mpr hsmall_lt)]; nlinarith [norm_nonneg B⁻¹]
  calc
    ‖yhate - ye‖ ≤ (‖B⁻¹‖ / (1 - ‖B⁻¹‖ * ‖ΔBj‖)) * (‖ΔBj‖ * ‖ye‖) := hpert
    _ ≤ (2 * ‖B⁻¹‖) * (‖ΔBj‖ * ‖ye‖) :=
      mul_le_mul_of_nonneg_right hfrac (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 2 * (‖B⁻¹‖ * ‖ΔBj‖) * ‖ye‖ := by ring

/-- **Frobenius norm bound on `Yhat(t) - Y(t)`** (Eq. (16)): assembling the columnwise
perturbation bounds across all `n` columns of `Y(t) = (t ^ 2 • 1 + A ^ 2)⁻¹ * A`. -/
theorem frobenius_resolventError_le {n : ℕ}
    (A Yhat : Matrix (Fin n) (Fin n) ℝ) (ΔB : Fin n → Matrix (Fin n) (Fin n) ℝ)
    {t u rhoHat : ℝ}
    (hB : IsUnit (t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2))
    (hcol : ∀ j : Fin n,
      ((t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2) + ΔB j) *ᵥ (fun i ↦ Yhat i j) =
        fun i ↦ A i j)
    (hsmall : ∀ j : Fin n,
      (open scoped Matrix.Norms.L2Operator in
        ‖(t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2)⁻¹‖ * ‖ΔB j‖) ≤ 1 / 2)
    (hΔB : ∀ j : Fin n,
      (open scoped Matrix.Norms.Frobenius in ‖ΔB j‖) ≤
        FloatingPoint.gammaFactor n u * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 +
          (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
            (open scoped Matrix.Norms.L2Operator in
              ‖t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2‖)) :
    (open scoped Matrix.Norms.Frobenius in ‖Yhat - realResolventIntegrand A t‖) ≤
      2 * (open scoped Matrix.Norms.L2Operator in
          ‖(t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2)⁻¹‖) *
        (FloatingPoint.gammaFactor n u * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 +
          (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
            (open scoped Matrix.Norms.L2Operator in
              ‖t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2‖)) *
        (open scoped Matrix.Norms.Frobenius in ‖realResolventIntegrand A t‖) := by
  set B : Matrix (Fin n) (Fin n) ℝ := t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A ^ 2
  set Y : Matrix (Fin n) (Fin n) ℝ := realResolventIntegrand A t
  set E_B : ℝ := FloatingPoint.gammaFactor n u * frobNorm A ^ 2 +
    (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * l2Norm B
  change frobNorm (Yhat - Y) ≤ 2 * l2Norm B⁻¹ * E_B * frobNorm Y
  have hEB_nn : 0 ≤ E_B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [E_B]
    · exact (frobNorm_nonneg (ΔB ⟨0, hn⟩)).trans (hΔB ⟨0, hn⟩)
  have hYcol : ∀ j : Fin n, B *ᵥ (fun i ↦ Y i j) = fun i ↦ A i j := by
    intro j
    have hBY : B * Y = A := by
      rw [show Y = B⁻¹ * A from realResolventIntegrand_def A t, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB), Matrix.one_mul]
    ext i; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun hBY i) j
  have hcol_err : ∀ j : Fin n,
      ‖WithLp.toLp 2 (fun i ↦ Yhat i j) - WithLp.toLp 2 (fun i ↦ Y i j)‖ ≤
        (2 * l2Norm B⁻¹ * E_B) * ‖WithLp.toLp 2 (fun i ↦ Y i j)‖ := by
    intro j
    have h1 : ‖WithLp.toLp 2 (fun i ↦ Yhat i j) - WithLp.toLp 2 (fun i ↦ Y i j)‖ ≤
        2 * (l2Norm B⁻¹ * l2Norm (ΔB j)) * ‖WithLp.toLp 2 (fun i ↦ Y i j)‖ :=
      norm_col_sub_le hB (hYcol j) (hcol j) (hsmall j)
    have hΔBj_l2 : l2Norm (ΔB j) ≤ E_B :=
      (Matrix.opNorm_toEuclideanLin_le_frobenius_norm (ΔB j)).trans (hΔB j)
    have hBinv_nn := l2Norm_nonneg B⁻¹
    calc
      ‖WithLp.toLp 2 (fun i ↦ Yhat i j) - WithLp.toLp 2 (fun i ↦ Y i j)‖
        ≤ 2 * (l2Norm B⁻¹ * l2Norm (ΔB j)) * ‖WithLp.toLp 2 (fun i ↦ Y i j)‖ := h1
      _ ≤ 2 * (l2Norm B⁻¹ * E_B) * ‖WithLp.toLp 2 (fun i ↦ Y i j)‖ := by gcongr
      _ = (2 * l2Norm B⁻¹ * E_B) * ‖WithLp.toLp 2 (fun i ↦ Y i j)‖ := by ring
  have hBinv_nn := l2Norm_nonneg B⁻¹
  have hscale_nn : 0 ≤ 2 * l2Norm B⁻¹ * E_B := by positivity
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg hscale_nn (frobNorm_nonneg Y))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_col_norm_sq (Yhat - Y),
    frobenius_norm_sq_eq_sum_col_norm_sq Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol_eq : WithLp.toLp 2 (fun i ↦ (Yhat - Y) i j) =
      WithLp.toLp 2 (fun i ↦ Yhat i j) - WithLp.toLp 2 (fun i ↦ Y i j) := rfl
  rw [hcol_eq, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hscale_nn (norm_nonneg _))).mpr (hcol_err j)

end PointwiseResolventError

/-! ### Section 3.3: Diagonalizability bounds and evaluation of $E_1$ (Eqs. (17)–(32)) -/

section SpectralIntegralBound

private lemma frobenius_conj_le_l2CondNumber_mul {n : ℕ}
    {X D : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X) :
    frobNorm (X * D * X⁻¹) ≤ X.l2CondNumber * frobNorm D := by
  have _ := hX
  have hXinv_nn := l2Norm_nonneg X⁻¹
  calc
    frobNorm (X * D * X⁻¹) ≤ frobNorm (X * D) * l2Norm X⁻¹ :=
      frobenius_mul_le_frobenius_mul_l2_opNorm (X * D) X⁻¹
    _ ≤ (l2Norm X * frobNorm D) * l2Norm X⁻¹ :=
      mul_le_mul_of_nonneg_right (frobenius_mul_le_l2_opNorm_mul_frobenius X D) hXinv_nn
    _ = X.l2CondNumber * frobNorm D := by
      rw [X.l2CondNumber_def]
      unfold l2Norm; open scoped Matrix.Norms.L2Operator in ring

private lemma l2_opNorm_conj_le_l2CondNumber_mul {n : ℕ}
    {X D : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X) :
    l2Norm (X * D * X⁻¹) ≤ X.l2CondNumber * l2Norm D := by
  have _ := hX
  unfold l2Norm
  open scoped Matrix.Norms.L2Operator in
  calc
    ‖X * D * X⁻¹‖ ≤ ‖X * D‖ * ‖X⁻¹‖ := norm_mul_le (X * D) X⁻¹
    _ ≤ (‖X‖ * ‖D‖) * ‖X⁻¹‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le X D) (norm_nonneg X⁻¹)
    _ = X.l2CondNumber * ‖D‖ := by rw [X.l2CondNumber_def]; ring

private lemma ofReal_sq_add_sq_ne_zero {lam : ℂ} (hre : lam.re ≠ 0) (t : ℝ) :
    (t : ℂ) ^ 2 + lam ^ 2 ≠ 0 := by
  intro h0
  have him : ((t : ℂ) ^ 2 + lam ^ 2).im = 0 := by rw [h0, Complex.zero_im]
  have hre0 : ((t : ℂ) ^ 2 + lam ^ 2).re = 0 := by rw [h0, Complex.zero_re]
  simp only [Complex.add_im, Complex.add_re, sq, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re] at him hre0
  have him0 : lam.im = 0 := (mul_eq_zero.mp (by linarith : lam.re * lam.im = 0)).resolve_left hre
  have hre_sq : 0 < lam.re * lam.re := mul_self_pos.mpr hre
  nlinarith [sq_nonneg t]

private lemma resolvent_poly_diag_eq {n : ℕ} (lam : Fin n → ℂ) (t : ℝ) :
    (t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2 =
      Matrix.diagonal fun j ↦ (t : ℂ) ^ 2 + lam j ^ 2 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [sq]
  · simp [hij, sq]

private lemma resolvent_poly_diag_inv_eq {n : ℕ} {lam : Fin n → ℂ}
    (hre : ∀ j, (lam j).re ≠ 0) (t : ℝ) :
    ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ =
      Matrix.diagonal fun j ↦ ((t : ℂ) ^ 2 + lam j ^ 2)⁻¹ := by
  rw [resolvent_poly_diag_eq]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun j : Fin n ↦ ((t : ℂ) ^ 2 + lam j ^ 2) * ((t : ℂ) ^ 2 + lam j ^ 2)⁻¹) = 1 :=
    funext fun j ↦ mul_inv_cancel₀ (ofReal_sq_add_sq_ne_zero (hre j) t)
  rw [h1]; rfl

private lemma resolvent_poly_conj_eq {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (t : ℝ) :
    (t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + A ^ 2 =
      X * ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2) * X⁻¹ := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hX1 : X * (1 : Matrix (Fin n) (Fin n) ℂ) * X⁻¹ = 1 := by
    rw [Matrix.mul_one, Matrix.mul_nonsing_inv X hdetX]
  have hA2 : A ^ 2 = X * Matrix.diagonal lam ^ 2 * X⁻¹ := by
    rw [hA, sq, sq]
    simp only [← Matrix.mul_assoc]
    congr 2
    rw [Matrix.mul_assoc (X * Matrix.diagonal lam) X⁻¹ X,
      Matrix.nonsing_inv_mul X hdetX, Matrix.mul_one]
  rw [hA2, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, hX1]

private lemma resolvent_inv_conj_eq {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (hre : ∀ j, (lam j).re ≠ 0) (t : ℝ) :
    ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + A ^ 2)⁻¹ =
      X * ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ * X⁻¹ := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  set D : Matrix (Fin n) (Fin n) ℂ :=
    (t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2
  set Dinv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun j ↦ ((t : ℂ) ^ 2 + lam j ^ 2)⁻¹
  have hDinv_eq : D⁻¹ = Dinv := resolvent_poly_diag_inv_eq hre t
  have hDDinv : D * Dinv = 1 := by
    rw [← hDinv_eq]
    have hdetD : IsUnit D.det := by
      have hdiag : D = Matrix.diagonal fun j ↦ (t : ℂ) ^ 2 + lam j ^ 2 :=
        resolvent_poly_diag_eq lam t
      rw [hdiag, Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ofReal_sq_add_sq_ne_zero (hre j) t).isUnit
    exact Matrix.mul_nonsing_inv D hdetD
  rw [resolvent_poly_conj_eq hX hA t, hDinv_eq]
  refine Matrix.inv_eq_right_inv ?_
  calc
    (X * D * X⁻¹) * (X * Dinv * X⁻¹)
      = X * (D * ((X⁻¹ * X) * Dinv)) * X⁻¹ := by simp only [← Matrix.mul_assoc]
    _ = X * (D * Dinv) * X⁻¹ := by
      rw [Matrix.nonsing_inv_mul X hdetX, Matrix.one_mul]
    _ = 1 := by rw [hDDinv, Matrix.mul_one, Matrix.mul_nonsing_inv X hdetX]

/-- **Frobenius similarity bound** (Eq. (17)): for `A = X * diagonal lam * X⁻¹`,
`‖A‖_F ^ 2 ≤ X.l2CondNumber ^ 2 * ‖diagonal lam‖_F ^ 2`. -/
theorem frobenius_sq_le_l2CondNumber_sq_mul {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 ≤
      X.l2CondNumber ^ 2 * (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖) ^ 2 := by
  change frobNorm A ^ 2 ≤ X.l2CondNumber ^ 2 * frobNorm (Matrix.diagonal lam) ^ 2
  have h1 : frobNorm A ≤ X.l2CondNumber * frobNorm (Matrix.diagonal lam) := by
    rw [hA]; exact frobenius_conj_le_l2CondNumber_mul hX
  rw [← mul_pow]
  exact (sq_le_sq₀ (frobNorm_nonneg A)
    (mul_nonneg X.l2CondNumber_nonneg (frobNorm_nonneg _))).mpr h1

/-- **Spectral similarity bound on `t ^ 2 • 1 + A ^ 2`** (Eq. (18)):
`‖(t : ℂ) ^ 2 • 1 + A ^ 2‖_{2→2} ≤ X.l2CondNumber * ‖(t : ℂ) ^ 2 • 1 + diagonal lam ^ 2‖_{2→2}`. -/
theorem l2_opNorm_resolvent_poly_le {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹) (t : ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      ‖(t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + A ^ 2‖) ≤
      X.l2CondNumber * (open scoped Matrix.Norms.L2Operator in
        ‖(t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2‖) := by
  rw [resolvent_poly_conj_eq hX hA t]
  exact l2_opNorm_conj_le_l2CondNumber_mul hX

/-- **Spectral similarity bound on `(t ^ 2 • 1 + A ^ 2)⁻¹`** (Eq. (19)):
`‖((t : ℂ) ^ 2 • 1 + A ^ 2)⁻¹‖_{2→2} ≤
  X.l2CondNumber * ‖((t : ℂ) ^ 2 • 1 + diagonal lam ^ 2)⁻¹‖_{2→2}`. -/
theorem l2_opNorm_resolvent_inv_le {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (hre : ∀ j, (lam j).re ≠ 0) (t : ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + A ^ 2)⁻¹‖) ≤
      X.l2CondNumber * (open scoped Matrix.Norms.L2Operator in
        ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹‖) := by
  rw [resolvent_inv_conj_eq hX hA hre t]
  exact l2_opNorm_conj_le_l2CondNumber_mul hX

/-- **Frobenius similarity bound on `((t ^ 2 • 1 + A ^ 2)⁻¹ * A)`** (Eq. (20)):
`‖((t : ℂ) ^ 2 • 1 + A ^ 2)⁻¹ * A‖_F ≤
  X.l2CondNumber * ‖((t : ℂ) ^ 2 • 1 + diagonal lam ^ 2)⁻¹ * diagonal lam‖_F`. -/
theorem frobenius_resolventIntegrand_le {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (hre : ∀ j, (lam j).re ≠ 0) (t : ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + A ^ 2)⁻¹ * A‖) ≤
      X.l2CondNumber * (open scoped Matrix.Norms.Frobenius in
        ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
          Matrix.diagonal lam‖) := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hconj : ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + A ^ 2)⁻¹ * A =
      X * (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
        Matrix.diagonal lam) * X⁻¹ := by
    rw [resolvent_inv_conj_eq hX hA hre t]
    conv_lhs => rhs; rw [hA]
    simp only [← Matrix.mul_assoc]
    congr 2
    rw [Matrix.mul_assoc
        (X * ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹)
        X⁻¹ X,
      Matrix.nonsing_inv_mul X hdetX, Matrix.mul_one]
  rw [hconj]
  exact frobenius_conj_le_l2CondNumber_mul hX

/-- The spectral majorizing integrand $e_{n, X, \Lambda}(t)$ from Eq. (22). -/
noncomputable def termwiseIntegrand (n : ℕ) (u rhoHat : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (t : ℝ) : ℝ :=
  (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 *
      (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖) ^ 2 +
    (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 *
      (open scoped Matrix.Norms.L2Operator in
        ‖(t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2‖)) *
    (open scoped Matrix.Norms.L2Operator in
      ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹‖) *
    (open scoped Matrix.Norms.Frobenius in
      ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
        Matrix.diagonal lam‖)

/-- Definitional expansion of `termwiseIntegrand`. -/
theorem termwiseIntegrand_def (n : ℕ) (u rhoHat : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (t : ℝ) :
    termwiseIntegrand n u rhoHat X lam t =
      (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 *
          (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖) ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 *
          (open scoped Matrix.Norms.L2Operator in
            ‖(t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2‖)) *
        (open scoped Matrix.Norms.L2Operator in
          ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹‖) *
        (open scoped Matrix.Norms.Frobenius in
          ‖((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
            Matrix.diagonal lam‖) := by
  rw [termwiseIntegrand]

/-- The coefficient
$c_{n, X, \Lambda} = \gamma_n(u) \kappa_2(X)^4 + 3 n^2 \gamma_{3n}(u) \hat{\rho}_n \kappa_2(X)^3$
from Eq. (27). -/
noncomputable def termwiseConst (n : ℕ) (u rhoHat : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 +
    3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3

/-- Definitional expansion of `termwiseConst`. -/
theorem termwiseConst_def (n : ℕ) (u rhoHat : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    termwiseConst n u rhoHat X =
      FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 +
        3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 := by
  rw [termwiseConst]

private lemma gammaFactor_n_nonneg {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) : 0 ≤ FloatingPoint.gammaFactor n u :=
  FloatingPoint.gammaFactor_nonneg hu
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n (by norm_num))) hu) h3nu)

/-- Nonnegativity of `termwiseConst`. -/
theorem termwiseConst_nonneg {n : ℕ} {u rhoHat : ℝ} (hu : 0 ≤ u)
    (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ termwiseConst n u rhoHat X := by
  have hγn := gammaFactor_n_nonneg hu h3nu
  have hγ3n := FloatingPoint.gammaFactor_nonneg hu h3nu
  have hk := X.l2CondNumber_nonneg
  rw [termwiseConst_def]; positivity

/-- Nonnegativity of `termwiseIntegrand`. -/
theorem termwiseIntegrand_nonneg {n : ℕ} {u rhoHat : ℝ} (hu : 0 ≤ u)
    (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (t : ℝ) :
    0 ≤ termwiseIntegrand n u rhoHat X lam t := by
  have hγn := gammaFactor_n_nonneg hu h3nu
  have hγ3n := FloatingPoint.gammaFactor_nonneg hu h3nu
  have hk := X.l2CondNumber_nonneg
  have h1 := frobNorm_nonneg (Matrix.diagonal lam)
  have h2 := l2Norm_nonneg ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)
  have h3 := l2Norm_nonneg
    (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹)
  have h4 := frobNorm_nonneg
    (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
      Matrix.diagonal lam)
  change (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * frobNorm (Matrix.diagonal lam) ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 *
        l2Norm ((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)) *
      l2Norm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹) *
      frobNorm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹ * Matrix.diagonal lam) ≥ 0
  positivity

/-- **Pointwise spectral bound** (Eq. (21)): for `A = X * diagonal lam * X⁻¹`,
`termwisePointwiseBound u rhoHat A t ≤ 2 * termwiseIntegrand n u rhoHat X lam t`. -/
theorem termwisePointwiseBound_le_two_mul_termwiseIntegrand {n : ℕ}
    {A X : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (hX : IsUnit X) (hA : A = X * Matrix.diagonal lam * X⁻¹)
    (hre : ∀ j, (lam j).re ≠ 0) (t : ℝ) :
    termwisePointwiseBound u rhoHat A t ≤ 2 * termwiseIntegrand n u rhoHat X lam t := by
  have hγn := gammaFactor_n_nonneg hu h3nu
  have hγ3n := FloatingPoint.gammaFactor_nonneg hu h3nu
  have hk := X.l2CondNumber_nonneg
  have h1 : frobNorm A ^ 2 ≤ X.l2CondNumber ^ 2 * frobNorm (Matrix.diagonal lam) ^ 2 :=
    frobenius_sq_le_l2CondNumber_sq_mul hX hA
  have h2 : l2Norm ((t : ℂ) ^ 2 • 1 + A ^ 2) ≤
      X.l2CondNumber * l2Norm ((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2) :=
    l2_opNorm_resolvent_poly_le hX hA t
  have h3 : l2Norm (((t : ℂ) ^ 2 • 1 + A ^ 2)⁻¹) ≤
      X.l2CondNumber * l2Norm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹) :=
    l2_opNorm_resolvent_inv_le hX hA hre t
  have h4 : frobNorm (((t : ℂ) ^ 2 • 1 + A ^ 2)⁻¹ * A) ≤
      X.l2CondNumber *
        frobNorm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹ * Matrix.diagonal lam) :=
    frobenius_resolventIntegrand_le hX hA hre t
  set fA : ℝ := frobNorm A
  set fΛ : ℝ := frobNorm (Matrix.diagonal lam)
  set pA : ℝ := l2Norm ((t : ℂ) ^ 2 • 1 + A ^ 2)
  set pΛ : ℝ := l2Norm ((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)
  set dA : ℝ := l2Norm (((t : ℂ) ^ 2 • 1 + A ^ 2)⁻¹)
  set dΛ : ℝ := l2Norm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹)
  set rA : ℝ := frobNorm (((t : ℂ) ^ 2 • 1 + A ^ 2)⁻¹ * A)
  set rΛ : ℝ := frobNorm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹ * Matrix.diagonal lam)
  have hfΛ_nn : 0 ≤ fΛ := frobNorm_nonneg _
  have hpΛ_nn : 0 ≤ pΛ := l2Norm_nonneg _
  have hdΛ_nn : 0 ≤ dΛ := l2Norm_nonneg _
  have hrA_nn : 0 ≤ rA := frobNorm_nonneg _
  have hrΛ_nn : 0 ≤ rΛ := frobNorm_nonneg _
  have hpA_nn : 0 ≤ pA := l2Norm_nonneg _
  have hmid :
      FloatingPoint.gammaFactor n u * fA ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * pA ≤
      FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 2 * fΛ ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber * pΛ := by
    calc
      FloatingPoint.gammaFactor n u * fA ^ 2 +
          (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * pA
        ≤ FloatingPoint.gammaFactor n u * (X.l2CondNumber ^ 2 * fΛ ^ 2) +
            (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat *
              (X.l2CondNumber * pΛ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hγn)
            (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 2 * fΛ ^ 2 +
            (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber * pΛ := by
          ring
  have hmid_nn : 0 ≤ FloatingPoint.gammaFactor n u * fA ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * pA := by positivity
  change 2 * dA * (FloatingPoint.gammaFactor n u * fA ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * pA) * rA ≤
    2 * ((FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 * pΛ) *
      dΛ * rΛ)
  calc
    2 * dA * (FloatingPoint.gammaFactor n u * fA ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * pA) * rA
      ≤ (2 * (X.l2CondNumber * dΛ) *
          (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 2 * fΛ ^ 2 +
            (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber * pΛ)) *
          (X.l2CondNumber * rΛ) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hmid hmid_nn (by positivity))
          h4 hrA_nn (by positivity)
    _ = 2 * ((FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
          (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 * pΛ) *
        dΛ * rΛ) := by ring

private lemma frobenius_diagonal_sq_eq_sum {n : ℕ} (d : Fin n → ℂ) :
    frobNorm (Matrix.diagonal d) ^ 2 = ∑ j : Fin n, ‖d j‖ ^ 2 := by
  unfold frobNorm
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma norm_sq_le_frobenius_diagonal_sq {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    ‖lam j‖ ^ 2 ≤ frobNorm (Matrix.diagonal lam) ^ 2 := by
  rw [frobenius_diagonal_sq_eq_sum]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖lam j‖) (Finset.mem_univ j)

private lemma frobenius_diagonal_pos_of_nonempty {n : ℕ} [NeZero n] {lam : Fin n → ℂ}
    (hre : ∀ j, (lam j).re ≠ 0) : 0 < frobNorm (Matrix.diagonal lam) := by
  refine (sq_lt_sq₀ le_rfl (frobNorm_nonneg _)).mp ?_
  rw [zero_pow (by norm_num), frobenius_diagonal_sq_eq_sum]
  have j₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hj₀_pos : 0 < ‖lam j₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hre j₀ (by simp [h0]))
  exact lt_of_lt_of_le hj₀_pos
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖lam j‖) (Finset.mem_univ j₀))

/-- Continuity of `termwiseIntegrand` in `t : ℝ`. -/
theorem continuous_termwiseIntegrand (n : ℕ) (u rhoHat : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (hre : ∀ j, (lam j).re ≠ 0) :
    Continuous (termwiseIntegrand n u rhoHat X lam) := by
  have hpoly_cont : Continuous fun t : ℝ ↦
      (t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2 := by fun_prop
  have hinv_cont : Continuous fun t : ℝ ↦
      ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ := by
    rw [show (fun t : ℝ ↦
        ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹) =
        fun t : ℝ ↦ Matrix.diagonal fun j ↦ ((t : ℂ) ^ 2 + lam j ^ 2)⁻¹ from
      funext (resolvent_poly_diag_inv_eq hre)]
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      exact Continuous.inv₀ (by fun_prop) fun t ↦ ofReal_sq_add_sq_ne_zero (hre i) t
    · simp only [hij, ne_eq, not_false_eq_true, Matrix.diagonal_apply_ne]; exact continuous_const
  have hn1 : Continuous fun t : ℝ ↦
      l2Norm ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2) := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in exact continuous_norm.comp hpoly_cont
  have hn2 : Continuous fun t : ℝ ↦
      l2Norm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹) := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in exact continuous_norm.comp hinv_cont
  have hn3 : Continuous fun t : ℝ ↦
      frobNorm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
        Matrix.diagonal lam) := by
    unfold frobNorm; open scoped Matrix.Norms.Frobenius in
    exact continuous_norm.comp (hinv_cont.mul continuous_const)
  change Continuous fun t : ℝ ↦
    (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * frobNorm (Matrix.diagonal lam) ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 *
        l2Norm ((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)) *
      l2Norm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹) *
      frobNorm (((t : ℂ) ^ 2 • 1 + Matrix.diagonal lam ^ 2)⁻¹ * Matrix.diagonal lam)
  exact ((continuous_const.add (continuous_const.mul hn1)).mul hn2).mul hn3

private lemma termwiseIntegrand_tail_bound {n : ℕ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0)
    {t : ℝ} (ht : Real.sqrt 2 * frobNorm (Matrix.diagonal lam) ≤ t) (ht_pos : 0 < t) :
    termwiseIntegrand n u rhoHat X lam t ≤
      termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) * (2 / t ^ 2) := by
  have hγn := gammaFactor_n_nonneg hu h3nu
  have hγ3n := FloatingPoint.gammaFactor_nonneg hu h3nu
  have hk := X.l2CondNumber_nonneg
  set fΛ : ℝ := frobNorm (Matrix.diagonal lam)
  have hΛ_nn : 0 ≤ fΛ := frobNorm_nonneg _
  have ht2 : 2 * fΛ ^ 2 ≤ t ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity) ht_pos.le).mpr ht
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; exact hsq
  have hΛ_le : fΛ ^ 2 ≤ t ^ 2 / 2 := by linarith
  have hpoly_le :
      l2Norm ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2) ≤
        3 / 2 * t ^ 2 := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in
    rw [resolvent_poly_diag_eq, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    calc
      ‖(t : ℂ) ^ 2 + lam j ^ 2‖ ≤ ‖(t : ℂ) ^ 2‖ + ‖lam j ^ 2‖ := norm_add_le _ _
      _ = t ^ 2 + ‖lam j‖ ^ 2 := by simp [Complex.norm_real, abs_of_pos ht_pos]
      _ ≤ t ^ 2 + fΛ ^ 2 := add_le_add_right (norm_sq_le_frobenius_diagonal_sq lam j) (t ^ 2)
      _ ≤ 3 / 2 * t ^ 2 := by linarith
  have hinv_le :
      l2Norm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹) ≤
        2 / t ^ 2 := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in
    rw [resolvent_poly_diag_inv_eq hre, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    rw [norm_inv]
    have hlow : t ^ 2 / 2 ≤ ‖(t : ℂ) ^ 2 + lam j ^ 2‖ := by
      have hrev := norm_sub_norm_le ((t : ℂ) ^ 2) (-(lam j ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht_pos] at hrev
      have hj := norm_sq_le_frobenius_diagonal_sq lam j
      linarith
    calc
      ‖(t : ℂ) ^ 2 + lam j ^ 2‖⁻¹ ≤ (t ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hlow
      _ = 2 / t ^ 2 := by field_simp [ht_pos.ne']
  have hres_le :
      frobNorm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
        Matrix.diagonal lam) ≤ 2 / t ^ 2 * fΛ :=
    (frobenius_mul_le_l2_opNorm_mul_frobenius _ _).trans
      (mul_le_mul_of_nonneg_right hinv_le hΛ_nn)
  set pΛ := l2Norm ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)
  set dΛ := l2Norm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹)
  set rΛ := frobNorm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
    Matrix.diagonal lam)
  have hdΛ_nn : 0 ≤ dΛ := l2Norm_nonneg _
  have hrΛ_nn : 0 ≤ rΛ := frobNorm_nonneg _
  have ht2_ne : t ^ 2 ≠ 0 := (sq_pos_of_pos ht_pos).ne'
  have h12 : FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 * pΛ ≤
      FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * (t ^ 2 / 2) +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 *
          (3 / 2 * t ^ 2) :=
    add_le_add (mul_le_mul_of_nonneg_left hΛ_le (mul_nonneg hγn (pow_nonneg hk 4)))
      (mul_le_mul_of_nonneg_left hpoly_le
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) hγ3n) hrho) (pow_nonneg hk 3)))
  change (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 * pΛ) *
    dΛ * rΛ ≤
    (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 +
      3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3) *
    fΛ * (2 / t ^ 2)
  calc
    (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 * pΛ) *
      dΛ * rΛ
      ≤ ((FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * (t ^ 2 / 2) +
            (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 *
              (3 / 2 * t ^ 2)) * (2 / t ^ 2)) * (2 / t ^ 2 * fΛ) :=
        mul_le_mul (mul_le_mul h12 hinv_le hdΛ_nn (by positivity)) hres_le hrΛ_nn (by positivity)
    _ = (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 +
          3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3) *
        fΛ * (2 / t ^ 2) := by field_simp [ht2_ne]

/-- Integrability of `termwiseIntegrand` on the tail interval
`Set.Ioi (Real.sqrt 2 * ‖Matrix.diagonal lam‖_F)`. -/
theorem integrableOn_Ioi_split_termwiseIntegrand {n : ℕ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0) :
    MeasureTheory.IntegrableOn (termwiseIntegrand n u rhoHat X lam)
      (Set.Ioi (Real.sqrt 2 * (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖))) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : termwiseIntegrand 0 u rhoHat X lam = 0 := by ext t; simp [termwiseIntegrand_def]
    rw [h0]; exact MeasureTheory.integrableOn_zero
  · have : NeZero n := ⟨hn⟩
    have ht1_pos : 0 < Real.sqrt 2 * frobNorm (Matrix.diagonal lam) :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (frobenius_diagonal_pos_of_nonempty hre)
    have hdom_int : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) *
          (2 * t ^ (-2 : ℝ)))
        (Set.Ioi (Real.sqrt 2 * frobNorm (Matrix.diagonal lam))) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht1_pos).const_mul 2).const_mul _
    refine hdom_int.mono'
      (continuous_termwiseIntegrand n u rhoHat X lam hre).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht1_pos.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (termwiseIntegrand_nonneg hu h3nu hrho X lam t),
      Real.rpow_neg ht_pos.le, Real.rpow_two, ← div_eq_mul_inv]
    exact termwiseIntegrand_tail_bound hu h3nu hrho X hre ht.le ht_pos

/-- **Tail integral bound on `e_{n, X, Λ}(t)`** (Eqs. (23)–(28)):
`∫ t in Set.Ioi (Real.sqrt 2 * ‖diagonal lam‖_F), termwiseIntegrand n u rhoHat X lam t ≤
  Real.sqrt 2 * termwiseConst n u rhoHat X`. -/
theorem integral_Ioi_split_termwiseIntegrand_le {n : ℕ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0) :
    (∫ t in Set.Ioi (Real.sqrt 2 * (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖)),
        termwiseIntegrand n u rhoHat X lam t) ≤
      Real.sqrt 2 * termwiseConst n u rhoHat X := by
  by_cases hn : n = 0
  · subst hn
    have h0 : termwiseIntegrand 0 u rhoHat X lam = 0 := by ext t; simp [termwiseIntegrand_def]
    simp [h0, termwiseConst_def]
  · have : NeZero n := ⟨hn⟩
    set fΛ : ℝ := frobNorm (Matrix.diagonal lam)
    have hΛ_pos : 0 < fΛ := frobenius_diagonal_pos_of_nonempty hre
    set t1 : ℝ := Real.sqrt 2 * fΛ
    have ht1_pos : 0 < t1 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hΛ_pos
    have hdom_int : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ termwiseConst n u rhoHat X * fΛ * (2 * t ^ (-2 : ℝ)))
        (Set.Ioi t1) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht1_pos).const_mul 2).const_mul _
    have hmono : (∫ t in Set.Ioi t1, termwiseIntegrand n u rhoHat X lam t) ≤
        ∫ t in Set.Ioi t1, termwiseConst n u rhoHat X * fΛ * (2 * t ^ (-2 : ℝ)) := by
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_Ioi_split_termwiseIntegrand hu h3nu hrho X hre)
        hdom_int measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht1_pos.trans ht
      rw [Real.rpow_neg ht_pos.le, Real.rpow_two, ← div_eq_mul_inv]
      exact termwiseIntegrand_tail_bound hu h3nu hrho X hre ht.le ht_pos
    have heval : (∫ t in Set.Ioi t1, termwiseConst n u rhoHat X * fΛ * (2 * t ^ (-2 : ℝ))) =
        Real.sqrt 2 * termwiseConst n u rhoHat X := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht1_pos]
      have hpow : -t1 ^ (-2 + 1 : ℝ) / (-2 + 1 : ℝ) = t1⁻¹ := by
        rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
      rw [hpow]; dsimp [t1]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hΛ_ne : fΛ ≠ 0 := hΛ_pos.ne'
      have hsq2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        termwiseConst n u rhoHat X * fΛ * (2 * (Real.sqrt 2 * fΛ)⁻¹)
          = termwiseConst n u rhoHat X * (fΛ * fΛ⁻¹) *
              (Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by
            rw [mul_inv, hsq2_mul]; ring
        _ = Real.sqrt 2 * termwiseConst n u rhoHat X := by
            rw [mul_inv_cancel₀ hΛ_ne, mul_one, mul_assoc, mul_inv_cancel₀ hsq2, mul_one, mul_comm]
    exact hmono.trans_eq heval

private lemma termwiseIntegrand_head_bound {n : ℕ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.sqrt 2 * frobNorm (Matrix.diagonal lam)) :
    termwiseIntegrand n u rhoHat X lam t ≤
      termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) ^ 3 *
        ∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹ := by
  have hγn := gammaFactor_n_nonneg hu h3nu
  have hγ3n := FloatingPoint.gammaFactor_nonneg hu h3nu
  have hk := X.l2CondNumber_nonneg
  set fΛ : ℝ := frobNorm (Matrix.diagonal lam)
  have hΛ_nn : 0 ≤ fΛ := frobNorm_nonneg _
  have ht2 : t ^ 2 ≤ 2 * fΛ ^ 2 := by
    have hsq := (sq_le_sq₀ ht0 (by positivity)).mpr ht1
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; exact hsq
  have hpoly_le :
      l2Norm ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2) ≤
        3 * fΛ ^ 2 := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in
    rw [resolvent_poly_diag_eq, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    calc
      ‖(t : ℂ) ^ 2 + lam j ^ 2‖ ≤ ‖(t : ℂ) ^ 2‖ + ‖lam j ^ 2‖ := norm_add_le _ _
      _ = t ^ 2 + ‖lam j‖ ^ 2 := by simp [Complex.norm_real, abs_of_nonneg ht0]
      _ ≤ t ^ 2 + fΛ ^ 2 := add_le_add_right (norm_sq_le_frobenius_diagonal_sq lam j) (t ^ 2)
      _ ≤ 3 * fΛ ^ 2 := by linarith
  have hres_le :
      frobNorm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
        Matrix.diagonal lam) ≤
      l2Norm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹) * fΛ :=
    frobenius_mul_le_l2_opNorm_mul_frobenius _ _
  have hinv_sq_le :
      l2Norm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹) ^ 2 ≤
      ∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹ := by
    unfold l2Norm; open scoped Matrix.Norms.L2Operator in
    rw [resolvent_poly_diag_inv_eq hre, Matrix.l2_opNorm_diagonal]
    have hmax : ‖fun j : Fin n ↦ ((t : ℂ) ^ 2 + lam j ^ 2)⁻¹‖ ≤
        Real.sqrt (∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
      rw [norm_inv]
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), inv_pow]
      exact Finset.single_le_sum (f := fun j : Fin n ↦ (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hmax).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity))
  set pΛ := l2Norm ((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)
  set dΛ := l2Norm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹)
  set rΛ := frobNorm (((t : ℂ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal lam ^ 2)⁻¹ *
    Matrix.diagonal lam)
  have hdΛ_nn : 0 ≤ dΛ := l2Norm_nonneg _
  have hrΛ_nn : 0 ≤ rΛ := frobNorm_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hpoly_le
    (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) hγ3n) hrho) (pow_nonneg hk 3))
  change (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
      (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 * pΛ) *
    dΛ * rΛ ≤
    (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 +
      3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3) *
    fΛ ^ 3 * ∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹
  calc
    (FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
        (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 * pΛ) *
      dΛ * rΛ
      ≤ ((FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 * fΛ ^ 2 +
            (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3 *
              (3 * fΛ ^ 2)) * dΛ) * (dΛ * fΛ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right h2 _) hdΛ_nn)
          hres_le hrΛ_nn (by positivity)
    _ = ((FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 +
            3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3) *
          fΛ ^ 3) * dΛ ^ 2 := by ring
    _ ≤ ((FloatingPoint.gammaFactor n u * X.l2CondNumber ^ 4 +
            3 * (n : ℝ) ^ 2 * FloatingPoint.gammaFactor (3 * n) u * rhoHat * X.l2CondNumber ^ 3) *
          fΛ ^ 3) * ∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) S) :
    MeasureTheory.IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_on {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) S) :
    (∫ t in S, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in S, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hcongr,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrableOn_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

/-- Integrability of `termwiseIntegrand` on the bounded interval
`Set.Ioo 0 (Real.sqrt 2 * ‖Matrix.diagonal lam‖_F)`. -/
theorem integrableOn_Ioo_split_termwiseIntegrand {n : ℕ}
    (u rhoHat : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0) :
    MeasureTheory.IntegrableOn (termwiseIntegrand n u rhoHat X lam)
      (Set.Ioo 0 (Real.sqrt 2 * (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖))) :=
  (continuous_termwiseIntegrand n u rhoHat X lam hre).continuousOn.integrableOn_Icc.mono_set
    Set.Ioo_subset_Icc_self

/-- **Head integral bound on `e_{n, X, Λ}(t)`** (Eqs. (29)–(31)):
`∫ t in Set.Ioo 0 (Real.sqrt 2 * ‖diagonal lam‖_F), termwiseIntegrand n u rhoHat X lam t ≤
  (Real.pi / 4) * termwiseConst n u rhoHat X *
    (‖diagonal lam‖_F ^ 3 * ∑ j : Fin n, (‖lam j‖ ^ 2 * |(lam j).re|)⁻¹)`. -/
theorem integral_Ioo_split_termwiseIntegrand_le {n : ℕ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0) :
    (∫ t in Set.Ioo 0 (Real.sqrt 2 *
        (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖)),
        termwiseIntegrand n u rhoHat X lam t) ≤
      (Real.pi / 4) * termwiseConst n u rhoHat X *
        ((open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖) ^ 3 *
          ∑ j : Fin n, (‖lam j‖ ^ 2 * |(lam j).re|)⁻¹) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : termwiseIntegrand 0 u rhoHat X lam = 0 := by ext t; simp [termwiseIntegrand_def]
    simp [h0]
  · have : NeZero n := ⟨hn⟩
    set t1 : ℝ := Real.sqrt 2 * frobNorm (Matrix.diagonal lam)
    have hΛ_nn := frobNorm_nonneg (Matrix.diagonal lam)
    have hc_nn : 0 ≤ termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) ^ 3 :=
      mul_nonneg (termwiseConst_nonneg hu h3nu hrho X) (pow_nonneg hΛ_nn 3)
    have hterm_int : ∀ j : Fin n,
        MeasureTheory.IntegrableOn
          (fun t : ℝ ↦ (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹) (Set.Ioo 0 t1) :=
      fun j ↦ (Real.integrableOn_Ioi_zero_inv_norm_sq_add_sq (hre j)).mono_set
        Set.Ioo_subset_Ioi_self
    have hsum_int : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) ^ 3 *
          ∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹) (Set.Ioo 0 t1) :=
      (integrableOn_finset_sum Finset.univ fun j _ ↦ hterm_int j).const_mul _
    have hmono : (∫ t in Set.Ioo 0 t1, termwiseIntegrand n u rhoHat X lam t) ≤
        ∫ t in Set.Ioo 0 t1, termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) ^ 3 *
          ∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹ := by
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_Ioo_split_termwiseIntegrand u rhoHat X hre)
        hsum_int measurableSet_Ioo fun t ht ↦ ?_
      exact termwiseIntegrand_head_bound hu h3nu hrho X hre ht.1.le ht.2.le
    have hterm_le : ∀ j : Fin n,
        (∫ t in Set.Ioo 0 t1, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹) ≤
          Real.pi / (4 * ‖lam j‖ ^ 2 * |(lam j).re|) := by
      intro j
      have hsub : Set.Ioo (0 : ℝ) t1 ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
      have hset := MeasureTheory.setIntegral_mono_set
        (s := Set.Ioo 0 t1) (t := Set.Ioi 0)
        (Real.integrableOn_Ioi_zero_inv_norm_sq_add_sq (hre j))
        (Filter.Eventually.of_forall fun t ↦ by positivity)
        hsub.eventuallySubset
      exact hset.trans_eq (Real.integral_Ioi_zero_inv_norm_sq_add_sq (hre j))
    calc
      (∫ t in Set.Ioo 0 t1, termwiseIntegrand n u rhoHat X lam t)
        ≤ ∫ t in Set.Ioo 0 t1, termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) ^ 3 *
            ∑ j : Fin n, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹ := hmono
      _ = termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) ^ 3 *
            ∑ j : Fin n, ∫ t in Set.Ioo 0 t1, (‖(t : ℂ) ^ 2 + lam j ^ 2‖ ^ 2)⁻¹ := by
          rw [MeasureTheory.integral_const_mul,
            integral_finset_sum_on Finset.univ fun j _ ↦ hterm_int j]
      _ ≤ termwiseConst n u rhoHat X * frobNorm (Matrix.diagonal lam) ^ 3 *
            ∑ j : Fin n, Real.pi / (4 * ‖lam j‖ ^ 2 * |(lam j).re|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_le j) hc_nn
      _ = (Real.pi / 4) * termwiseConst n u rhoHat X *
            (frobNorm (Matrix.diagonal lam) ^ 3 *
              ∑ j : Fin n, (‖lam j‖ ^ 2 * |(lam j).re|)⁻¹) := by
          have hrew : (∑ j : Fin n, Real.pi / (4 * ‖lam j‖ ^ 2 * |(lam j).re|)) =
              (Real.pi / 4) * ∑ j : Fin n, (‖lam j‖ ^ 2 * |(lam j).re|)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hrew]; ring

private lemma Ioi_zero_eq_Ioo_union_singleton_union_Ioi {t1 : ℝ} (ht1 : 0 < t1) :
    Set.Ioi (0 : ℝ) = (Set.Ioo 0 t1 ∪ {t1}) ∪ Set.Ioi t1 := by
  ext t
  simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · intro ht
    rcases lt_trichotomy t t1 with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨ht, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hgt
  · rintro ((⟨ht, _⟩ | rfl) | hgt)
    · exact ht
    · exact ht1
    · exact ht1.trans hgt

/-- Lebesgue integrability of `termwiseIntegrand` on `Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_Ioi_zero_termwiseIntegrand {n : ℕ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0) :
    MeasureTheory.IntegrableOn (termwiseIntegrand n u rhoHat X lam) (Set.Ioi (0 : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : termwiseIntegrand 0 u rhoHat X lam = 0 := by ext t; simp [termwiseIntegrand_def]
    rw [h0]; exact MeasureTheory.integrableOn_zero
  · have : NeZero n := ⟨hn⟩
    have ht1_pos : 0 < Real.sqrt 2 * frobNorm (Matrix.diagonal lam) :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (frobenius_diagonal_pos_of_nonempty hre)
    rw [Ioi_zero_eq_Ioo_union_singleton_union_Ioi ht1_pos]
    exact ((integrableOn_Ioo_split_termwiseIntegrand u rhoHat X hre).union
      (MeasureTheory.integrableOn_singleton (hx := by simp))).union
      (integrableOn_Ioi_split_termwiseIntegrand hu h3nu hrho X hre)

/-- **Combined improper integral bound for `E_1`** (Eq. (32) / `\label{TermwiseError}`):
`(4 / π) * ∫ t in Set.Ioi 0, e_{n, X, Λ}(t) ≤
  c_{n, X, Λ} * (4 * √2 / π + ‖Λ‖_F ^ 3 * ∑ j, (‖λ_j‖ ^ 2 * |Re λ_j|)⁻¹)`. -/
theorem two_div_pi_mul_integral_Ioi_termwiseBound_le {n : ℕ} {u rhoHat : ℝ}
    (hu : 0 ≤ u) (h3nu : ((3 * n : ℕ) : ℝ) * u < 1) (hrho : 0 ≤ rhoHat)
    (X : Matrix (Fin n) (Fin n) ℂ) {lam : Fin n → ℂ} (hre : ∀ j, (lam j).re ≠ 0) :
    (4 / Real.pi) *
        (∫ t in Set.Ioi (0 : ℝ), termwiseIntegrand n u rhoHat X lam t) ≤
      termwiseConst n u rhoHat X *
        (4 * Real.sqrt 2 / Real.pi +
          (open scoped Matrix.Norms.Frobenius in ‖Matrix.diagonal lam‖) ^ 3 *
            ∑ j : Fin n, (‖lam j‖ ^ 2 * |(lam j).re|)⁻¹) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : termwiseIntegrand 0 u rhoHat X lam = 0 := by ext t; simp [termwiseIntegrand_def]
    simp [h0, termwiseConst_def]
  · have : NeZero n := ⟨hn⟩
    set t1 : ℝ := Real.sqrt 2 * frobNorm (Matrix.diagonal lam)
    have ht1_pos : 0 < t1 :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (frobenius_diagonal_pos_of_nonempty hre)
    have hsplit : (∫ t in Set.Ioi (0 : ℝ), termwiseIntegrand n u rhoHat X lam t) =
        (∫ t in Set.Ioo 0 t1, termwiseIntegrand n u rhoHat X lam t) +
          (∫ t in Set.Ioi t1, termwiseIntegrand n u rhoHat X lam t) := by
      have hdisj1 : Disjoint (Set.Ioo 0 t1) ({t1} : Set ℝ) :=
        Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl t1 h.2
      have hdisj2 : Disjoint (Set.Ioo 0 t1 ∪ {t1}) (Set.Ioi t1) := by
        rw [Set.disjoint_union_left]
        exact ⟨Set.disjoint_left.mpr fun t ht1 ht2 ↦ lt_irrefl t (ht1.2.trans ht2),
          Set.disjoint_singleton_left.mpr (lt_irrefl t1)⟩
      rw [Ioi_zero_eq_Ioo_union_singleton_union_Ioi ht1_pos,
        MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi
          ((integrableOn_Ioo_split_termwiseIntegrand u rhoHat X hre).union
            (MeasureTheory.integrableOn_singleton (hx := by simp)))
          (integrableOn_Ioi_split_termwiseIntegrand hu h3nu hrho X hre),
        MeasureTheory.setIntegral_union hdisj1 (measurableSet_singleton t1)
          (integrableOn_Ioo_split_termwiseIntegrand u rhoHat X hre)
          (MeasureTheory.integrableOn_singleton (hx := by simp)),
        MeasureTheory.setIntegral_measure_zero _ (MeasureTheory.measure_singleton t1), add_zero]
    have hhead := integral_Ioo_split_termwiseIntegrand_le hu h3nu hrho X hre
    have htail := integral_Ioi_split_termwiseIntegrand_le hu h3nu hrho X hre
    have h4pi_pos : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      (4 / Real.pi) * (∫ t in Set.Ioi (0 : ℝ), termwiseIntegrand n u rhoHat X lam t)
        = (4 / Real.pi) *
            ((∫ t in Set.Ioo 0 t1, termwiseIntegrand n u rhoHat X lam t) +
              (∫ t in Set.Ioi t1, termwiseIntegrand n u rhoHat X lam t)) := by rw [hsplit]
      _ ≤ (4 / Real.pi) *
            ((Real.pi / 4) * termwiseConst n u rhoHat X *
                (frobNorm (Matrix.diagonal lam) ^ 3 *
                  ∑ j : Fin n, (‖lam j‖ ^ 2 * |(lam j).re|)⁻¹) +
              Real.sqrt 2 * termwiseConst n u rhoHat X) :=
          mul_le_mul_of_nonneg_left (add_le_add hhead htail) h4pi_pos.le
      _ = termwiseConst n u rhoHat X *
            (4 * Real.sqrt 2 / Real.pi +
              frobNorm (Matrix.diagonal lam) ^ 3 *
                ∑ j : Fin n, (‖lam j‖ ^ 2 * |(lam j).re|)⁻¹) := by
          field_simp [hpi_ne]; ring

end SpectralIntegralBound

end Papers.arxiv_2309_17228
