module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Subspace projection
   regularization for large-scale Bayesian linear inverse problems", arXiv:2310.18618 (v1),
   https://arxiv.org/abs/2310.18618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2310_18618.BayesianGSVD
public import Papers.arxiv_2310_18618.BidiagonalQR
public import Papers.arxiv_2310_18618.GenGKB

/-!
# Iterative SPR Givens Updates, Early Stopping Rules, and Projected Hybrid Regularization

This module formalizes under standard Lean axioms the iterative subspace projection regularization
(`genGKB_SPR`) update procedure, early stopping rules, and projected hybrid Tikhonov comparison of
Haibo Li, *Subspace projection regularization for large-scale Bayesian linear inverse problems*
(`arXiv:2310.18618v1`, Sections 3.2, 3.3, and 5):

1. **Projected SPR least squares and constructive Givens updates**: isometric reduction of the
   `M⁻¹`-weighted least-squares residual over `span(V_k)` to the `(k + 1) × k` Euclidean bidiagonal
   problem, unique SPR optimality of `V_k (B_k⁺ (β₁ e₁))` (`= V_k ((B_kᵀ B_k)⁻¹ B_kᵀ (β₁ e₁))`),
   the constructive primal and dual sequences `genGkbSprSol`, `genGkbSprSolBar`, `genGkbSprDir`,
   `genGkbSprDirBar`, and `genGkbSprPhiBar`, matrix-free `N⁻¹`-norm evaluation via
   `(x_kᵀ x̄_k)^{1/2}`, and exact SPR optimality and residual norm update `φ̄_k = ‖A x_k - b‖_{M⁻¹}`
   covering both non-terminating steps (`β_k ≠ 0`) and exact-solution lucky breakdown (`β_k = 0`).
2. **Noise whitening, covariance trace expectations, and early stopping rules**:
   whitened observation model and residual norm preservation under `M⁻¹ = L_Mᵀ L_M`, Bochner
   integral proof that whitening maps any noise vector `ε` with second-moment matrix `M` to white
   noise `ε̄ = L_M ε` with identity covariance and expected squared Euclidean norm `m` (with the
   unwhitened trace identity `𝔼[‖ε‖₂²] = trace(M)` and its isotropic `m σ²` and diagonal
   `γ ∑_i d_i` specializations), unconditional and variational residual monotonicity, the
   discrepancy principle `discrepancyRule` and stopping output `genGkbSprStopOutput` with least
   stopping index existence, L-curve log-log coordinates `sprLCurvePoint` with positivity guards,
   and generalized cross-validation (`sprGcvOperator`, `sprGcvFunctional`, `sprGcvScore`) with exact
   projected trace `trace(L_M A A_k⁺) = k` and reduced formula `φ̄_k² / (m - k)²`.
3. **Projected generalized hybrid Tikhonov equivalence**: isometric reduction of the Bayesian
   Tikhonov objective `‖A x - b‖_{M⁻¹}² + λ ‖x‖_{N⁻¹}²` on `x = V_k y` to the `k`-dimensional
   projected objective `‖B_k y - β₁ e₁‖₂² + λ ‖y‖₂²`, equality of subspace and coordinate infima,
   and attainment for `0 < λ`, together with a joint `2 × 2` non-degenerate benchmark witness.

## Main declarations

* `Papers.«arxiv-2310.18618».IsGenGKBBidiag.spr_residual_isometry`,
  `Papers.«arxiv-2310.18618».IsGenGKBBidiag.isSprSolution_iff_of_posDef`,
  `Papers.«arxiv-2310.18618».IsGenGKBBidiag.isSprSolution_unique_of_alpha_ne_zero`:
  projected SPR residual isometry and unique pseudoinverse / normal-equation characterization.
* `Papers.«arxiv-2310.18618».genGkbSprSol`, `Papers.«arxiv-2310.18618».genGkbSprSolBar`,
  `Papers.«arxiv-2310.18618».genGkbSprDir`, `Papers.«arxiv-2310.18618».genGkbSprDirBar`,
  `Papers.«arxiv-2310.18618».genGkbSprPhiBar`,
  `Papers.«arxiv-2310.18618».genGkbSprSol_eq_pinv`,
  `Papers.«arxiv-2310.18618».isSprSolution_genGkbSprSol`,
  `Papers.«arxiv-2310.18618».genGkbSprPhiBar_eq_weightedVecNorm_residual`:
  constructive `genGKB_SPR` recurrences, matrix-free dual norms, SPR optimality, and residual norm.
* `Papers.«arxiv-2310.18618».integral_whitened_noise_cov`,
  `Papers.«arxiv-2310.18618».integral_whitened_noise_norm_sq`,
  `Papers.«arxiv-2310.18618».integral_noise_norm_sq_eq_trace`:
  measure-theoretic whitened and unwhitened noise second-moment trace identities.
* `Papers.«arxiv-2310.18618».weightedVecNorm_residual_le_of_isSprSolution_mono`,
  `Papers.«arxiv-2310.18618».discrepancyRule`, `Papers.«arxiv-2310.18618».genGkbSprStopOutput`,
  `Papers.«arxiv-2310.18618».discrepancyStopIndex`, `Papers.«arxiv-2310.18618».sprLCurvePoint`:
  residual monotonicity, discrepancy principle stopping rule, and L-curve log-log coordinates.
* `Papers.«arxiv-2310.18618».sprGcvOperator`, `Papers.«arxiv-2310.18618».sprGcvFunctional`,
  `Papers.«arxiv-2310.18618».sprGcvScore`,
  `Papers.«arxiv-2310.18618».IsGenGKBBidiag.trace_mul_sprGcvOperator`,
  `Papers.«arxiv-2310.18618».sprGcvFunctional_eq_sprGcvScore`:
  generalized cross-validation operator, trace reduction, and scalar GCV score identity.
* `Papers.«arxiv-2310.18618».IsGenGKBBidiag.bayesianTikhonovObj_mulVec`,
  `Papers.«arxiv-2310.18618».IsGenGKBBidiag.sInf_bayesianTikhonovObj_range_eq`:
  projected generalized hybrid Tikhonov objective and infimum equivalence.

## Source correspondence

Corresponds to `manuscript.tex` (lines 445–625, 949–954, 970, 1041):
* Section 3.2 (`\label{k_dim_ls}`, `\label{up1_x}`–`\label{up3_x}`, `\label{res_norm}`,
  Algorithm `\label{up_alg}`): `IsGenGKBBidiag.spr_residual_isometry`,
  `IsGenGKBBidiag.isSprSolution_iff_of_posDef`,
  `IsGenGKBBidiag.isSprSolution_unique_of_alpha_ne_zero`, `genGkbSprSol`, `genGkbSprSolBar`,
  `genGkbSprDir`, `genGkbSprDirBar`, `genGkbSprPhiBar`, `genGkbSprSol_eq_pinv`,
  `isSprSolution_genGkbSprSol`, `genGkbSprPhiBar_eq_weightedVecNorm_residual`,
  `genGkbSprSol_lucky_breakdown`.
* Section 3.3 (`\label{trans}`, `\label{discrepancy}`, Algorithm `\label{alg3}`, lines 553–625,
  970, 1041): `whitened_obs_eq`, `whitened_residual_norm_eq`, `trace_whitened_cov_eq`,
  `integral_whitened_noise_cov`, `integral_whitened_noise_norm_sq_chain`,
  `integral_whitened_noise_norm_sq`, `integral_noise_norm_sq_eq_trace`,
  `integral_white_noise_norm_sq`, `integral_diag_noise_norm_sq`, `genGkbSprPhiBar_succ_le`,
  `weightedVecNorm_residual_le_of_isSprSolution_mono`, `discrepancyRule`, `genGkbSprStopOutput`,
  `discrepancyStopIndex`, `exists_least_discrepancyRule`, `sprLCurvePoint`, `sprLCurvePoint_eq`,
  `sprGcvOperator`, `sprGcvFunctional`, `sprGcvScore`,
  `IsGenGKBBidiag.sprGcvOperator_mulVec_whitened`,
  `IsGenGKBBidiag.trace_mul_sprGcvOperator`, `IsGenGKBBidiag.trace_one_sub_mul_sprGcvOperator`,
  `sprGcvFunctional_eq_sprGcvScore`.
* Section 5 (`\label{hyb_k}`, lines 949–954): `IsGenGKBBidiag.bayesianTikhonovObj_mulVec`,
  `IsGenGKBBidiag.sInf_bayesianTikhonovObj_range_eq`, `bayesianTikhonovObj_genGkbVMat_mulVec`,
  `sInf_bayesianTikhonovObj_genGkbVMat_eq`.

## Formalization notes

None.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2310_18618

/-! ### 1. Projected SPR Least Squares and Constructive Givens Updates -/

private lemma norm_toLp_two_sq_eq_sum {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma pinv_orth_mul {m p k : ℕ} {Q : Matrix (Fin m) (Fin p) ℝ} (hQ : Qᵀ * Q = 1)
    (B : Matrix (Fin p) (Fin k) ℝ) : (Q * B).pinv = B.pinv * Qᵀ := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have h1 : Q * B * (B.pinv * Qᵀ) * (Q * B) = Q * B := by
    calc Q * B * (B.pinv * Qᵀ) * (Q * B)
        = Q * (B * B.pinv * (Qᵀ * Q) * B) := by simp only [Matrix.mul_assoc]
      _ = Q * B := by rw [hQ, Matrix.mul_one, Matrix.mul_pinv_mul_self]
  have h2 : B.pinv * Qᵀ * (Q * B) * (B.pinv * Qᵀ) = B.pinv * Qᵀ := by
    calc B.pinv * Qᵀ * (Q * B) * (B.pinv * Qᵀ)
        = (B.pinv * (Qᵀ * Q) * B * B.pinv) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = B.pinv * Qᵀ := by rw [hQ, Matrix.mul_one, Matrix.pinv_mul_self_mul_pinv]
  have h3 : (Q * B * (B.pinv * Qᵀ)).IsHermitian := by
    have hBB : (B * B.pinv)ᵀ = B * B.pinv := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_pinv B
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc (Q * B * (B.pinv * Qᵀ))ᵀ
        = Q * (B * B.pinv)ᵀ * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Q * B * (B.pinv * Qᵀ) := by rw [hBB]; simp only [Matrix.mul_assoc]
  have h4 : (B.pinv * Qᵀ * (Q * B)).IsHermitian := by
    have hEq : B.pinv * Qᵀ * (Q * B) = B.pinv * B := by
      calc B.pinv * Qᵀ * (Q * B)
          = B.pinv * (Qᵀ * Q) * B := by simp only [Matrix.mul_assoc]
        _ = B.pinv * B := by rw [hQ, Matrix.mul_one]
    rw [hEq]
    exact Matrix.isHermitian_pinv_mul B
  exact ⟨h1, h2, h3, h4⟩

/-- Residual isometry reducing the `M⁻¹`-weighted residual norm on `V *ᵥ y` to the Euclidean
`2`-norm of `genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1`. -/
theorem IsGenGKBBidiag.spr_residual_isometry {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) (y : Fin k → ℝ) :
    weightedVecNorm M⁻¹ (A *ᵥ (V *ᵥ y) - b) =
      ‖WithLp.toLp 2 (genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1)‖ :=
  hGKB.weightedVecNorm_residual_eq y

/-- Equality of the infimum of `weightedVecNorm M⁻¹ (A *ᵥ x - b)` over `x ∈ range V.mulVecLin` and
the infimum of `‖WithLp.toLp 2 (genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1)‖` over `y`. -/
theorem IsGenGKBBidiag.sInf_spr_residual_range_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) :
    sInf ((fun x ↦ weightedVecNorm M⁻¹ (A *ᵥ x - b)) ''
        (LinearMap.range V.mulVecLin : Set (Fin n → ℝ))) =
      sInf (Set.range fun y : Fin k → ℝ ↦
        ‖WithLp.toLp 2 (genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1)‖) := by
  congr 1
  ext r
  simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range, mulVecLin_apply, Set.mem_range]
  refine ⟨fun ⟨x, ⟨y, hy⟩, hr⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hr⟩ ↦ ⟨V *ᵥ y, ⟨y, rfl⟩, ?_⟩⟩
  · rw [← hy, hGKB.spr_residual_isometry y] at hr; exact hr
  · rw [hGKB.spr_residual_isometry y]; exact hr

/-- For any `IsGenGKBBidiag` with `M.PosDef`, `x_k` is an SPR solution on `range V.mulVecLin` if and
only if `x_k = V *ᵥ ((genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1))`. -/
theorem IsGenGKBBidiag.isSprSolution_iff_of_posDef {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) (hM : M.PosDef)
    (x_k : Fin n → ℝ) :
    IsSprSolution A b M N (LinearMap.range V.mulVecLin) x_k ↔
      x_k = V *ᵥ ((genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1)) := by
  obtain ⟨L_M, -, -, hLM⟩ := exists_cholesky_inv hM
  rw [isSprSolution_iff_eq_mulVec_pinv A b hLM hGKB.hV_orth rfl x_k]
  have hLU_orth : (L_M * U)ᵀ * (L_M * U) = 1 := by
    calc (L_M * U)ᵀ * (L_M * U)
        = Uᵀ * (L_Mᵀ * L_M) * U := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * M⁻¹ * U := by rw [← hLM]
      _ = 1 := isWeightedOrthonormal_iff.mp hGKB.hU_orth
  have hLAV : L_M * A * V = (L_M * U) * genGkbBidiagMat α βSub := by
    rw [Matrix.mul_assoc, hGKB.hGKB2, ← Matrix.mul_assoc]
  have hpinv : (L_M * A * V).pinv *ᵥ (L_M *ᵥ b) =
      (genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1) := by
    calc (L_M * A * V).pinv *ᵥ (L_M *ᵥ b)
        = ((genGkbBidiagMat α βSub).pinv * (Uᵀ * L_Mᵀ)) *ᵥ (L_M *ᵥ b) := by
          rw [hLAV, pinv_orth_mul hLU_orth, Matrix.transpose_mul]
      _ = (genGkbBidiagMat α βSub).pinv *ᵥ ((Uᵀ * (L_Mᵀ * L_M)) *ᵥ b) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1) := by
          rw [← hLM, hGKB.transpose_mul_inv_mulVec_eq]
  rw [hpinv]

/-- Full-rank projected SPR uniqueness: when `∀ j : Fin k, α j ≠ 0`, the projected least-squares
set on `range V.mulVecLin` is the singleton `{x_k}` where
`x_k := V *ᵥ ((genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1))` equals the normal-equation
form `V *ᵥ (((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub)⁻¹ *ᵥ ((genGkbBidiagMat α βSub)ᵀ *ᵥ
(β₁ • Pi.single 0 1)))`, and `x_k` is the unique SPR solution on `range V.mulVecLin`. -/
theorem IsGenGKBBidiag.isSprSolution_unique_of_alpha_ne_zero {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext)
    (hα : ∀ j : Fin k, α j ≠ 0) :
    let B_k := genGkbBidiagMat α βSub
    let x_k := V *ᵥ (B_k.pinv *ᵥ (β₁ • Pi.single 0 1))
    x_k = V *ᵥ ((B_kᵀ * B_k)⁻¹ *ᵥ (B_kᵀ *ᵥ (β₁ • Pi.single 0 1))) ∧
      sprLeastSquaresSet A b M (LinearMap.range V.mulVecLin) = {x_k} ∧
      IsSprSolution A b M N (LinearMap.range V.mulVecLin) x_k ∧
      ∀ x : Fin n → ℝ, IsSprSolution A b M N (LinearMap.range V.mulVecLin) x → x = x_k := by
  intro B_k x_k
  have hpinv_eq : B_k.pinv = (B_kᵀ * B_k)⁻¹ * B_kᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective (mulVec_genGkbBidiagMat_injective hα)
  have hnorm_form : x_k = V *ᵥ ((B_kᵀ * B_k)⁻¹ *ᵥ (B_kᵀ *ᵥ (β₁ • Pi.single 0 1))) := by
    dsimp only [x_k]; rw [hpinv_eq, ← Matrix.mulVec_mulVec]
  let rhs : Fin (k + 1) → ℝ := β₁ • Pi.single 0 1
  let y_k : Fin k → ℝ := B_k.pinv *ᵥ rhs
  have hBtB_det : IsUnit (B_kᵀ * B_k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_genGkbBidiagMat_mul_self hα)
  have hls_iff : ∀ y : Fin k → ℝ,
      (∀ z : Fin k → ℝ, ‖WithLp.toLp 2 (B_k *ᵥ y - rhs)‖ ≤ ‖WithLp.toLp 2 (B_k *ᵥ z - rhs)‖) ↔
        y = y_k := fun y ↦ by
    have hE : (∀ z : Fin k → ℝ,
        ‖WithLp.toLp 2 (B_k *ᵥ y - rhs)‖ ≤ ‖WithLp.toLp 2 (B_k *ᵥ z - rhs)‖) ↔
        B_k.IsLeastSquaresSol (WithLp.toLp 2 rhs) (WithLp.toLp 2 y) := by
      rw [Matrix.isLeastSquaresSol_iff]
      have hconv : ∀ w : Fin k → ℝ,
          B_k.toEuclideanLin (WithLp.toLp 2 w) - WithLp.toLp 2 rhs =
            WithLp.toLp 2 (B_k *ᵥ w - rhs) := fun w ↦ by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      refine ⟨fun h zE ↦ ?_, fun h z ↦ ?_⟩
      · simpa only [WithLp.toLp_ofLp, hconv] using h zE.ofLp
      · simpa only [hconv] using h (WithLp.toLp 2 z)
    rw [hE, Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc y = ((B_kᵀ * B_k)⁻¹ * (B_kᵀ * B_k)) *ᵥ y := by
            rw [Matrix.nonsing_inv_mul _ hBtB_det, Matrix.one_mulVec]
        _ = (B_kᵀ * B_k)⁻¹ *ᵥ (B_kᵀ *ᵥ rhs) := by rw [← Matrix.mulVec_mulVec, h]
        _ = y_k := by dsimp only [y_k]; rw [hpinv_eq, Matrix.mulVec_mulVec]
    · rw [h]; dsimp only [y_k]
      rw [hpinv_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBtB_det,
        Matrix.one_mul]
  have hset : sprLeastSquaresSet A b M (LinearMap.range V.mulVecLin) = {x_k} := by
    ext x
    rw [mem_sprLeastSquaresSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxR, hmin⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases LinearMap.mem_range.mp hxR with ⟨y, rfl⟩
      change V *ᵥ y = V *ᵥ y_k
      congr 1
      refine (hls_iff y).mp fun z ↦ ?_
      simpa only [mulVecLin_apply, hGKB.spr_residual_isometry] using hmin (V *ᵥ z) ⟨z, rfl⟩
    · rw [hx]
      refine ⟨⟨y_k, rfl⟩, fun x' hx' ↦ ?_⟩
      rcases LinearMap.mem_range.mp hx' with ⟨z, rfl⟩
      change weightedVecNorm M⁻¹ (A *ᵥ (V *ᵥ y_k) - b) ≤ weightedVecNorm M⁻¹ (A *ᵥ (V *ᵥ z) - b)
      rw [hGKB.spr_residual_isometry, hGKB.spr_residual_isometry]
      exact (hls_iff y_k).mpr rfl z
  have hSpr : IsSprSolution A b M N (LinearMap.range V.mulVecLin) x_k := by
    rw [isSprSolution_iff, hset]
    exact ⟨Set.mem_singleton x_k, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]⟩
  refine ⟨hnorm_form, hset, hSpr, fun x hx ↦ ?_⟩
  exact Set.mem_singleton_iff.mp (hset ▸ (isSprSolution_iff.mp hx).1)

/-- Constructive primal SPR iterate sequence `x_k` generated by `gen-GKB` and LSQR-style Givens
updates (`x_0 = 0`, `x_{i+1} = x_i + (φ_i / ρ_i) • w_i`). -/
noncomputable def genGkbSprSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ) :=
  givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N)

/-- Definitional unfolding of `genGkbSprSol`. -/
theorem genGkbSprSol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprSol A b M N =
      givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) := rfl

/-- Constructive dual SPR iterate sequence `x̄_k` (`= N⁻¹ x_k` when `N.PosDef`), updated directly
from `v̄_i` without explicit `N⁻¹` solves. -/
noncomputable def genGkbSprSolBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ) :=
  givensSol (genGkbVBar A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N)

/-- Definitional unfolding of `genGkbSprSolBar`. -/
theorem genGkbSprSolBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprSolBar A b M N =
      givensSol (genGkbVBar A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) := rfl

/-- Constructive primal search-direction sequence `w_i` (`w_0 = v_0`,
`w_{i+1} = v_{i+1} - (θ_{i+1} / ρ_i) • w_i`) of `genGKB_SPR`. -/
noncomputable def genGkbSprDir {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ) :=
  givensDir (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N)

/-- Definitional unfolding of `genGkbSprDir`. -/
theorem genGkbSprDir_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprDir A b M N =
      givensDir (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) := rfl

/-- Constructive dual search-direction sequence `w̄_i` (`= N⁻¹ w_i` when `N.PosDef`), updated from
`v̄_i` without explicit `N⁻¹` solves. -/
noncomputable def genGkbSprDirBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ) :=
  givensDir (genGkbVBar A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N)

/-- Definitional unfolding of `genGkbSprDirBar`. -/
theorem genGkbSprDirBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprDirBar A b M N =
      givensDir (genGkbVBar A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) := rfl

/-- Constructive Givens residual scalar sequence `φ̄_k` (`φ̄_0 = β_0`, `φ̄_{i+1} = s_i * φ̄_i`)
tracking `weightedVecNorm M⁻¹ (A *ᵥ x_k - b)` without matrix-vector products. -/
noncomputable def genGkbSprPhiBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ :=
  givensPhiBar (genGkbAlpha A b M N) (genGkbBeta A b M N)

/-- Definitional unfolding of `genGkbSprPhiBar`. -/
theorem genGkbSprPhiBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprPhiBar A b M N = givensPhiBar (genGkbAlpha A b M N) (genGkbBeta A b M N) := rfl

/-- Initial value `genGkbSprSol A b M N 0 = 0`. -/
@[simp, grind =] theorem genGkbSprSol_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprSol A b M N 0 = 0 := rfl

/-- Step recurrence `x_{i+1} = x_i + (φ_i / ρ_i) • w_i` for `genGkbSprSol`. -/
@[simp, grind =] theorem genGkbSprSol_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbSprSol A b M N (i + 1) = genGkbSprSol A b M N i +
      (givensPhi (genGkbAlpha A b M N) (genGkbBeta A b M N) i /
        givensRho (genGkbAlpha A b M N) (genGkbBeta A b M N) i) • genGkbSprDir A b M N i := rfl

/-- Initial value `genGkbSprSolBar A b M N 0 = 0`. -/
@[simp, grind =] theorem genGkbSprSolBar_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprSolBar A b M N 0 = 0 := rfl

/-- Step recurrence `x̄_{i+1} = x̄_i + (φ_i / ρ_i) • w̄_i` for `genGkbSprSolBar`. -/
@[simp, grind =] theorem genGkbSprSolBar_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbSprSolBar A b M N (i + 1) = genGkbSprSolBar A b M N i +
      (givensPhi (genGkbAlpha A b M N) (genGkbBeta A b M N) i /
        givensRho (genGkbAlpha A b M N) (genGkbBeta A b M N) i) • genGkbSprDirBar A b M N i := rfl

/-- Initial search direction `genGkbSprDir A b M N 0 = genGkbV A b M N 0`. -/
@[simp, grind =] theorem genGkbSprDir_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprDir A b M N 0 = genGkbV A b M N 0 := rfl

/-- Step recurrence `w_{i+1} = v_{i+1} - (θ_{i+1} / ρ_i) • w_i` for `genGkbSprDir`. -/
@[simp, grind =] theorem genGkbSprDir_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbSprDir A b M N (i + 1) = genGkbV A b M N (i + 1) -
      (givensTheta (genGkbAlpha A b M N) (genGkbBeta A b M N) (i + 1) /
        givensRho (genGkbAlpha A b M N) (genGkbBeta A b M N) i) • genGkbSprDir A b M N i := rfl

/-- Initial dual search direction `genGkbSprDirBar A b M N 0 = genGkbVBar A b M N 0`. -/
@[simp, grind =] theorem genGkbSprDirBar_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprDirBar A b M N 0 = genGkbVBar A b M N 0 := rfl

/-- Step recurrence `w̄_{i+1} = v̄_{i+1} - (θ_{i+1} / ρ_i) • w̄_i` for `genGkbSprDirBar`. -/
@[simp, grind =] theorem genGkbSprDirBar_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbSprDirBar A b M N (i + 1) = genGkbVBar A b M N (i + 1) -
      (givensTheta (genGkbAlpha A b M N) (genGkbBeta A b M N) (i + 1) /
        givensRho (genGkbAlpha A b M N) (genGkbBeta A b M N) i) • genGkbSprDirBar A b M N i := rfl

/-- Initial residual scalar `genGkbSprPhiBar A b M N 0 = genGkbBeta A b M N 0`. -/
@[simp, grind =] theorem genGkbSprPhiBar_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbSprPhiBar A b M N 0 = genGkbBeta A b M N 0 := rfl

/-- Step recurrence `φ̄_{i+1} = s_i * φ̄_i` for `genGkbSprPhiBar`. -/
@[simp, grind =] theorem genGkbSprPhiBar_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbSprPhiBar A b M N (i + 1) =
      givensS (genGkbAlpha A b M N) (genGkbBeta A b M N) i * genGkbSprPhiBar A b M N i := rfl

/-- Unconditional covariance relation `N *ᵥ genGkbSprSolBar A b M N k = genGkbSprSol A b M N k`. -/
theorem mulVec_genGkbSprSolBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    N *ᵥ genGkbSprSolBar A b M N k = genGkbSprSol A b M N k := by
  rw [genGkbSprSolBar_def, genGkbSprSol_def, mulVec_givensSol]
  congr 1; ext j; exact congr_fun (mulVec_genGkbVBar A b M N j) _

/-- Unconditional covariance relation `N *ᵥ genGkbSprDirBar A b M N i = genGkbSprDir A b M N i`. -/
theorem mulVec_genGkbSprDirBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    N *ᵥ genGkbSprDirBar A b M N i = genGkbSprDir A b M N i := by
  rw [genGkbSprDirBar_def, genGkbSprDir_def, mulVec_givensDir]
  congr 1; ext j; exact congr_fun (mulVec_genGkbVBar A b M N j) _

/-- Matrix-free dual solution identity `genGkbSprSolBar A b M N k = N⁻¹ *ᵥ genGkbSprSol A b M N k`
when `N` is positive definite. -/
theorem genGkbSprSolBar_eq_inv_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (k : ℕ) :
    genGkbSprSolBar A b M N k = N⁻¹ *ᵥ genGkbSprSol A b M N k := by
  rw [genGkbSprSolBar_def, genGkbSprSol_def, mulVec_givensSol]
  congr 1; ext j; exact congr_fun (genGkbVBar_eq A b M hN j) _

/-- Matrix-free dual direction identity `genGkbSprDirBar A b M N i = N⁻¹ *ᵥ genGkbSprDir A b M N i`
when `N` is positive definite. -/
theorem genGkbSprDirBar_eq_inv_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (i : ℕ) :
    genGkbSprDirBar A b M N i = N⁻¹ *ᵥ genGkbSprDir A b M N i := by
  rw [genGkbSprDirBar_def, genGkbSprDir_def, mulVec_givensDir]
  congr 1; ext j; exact congr_fun (genGkbVBar_eq A b M hN j) _

/-- Matrix-free `N⁻¹`-norm identity `√(x_k ⬝ᵥ x̄_k) = weightedVecNorm N⁻¹ x_k` for `N.PosDef`. -/
theorem sqrt_dotProduct_genGkbSprSolBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (k : ℕ) :
    Real.sqrt (genGkbSprSol A b M N k ⬝ᵥ genGkbSprSolBar A b M N k) =
      weightedVecNorm N⁻¹ (genGkbSprSol A b M N k) := by
  rw [genGkbSprSolBar_eq_inv_mulVec A b M hN k, ← weightedInner_def, ← weightedVecNorm_def]

/-- Unified constructive residual isometry on `genGkbVMat A b M N k`: assuming only `β_j ≠ 0` and
`α_j ≠ 0` for `j < k` (covering both `β_k ≠ 0` and lucky breakdown `β_k = 0`), the `M⁻¹`-norm of
`A *ᵥ (V_k *ᵥ y) - b` equals the Euclidean `2`-norm of `B_k *ᵥ y - β_0 • Pi.single 0 1`. -/
theorem weightedVecNorm_genGkbVMat_residual_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    (y : Fin k → ℝ) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
    weightedVecNorm M⁻¹ (A *ᵥ (genGkbVMat A b M N k *ᵥ y) - b) =
      ‖WithLp.toLp 2 (B_k *ᵥ y - genGkbBeta A b M N 0 • Pi.single 0 1)‖ := by
  intro B_k
  let w : Fin (k + 1) → ℝ := B_k *ᵥ y - genGkbBeta A b M N 0 • Pi.single 0 1
  have hres_U : A *ᵥ (genGkbVMat A b M N k *ᵥ y) - b = genGkbUMat A b M N (k + 1) *ᵥ w := by
    have hb_eq : b = genGkbUMat A b M N (k + 1) *ᵥ
        (genGkbBeta A b M N 0 • Pi.single (0 : Fin (k + 1)) (1 : ℝ)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, col_genGkbUMat, Fin.val_zero,
        genGkbBeta_zero_smul_genGkbU A b N hM]
    have hAv : A *ᵥ (genGkbVMat A b M N k *ᵥ y) = genGkbUMat A b M N (k + 1) *ᵥ (B_k *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, mul_genGkbVMat_eq A b N hM, ← Matrix.mulVec_mulVec]
    rw [hAv]
    conv_lhs => rhs; rw [hb_eq]
    exact (Matrix.mulVec_sub (genGkbUMat A b M N (k + 1)) (B_k *ᵥ y)
      (genGkbBeta A b M N 0 • Pi.single (0 : Fin (k + 1)) (1 : ℝ))).symm
  change weightedVecNorm M⁻¹ (A *ᵥ (genGkbVMat A b M N k *ᵥ y) - b) = ‖WithLp.toLp 2 w‖
  by_cases hβk : genGkbBeta A b M N k = 0
  · rcases k with _ | p
    · have hw0 : w = 0 := by
        dsimp only [w]
        have hBy : B_k *ᵥ y = 0 := by ext r; simp [Matrix.mulVec, dotProduct]
        rw [hBy, hβk, zero_smul, sub_zero]
      rw [hres_U, hw0, Matrix.mulVec_zero, weightedVecNorm_zero, WithLp.toLp_zero, norm_zero]
    · have hw_last : w (Fin.last (p + 1)) = 0 := by
        have hsingle : (genGkbBeta A b M N 0 • Pi.single (0 : Fin ((p + 1) + 1)) (1 : ℝ))
            (Fin.last (p + 1)) = 0 := by
          simp
        have hBw : (B_k *ᵥ y) (Fin.last (p + 1)) = 0 := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjp : j = Fin.last p
          · subst hjp
            have hlast_succ : Fin.last (p + 1) = (Fin.last p).succ := Fin.ext rfl
            rw [hlast_succ]
            change genGkbBidiagMat _ _ (Fin.last p).succ (Fin.last p) * y (Fin.last p) = 0
            rw [genGkbBidiagMat_succ_self]; dsimp only [Fin.val_last]; rw [hβk, zero_mul]
          · have hj_lt : j.1 < p := by
              have hj2 := j.2
              have hne : j.1 ≠ p := fun h ↦ hjp (Fin.ext h)
              omega
            change genGkbBidiagMat _ _ (Fin.last (p + 1)) j * y j = 0
            rw [genGkbBidiagMat_apply_of_ne _ _ (by simp; omega) (by simp; omega), zero_mul]
        dsimp only [w]; rw [Pi.sub_apply, hBw, hsingle, sub_zero]
      let wInit : Fin (p + 1) → ℝ := fun i ↦ w i.castSucc
      have hUw : genGkbUMat A b M N ((p + 1) + 1) *ᵥ w =
          genGkbUMat A b M N (p + 1) *ᵥ wInit := by
        ext r
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hw_last, mul_zero, add_zero]
        simp only [Matrix.mulVec, dotProduct, genGkbUMat_apply, Fin.val_castSucc, wInit]
      have hUk_orth : IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (p + 1)) :=
        (range_genGkbUMat_eq_krylovSubspace hM hN hβ
          (fun j hj ↦ hα j (Nat.lt_of_lt_pred hj))).1
      have hnorm_eq : ‖WithLp.toLp 2 wInit‖ = ‖WithLp.toLp 2 w‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_toLp_two_sq_eq_sum w, Fin.sum_univ_castSucc, hw_last, zero_pow two_ne_zero,
          add_zero, norm_toLp_two_sq_eq_sum wInit]
      rw [hres_U, hUw, hUk_orth.weightedVecNorm_mulVec, hnorm_eq]
  · have hβ_le : ∀ j ≤ k, genGkbBeta A b M N j ≠ 0 := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hβ j hlt
      · exact hβk
    exact (isGenGKBBidiag_genGkb hM hN hβ_le hα).spr_residual_isometry y

/-- Equivalence of the constructive Givens update `genGkbSprSol A b M N k` with the Moore–Penrose
pseudoinverse solution `V_k *ᵥ (B_k.pinv *ᵥ (β_0 • e_0))`, the QR backsolve
`V_k *ᵥ (R_k⁻¹ *ᵥ g_k)`, the factored backsolve `(V_k * R̄_k⁻¹) *ᵥ (D_k⁻¹ *ᵥ g_k)`, and the
normal-equation formula `V_k *ᵥ ((B_kᵀ * B_k)⁻¹ *ᵥ (B_kᵀ *ᵥ (β_0 • e_0)))` whenever
`∀ j < k, genGkbAlpha A b M N j ≠ 0`. -/
theorem genGkbSprSol_eq_pinv_and_qr {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    let α := genGkbAlpha A b M N
    let β := genGkbBeta A b M N
    let V_k := genGkbVMat A b M N k
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    genGkbSprSol A b M N k = V_k *ᵥ (B_k.pinv *ᵥ (β 0 • Pi.single 0 1)) ∧
      genGkbSprSol A b M N k =
        V_k *ᵥ ((B_kᵀ * B_k)⁻¹ *ᵥ (B_kᵀ *ᵥ (β 0 • Pi.single 0 1))) ∧
      genGkbSprSol A b M N k =
        V_k *ᵥ ((givensRMat α β k)⁻¹ *ᵥ givensGVec α β k) ∧
      genGkbSprSol A b M N k =
        (V_k * (givensRBarMat α β k)⁻¹) *ᵥ ((givensDMat α β k)⁻¹ *ᵥ givensGVec α β k) := by
  intro α β V_k B_k
  rcases givensSol_eq_mulVec_inv_givensRMat V_k (genGkbV A b M N)
    (col_genGkbVMat A b M N k) hα with ⟨hQR, hFact⟩
  rcases givens_sol_eq_pinv_and_normal (β := β) hα with ⟨hPinv, hNorm⟩
  rw [← genGkbSprSol_def A b M N] at hQR hFact
  exact ⟨by rw [hQR, hPinv], by rw [hQR, hPinv, hNorm], hQR, hFact⟩

/-- Concise Moore–Penrose pseudoinverse formula for `genGkbSprSol A b M N k` when
`∀ j < k, genGkbAlpha A b M N j ≠ 0`. -/
theorem genGkbSprSol_eq_pinv {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    genGkbSprSol A b M N k =
      genGkbVMat A b M N k *ᵥ
        ((genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
          (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))).pinv *ᵥ
            (genGkbBeta A b M N 0 • Pi.single 0 1)) :=
  (genGkbSprSol_eq_pinv_and_qr hα).1

/-- Exact SPR optimality and uniqueness of `genGkbSprSol A b M N k` on
`LinearMap.range (genGkbVMat A b M N k).mulVecLin` whenever `β_j ≠ 0` and `α_j ≠ 0` for all
`j < k` (valid both when `β_k ≠ 0` and at lucky breakdown `β_k = 0`). -/
theorem isSprSolution_genGkbSprSol {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    IsSprSolution A b M N (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
        (genGkbSprSol A b M N k) ∧
      ∀ x : Fin n → ℝ,
        IsSprSolution A b M N (LinearMap.range (genGkbVMat A b M N k).mulVecLin) x →
          x = genGkbSprSol A b M N k := by
  let α := genGkbAlpha A b M N
  let β := genGkbBeta A b M N
  let V_k := genGkbVMat A b M N k
  let y_k := (givensRMat α β k)⁻¹ *ᵥ givensGVec α β k
  have hx_eq : genGkbSprSol A b M N k = V_k *ᵥ y_k := (genGkbSprSol_eq_pinv_and_qr hα).2.2.1
  rcases givens_leastSquares_sol_unique (β := β) hα with ⟨hLS_min, hLS_uniq⟩
  have hset : sprLeastSquaresSet A b M (LinearMap.range V_k.mulVecLin) =
      {genGkbSprSol A b M N k} := by
    ext x
    rw [mem_sprLeastSquaresSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxR, hmin⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases LinearMap.mem_range.mp hxR with ⟨y, rfl⟩
      rw [hx_eq, mulVecLin_apply]
      congr 1
      refine hLS_uniq y fun z ↦ ?_
      have hmin_z := hmin (V_k *ᵥ z) ⟨z, rfl⟩
      dsimp only [V_k, α, β] at hmin_z ⊢
      simpa only [mulVecLin_apply, weightedVecNorm_genGkbVMat_residual_eq hM hN hβ hα] using hmin_z
    · rw [hx, hx_eq]
      refine ⟨⟨y_k, rfl⟩, fun x' hx' ↦ ?_⟩
      rcases LinearMap.mem_range.mp hx' with ⟨z, rfl⟩
      change weightedVecNorm M⁻¹ (A *ᵥ (V_k *ᵥ y_k) - b) ≤
        weightedVecNorm M⁻¹ (A *ᵥ (V_k *ᵥ z) - b)
      rw [weightedVecNorm_genGkbVMat_residual_eq hM hN hβ hα,
        weightedVecNorm_genGkbVMat_residual_eq hM hN hβ hα]
      exact hLS_min z
  refine ⟨?_, fun x hx ↦ Set.mem_singleton_iff.mp (hset ▸ (isSprSolution_iff.mp hx).1)⟩
  rw [isSprSolution_iff, hset]
  exact ⟨Set.mem_singleton _, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]⟩

/-- Exact residual norm update formula `genGkbSprPhiBar A b M N k = ‖A x_k - b‖_{M⁻¹}` whenever
`β_j ≠ 0` and `α_j ≠ 0` for all `j < k` (covering both `β_k ≠ 0` and lucky breakdown `β_k = 0`). -/
theorem genGkbSprPhiBar_eq_weightedVecNorm_residual {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    genGkbSprPhiBar A b M N k =
      weightedVecNorm M⁻¹ (A *ᵥ genGkbSprSol A b M N k - b) := by
  have hx_eq := (genGkbSprSol_eq_pinv_and_qr (M := M) (N := N) hα).2.2.1
  rw [hx_eq, weightedVecNorm_genGkbVMat_residual_eq hM hN hβ hα, genGkbSprPhiBar_def]
  exact (norm_genGkbBidiagMat_residual_eq_givensPhiBar hα
    (genGkbBeta_nonneg A b M N 0) (fun i _ ↦ genGkbBeta_nonneg A b M N (i + 1))).symm

/-- Whenever `genGkbBeta A b M N k = 0`, the Givens residual scalar `genGkbSprPhiBar A b M N k`
vanishes unconditionally. -/
theorem genGkbSprPhiBar_eq_zero_of_beta_eq_zero {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hβk : genGkbBeta A b M N k = 0) : genGkbSprPhiBar A b M N k = 0 := by
  cases k with
  | zero => simpa using hβk
  | succ p => rw [genGkbSprPhiBar_succ, givensS_def, hβk, zero_div, zero_mul]

/-- Lucky breakdown theorem: if `β_j ≠ 0` and `α_j ≠ 0` for `j < k` and `genGkbBeta A b M N k = 0`,
then `genGkbSprPhiBar A b M N k = 0` and `genGkbSprSol A b M N k` solves `A *ᵥ x_k = b` exactly. -/
theorem genGkbSprSol_lucky_breakdown {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    (hβk : genGkbBeta A b M N k = 0) :
    genGkbSprPhiBar A b M N k = 0 ∧ A *ᵥ genGkbSprSol A b M N k = b := by
  have hphi0 := genGkbSprPhiBar_eq_zero_of_beta_eq_zero hβk
  have hnorm0 : weightedVecNorm M⁻¹ (A *ᵥ genGkbSprSol A b M N k - b) = 0 := by
    rw [← genGkbSprPhiBar_eq_weightedVecNorm_residual hM hN hβ hα, hphi0]
  exact ⟨hphi0, sub_eq_zero.mp ((weightedVecNorm_eq_zero_iff hM.inv).mp hnorm0)⟩

/-! ### 2. Whitening, Expected Noise Norm, and Early Stopping Rules -/

/-- Whitened linear observation equation `L_M *ᵥ (A *ᵥ x + ε) = (L_M * A) *ᵥ x + L_M *ᵥ ε`. -/
theorem whitened_obs_eq {m n : ℕ} (L_M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (ε : Fin m → ℝ) :
    L_M *ᵥ (A *ᵥ x + ε) = (L_M * A) *ᵥ x + L_M *ᵥ ε := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Whitened Euclidean residual norm identity
`‖WithLp.toLp 2 ((L_M * A) *ᵥ x - L_M *ᵥ b)‖ = weightedVecNorm M⁻¹ (A *ᵥ x - b)` under
`M⁻¹ = L_Mᵀ * L_M`. -/
theorem whitened_residual_norm_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M L_M : Matrix (Fin m) (Fin m) ℝ} (hLM : M⁻¹ = L_Mᵀ * L_M) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((L_M * A) *ᵥ x - L_M *ᵥ b)‖ = weightedVecNorm M⁻¹ (A *ᵥ x - b) := by
  rw [hLM, weightedVecNorm_transpose_mul_self, Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- Algebraic whitening covariance trace `Matrix.trace (L_M * M * L_Mᵀ) = m` for `M.PosDef` and
`M⁻¹ = L_Mᵀ * L_M`. -/
theorem trace_whitened_cov_eq {m : ℕ} {M L_M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) :
    Matrix.trace (L_M * M * L_Mᵀ) = (m : ℝ) := by
  rw [mul_self_mul_transpose_of_inv_eq_transpose_mul_self hM hLM, Matrix.trace_one,
    Fintype.card_fin]

private lemma integrable_whitened_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    (L_M : Matrix (Fin m) (Fin m) ℝ) {ε : Ω → Fin m → ℝ}
    (hInt : ∀ i j : Fin m, Integrable (fun ω ↦ ε ω i * ε ω j) μ) (i j : Fin m) :
    Integrable (fun ω ↦ (L_M *ᵥ ε ω) i * (L_M *ᵥ ε ω) j) μ := by
  have hexp : (fun ω ↦ (L_M *ᵥ ε ω) i * (L_M *ᵥ ε ω) j) =
      fun ω ↦ ∑ p : Fin m, ∑ q : Fin m, (L_M i p * L_M j q) * (ε ω p * ε ω q) := by
    ext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ (hInt p q).const_mul _

/-- Measure-theoretic whitening covariance theorem: for any random noise vector `ε : Ω → Fin m → ℝ`
with integrable second moments `(∫ ω, ε ω i * ε ω j ∂μ) = M i j` under `M.PosDef` and
`M⁻¹ = L_Mᵀ * L_M`, the whitened vector `εBar ω := L_M *ᵥ ε ω` has integrable second moments equal
to the identity matrix `(1 : Matrix (Fin m) (Fin m) ℝ) i j`. -/
theorem integral_whitened_noise_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {M L_M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    {ε : Ω → Fin m → ℝ}
    (hInt : ∀ i j : Fin m, Integrable (fun ω ↦ ε ω i * ε ω j) μ)
    (hCov : ∀ i j : Fin m, (∫ ω, ε ω i * ε ω j ∂μ) = M i j) (i j : Fin m) :
    (∫ ω, (L_M *ᵥ ε ω) i * (L_M *ᵥ ε ω) j ∂μ) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  have hexp : (fun ω ↦ (L_M *ᵥ ε ω) i * (L_M *ᵥ ε ω) j) =
      fun ω ↦ ∑ p : Fin m, ∑ q : Fin m, (L_M i p * L_M j q) * (ε ω p * ε ω q) := by
    ext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ (hInt p q).const_mul _]
  have hsum : (∑ p : Fin m, ∫ ω, ∑ q : Fin m, (L_M i p * L_M j q) * (ε ω p * ε ω q) ∂μ) =
      (L_M * M * L_Mᵀ) i j := by
    calc (∑ p : Fin m, ∫ ω, ∑ q : Fin m, (L_M i p * L_M j q) * (ε ω p * ε ω q) ∂μ)
        = ∑ p : Fin m, ∑ q : Fin m, (L_M i p * L_M j q) * (∫ ω, ε ω p * ε ω q ∂μ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [integral_finsetSum _ fun q _ ↦ (hInt p q).const_mul _]
          exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
      _ = ∑ p : Fin m, ∑ q : Fin m, L_M i p * M p q * L_Mᵀ q j := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hCov p q, Matrix.transpose_apply]; ring
      _ = (L_M * M * L_Mᵀ) i j := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_comm
  rw [hsum, mul_self_mul_transpose_of_inv_eq_transpose_mul_self hM hLM]

/-- Full expected whitened-noise trace identity chain:
`𝔼[‖ε̄‖₂²] = 𝔼[trace(ε̄ᵀ ε̄)] = 𝔼[trace(ε̄ ε̄ᵀ)] = trace(𝔼[ε̄ ε̄ᵀ]) = trace(I) = m`. -/
theorem integral_whitened_noise_norm_sq_chain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {M L_M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    {ε : Ω → Fin m → ℝ}
    (hInt : ∀ i j : Fin m, Integrable (fun ω ↦ ε ω i * ε ω j) μ)
    (hCov : ∀ i j : Fin m, (∫ ω, ε ω i * ε ω j ∂μ) = M i j) :
    let εBar := fun ω ↦ L_M *ᵥ ε ω
    let colMat := fun ω ↦ Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ εBar ω i
    (∫ ω, ‖WithLp.toLp 2 (εBar ω)‖ ^ 2 ∂μ) =
        (∫ ω, Matrix.trace ((colMat ω)ᵀ * colMat ω) ∂μ) ∧
      (∫ ω, Matrix.trace ((colMat ω)ᵀ * colMat ω) ∂μ) =
        (∫ ω, Matrix.trace (Matrix.vecMulVec (εBar ω) (εBar ω)) ∂μ) ∧
      (∫ ω, Matrix.trace (Matrix.vecMulVec (εBar ω) (εBar ω)) ∂μ) =
        Matrix.trace (Matrix.of fun i j : Fin m ↦ ∫ ω, εBar ω i * εBar ω j ∂μ) ∧
      Matrix.trace (Matrix.of fun i j : Fin m ↦ ∫ ω, εBar ω i * εBar ω j ∂μ) =
        Matrix.trace (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      Matrix.trace (1 : Matrix (Fin m) (Fin m) ℝ) = (m : ℝ) := by
  intro εBar colMat
  have hpt1 : ∀ ω, ‖WithLp.toLp 2 (εBar ω)‖ ^ 2 = Matrix.trace ((colMat ω)ᵀ * colMat ω) := by
    intro ω
    rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply,
      norm_toLp_two_sq_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [colMat, sq]
  have hpt2 : ∀ ω, Matrix.trace ((colMat ω)ᵀ * colMat ω) =
      Matrix.trace (Matrix.vecMulVec (εBar ω) (εBar ω)) := by
    intro ω
    rw [← hpt1 ω, norm_toLp_two_sq_eq_sum, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vecMulVec_apply, sq]
  have h3 : (∫ ω, Matrix.trace (Matrix.vecMulVec (εBar ω) (εBar ω)) ∂μ) =
      Matrix.trace (Matrix.of fun i j : Fin m ↦ ∫ ω, εBar ω i * εBar ω j ∂μ) := by
    have htr : (fun ω ↦ Matrix.trace (Matrix.vecMulVec (εBar ω) (εBar ω))) =
        fun ω ↦ ∑ i : Fin m, εBar ω i * εBar ω i := by
      ext ω; simp [Matrix.trace, Matrix.vecMulVec_apply]
    rw [htr, integral_finsetSum _ fun i _ ↦ integrable_whitened_prod L_M hInt i i]
    rfl
  have h4 : Matrix.of (fun i j : Fin m ↦ ∫ ω, εBar ω i * εBar ω j ∂μ) = 1 := by
    ext i j; exact integral_whitened_noise_cov hM hLM hInt hCov i j
  exact ⟨integral_congr_ae (Filter.Eventually.of_forall hpt1),
    integral_congr_ae (Filter.Eventually.of_forall hpt2), h3, congr_arg Matrix.trace h4,
    by rw [Matrix.trace_one, Fintype.card_fin]⟩

/-- Expected squared Euclidean `2`-norm of whitened noise: `(∫ ω, ‖WithLp.toLp 2 (L_M *ᵥ ε ω)‖ ^ 2
∂μ) = m` for any random noise vector `ε` with integrable covariance `M` (`M.PosDef`,
`M⁻¹ = L_Mᵀ * L_M`). -/
theorem integral_whitened_noise_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {M L_M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    {ε : Ω → Fin m → ℝ}
    (hInt : ∀ i j : Fin m, Integrable (fun ω ↦ ε ω i * ε ω j) μ)
    (hCov : ∀ i j : Fin m, (∫ ω, ε ω i * ε ω j ∂μ) = M i j) :
    (∫ ω, ‖WithLp.toLp 2 (L_M *ᵥ ε ω)‖ ^ 2 ∂μ) = (m : ℝ) := by
  rcases integral_whitened_noise_norm_sq_chain hM hLM hInt hCov with ⟨h1, h2, h3, h4, h5⟩
  exact (((h1.trans h2).trans h3).trans h4).trans h5

/-- Unwhitened expected squared Euclidean `2`-norm identity: for any random noise vector `ε` with
integrable second moments `(∫ ω, ε ω i * ε ω j ∂μ) = M i j`,
`(∫ ω, ‖WithLp.toLp 2 (ε ω)‖ ^ 2 ∂μ) = Matrix.trace M`. -/
theorem integral_noise_norm_sq_eq_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {ε : Ω → Fin m → ℝ}
    (hInt : ∀ i j : Fin m, Integrable (fun ω ↦ ε ω i * ε ω j) μ)
    (hCov : ∀ i j : Fin m, (∫ ω, ε ω i * ε ω j ∂μ) = M i j) :
    (∫ ω, ‖WithLp.toLp 2 (ε ω)‖ ^ 2 ∂μ) = Matrix.trace M := by
  have hexp : (fun ω ↦ ‖WithLp.toLp 2 (ε ω)‖ ^ 2) = fun ω ↦ ∑ i : Fin m, ε ω i * ε ω i := by
    ext ω; rw [norm_toLp_two_sq_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ sq (ε ω i)
  rw [hexp, integral_finsetSum _ fun i _ ↦ hInt i i]
  exact Finset.sum_congr rfl fun i _ ↦ hCov i i

/-- Isotropic Gaussian white-noise specialization `M = (σ ^ 2) • 1`:
`(∫ ω, ‖WithLp.toLp 2 (ε ω)‖ ^ 2 ∂μ) = m * σ ^ 2` (and root-mean-square `√m * σ` for `0 ≤ σ`). -/
theorem integral_white_noise_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {σ : ℝ} {ε : Ω → Fin m → ℝ}
    (hInt : ∀ i j : Fin m, Integrable (fun ω ↦ ε ω i * ε ω j) μ)
    (hCov : ∀ i j : Fin m,
      (∫ ω, ε ω i * ε ω j ∂μ) = ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j) :
    (∫ ω, ‖WithLp.toLp 2 (ε ω)‖ ^ 2 ∂μ) = (m : ℝ) * σ ^ 2 := by
  rw [integral_noise_norm_sq_eq_trace hInt hCov, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Diagonal non-white covariance specialization `M = Matrix.diagonal (γ • d)`:
`(∫ ω, ‖WithLp.toLp 2 (ε ω)‖ ^ 2 ∂μ) = γ * ∑ i, d i`. -/
theorem integral_diag_noise_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    {γ : ℝ} {d : Fin m → ℝ} {ε : Ω → Fin m → ℝ}
    (hInt : ∀ i j : Fin m, Integrable (fun ω ↦ ε ω i * ε ω j) μ)
    (hCov : ∀ i j : Fin m, (∫ ω, ε ω i * ε ω j ∂μ) = Matrix.diagonal (γ • d) i j) :
    (∫ ω, ‖WithLp.toLp 2 (ε ω)‖ ^ 2 ∂μ) = γ * ∑ i : Fin m, d i := by
  rw [integral_noise_norm_sq_eq_trace hInt hCov]
  simp [Matrix.trace, Finset.mul_sum]

/-- Unconditional nonnegativity `0 ≤ genGkbSprPhiBar A b M N k`. -/
theorem genGkbSprPhiBar_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    0 ≤ genGkbSprPhiBar A b M N k :=
  givensPhiBar_nonneg (genGkbAlpha A b M N) (genGkbBeta_nonneg A b M N 0)
    fun i _ ↦ genGkbBeta_nonneg A b M N (i + 1)

/-- Unconditional step-to-step residual decrease
`genGkbSprPhiBar A b M N (k + 1) ≤ genGkbSprPhiBar A b M N k`. -/
theorem genGkbSprPhiBar_succ_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    genGkbSprPhiBar A b M N (k + 1) ≤ genGkbSprPhiBar A b M N k :=
  givensPhiBar_succ_le (genGkbAlpha A b M N) (genGkbBeta_nonneg A b M N 0)
    (fun j _ ↦ genGkbBeta_nonneg A b M N (j + 1)) (Nat.lt_succ_self k)

/-- Global monotonicity (`Antitone`) of `genGkbSprPhiBar A b M N`. -/
theorem antitone_genGkbSprPhiBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    Antitone (genGkbSprPhiBar A b M N) :=
  antitone_nat_of_succ_le (genGkbSprPhiBar_succ_le A b M N)

/-- Variational residual monotonicity for SPR over nested subspaces: whenever `S₁ ≤ S₂`,
`IsSprSolution A b M N S₁ x₁`, and `IsSprSolution A b M N S₂ x₂`,
`weightedVecNorm M⁻¹ (A *ᵥ x₂ - b) ≤ weightedVecNorm M⁻¹ (A *ᵥ x₁ - b)`. -/
theorem weightedVecNorm_residual_le_of_isSprSolution_mono {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {S₁ S₂ : Submodule ℝ (Fin n → ℝ)} (hS : S₁ ≤ S₂)
    {x₁ x₂ : Fin n → ℝ} (hx₁ : IsSprSolution A b M N S₁ x₁)
    (hx₂ : IsSprSolution A b M N S₂ x₂) :
    weightedVecNorm M⁻¹ (A *ᵥ x₂ - b) ≤ weightedVecNorm M⁻¹ (A *ᵥ x₁ - b) := by
  have hx₁_mem : x₁ ∈ S₂ := hS (mem_sprLeastSquaresSet_iff.mp (isSprSolution_iff.mp hx₁).1).1
  exact (mem_sprLeastSquaresSet_iff.mp (isSprSolution_iff.mp hx₂).1).2 x₁ hx₁_mem

/-- Nested subspace inclusion for consecutive `gen-GKB` right basis matrices:
`range (genGkbVMat A b M N k).mulVecLin ≤ range (genGkbVMat A b M N (k + 1)).mulVecLin`. -/
theorem range_genGkbVMat_le_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    LinearMap.range (genGkbVMat A b M N k).mulVecLin ≤
      LinearMap.range (genGkbVMat A b M N (k + 1)).mulVecLin := by
  rintro _ ⟨y, rfl⟩
  refine ⟨@Fin.snoc k (fun _ ↦ ℝ) y 0, ?_⟩
  ext r
  rw [mulVecLin_apply, mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [Matrix.mulVec, dotProduct]

/-- Discrepancy principle early stopping predicate `φ̄_k ≤ τ √m` for `genGKB_SPR`. -/
def discrepancyRule {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (k : ℕ) : Prop :=
  genGkbSprPhiBar A b M N k ≤ τ * Real.sqrt m

/-- Definitional unfolding of `discrepancyRule`. -/
theorem discrepancyRule_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (k : ℕ) :
    discrepancyRule A b M N τ k ↔ genGkbSprPhiBar A b M N k ≤ τ * Real.sqrt m := Iff.rfl

/-- Equivalence characterization of `discrepancyRule`. -/
@[simp, grind =] theorem discrepancyRule_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {τ : ℝ} {k : ℕ} :
    discrepancyRule A b M N τ k ↔ genGkbSprPhiBar A b M N k ≤ τ * Real.sqrt m := Iff.rfl

/-- Upward persistence of `discrepancyRule`: if `k₁ ≤ k₂` and `discrepancyRule A b M N τ k₁` holds,
then `discrepancyRule A b M N τ k₂` holds. -/
theorem discrepancyRule_mono {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : discrepancyRule A b M N τ k₁) : discrepancyRule A b M N τ k₂ :=
  (antitone_genGkbSprPhiBar A b M N hk).trans h

/-- At any exact-termination index where `genGkbSprPhiBar A b M N k = 0` (such as lucky breakdown
`genGkbBeta A b M N k = 0`) and `0 ≤ τ`, `discrepancyRule A b M N τ k` holds. -/
theorem discrepancyRule_of_phiBar_eq_zero {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hphi : genGkbSprPhiBar A b M N k = 0) (hτ : 0 ≤ τ) :
    discrepancyRule A b M N τ k := by
  rw [discrepancyRule_iff, hphi]
  exact mul_nonneg hτ (Real.sqrt_nonneg _)

/-- Final regularized solution output `x_{k₁}` returned by `genGKB_SPR` upon stopping at iteration
`k₁`. -/
noncomputable def genGkbSprStopOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k₁ : ℕ) : Fin n → ℝ :=
  genGkbSprSol A b M N k₁

/-- Definitional unfolding of `genGkbSprStopOutput`. -/
theorem genGkbSprStopOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k₁ : ℕ) :
    genGkbSprStopOutput A b M N k₁ = genGkbSprSol A b M N k₁ := rfl

/-- Evaluation unfolding of `genGkbSprStopOutput`. -/
@[simp, grind =] theorem genGkbSprStopOutput_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k₁ : ℕ) :
    genGkbSprStopOutput A b M N k₁ = genGkbSprSol A b M N k₁ := rfl

/-- First iteration index `Nat.find h` at which the discrepancy principle `discrepancyRule` is
satisfied, given `h : ∃ k, discrepancyRule A b M N τ k`. -/
noncomputable def discrepancyStopIndex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (h : ∃ k, discrepancyRule A b M N τ k) : ℕ := by
  classical exact Nat.find h

/-- `discrepancyStopIndex` satisfies `discrepancyRule` and is strictly minimal among all indices
satisfying `discrepancyRule`. -/
theorem discrepancyStopIndex_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (h : ∃ k, discrepancyRule A b M N τ k) :
    discrepancyRule A b M N τ (discrepancyStopIndex A b M N τ h) ∧
      ∀ j < discrepancyStopIndex A b M N τ h, ¬ discrepancyRule A b M N τ j := by
  classical
  change discrepancyRule A b M N τ (Nat.find h) ∧ ∀ j < Nat.find h, ¬ discrepancyRule A b M N τ j
  exact ⟨Nat.find_spec h, fun j hj ↦ Nat.find_min h hj⟩

/-- Existence of a unique least discrepancy-principle stopping index whenever `discrepancyRule` is
attained (for instance whenever `genGkbSprPhiBar A b M N k = 0` at termination with `0 ≤ τ`). -/
theorem exists_least_discrepancyRule {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (h : ∃ k, discrepancyRule A b M N τ k) :
    ∃! k₁ : ℕ, discrepancyRule A b M N τ k₁ ∧ ∀ j < k₁, ¬ discrepancyRule A b M N τ j := by
  refine ⟨discrepancyStopIndex A b M N τ h, discrepancyStopIndex_spec A b M N τ h, ?_⟩
  rintro k₂ ⟨hk₂, hmin₂⟩
  rcases discrepancyStopIndex_spec A b M N τ h with ⟨hk₁, hmin₁⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin₁ k₂ hlt hk₂
  · exact hmin₂ _ hgt hk₁

/-- Log-log L-curve point `(log ‖A x_k - b‖_{M⁻¹}, log ‖x_k‖_{N⁻¹})` at iteration `k` of
`genGKB_SPR`. -/
noncomputable def sprLCurvePoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ × ℝ :=
  (Real.log (weightedVecNorm M⁻¹ (A *ᵥ genGkbSprSol A b M N k - b)),
    Real.log (weightedVecNorm N⁻¹ (genGkbSprSol A b M N k)))

/-- Definitional unfolding of `sprLCurvePoint`. -/
theorem sprLCurvePoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    sprLCurvePoint A b M N k =
      (Real.log (weightedVecNorm M⁻¹ (A *ᵥ genGkbSprSol A b M N k - b)),
        Real.log (weightedVecNorm N⁻¹ (genGkbSprSol A b M N k))) := rfl

/-- First coordinate of `sprLCurvePoint`. -/
@[simp, grind =] theorem sprLCurvePoint_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (sprLCurvePoint A b M N k).1 =
      Real.log (weightedVecNorm M⁻¹ (A *ᵥ genGkbSprSol A b M N k - b)) := rfl

/-- Second coordinate of `sprLCurvePoint`. -/
@[simp, grind =] theorem sprLCurvePoint_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (sprLCurvePoint A b M N k).2 =
      Real.log (weightedVecNorm N⁻¹ (genGkbSprSol A b M N k)) := rfl

/-- Matrix-free Givens formula for `sprLCurvePoint`:
`(log φ̄_k, log √(x_k ⬝ᵥ x̄_k)) = sprLCurvePoint A b M N k` when `β_j, α_j ≠ 0` for `j < k`. -/
theorem sprLCurvePoint_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    (Real.log (genGkbSprPhiBar A b M N k),
      Real.log (Real.sqrt (genGkbSprSol A b M N k ⬝ᵥ genGkbSprSolBar A b M N k))) =
      sprLCurvePoint A b M N k := by
  rw [sprLCurvePoint_def, genGkbSprPhiBar_eq_weightedVecNorm_residual hM hN hβ hα,
    sqrt_dotProduct_genGkbSprSolBar A b M hN k]

/-- Strict positivity guard `0 < genGkbSprPhiBar A b M N k` (ensuring `Real.log` in the first
coordinate of `sprLCurvePoint` is evaluated on `(0, ∞)`) whenever `β_j ≠ 0` (`j ≤ k`) and
`α_j ≠ 0` (`j < k`). -/
theorem genGkbSprPhiBar_pos {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hβ : ∀ j ≤ k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    0 < genGkbSprPhiBar A b M N k := by
  induction k with
  | zero =>
    rw [genGkbSprPhiBar_zero]
    exact lt_of_le_of_ne (genGkbBeta_nonneg A b M N 0) (hβ 0 le_rfl).symm
  | succ i ih =>
    rw [genGkbSprPhiBar_succ, givensS_def]
    have hβ_succ : 0 < genGkbBeta A b M N (i + 1) :=
      lt_of_le_of_ne (genGkbBeta_nonneg A b M N (i + 1)) (hβ (i + 1) le_rfl).symm
    have hrho : 0 < givensRho (genGkbAlpha A b M N) (genGkbBeta A b M N) i :=
      givensRho_pos (genGkbBeta A b M N) hα (Nat.lt_succ_self i)
    exact mul_pos (div_pos hβ_succ hrho)
      (ih (fun j hj ↦ hβ j (Nat.le_succ_of_le hj)) (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj)))

/-- Strict positivity guard `0 < weightedVecNorm N⁻¹ (genGkbSprSol A b M N k)` (ensuring `Real.log`
in the second coordinate of `sprLCurvePoint` is evaluated on `(0, ∞)`) for every `0 < k` under
non-breakdown `β_j, α_j ≠ 0` (`j < k`). -/
theorem weightedVecNorm_genGkbSprSol_pos {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hk : 0 < k)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    0 < weightedVecNorm N⁻¹ (genGkbSprSol A b M N k) := by
  refine weightedVecNorm_pos hN.inv fun hx0 ↦ ?_
  have hx_eq := (genGkbSprSol_eq_pinv_and_qr (M := M) (N := N) hα).2.1
  rw [hx0] at hx_eq
  have hV_orth := isWeightedOrthonormal_genGkbVMat hM hN hβ hα
  have hy0 : ((genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)))ᵀ *
      genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
        (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)))⁻¹ *ᵥ
      ((genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
        (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)))ᵀ *ᵥ
        (genGkbBeta A b M N 0 • Pi.single 0 1)) = 0 :=
    hV_orth.mulVec_injective (hx_eq.symm.trans (Matrix.mulVec_zero _).symm)
  let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
    (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
  have hdet : IsUnit (B_kᵀ * B_k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_transpose_genGkbBidiagMat_mul_self fun j ↦ hα j.1 j.2)
  have hrhs0 : B_kᵀ *ᵥ (genGkbBeta A b M N 0 • Pi.single 0 1) = 0 := by
    calc B_kᵀ *ᵥ (genGkbBeta A b M N 0 • Pi.single 0 1)
        = (B_kᵀ * B_k) *ᵥ ((B_kᵀ * B_k)⁻¹ *ᵥ
            (B_kᵀ *ᵥ (genGkbBeta A b M N 0 • Pi.single 0 1))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  rw [transpose_genGkbBidiagMat_mulVec_smul_single_zero _ _ _ hk] at hrhs0
  have h0 := congr_fun hrhs0 ⟨0, hk⟩
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h0
  exact mul_ne_zero (hβ 0 hk) (hα 0 hk) h0

/-- Generalized cross-validation solution operator `A_k⁺ = V * B_k⁺ * Uᵀ * M⁻¹ * L_M⁻¹` mapping the
whitened right-hand side `L_M *ᵥ b` to the `k`-th regularized SPR iterate `x_k`. -/
noncomputable def sprGcvOperator {m n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ)
    (B_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (U : Matrix (Fin m) (Fin (k + 1)) ℝ)
    (M L_M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  V * B_k.pinv * Uᵀ * M⁻¹ * L_M⁻¹

/-- Definitional unfolding of `sprGcvOperator`. -/
theorem sprGcvOperator_def {m n k : ℕ} (V : Matrix (Fin n) (Fin k) ℝ)
    (B_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (U : Matrix (Fin m) (Fin (k + 1)) ℝ)
    (M L_M : Matrix (Fin m) (Fin m) ℝ) :
    sprGcvOperator V B_k U M L_M = V * B_k.pinv * Uᵀ * M⁻¹ * L_M⁻¹ := rfl

/-- Generalized cross-validation functional `‖A x_k - b‖_{M⁻¹}² / (trace(I - L_M A A_k⁺))²` for
the whitened inverse problem. -/
noncomputable def sprGcvFunctional {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M L_M : Matrix (Fin m) (Fin m) ℝ) (x_k : Fin n → ℝ)
    (A_k_dag : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  weightedVecNorm M⁻¹ (A *ᵥ x_k - b) ^ 2 / (Matrix.trace (1 - L_M * A * A_k_dag)) ^ 2

/-- Definitional unfolding of `sprGcvFunctional`. -/
theorem sprGcvFunctional_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M L_M : Matrix (Fin m) (Fin m) ℝ) (x_k : Fin n → ℝ)
    (A_k_dag : Matrix (Fin n) (Fin m) ℝ) :
    sprGcvFunctional A b M L_M x_k A_k_dag =
      weightedVecNorm M⁻¹ (A *ᵥ x_k - b) ^ 2 / (Matrix.trace (1 - L_M * A * A_k_dag)) ^ 2 := rfl

/-- Equivalence of `sprGcvFunctional` with the whitened Euclidean `2`-norm expression
`‖(L_M * A) *ᵥ x_k - L_M *ᵥ b‖₂² / (trace(I - L_M A A_k⁺))²` under `M⁻¹ = L_Mᵀ * L_M`. -/
theorem sprGcvFunctional_eq_whitened {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M L_M : Matrix (Fin m) (Fin m) ℝ} (hLM : M⁻¹ = L_Mᵀ * L_M) (x_k : Fin n → ℝ)
    (A_k_dag : Matrix (Fin n) (Fin m) ℝ) :
    sprGcvFunctional A b M L_M x_k A_k_dag =
      ‖WithLp.toLp 2 ((L_M * A) *ᵥ x_k - L_M *ᵥ b)‖ ^ 2 /
        (Matrix.trace (1 - L_M * A * A_k_dag)) ^ 2 := by
  rw [sprGcvFunctional_def, whitened_residual_norm_eq A b hLM x_k]

/-- Scalar generalized cross-validation score `φ̄_k² / (m - k)²` of `genGKB_SPR` at step `k`. -/
noncomputable def sprGcvScore {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  genGkbSprPhiBar A b M N k ^ 2 / ((m : ℝ) - (k : ℝ)) ^ 2

/-- Definitional unfolding of `sprGcvScore`. -/
theorem sprGcvScore_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    sprGcvScore A b M N k = genGkbSprPhiBar A b M N k ^ 2 / ((m : ℝ) - (k : ℝ)) ^ 2 := rfl

/-- For any `IsGenGKBBidiag` with `M.PosDef` and `M⁻¹ = L_Mᵀ * L_M`, `sprGcvOperator` maps the
whitened right-hand side `L_M *ᵥ b` to
`V *ᵥ ((genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1))`. -/
theorem IsGenGKBBidiag.sprGcvOperator_mulVec_whitened {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M L_M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext)
    (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) :
    sprGcvOperator V (genGkbBidiagMat α βSub) U M L_M *ᵥ (L_M *ᵥ b) =
      V *ᵥ ((genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1)) := by
  have hL_det : IsUnit L_M.det :=
    (Matrix.isUnit_iff_isUnit_det L_M).mp (isUnit_of_inv_eq_transpose_mul_self hM hLM)
  calc sprGcvOperator V (genGkbBidiagMat α βSub) U M L_M *ᵥ (L_M *ᵥ b)
      = (V * (genGkbBidiagMat α βSub).pinv * (Uᵀ * M⁻¹) * (L_M⁻¹ * L_M)) *ᵥ b := by
        rw [sprGcvOperator_def, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    _ = (V * (genGkbBidiagMat α βSub).pinv) *ᵥ ((Uᵀ * M⁻¹) *ᵥ b) := by
        rw [Matrix.nonsing_inv_mul L_M hL_det, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = V *ᵥ ((genGkbBidiagMat α βSub).pinv *ᵥ (β₁ • Pi.single 0 1)) := by
        rw [hGKB.transpose_mul_inv_mulVec_eq, Matrix.mulVec_mulVec]

/-- Influence-matrix trace reduction `Matrix.trace (L_M * A * sprGcvOperator ...) = k` for any
`IsGenGKBBidiag` with `M.PosDef`, `M⁻¹ = L_Mᵀ * L_M`, and `∀ j : Fin k, α j ≠ 0`. -/
theorem IsGenGKBBidiag.trace_mul_sprGcvOperator {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M L_M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext)
    (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hα : ∀ j : Fin k, α j ≠ 0) :
    Matrix.trace (L_M * A * sprGcvOperator V (genGkbBidiagMat α βSub) U M L_M) = (k : ℝ) := by
  let B_k := genGkbBidiagMat α βSub
  have hL_det : IsUnit L_M.det :=
    (Matrix.isUnit_iff_isUnit_det L_M).mp (isUnit_of_inv_eq_transpose_mul_self hM hLM)
  have hpinv_B : B_k.pinv * B_k = 1 := by
    have hpinv_eq : B_k.pinv = (B_kᵀ * B_k)⁻¹ * B_kᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.pinv_eq_of_mulVec_injective (mulVec_genGkbBidiagMat_injective hα)
    have hBtB_det : IsUnit (B_kᵀ * B_k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_genGkbBidiagMat_mul_self hα)
    rw [hpinv_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBtB_det]
  calc Matrix.trace (L_M * A * sprGcvOperator V B_k U M L_M)
      = Matrix.trace ((L_M * (A * V) * B_k.pinv * Uᵀ * M⁻¹) * L_M⁻¹) := by
        rw [sprGcvOperator_def]; congr 1; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (L_M⁻¹ * (L_M * (A * V) * B_k.pinv * Uᵀ * M⁻¹)) :=
        Matrix.trace_mul_comm _ L_M⁻¹
    _ = Matrix.trace ((L_M⁻¹ * L_M) * (A * V) * B_k.pinv * Uᵀ * M⁻¹) := by
        congr 1; simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((U * (B_k * B_k.pinv)) * (Uᵀ * M⁻¹)) := by
        rw [Matrix.nonsing_inv_mul L_M hL_det, Matrix.one_mul, hGKB.hGKB2]
        congr 1; dsimp only [B_k]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Uᵀ * M⁻¹) * (U * (B_k * B_k.pinv))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Uᵀ * M⁻¹ * U) * (B_k * B_k.pinv)) := by
        congr 1; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (B_k * B_k.pinv) := by
        rw [isWeightedOrthonormal_iff.mp hGKB.hU_orth, Matrix.one_mul]
    _ = Matrix.trace (B_k.pinv * B_k) := Matrix.trace_mul_comm B_k B_k.pinv
    _ = (k : ℝ) := by rw [hpinv_B, Matrix.trace_one, Fintype.card_fin]

/-- Residual degrees-of-freedom trace `Matrix.trace (1 - L_M * A * sprGcvOperator ...) = m - k`
for any `IsGenGKBBidiag` with `M.PosDef`, `M⁻¹ = L_Mᵀ * L_M`, and `∀ j : Fin k, α j ≠ 0`. -/
theorem IsGenGKBBidiag.trace_one_sub_mul_sprGcvOperator {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M L_M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext)
    (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hα : ∀ j : Fin k, α j ≠ 0) :
    Matrix.trace (1 - L_M * A * sprGcvOperator V (genGkbBidiagMat α βSub) U M L_M) =
      (m : ℝ) - (k : ℝ) := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    hGKB.trace_mul_sprGcvOperator hM hLM hα]

private lemma sub_cast_sq_pos_of_lt {m k : ℕ} (hk : k < m) : 0 < ((m : ℝ) - (k : ℝ)) ^ 2 :=
  sq_pos_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hk))

/-- Constructive GCV theorem for `genGKB_SPR`: when `M.PosDef`, `N.PosDef`, `M⁻¹ = L_Mᵀ * L_M`,
`∀ j ≤ k, genGkbBeta A b M N j ≠ 0`, and `∀ j < k, genGkbAlpha A b M N j ≠ 0`, `sprGcvOperator`
maps `L_M *ᵥ b` to `genGkbSprSol A b M N k` and `sprGcvFunctional` reduces to
`sprGcvScore A b M N k = genGkbSprPhiBar A b M N k ^ 2 / (m - k) ^ 2`. -/
theorem sprGcvFunctional_eq_sprGcvScore {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M L_M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (hβ : ∀ j ≤ k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
    let A_k_dag := sprGcvOperator (genGkbVMat A b M N k) B_k (genGkbUMat A b M N (k + 1)) M L_M
    A_k_dag *ᵥ (L_M *ᵥ b) = genGkbSprSol A b M N k ∧
      sprGcvFunctional A b M L_M (genGkbSprSol A b M N k) A_k_dag =
        sprGcvScore A b M N k := by
  intro B_k A_k_dag
  have hGKB := isGenGKBBidiag_genGkb hM hN hβ hα
  have hmap : A_k_dag *ᵥ (L_M *ᵥ b) = genGkbSprSol A b M N k := by
    rw [hGKB.sprGcvOperator_mulVec_whitened hM hLM, ← genGkbSprSol_eq_pinv hα]
  have hscore : sprGcvFunctional A b M L_M (genGkbSprSol A b M N k) A_k_dag =
      sprGcvScore A b M N k := by
    rw [sprGcvFunctional_def, sprGcvScore_def,
      ← genGkbSprPhiBar_eq_weightedVecNorm_residual hM hN (fun j hj ↦ hβ j hj.le) hα,
      hGKB.trace_one_sub_mul_sprGcvOperator hM hLM (fun j ↦ hα j.1 j.2)]
  exact ⟨hmap, hscore⟩

/-! ### 3. Projected Generalized Hybrid Tikhonov Equivalence and Joint Benchmark Witness -/

/-- Projected generalized hybrid Tikhonov objective identity: for any `IsGenGKBBidiag`, evaluating
`bayesianTikhonovObj A b M N lam` at `V *ᵥ y` equals the `k`-dimensional projected Euclidean
objective `‖B_k *ᵥ y - β₁ • e_0‖₂² + lam * ‖y‖₂²`. -/
theorem IsGenGKBBidiag.bayesianTikhonovObj_mulVec {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) (lam : ℝ) (y : Fin k → ℝ) :
    bayesianTikhonovObj A b M N lam (V *ᵥ y) =
      ‖WithLp.toLp 2 (genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1)‖ ^ 2 +
        lam * ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [bayesianTikhonovObj_def, hGKB.spr_residual_isometry y, hGKB.hV_orth.weightedVecNorm_mulVec y]

/-- Subspace-to-coordinate infimum equivalence (`sInf`) for the projected generalized hybrid
Tikhonov problem on `LinearMap.range V.mulVecLin`. -/
theorem IsGenGKBBidiag.sInf_bayesianTikhonovObj_range_eq {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) (lam : ℝ) :
    sInf (bayesianTikhonovObj A b M N lam '' (LinearMap.range V.mulVecLin : Set (Fin n → ℝ))) =
      sInf (Set.range fun y : Fin k → ℝ ↦
        ‖WithLp.toLp 2 (genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1)‖ ^ 2 +
          lam * ‖WithLp.toLp 2 y‖ ^ 2) := by
  congr 1
  ext r
  simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range, mulVecLin_apply, Set.mem_range]
  refine ⟨fun ⟨x, ⟨y, hy⟩, hr⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hr⟩ ↦ ⟨V *ᵥ y, ⟨y, rfl⟩, ?_⟩⟩
  · rw [← hy, hGKB.bayesianTikhonovObj_mulVec lam y] at hr; exact hr
  · rw [hGKB.bayesianTikhonovObj_mulVec lam y]; exact hr

/-- Attainment (`IsLeast`) of the projected generalized hybrid Tikhonov minimum on
`LinearMap.range V.mulVecLin` for `0 < lam`. -/
theorem IsGenGKBBidiag.isLeast_bayesianTikhonovObj_range {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ}
    (hGKB : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) {lam : ℝ} (hlam : 0 < lam) :
    let B_k := genGkbBidiagMat α βSub
    let y_lam := B_k.tikhonovMatrix lam *ᵥ (β₁ • Pi.single 0 1)
    IsLeast (bayesianTikhonovObj A b M N lam '' (LinearMap.range V.mulVecLin : Set (Fin n → ℝ)))
      (bayesianTikhonovObj A b M N lam (V *ᵥ y_lam)) := by
  intro B_k y_lam
  let bE : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (β₁ • Pi.single 0 1)
  have hobj_eq : ∀ y : Fin k → ℝ,
      bayesianTikhonovObj A b M N lam (V *ᵥ y) =
        B_k.tikhonovObjective bE lam (WithLp.toLp 2 y) := by
    intro y
    have hlin : WithLp.toLp 2 (B_k *ᵥ y - β₁ • Pi.single 0 1) =
        B_k.toEuclideanLin (WithLp.toLp 2 y) - bE := rfl
    rw [hGKB.bayesianTikhonovObj_mulVec lam y, Matrix.tikhonovObjective_def, hlin]
  have hy_toLp : WithLp.toLp 2 y_lam = (B_k.tikhonovMatrix lam).toEuclideanLin bE := rfl
  refine ⟨⟨V *ᵥ y_lam, ⟨y_lam, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  change bayesianTikhonovObj A b M N lam (V *ᵥ y_lam) ≤ bayesianTikhonovObj A b M N lam (V *ᵥ y)
  rw [hobj_eq y_lam, hobj_eq y, hy_toLp]
  exact (Matrix.isLeast_tikhonovObjective B_k bE hlam).2 ⟨WithLp.toLp 2 y, rfl⟩

/-- Constructive `gen-GKB` projected hybrid Tikhonov objective identity assuming only `β_j, α_j ≠ 0`
for `j < k` (valid both when `β_k ≠ 0` and at lucky breakdown `β_k = 0`). -/
theorem bayesianTikhonovObj_genGkbVMat_mulVec {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    (lam : ℝ) (y : Fin k → ℝ) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
    bayesianTikhonovObj A b M N lam (genGkbVMat A b M N k *ᵥ y) =
      ‖WithLp.toLp 2 (B_k *ᵥ y - genGkbBeta A b M N 0 • Pi.single 0 1)‖ ^ 2 +
        lam * ‖WithLp.toLp 2 y‖ ^ 2 := by
  intro B_k
  have hV := isWeightedOrthonormal_genGkbVMat hM hN hβ hα
  rw [bayesianTikhonovObj_def, weightedVecNorm_genGkbVMat_residual_eq hM hN hβ hα y,
    hV.weightedVecNorm_mulVec y]

/-- Constructive `gen-GKB` subspace-to-coordinate infimum equivalence (`sInf`) for the projected
generalized hybrid Tikhonov objective. -/
theorem sInf_bayesianTikhonovObj_genGkbVMat_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    (lam : ℝ) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
    sInf (bayesianTikhonovObj A b M N lam ''
        (LinearMap.range (genGkbVMat A b M N k).mulVecLin : Set (Fin n → ℝ))) =
      sInf (Set.range fun y : Fin k → ℝ ↦
        ‖WithLp.toLp 2 (B_k *ᵥ y - genGkbBeta A b M N 0 • Pi.single 0 1)‖ ^ 2 +
          lam * ‖WithLp.toLp 2 y‖ ^ 2) := by
  intro B_k
  congr 1
  ext r
  simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range, mulVecLin_apply, Set.mem_range]
  refine ⟨fun ⟨x, ⟨y, hy⟩, hr⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hr⟩ ↦ ⟨genGkbVMat A b M N k *ᵥ y, ⟨y, rfl⟩, ?_⟩⟩
  · rw [← hy, bayesianTikhonovObj_genGkbVMat_mulVec hM hN hβ hα lam y] at hr; exact hr
  · rw [bayesianTikhonovObj_genGkbVMat_mulVec hM hN hβ hα lam y]; exact hr

/-- Non-degenerate `2 × 2` benchmark witness on non-identity covariance matrices `M = diag(2, 1)`
and `N = diag(3, 1)` and non-symmetric forward operator `A = !![1, 1; 0, 1]`, jointly instantiating
strictly positive L-curve and GCV quantities at `k = 1 < m = 2` together with lucky-breakdown exact
recovery and discrepancy-principle termination at `k = 2`. -/
theorem exists_genGkbSpr_stopping_benchmark_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let b : Fin 2 → ℝ := ![1, 0]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let L_M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / Real.sqrt 2, 1]
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let B_1 := genGkbBidiagMat (fun j : Fin 1 ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin 1 ↦ genGkbBeta A b M N (j.1 + 1))
    let A_1_dag := sprGcvOperator (genGkbVMat A b M N 1) B_1 (genGkbUMat A b M N 2) M L_M
    M.PosDef ∧ N.PosDef ∧ M⁻¹ = L_Mᵀ * L_M ∧
      IsSprSolution A b M N (LinearMap.range (genGkbVMat A b M N 1).mulVecLin)
        (genGkbSprSol A b M N 1) ∧
      0 < genGkbSprPhiBar A b M N 1 ∧
      0 < weightedVecNorm N⁻¹ (genGkbSprSol A b M N 1) ∧
      sprGcvFunctional A b M L_M (genGkbSprSol A b M N 1) A_1_dag =
        sprGcvScore A b M N 1 ∧
      0 < sprGcvScore A b M N 1 ∧
      genGkbSprPhiBar A b M N 2 = 0 ∧
      A *ᵥ genGkbSprSol A b M N 2 = b ∧
      ∀ τ : ℝ, 0 ≤ τ → ∃! k₁ : ℕ,
        discrepancyRule A b M N τ k₁ ∧ ∀ j < k₁, ¬ discrepancyRule A b M N τ j := by
  intro A b M L_M N B_1 A_1_dag
  rcases exists_isGenGKBBidiag_fin_two with ⟨hM, hN, -, -, hβ2, hα2, -⟩
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hLM : M⁻¹ = L_Mᵀ * L_M := by
    rw [hMinv, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i
    · change (1 : ℝ) / 2 = (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    · norm_num
  have hβ1_le : ∀ j ≤ 1, genGkbBeta A b M N j ≠ 0 :=
    fun j hj ↦ (hβ2 j (Nat.lt_succ_iff.mpr hj)).ne'
  have hα1_lt : ∀ j < 1, genGkbAlpha A b M N j ≠ 0 :=
    fun j hj ↦ (hα2 j (lt_trans hj (by norm_num))).ne'
  have hβ2_lt : ∀ j < 2, genGkbBeta A b M N j ≠ 0 := fun j hj ↦ (hβ2 j hj).ne'
  have hα2_lt : ∀ j < 2, genGkbAlpha A b M N j ≠ 0 := fun j hj ↦ (hα2 j hj).ne'
  have hSpr1 := (isSprSolution_genGkbSprSol hM hN (fun j hj ↦ hβ1_le j hj.le) hα1_lt).1
  have hPhi1_pos := genGkbSprPhiBar_pos hβ1_le hα1_lt
  have hSol1_pos := weightedVecNorm_genGkbSprSol_pos hM hN (by norm_num)
    (fun j hj ↦ hβ1_le j hj.le) hα1_lt
  have hGcv1 := (sprGcvFunctional_eq_sprGcvScore hM hN hLM hβ1_le hα1_lt).2
  have hScore1_pos : 0 < sprGcvScore A b M N 1 := by
    rw [sprGcvScore_def]
    exact div_pos (sq_pos_of_pos hPhi1_pos) (sub_cast_sq_pos_of_lt (by norm_num))
  have hβ_at_2 : genGkbBeta A b M N 2 = 0 := by
    by_contra hne
    have hβ3 : ∀ j < 3, genGkbBeta A b M N j ≠ 0 := fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact hβ2_lt j hlt
      · exact hne
    have hU3 := (range_genGkbUMat_eq_krylovSubspace hM hN hβ3 hα2_lt).1
    have hlin := hU3.linearIndependent_col
    have hcard := hlin.fintype_card_le_finrank
    simp at hcard
  rcases genGkbSprSol_lucky_breakdown hM hN hβ2_lt hα2_lt hβ_at_2 with ⟨hPhi2, hExact2⟩
  refine ⟨hM, hN, hLM, hSpr1, hPhi1_pos, hSol1_pos, hGcv1, hScore1_pos, hPhi2, hExact2,
    fun τ hτ ↦ exists_least_discrepancyRule ⟨2, discrepancyRule_of_phiBar_eq_zero hPhi2 hτ⟩⟩

end Papers.arxiv_2310_18618
