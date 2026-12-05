module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.WellPosednessAndICN
public import Papers.arxiv_2303_04251.RpGmresSubspaces

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Restarted RP-GMRES Convergence, Complex Givens Rotations, and Hessenberg QR Optimality

Formalization of Section 3.2 (`thm:restarted-rpgmres`) and Section 4 complex Givens rotations
and upper-Hessenberg projected least-squares QR optimality (`alg:PGMRES`, `alg:FBSMR`) of
Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems via Low-Precision
Right-Preconditioned GMRES with Forward and Backward Stabilization* (`arXiv:2303.04251v1`), over
`RCLike` fields (`ℝ` and `ℂ`) under standard Lean axioms:

1. **Restarted RP-GMRES convergence (`thm:restarted-rpgmres`)**: geometric residual contraction,
   sharp restart count $\log_C(\varepsilon_w) + \log_C(\|b\| / \|b - A x_0\|)$, and
   $\mathcal{O}(\varepsilon_w)$ forward-error convergence for intrinsically well-conditioned
   systems and quasi-minimization cycles.
2. **Complex Givens rotations (`alg:FBSMR`)**: normalization, unitarity, determinant `1`, norm
   preservation, and coordinate annihilation for `fbsmrGivens2x2` and `fbsmrEmbeddedGivens`.
3. **Givens QR upper-Hessenberg least-squares optimality**: Euclidean norm decomposition
   $\|\beta e_0 - \bar{H} y'\|^2 = |g_{k+1}|^2 + \|g_{1:k} - \hat{R} y'\|^2$, exact-solution
   optimality and residual identity $|g_{k+1}|$, unitary-column quasi-minimization and
   non-orthogonal CGS $\sqrt{k + 1}$ residual bound, and inductive Givens QR decomposition via
   `fbsmrEmbeddedGivens`.

## Main declarations

- `Papers.«arxiv-2303.04251».norm_linearResidual_le_pow_mul_initial`,
  `Papers.«arxiv-2303.04251».div_norm_linearResidual_le_of_logb_restarts`,
  `Papers.«arxiv-2303.04251».div_norm_sub_inv_le_cond_mul_residual`,
  `Papers.«arxiv-2303.04251».div_norm_sub_inv_le_mul_of_logb_restarts`,
  `Papers.«arxiv-2303.04251».div_norm_sub_inv_le_of_quasiMinimizer_restarts`
- `Papers.«arxiv-2303.04251».fbsmrGivensCos_sq_add_norm_sq_sin`,
  `Papers.«arxiv-2303.04251».fbsmrGivens2x2_mem_unitaryGroup`,
  `Papers.«arxiv-2303.04251».det_fbsmrGivens2x2`,
  `Papers.«arxiv-2303.04251».fbsmrEmbeddedGivens_mem_unitaryGroup`,
  `Papers.«arxiv-2303.04251».det_fbsmrEmbeddedGivens`,
  `Papers.«arxiv-2303.04251».norm_fbsmrGivensR`,
  `Papers.«arxiv-2303.04251».fbsmrGivens2x2_toEuclideanLin_eq`,
  `Papers.«arxiv-2303.04251».norm_fbsmrEmbeddedGivens_toEuclideanLin`,
  `Papers.«arxiv-2303.04251».fbsmrEmbeddedGivens_toEuclideanLin_annihilate`
- `Papers.«arxiv-2303.04251».givens_qr_least_squares_norm_sq`,
  `Papers.«arxiv-2303.04251».givens_qr_solve_optimality`,
  `Papers.«arxiv-2303.04251».exists_fbsmrEmbeddedGivens_qr_of_hessenberg`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{thm:restarted-rpgmres}` (lines 974–1000): `norm_linearResidual_le_pow_mul_initial`,
    `div_norm_linearResidual_le_of_logb_restarts`, `div_norm_sub_inv_le_cond_mul_residual`,
    `div_norm_sub_inv_le_mul_of_logb_restarts`, `div_norm_sub_inv_le_of_quasiMinimizer_restarts`.
  - `\label{alg:FBSMR}` Givens rotations (lines 1087–1096, 1167–1189):
    `fbsmrGivensCos_sq_add_norm_sq_sin`, `fbsmrGivens2x2_mem_unitaryGroup`, `det_fbsmrGivens2x2`,
    `fbsmrEmbeddedGivens_mem_unitaryGroup`, `det_fbsmrEmbeddedGivens`, `norm_fbsmrGivensR`,
    `fbsmrGivens2x2_toEuclideanLin_eq`, `norm_fbsmrEmbeddedGivens_toEuclideanLin`,
    `fbsmrEmbeddedGivens_toEuclideanLin_annihilate`.
  - `\label{alg:PGMRES}` & `\label{alg:FBSMR}` Hessenberg Givens QR least-squares (lines 359–365,
    1087–1096, 1186–1189): `givens_qr_least_squares_norm_sq`, `givens_qr_solve_optimality`,
    `exists_fbsmrEmbeddedGivens_qr_of_hessenberg`.

## Formalization notes

See `README.md#formalization-notes` for the sign of the second logarithm term in
`thm:restarted-rpgmres`.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

section PrivateHelpers

private lemma toEuclideanLin_mul {m p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin n) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  simp

private lemma inv_toEuclideanLin_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨?_, ?_⟩ <;> apply WithLp.ofLp_injective 2
  · simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet]

private lemma inner_toEuclideanLin_eq_conjTranspose {m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (B : Matrix (Fin m) (Fin k) 𝕜) (x : EuclideanSpace 𝕜 (Fin m))
    (u : EuclideanSpace 𝕜 (Fin k)) :
    ⟪x, B.toEuclideanLin u⟫_𝕜 = ⟪Bᴴ.toEuclideanLin x, u⟫_𝕜 := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, RCLike.inner_apply, ← RCLike.star_def, star_sum, star_mul,
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma linearResidual_sub_inv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    (b x : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin b - x = A⁻¹.toEuclideanLin (A.linearResidual b x) := by
  rw [Matrix.linearResidual_def, map_sub, (inv_toEuclideanLin_apply hA x).1]

private lemma inv_toEuclideanLin_ne_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) : A⁻¹.toEuclideanLin b ≠ 0 := fun h ↦ by
  have h1 := (inv_toEuclideanLin_apply hA b).2
  rw [h, map_zero] at h1
  exact hb h1.symm

private lemma div_pow_le_of_logb_ge {C εw r0 bnorm : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hεw : 0 < εw) (hr0 : 0 < r0) (hb : 0 < bnorm) {m : ℕ}
    (hm : Real.logb C εw + Real.logb C (bnorm / r0) ≤ (m : ℝ)) :
    C ^ m * r0 / bnorm ≤ εw := by
  have hlogC : Real.log C < 0 := Real.log_neg hC0 hC1
  have hratio : 0 < bnorm / r0 := div_pos hb hr0
  have hsum :
      Real.logb C εw + Real.logb C (bnorm / r0) = Real.logb C (εw * (bnorm / r0)) := by
    rw [Real.logb, Real.logb, Real.logb, ← add_div, ← Real.log_mul hεw.ne' hratio.ne']
  rw [hsum, Real.logb] at hm
  have hmul : (m : ℝ) * Real.log C ≤ Real.log (εw * (bnorm / r0)) := by
    have h1 := mul_le_mul_of_nonpos_right hm hlogC.le
    rwa [div_mul_cancel₀ _ hlogC.ne] at h1
  have hexp : C ^ m ≤ εw * (bnorm / r0) := by
    rw [← Real.rpow_natCast C m, Real.rpow_def_of_pos hC0, mul_comm]
    exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (mul_pos hεw hratio))
  calc C ^ m * r0 / bnorm ≤ (εw * (bnorm / r0)) * r0 / bnorm := by gcongr
    _ = εw := by field_simp [hr0.ne', hb.ne']

private lemma fin_sum_eq_add_two {n : ℕ} {α : Type*} [AddCommMonoid α] {a b : Fin n}
    (hab : a ≠ b) (f : Fin n → α) (hf : ∀ j : Fin n, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : Fin n, f j = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun j hj ↦ ?_, add_zero]
  have h1 := Finset.mem_erase.mp hj
  have h2 := Finset.mem_erase.mp h1.2
  exact hf j h2.1 h1.1

private lemma norm_toEuclideanLin_eq_of_isUnitaryCols {n k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {W : Matrix (Fin n) (Fin k) 𝕜} (hW : W.IsUnitaryCols) (u : EuclideanSpace 𝕜 (Fin k)) :
    ‖W.toEuclideanLin u‖ = ‖u‖ := by
  have hsq : ‖W.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, RCLike.ofReal_pow,
      ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      inner_toEuclideanLin_eq_conjTranspose, ← toEuclideanLin_mul,
      Matrix.isUnitaryCols_iff.mp hW, toEuclideanLin_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma isUnitaryCols_conjTranspose_of_mem_unitaryGroup {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : unitaryGroup (Fin n) 𝕜) :
    (Q : Matrix (Fin n) (Fin n) 𝕜)ᴴ.IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_conjTranspose, ← star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp Q.2

private lemma norm_toEuclideanLin_le_sqrt_mul_norm_of_norm_col_eq_one {n m : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {W : Matrix (Fin n) (Fin m) 𝕜}
    (hW : ∀ j : Fin m, ‖WithLp.toLp 2 (W.col j)‖ = 1) (u : EuclideanSpace 𝕜 (Fin m)) :
    ‖W.toEuclideanLin u‖ ≤ Real.sqrt m * ‖u‖ := by
  have hlin : W.toEuclideanLin u = ∑ j : Fin m, u.ofLp j • WithLp.toLp 2 (W.col j) := by
    apply WithLp.ofLp_injective 2
    ext i
    have hsum : (∑ j : Fin m, u.ofLp j • WithLp.toLp 2 (W.col j)).ofLp i =
        ∑ j : Fin m, u.ofLp j * W i j := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [ha, ih, Matrix.col_apply]
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum, hsum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have htri : ‖W.toEuclideanLin u‖ ≤ ∑ j : Fin m, ‖u.ofLp j‖ := by
    rw [hlin]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, hW j, mul_one]
  have hcs : (∑ j : Fin m, ‖u.ofLp j‖) ^ 2 ≤ (m : ℝ) * ‖u‖ ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖u.ofLp j‖)
    simpa [EuclideanSpace.norm_sq_eq] using hsq
  calc ‖W.toEuclideanLin u‖ ≤ ∑ j : Fin m, ‖u.ofLp j‖ := htri
    _ ≤ Real.sqrt ((∑ j : Fin m, ‖u.ofLp j‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm.le
    _ ≤ Real.sqrt ((m : ℝ) * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt m * ‖u‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg u)]

end PrivateHelpers

/-! ### Section 1: Restarted RP-GMRES Convergence (`thm:restarted-rpgmres`) -/

section RestartedRpGmres

/-- **Geometric residual contraction**: `‖b - A (x m)‖ ≤ C ^ m * ‖b - A (x 0)‖`. -/
theorem norm_linearResidual_le_pow_mul_initial {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : EuclideanSpace 𝕜 (Fin n))
    (x : ℕ → EuclideanSpace 𝕜 (Fin n)) {C : ℝ} (hC0 : 0 ≤ C)
    (hcyc : ∀ m : ℕ, ‖A.linearResidual b (x (m + 1))‖ ≤ C * ‖A.linearResidual b (x m)‖)
    (m : ℕ) :
    ‖A.linearResidual b (x m)‖ ≤ C ^ m * ‖A.linearResidual b (x 0)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc ‖A.linearResidual b (x (m + 1))‖ ≤ C * ‖A.linearResidual b (x m)‖ := hcyc m
      _ ≤ C * (C ^ m * ‖A.linearResidual b (x 0)‖) := mul_le_mul_of_nonneg_left ih hC0
      _ = C ^ (m + 1) * ‖A.linearResidual b (x 0)‖ := by rw [pow_succ', mul_assoc]

/-- **Sharp restart count for backward error (`thm:restarted-rpgmres`, repaired)**:
for `0 < C < 1`, `0 < εw`, `b ≠ 0`, `0 < ‖b - A (x 0)‖`, if
`(m : ℝ) ≥ Real.logb C εw + Real.logb C (‖b‖ / ‖b - A (x 0)‖)`, then
`‖b - A (x m)‖ / ‖b‖ ≤ εw`. -/
theorem div_norm_linearResidual_le_of_logb_restarts {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0)
    (x : ℕ → EuclideanSpace 𝕜 (Fin n)) {C εw : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hεw : 0 < εw)
    (hr0 : 0 < ‖A.linearResidual b (x 0)‖)
    (hcyc : ∀ m : ℕ, ‖A.linearResidual b (x (m + 1))‖ ≤ C * ‖A.linearResidual b (x m)‖)
    {m : ℕ}
    (hm : Real.logb C εw + Real.logb C (‖b‖ / ‖A.linearResidual b (x 0)‖) ≤ (m : ℝ)) :
    ‖A.linearResidual b (x m)‖ / ‖b‖ ≤ εw :=
  (div_le_div_of_nonneg_right (norm_linearResidual_le_pow_mul_initial A b x hC0.le hcyc m)
    (norm_nonneg b)).trans (div_pow_le_of_logb_ge hC0 hC1 hεw hr0 (norm_pos_iff.mpr hb) hm)

/-- **Forward error from backward error via $\kappa_{\delta b}(A, b)$**. -/
theorem div_norm_sub_inv_le_cond_mul_residual {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0)
    (xHat : EuclideanSpace 𝕜 (Fin n)) :
    ‖A⁻¹.toEuclideanLin b - xHat‖ / ‖A⁻¹.toEuclideanLin b‖ ≤
      linearIntrinsicCondRhs A b * (‖A.linearResidual b xHat‖ / ‖b‖) := by
  have hx_pos : 0 < ‖A⁻¹.toEuclideanLin b‖ := norm_pos_iff.mpr (inv_toEuclideanLin_ne_zero hA hb)
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [linearIntrinsicCondRhs_eq hA hb]
  have hinv : ‖A⁻¹.toEuclideanLin b - xHat‖ ≤ ‖A⁻¹‖ * ‖A.linearResidual b xHat‖ := by
    rw [linearResidual_sub_inv hA b xHat]; exact A⁻¹.l2_opNorm_mulVec _
  calc ‖A⁻¹.toEuclideanLin b - xHat‖ / ‖A⁻¹.toEuclideanLin b‖
      ≤ (‖A⁻¹‖ * ‖A.linearResidual b xHat‖) / ‖A⁻¹.toEuclideanLin b‖ :=
        div_le_div_of_nonneg_right hinv hx_pos.le
    _ = (‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖) * (‖A.linearResidual b xHat‖ / ‖b‖) := by
        field_simp [hb_pos.ne', hx_pos.ne']

/-- **Forward error convergence (`thm:restarted-rpgmres`)**: when `A⁻¹ b` is intrinsically
well-conditioned with constant `K`, after `m ≥ logb C εw + logb C (‖b‖ / ‖r₀‖)` restarts,
`‖A⁻¹ b - x m‖ / ‖A⁻¹ b‖ ≤ K * εw`, independent of `κ(A)`. -/
theorem div_norm_sub_inv_le_mul_of_logb_restarts {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0)
    {K : ℝ} (hK : IsIntrinsicallyWellConditionedWith A⁻¹.toEuclideanLin b K)
    (x : ℕ → EuclideanSpace 𝕜 (Fin n)) {C εw : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hεw : 0 < εw)
    (hr0 : 0 < ‖A.linearResidual b (x 0)‖)
    (hcyc : ∀ m : ℕ, ‖A.linearResidual b (x (m + 1))‖ ≤ C * ‖A.linearResidual b (x m)‖)
    {m : ℕ}
    (hm : Real.logb C εw + Real.logb C (‖b‖ / ‖A.linearResidual b (x 0)‖) ≤ (m : ℝ)) :
    ‖A⁻¹.toEuclideanLin b - x m‖ / ‖A⁻¹.toEuclideanLin b‖ ≤ K * εw := by
  obtain ⟨hK_pos, hK_bound⟩ := le_of_isIntrinsicallyWellConditionedWith_inv hA hb hK
  have hres := div_norm_linearResidual_le_of_logb_restarts A hb x hC0 hC1 hεw hr0 hcyc hm
  have hfwd := div_norm_sub_inv_le_cond_mul_residual hA hb (x m)
  exact hfwd.trans (mul_le_mul hK_bound hres (div_nonneg (norm_nonneg _) (norm_nonneg _))
    hK_pos.le)

/-- **Quasi-minimization-triggered restarted RP-GMRES convergence (`thm:restarted-rpgmres`)**. -/
theorem div_norm_sub_inv_le_of_quasiMinimizer_restarts {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0)
    {K : ℝ} (hK : IsIntrinsicallyWellConditionedWith A⁻¹.toEuclideanLin b K)
    {rw_dim col_dim : ℕ → ℕ}
    (W : ∀ m : ℕ, Matrix (Fin n) (Fin (rw_dim m)) 𝕜)
    (Z : ∀ m : ℕ, Matrix (Fin n) (Fin (col_dim m)) 𝕜)
    (x : ℕ → EuclideanSpace 𝕜 (Fin n)) (y : ∀ m : ℕ, EuclideanSpace 𝕜 (Fin (col_dim m)))
    {C εw : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hεw : 0 < εw)
    (hr0 : 0 < ‖A.linearResidual b (x 0)‖)
    (hstep : ∀ m : ℕ, x (m + 1) = x m + (Z m).toEuclideanLin (y m))
    (hqm : ∀ m : ℕ, IsQuasiMinimizer A (W m) (Z m) (A.linearResidual b (x m)) (y m))
    (hcontract : ∀ m : ℕ,
      IsQuasiMinimizer A (W m) (Z m) (A.linearResidual b (x m)) (y m) →
        ‖A.linearResidual b (x m + (Z m).toEuclideanLin (y m))‖ ≤
          C * ‖A.linearResidual b (x m)‖)
    {m : ℕ}
    (hm : Real.logb C εw + Real.logb C (‖b‖ / ‖A.linearResidual b (x 0)‖) ≤ (m : ℝ)) :
    ‖A.linearResidual b (x m)‖ / ‖b‖ ≤ εw ∧
      ‖A⁻¹.toEuclideanLin b - x m‖ / ‖A⁻¹.toEuclideanLin b‖ ≤ K * εw := by
  have hcyc : ∀ j : ℕ, ‖A.linearResidual b (x (j + 1))‖ ≤ C * ‖A.linearResidual b (x j)‖ :=
    fun j ↦ by rw [hstep j]; exact hcontract j (hqm j)
  exact ⟨div_norm_linearResidual_le_of_logb_restarts A hb x hC0 hC1 hεw hr0 hcyc hm,
    div_norm_sub_inv_le_mul_of_logb_restarts hA hb hK x hC0 hC1 hεw hr0 hcyc hm⟩

end RestartedRpGmres

/-! ### Section 2: Complex Givens Rotations (`alg:FBSMR`) -/

section ComplexGivens

/-- Normalization identity `c ^ 2 + ‖s‖ ^ 2 = 1` for `fbsmrGivensCos` and `fbsmrGivensSin`. -/
theorem fbsmrGivensCos_sq_add_norm_sq_sin {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    fbsmrGivensCos h α ^ 2 + ‖fbsmrGivensSin h α‖ ^ 2 = 1 := by
  rw [fbsmrGivensCos_def, fbsmrGivensSin_def]
  by_cases h0 : h = 0 ∧ α = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < ‖h‖ ^ 2 + α ^ 2 := by
      rcases not_and_or.mp h0 with hh | hα
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hh)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hα)
    have hr_pos : 0 < fbsmrGivensNorm h α := by
      rw [fbsmrGivensNorm_apply]
      exact Real.sqrt_pos.mpr hpos
    have hrsq : fbsmrGivensNorm h α ^ 2 = ‖h‖ ^ 2 + α ^ 2 := by
      rw [fbsmrGivensNorm_apply, Real.sq_sqrt hpos.le]
    rw [norm_mul, Matrix.norm_householderPhase, one_mul, RCLike.norm_ofReal, abs_div,
      abs_of_pos hr_pos, div_pow, div_pow, sq_abs, ← add_div, hrsq, div_self hpos.ne']

/-- The $2 \times 2$ complex Givens rotation `fbsmrGivens2x2 h α` is unitary. -/
theorem fbsmrGivens2x2_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    fbsmrGivens2x2 h α ∈ unitaryGroup (Fin 2) 𝕜 := by
  rw [fbsmrGivens2x2_def]
  refine Matrix.givensMatrix_mem_unitaryGroup (by decide : (0 : Fin 2) ≠ 1) ?_
  simpa [RCLike.norm_ofReal, sq_abs] using fbsmrGivensCos_sq_add_norm_sq_sin h α

/-- The $2 \times 2$ complex Givens rotation `fbsmrGivens2x2 h α` has determinant `1`. -/
theorem det_fbsmrGivens2x2 {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    (fbsmrGivens2x2 h α).det = 1 := by
  rw [fbsmrGivens2x2_def]
  refine Matrix.det_givensMatrix (by decide : (0 : Fin 2) ≠ 1) ?_
  simpa [RCLike.norm_ofReal, sq_abs] using fbsmrGivensCos_sq_add_norm_sq_sin h α

/-- The embedded $(k + 1) \times (k + 1)$ Givens rotation `fbsmrEmbeddedGivens i h α` is unitary.
-/
theorem fbsmrEmbeddedGivens_mem_unitaryGroup {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (i : Fin k) (h : 𝕜) (α : ℝ) :
    fbsmrEmbeddedGivens i h α ∈ unitaryGroup (Fin (k + 1)) 𝕜 := by
  rw [fbsmrEmbeddedGivens_def]
  refine Matrix.givensMatrix_mem_unitaryGroup (Fin.castSucc_lt_succ (i := i)).ne ?_
  simpa [RCLike.norm_ofReal, sq_abs] using fbsmrGivensCos_sq_add_norm_sq_sin h α

/-- The embedded $(k + 1) \times (k + 1)$ Givens rotation `fbsmrEmbeddedGivens i h α` has
determinant `1`. -/
theorem det_fbsmrEmbeddedGivens {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (i : Fin k) (h : 𝕜) (α : ℝ) :
    (fbsmrEmbeddedGivens i h α).det = 1 := by
  rw [fbsmrEmbeddedGivens_def]
  refine Matrix.det_givensMatrix (Fin.castSucc_lt_succ (i := i)).ne ?_
  simpa [RCLike.norm_ofReal, sq_abs] using fbsmrGivensCos_sq_add_norm_sq_sin h α

/-- The rotated diagonal entry `fbsmrGivensR h α` has norm `fbsmrGivensNorm h α`. -/
theorem norm_fbsmrGivensR {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    ‖fbsmrGivensR h α‖ = fbsmrGivensNorm h α := by
  rw [fbsmrGivensR_apply, norm_mul, Matrix.norm_householderPhase, one_mul, RCLike.norm_ofReal,
    fbsmrGivensNorm_apply, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Exact annihilation of `(h, α)` by `fbsmrGivens2x2 h α`: `Ω(h, α) [h, α]ᵀ = [r, 0]ᵀ`. -/
theorem fbsmrGivens2x2_toEuclideanLin_eq {𝕜 : Type*} [RCLike 𝕜] (h : 𝕜) (α : ℝ) :
    (fbsmrGivens2x2 h α).toEuclideanLin (WithLp.toLp 2 ![h, (α : 𝕜)]) =
      WithLp.toLp 2 ![fbsmrGivensR h α, 0] := by
  apply WithLp.ofLp_injective 2; ext j
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, fbsmrGivens2x2_def]
  have hphase : Matrix.householderPhase h * (‖h‖ : 𝕜) = h := by
    rw [Matrix.householderPhase_def]; split_ifs with hh
    · simp [hh]
    · exact div_mul_cancel₀ h (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh))
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fbsmrGivensCos_def, fbsmrGivensSin_def,
      fbsmrGivensR_apply]
    by_cases h0 : h = 0 ∧ α = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < ‖h‖ ^ 2 + α ^ 2 := by
        rcases not_and_or.mp h0 with hh | hα
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hh)) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hα)
      have hrK : (fbsmrGivensNorm h α : 𝕜) ≠ 0 := by
        refine RCLike.ofReal_ne_zero.mpr ?_
        rw [fbsmrGivensNorm_apply]
        exact (Real.sqrt_pos.mpr hpos).ne'
      have hrsq : (fbsmrGivensNorm h α : 𝕜) ^ 2 = (‖h‖ : 𝕜) ^ 2 + (α : 𝕜) ^ 2 := by
        exact_mod_cast (by rw [fbsmrGivensNorm_apply, Real.sq_sqrt hpos.le] :
          fbsmrGivensNorm h α ^ 2 = ‖h‖ ^ 2 + α ^ 2)
      calc (((‖h‖ / fbsmrGivensNorm h α : ℝ) : 𝕜) * h +
            Matrix.householderPhase h * ((α / fbsmrGivensNorm h α : ℝ) : 𝕜) * (α : 𝕜))
          = (((‖h‖ / fbsmrGivensNorm h α : ℝ) : 𝕜) *
                (Matrix.householderPhase h * (‖h‖ : 𝕜)) +
              Matrix.householderPhase h * ((α / fbsmrGivensNorm h α : ℝ) : 𝕜) * (α : 𝕜)) := by
            rw [hphase]
        _ = Matrix.householderPhase h *
              (((‖h‖ : 𝕜) ^ 2 + (α : 𝕜) ^ 2) / (fbsmrGivensNorm h α : 𝕜)) := by
            push_cast; ring
        _ = Matrix.householderPhase h * (fbsmrGivensNorm h α : 𝕜) := by
            rw [← hrsq, sq, mul_div_cancel_right₀ _ hrK]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [Matrix.givensMatrix_apply_qp (by decide : (0 : Fin 2) ≠ 1),
      Matrix.givensMatrix_apply_qq (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fbsmrGivensCos_def, fbsmrGivensSin_def]
    by_cases h0 : h = 0 ∧ α = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, star_mul]
      have hstar (r : ℝ) : star (r : 𝕜) = (r : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_ofReal]
      rw [hstar, hstar]
      calc -(((α / fbsmrGivensNorm h α : ℝ) : 𝕜) * star (Matrix.householderPhase h)) * h +
            ((‖h‖ / fbsmrGivensNorm h α : ℝ) : 𝕜) * (α : 𝕜)
          = -((α / fbsmrGivensNorm h α : ℝ) : 𝕜) * (star (Matrix.householderPhase h) * h) +
              ((‖h‖ / fbsmrGivensNorm h α : ℝ) : 𝕜) * (α : 𝕜) := by ring
        _ = 0 := by rw [Matrix.star_householderPhase_mul h]; push_cast; ring

/-- Embedded Givens rotation preserves Euclidean norms. -/
theorem norm_fbsmrEmbeddedGivens_toEuclideanLin {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (i : Fin k) (h : 𝕜) (α : ℝ) (v : EuclideanSpace 𝕜 (Fin (k + 1))) :
    ‖(fbsmrEmbeddedGivens i h α).toEuclideanLin v‖ = ‖v‖ := by
  let U : unitaryGroup (Fin (k + 1)) 𝕜 :=
    ⟨fbsmrEmbeddedGivens i h α, fbsmrEmbeddedGivens_mem_unitaryGroup i h α⟩
  have hact : (fbsmrEmbeddedGivens i h α).toEuclideanLin v =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U v :=
    WithLp.ofLp_injective 2 (by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]; rfl)
  rw [hact]; exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map v

/-- Embedded Givens rotation `fbsmrEmbeddedGivens i h α` annihilates the `(i + 1)`-th entry. -/
theorem fbsmrEmbeddedGivens_toEuclideanLin_annihilate {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (i : Fin k) (h : 𝕜) (α : ℝ) (v : EuclideanSpace 𝕜 (Fin (k + 1)))
    (hv1 : v.ofLp i.castSucc = h) (hv2 : v.ofLp i.succ = (α : 𝕜)) :
    ((fbsmrEmbeddedGivens i h α).toEuclideanLin v).ofLp i.castSucc = fbsmrGivensR h α ∧
      ((fbsmrEmbeddedGivens i h α).toEuclideanLin v).ofLp i.succ = 0 := by
  have h2 := fbsmrGivens2x2_toEuclideanLin_eq h α
  have h20 := congr_fun (congr_arg WithLp.ofLp h2) 0
  have h21 := congr_fun (congr_arg WithLp.ofLp h2) 1
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    fbsmrGivens2x2_def, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h20 h21
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  refine ⟨?_, ?_⟩ <;> rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum,
    fin_sum_eq_add_two hne]
  · rw [hv1, hv2, fbsmrEmbeddedGivens_def, Matrix.givensMatrix_apply_pp,
      Matrix.givensMatrix_apply_pq hne]
    simpa [Matrix.givensMatrix_apply_pp,
      Matrix.givensMatrix_apply_pq (by decide : (0 : Fin 2) ≠ 1)] using h20
  · intro j hj1 hj2
    rw [fbsmrEmbeddedGivens_def, Matrix.givensMatrix_apply_of_ne_col hj1 hj2,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hj1), zero_mul]
  · rw [hv1, hv2, fbsmrEmbeddedGivens_def, Matrix.givensMatrix_apply_qp hne,
      Matrix.givensMatrix_apply_qq hne]
    simpa [Matrix.givensMatrix_apply_qp (by decide : (0 : Fin 2) ≠ 1),
      Matrix.givensMatrix_apply_qq (by decide : (0 : Fin 2) ≠ 1)] using h21
  · intro j hj1 hj2
    rw [fbsmrEmbeddedGivens_def, Matrix.givensMatrix_apply_of_ne_col hj1 hj2,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hj2), zero_mul]

end ComplexGivens

/-! ### Section 3: Givens QR Hessenberg Least-Squares Optimality & Inductive Decomposition -/

section GivensQR

/-- **Hessenberg Givens QR Euclidean least-squares decomposition** (`alg:PGMRES`, `alg:FBSMR`):
when `Qhatᴴ * Hbar = [Rhat; 0]` with `Qhat` unitary and `g := Qhatᴴ (β e₀)`, the projected
least-squares objective splits orthogonally as
`‖β e₀ - Hbar y'‖ ^ 2 = ‖g (Fin.last k)‖ ^ 2 + ‖gTop - Rhat y'‖ ^ 2`. -/
theorem givens_qr_least_squares_norm_sq {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Hbar : Matrix (Fin (k + 1)) (Fin k) 𝕜} {Qhat : unitaryGroup (Fin (k + 1)) 𝕜}
    {Rhat : Matrix (Fin k) (Fin k) 𝕜} (β : ℝ)
    (hlast : ∀ j : Fin k,
      ((Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar) (Fin.last k) j = 0)
    (htop : ∀ i j : Fin k,
      ((Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar) i.castSucc j = Rhat i j)
    (y' : EuclideanSpace 𝕜 (Fin k)) :
    let g := (Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ.toEuclideanLin
      (((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1)
    let gTop := WithLp.toLp 2 (fun i : Fin k ↦ g.ofLp i.castSucc)
    ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y'‖ ^ 2 =
      ‖g.ofLp (Fin.last k)‖ ^ 2 + ‖gTop - Rhat.toEuclideanLin y'‖ ^ 2 := by
  intro g gTop
  let Q := (Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)
  have hQ : Qᴴ.IsUnitaryCols := isUnitaryCols_conjTranspose_of_mem_unitaryGroup Qhat
  let v := ((β : ℝ) : 𝕜) • EuclideanSpace.single (0 : Fin (k + 1)) (1 : 𝕜) -
    Hbar.toEuclideanLin y'
  have hnorm : ‖v‖ = ‖Qᴴ.toEuclideanLin v‖ :=
    (norm_toEuclideanLin_eq_of_isUnitaryCols hQ v).symm
  have hQv : Qᴴ.toEuclideanLin v = g - (Qᴴ * Hbar).toEuclideanLin y' := by
    dsimp only [v]
    rw [map_sub, toEuclideanLin_mul]
  have hlast_mat : ((Qᴴ * Hbar).toEuclideanLin y').ofLp (Fin.last k) = 0 := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum]
    simp [Q, hlast]
  have hlast_coord : (Qᴴ.toEuclideanLin v).ofLp (Fin.last k) = g.ofLp (Fin.last k) := by
    rw [hQv, PiLp.sub_apply, hlast_mat, sub_zero]
  have htop_mat : ∀ i : Fin k,
      ((Qᴴ * Hbar).toEuclideanLin y').ofLp i.castSucc = (Rhat.toEuclideanLin y').ofLp i := by
    intro i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [htop i j]
  have htop_coord : ∀ i : Fin k,
      (Qᴴ.toEuclideanLin v).ofLp i.castSucc = (gTop - Rhat.toEuclideanLin y').ofLp i := by
    intro i
    rw [hQv, PiLp.sub_apply, PiLp.sub_apply, htop_mat i]
  calc ‖v‖ ^ 2 = ‖Qᴴ.toEuclideanLin v‖ ^ 2 := by rw [hnorm]
    _ = ∑ i : Fin (k + 1), ‖(Qᴴ.toEuclideanLin v).ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    _ = (∑ i : Fin k, ‖(Qᴴ.toEuclideanLin v).ofLp i.castSucc‖ ^ 2) +
          ‖(Qᴴ.toEuclideanLin v).ofLp (Fin.last k)‖ ^ 2 := Fin.sum_univ_castSucc _
    _ = ‖gTop - Rhat.toEuclideanLin y'‖ ^ 2 + ‖g.ofLp (Fin.last k)‖ ^ 2 := by
        rw [hlast_coord, EuclideanSpace.norm_sq_eq]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [htop_coord i]
    _ = ‖g.ofLp (Fin.last k)‖ ^ 2 + ‖gTop - Rhat.toEuclideanLin y'‖ ^ 2 := add_comm _ _

/-- **Givens QR optimality, residual identity, and FBSMR/PGMRES column bounds** (`alg:PGMRES`
L359–365, `alg:FBSMR` L1087–1096, L1186–1189): if `Rhat y = gTop`, then:
1. `y` minimizes `‖β e₀ - Hbar y'‖` with minimum value `‖g (Fin.last k)‖`;
2. given `A * Z = W * Hbar` and `r = β (W e₀)`, if `W.IsUnitaryCols` then `y` is a quasi-minimizer
   and true minimizer with residual `‖g (Fin.last k)‖`, while if `W` merely has unit columns
   (non-orthogonal CGS in `alg:FBSMR`) then `‖r - A Z y‖ ≤ √(k + 1) ‖g (Fin.last k)‖`. -/
theorem givens_qr_solve_optimality {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Hbar : Matrix (Fin (k + 1)) (Fin k) 𝕜} {Qhat : unitaryGroup (Fin (k + 1)) 𝕜}
    {Rhat : Matrix (Fin k) (Fin k) 𝕜} (β : ℝ) {y : EuclideanSpace 𝕜 (Fin k)}
    (hlast : ∀ j : Fin k,
      ((Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar) (Fin.last k) j = 0)
    (htop : ∀ i j : Fin k,
      ((Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar) i.castSucc j = Rhat i j) :
    let g := (Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ.toEuclideanLin
      (((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1)
    let gTop := WithLp.toLp 2 (fun i : Fin k ↦ g.ofLp i.castSucc)
    Rhat.toEuclideanLin y = gTop →
      ((∀ y' : EuclideanSpace 𝕜 (Fin k),
          ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y‖ ≤
            ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y'‖) ∧
        ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y‖ =
          ‖g.ofLp (Fin.last k)‖) ∧
      (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (W : Matrix (Fin n) (Fin (k + 1)) 𝕜)
          (Z : Matrix (Fin n) (Fin k) 𝕜) (r : EuclideanSpace 𝕜 (Fin n)),
          r = ((β : ℝ) : 𝕜) • W.toEuclideanLin (EuclideanSpace.single 0 1) →
          A * Z = W * Hbar →
          (W.IsUnitaryCols →
            IsQuasiMinimizer A W Z r y ∧
              ‖r - (A * Z).toEuclideanLin y‖ = ‖g.ofLp (Fin.last k)‖ ∧
              ∀ y' : EuclideanSpace 𝕜 (Fin k),
                ‖r - (A * Z).toEuclideanLin y‖ ≤ ‖r - (A * Z).toEuclideanLin y'‖) ∧
          ((∀ j : Fin (k + 1), ‖WithLp.toLp 2 (W.col j)‖ = 1) →
            ‖r - (A * Z).toEuclideanLin y‖ ≤
              Real.sqrt ((k : ℝ) + 1) * ‖g.ofLp (Fin.last k)‖)) := by
  intro g gTop hy
  have hsq_y :
      ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y‖ ^ 2 =
        ‖g.ofLp (Fin.last k)‖ ^ 2 := by
    have h := givens_qr_least_squares_norm_sq β hlast htop y
    dsimp only at h
    rw [h, hy, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
  have hnorm_y :
      ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y‖ =
        ‖g.ofLp (Fin.last k)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_y
  have hmin : ∀ y' : EuclideanSpace 𝕜 (Fin k),
      ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y‖ ≤
        ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y'‖ := by
    intro y'
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy' := givens_qr_least_squares_norm_sq β hlast htop y'
    dsimp only at hy'
    rw [hsq_y, hy']
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨⟨hmin, hnorm_y⟩, ?_⟩
  intro n A W Z r hr hAZ
  have hres_eq : ∀ y' : EuclideanSpace 𝕜 (Fin k),
      r - (A * Z).toEuclideanLin y' =
        W.toEuclideanLin
          (((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y') := by
    intro y'
    rw [hr, hAZ, toEuclideanLin_mul, map_sub, map_smul]
  refine ⟨fun hW ↦ ?_, fun hWcol ↦ ?_⟩
  · have hnorm_res : ∀ y' : EuclideanSpace 𝕜 (Fin k),
        ‖r - (A * Z).toEuclideanLin y'‖ =
          ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y'‖ := by
      intro y'
      rw [hres_eq y', norm_toEuclideanLin_eq_of_isUnitaryCols hW]
    refine ⟨?_, ?_, ?_⟩
    · rw [isQuasiMinimizer_iff]
      intro y'
      rw [weightedSeminorm_eq_norm_of_mem_range_of_isUnitaryCols hW ⟨_, (hres_eq y).symm⟩,
        weightedSeminorm_eq_norm_of_mem_range_of_isUnitaryCols hW ⟨_, (hres_eq y').symm⟩,
        hnorm_res y, hnorm_res y']
      exact hmin y'
    · rw [hnorm_res y, hnorm_y]
    · intro y'
      rw [hnorm_res y, hnorm_res y']
      exact hmin y'
  · rw [hres_eq y]
    calc ‖W.toEuclideanLin
            (((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y)‖
        ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) *
            ‖((β : ℝ) : 𝕜) • EuclideanSpace.single 0 1 - Hbar.toEuclideanLin y‖ :=
          norm_toEuclideanLin_le_sqrt_mul_norm_of_norm_col_eq_one hWcol _
      _ = Real.sqrt ((k : ℝ) + 1) * ‖g.ofLp (Fin.last k)‖ := by rw [Nat.cast_add_one, hnorm_y]

private lemma givens_qr_hessenberg_prefix {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Hbar : Matrix (Fin (k + 1)) (Fin k) 𝕜)
    (hhess : ∀ (i : Fin (k + 1)) (j : Fin k), j.1 + 1 < i.1 → Hbar i j = 0)
    (hsub : ∀ j : Fin k, ∃ α : ℝ, Hbar j.succ j = (α : 𝕜)) :
    ∀ m ≤ k, ∃ Qhat : unitaryGroup (Fin (k + 1)) 𝕜,
      let M := (Qhat : Matrix _ _ _)ᴴ * Hbar
      (∀ (i : Fin (k + 1)) (j : Fin k), j.1 < m → j.1 < i.1 → M i j = 0) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), m ≤ j.1 → j.1 + 1 < i.1 → M i j = 0) ∧
      (∀ j : Fin k, m ≤ j.1 → ∃ α : ℝ, M j.succ j = (α : 𝕜)) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨1, ?_, fun i j _ hij ↦ ?_, fun j _ ↦ ?_⟩
    · intro _ j hj; exact absurd hj (Nat.not_lt_zero _)
    · simpa using hhess i j hij
    · simpa using hsub j
  | succ m ih =>
    obtain ⟨Q, hQ_lt, hQ_ge, hQ_sub⟩ := ih (Nat.le_of_succ_le hm)
    let M := (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar
    let j₀ : Fin k := ⟨m, hm⟩
    obtain ⟨α, hα⟩ := hQ_sub j₀ le_rfl
    let h : 𝕜 := M j₀.castSucc j₀
    let Ωmat := fbsmrEmbeddedGivens j₀ h α
    let Ω : unitaryGroup (Fin (k + 1)) 𝕜 :=
      ⟨Ωmat, fbsmrEmbeddedGivens_mem_unitaryGroup j₀ h α⟩
    have hΩstar_mem : Ωmatᴴ ∈ unitaryGroup (Fin (k + 1)) 𝕜 := by
      rw [Matrix.mem_unitaryGroup_iff, ← star_eq_conjTranspose, star_star]
      exact Matrix.mem_unitaryGroup_iff'.mp Ω.2
    let Q' : unitaryGroup (Fin (k + 1)) 𝕜 :=
      Q * ⟨Ωmatᴴ, hΩstar_mem⟩
    have hM' : (Q' : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar = Ωmat * M := by
      change ((Q : Matrix _ _ _) * Ωmatᴴ)ᴴ * Hbar = Ωmat * M
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hrow_ne : ∀ (i : Fin (k + 1)) (j : Fin k),
        i ≠ j₀.castSucc → i ≠ j₀.succ → (Ωmat * M) i j = M i j := by
      intro i j hi1 hi2
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [Ωmat, fbsmrEmbeddedGivens_def]
        rw [Matrix.givensMatrix_apply_of_ne_row hi1 hi2,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
      · intro r _ hri
        simp only [Ωmat, fbsmrEmbeddedGivens_def]
        rw [Matrix.givensMatrix_apply_of_ne_row hi1 hi2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hri), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem
    have hcol_zero : ∀ (i : Fin (k + 1)) (j : Fin k),
        M j₀.castSucc j = 0 → M j₀.succ j = 0 →
        i = j₀.castSucc ∨ i = j₀.succ → (Ωmat * M) i j = 0 := by
      intro i j h1 h2 hi
      rw [Matrix.mul_apply, fin_sum_eq_add_two (Fin.castSucc_lt_succ (i := j₀)).ne]
      · rw [h1, h2, mul_zero, mul_zero, add_zero]
      · intro r hr1 hr2
        have hir : i ≠ r := by rcases hi with rfl | rfl <;> exact Ne.symm (by assumption)
        simp only [Ωmat, fbsmrEmbeddedGivens_def]
        rw [Matrix.givensMatrix_apply_of_ne_col hr1 hr2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hir), zero_mul]
    have hannih : (Ωmat * M) j₀.succ j₀ = 0 := by
      let v : EuclideanSpace 𝕜 (Fin (k + 1)) := WithLp.toLp 2 (fun r ↦ M r j₀)
      have hv1 : v.ofLp j₀.castSucc = h := rfl
      have hv2 : v.ofLp j₀.succ = (α : 𝕜) := hα
      have ha := (fbsmrEmbeddedGivens_toEuclideanLin_annihilate j₀ h α v hv1 hv2).2
      simpa [Ωmat, v, Matrix.toLpLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.mul_apply] using ha
    refine ⟨Q', ?_, ?_, ?_⟩
    · intro i j hj hji
      rw [hM']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · have hm1 : M j₀.castSucc j = 0 := hQ_lt j₀.castSucc j hjm (by simpa [j₀] using hjm)
        have hm2 : M j₀.succ j = 0 :=
          hQ_lt j₀.succ j hjm (by simp only [Fin.val_succ, j₀]; omega)
        by_cases hi1 : i = j₀.castSucc
        · exact hcol_zero i j hm1 hm2 (Or.inl hi1)
        · by_cases hi2 : i = j₀.succ
          · exact hcol_zero i j hm1 hm2 (Or.inr hi2)
          · rw [hrow_ne i j hi1 hi2]; exact hQ_lt i j hjm hji
      · have hj_eq : j = j₀ := Fin.ext rfl
        have hi1 : i ≠ j₀.castSucc := by
          intro heq; rw [hj_eq, heq] at hji; exact Nat.lt_irrefl _ hji
        by_cases hi2 : i = j₀.succ
        · rw [hj_eq, hi2]; exact hannih
        · rw [hj_eq, hrow_ne i j₀ hi1 hi2]
          refine hQ_ge i j₀ le_rfl ?_
          have hi_ne : i.1 ≠ j₀.1 + 1 := fun heq ↦ hi2 (Fin.ext (by simp [heq]))
          rw [hj_eq] at hji
          omega
    · intro i j hj hji
      rw [hM']
      have hi1 : i ≠ j₀.castSucc := fun heq ↦ by
        have : i.1 = m := by simp [heq, j₀]
        omega
      have hi2 : i ≠ j₀.succ := fun heq ↦ by
        have : i.1 = m + 1 := by simp [heq, j₀]
        omega
      rw [hrow_ne i j hi1 hi2]
      exact hQ_ge i j (Nat.le_of_succ_le hj) hji
    · intro j hj
      rw [hM']
      have hi1 : j.succ ≠ j₀.castSucc := fun heq ↦ by
        have h1 := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_castSucc, j₀] at h1
        omega
      have hi2 : j.succ ≠ j₀.succ := fun heq ↦ by
        have h1 := congrArg Fin.val heq
        simp only [Fin.val_succ, j₀] at h1
        omega
      rw [hrow_ne j.succ j hi1 hi2]
      exact hQ_sub j (Nat.le_of_succ_le hj)

/-- **Inductive Givens QR decomposition of an upper Hessenberg matrix** (`alg:PGMRES`,
`alg:FBSMR`): every upper Hessenberg matrix `Hbar : Matrix (Fin (k + 1)) (Fin k) 𝕜` with real
subdiagonal entries admits a unitary matrix `Qhat : unitaryGroup (Fin (k + 1)) 𝕜` (built
inductively from `fbsmrEmbeddedGivens`) and an upper triangular matrix
`Rhat : Matrix (Fin k) (Fin k) 𝕜` such that `Qhatᴴ * Hbar = [Rhat; 0]`. -/
theorem exists_fbsmrEmbeddedGivens_qr_of_hessenberg {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Hbar : Matrix (Fin (k + 1)) (Fin k) 𝕜)
    (hhess : ∀ (i : Fin (k + 1)) (j : Fin k), j.1 + 1 < i.1 → Hbar i j = 0)
    (hsub : ∀ j : Fin k, ∃ α : ℝ, Hbar j.succ j = (α : 𝕜)) :
    ∃ (Qhat : unitaryGroup (Fin (k + 1)) 𝕜) (Rhat : Matrix (Fin k) (Fin k) 𝕜),
      (∀ i j : Fin k, j < i → Rhat i j = 0) ∧
      (∀ j : Fin k,
        ((Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar) (Fin.last k) j = 0) ∧
      (∀ i j : Fin k,
        ((Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar) i.castSucc j = Rhat i j) := by
  obtain ⟨Qhat, hQ_lt, -, -⟩ := givens_qr_hessenberg_prefix Hbar hhess hsub k le_rfl
  refine ⟨Qhat,
    Matrix.of fun i j ↦
      ((Qhat : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜)ᴴ * Hbar) i.castSucc j,
    fun i j hji ↦ ?_, fun j ↦ ?_, fun _ _ ↦ rfl⟩
  · exact hQ_lt i.castSucc j j.isLt (by simpa using hji)
  · exact hQ_lt (Fin.last k) j j.isLt (by simp)

end GivensQR

end Papers.arxiv_2303_04251
