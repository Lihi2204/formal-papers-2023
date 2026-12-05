module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.RegularizedPolicy

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite-Horizon Aim-Price Series, Eq. (8) Factor Order, and Weight Symmetry

Formalization of the infinite-horizon aim-price series representation for the regularized LINDY
optimal pricing policy in Section 3.2 (Theorem 2, , Eq. (8)
) of Crapis, Moallemi, and Wang (2023), *Optimal Dynamic Fees for Blockchain
Resources*, together with exact finite-dimensional counterexamples and sharp repairs for two
matrix-algebraic discrepancies in the published statement of Theorem 2:

1. **Telescoping similarity and non-commuting geometric contraction**: Defining the Bellman gain
   matrix $M_s = \lambda (\lambda I + Q_s + B_s^\top B_s)^{-1}$, the Riccati step satisfies the
   similarity relation $Q_{s-1} Z_s = M_s Q_s$. Iterating along any time-varying sensitivity
   sequence gives $Z_{k+1} \cdots Z_{k+m} = Q_k^{-1} (M_{k+1} \cdots M_{k+m}) Q_{k+m}$, whose
   Euclidean contraction rate $(\lambda / (\lambda + c))^m$ yields unconditional convergence
   (`HasSum` and `tsum`) of the aim-price weights to $I$ and of the forward-ordered aim-price
   series to `lindyAimFromCoeffs`.
2. **Stationary equivalence and non-commuting Eq. (8) factor order**: For a constant sensitivity
   matrix $B_s \equiv B_0$ and stationary Riccati fixed point $(Q^*, R^*, \tau^*)$, the weight
   factors commute and Theorem 2 Eq. (8) holds verbatim. For time-varying non-commuting $B_s$
   satisfying Assumption 2 Eq. (6) (`mpcSensitivityRollout`), an explicit `Fin 2` counterexample
   proves that the forward-ordered series converges to `lindyAimFromCoeffs` whereas the
   reversed-product series $(I - Z_s) Z_{s-1} \cdots Z_{k+1}$ printed in Eq. (8) converges to a
   strictly different vector.
3. **Symmetry of $Z_s$**: Although $Z_s = (Q_s + B_s^\top B_s)^{-1} Q_s$ is generally asymmetric
   (and hence not symmetric positive definite) in dimension $n \ge 2$, the product $Q_s Z_s =
   Q_s (Q_s + B_s^\top B_s)^{-1} Q_s$ is always symmetric positive definite whenever $Q_s \succ 0$.

## Main declarations

- `Papers.arxiv_2309_12735.lindyGainM`,
  `Papers.arxiv_2309_12735.lindyQStep_mul_lindyWeightZ`,
  `Papers.arxiv_2309_12735.aimForwardProd_lindyWeightZ_eq`,
  `Papers.arxiv_2309_12735.vecNormSq_lindyGainM_mulVec_le`,
  `Papers.arxiv_2309_12735.vecNormSq_lindyQStep_mulVec_le`,
  `Papers.arxiv_2309_12735.tendsto_aimForwardProd_lindyWeightZ`,
  `Papers.arxiv_2309_12735.hasSum_aimForwardProd_lindyWeightZ_mul_one_sub`,
  `Papers.arxiv_2309_12735.tsum_aimForwardProd_lindyWeightZ_mul_one_sub`: Bellman gain matrix,
  telescoping similarity identity, elementary Euclidean contraction bounds, and geometric
  convergence of forward aim-weight products.
- `Papers.arxiv_2309_12735.iterPredMean`,
  `Papers.arxiv_2309_12735.hasSum_lindyAimFromCoeffs`,
  `Papers.arxiv_2309_12735.tsum_lindyAimFromCoeffs`,
  `Papers.arxiv_2309_12735.hasSum_lindyAimFromCoeffs_stationary`,
  `Papers.arxiv_2309_12735.tsum_lindyAimFromCoeffs_stationary`,
  `Papers.arxiv_2309_12735.hasSum_lindyAimFromCoeffs_mpcRollout`,
  `Papers.arxiv_2309_12735.tsum_lindyAimFromCoeffs_mpcRollout`: iterated conditional demand
  predictions and infinite-series `HasSum`/`tsum` convergence of the aim price in general,
  stationary, and MPC rollout regimes.
- `Papers.arxiv_2309_12735.posDef_mul_lindyWeightZ`,
  `Papers.arxiv_2309_12735.exists_lindyWeightZ_not_isSymm_counterexample`,
  `Papers.arxiv_2309_12735.exists_eq_aim_reversed_product_counterexample`: sharp positive
  definiteness repair for $Q_s Z_s$ and explicit `Fin 2` counterexamples to $Z_s$ symmetry and
  the reversed-order matrix product in Theorem 2 Eq. (8).

## Source correspondence

- Section 3.2 (`optimal-policy.tex`, Theorem 2 , lines 148–166):
  - Eq. (8) (, line 157): `hasSum_lindyAimFromCoeffs`, `tsum_lindyAimFromCoeffs`,
    `tsum_lindyAimFromCoeffs_stationary`, `tsum_lindyAimFromCoeffs_mpcRollout`,
    `exists_eq_aim_reversed_product_counterexample`.
  - Weight matrix properties (`optimal-policy.tex`, lines 159, 164):
    `tendsto_aimForwardProd_lindyWeightZ`, `hasSum_aimForwardProd_lindyWeightZ_mul_one_sub`,
    `tsum_aimForwardProd_lindyWeightZ_mul_one_sub`, `posDef_mul_lindyWeightZ`,
    `exists_lindyWeightZ_not_isSymm_counterexample`.
- Appendix A (`appendix-a-proofs.tex`, proof of Theorem 2, lines 73–88):
  - Telescoping iteration of the one-step aim-price recurrence: `lindyGainM`,
    `lindyQStep_mul_lindyWeightZ`, `aimForwardProd_lindyWeightZ_eq`,
    `hasSum_lindyAimFromCoeffs`.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix

/-! ### Elementary Euclidean Vector and Matrix Bounds -/

section EuclideanBounds
variable {ι : Type*} [Fintype ι]

private lemma vecNormSq_smul (c : ℝ) (v : ι → ℝ) :
    vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  rw [vecNormSq_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, vecNormSq_def]
  ring

private lemma dotProduct_sq_le_vecNormSq_mul (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  by_cases hu : vecNormSq u = 0
  · have hu0 : u = 0 := (vecNormSq_eq_zero_iff u).mp hu
    simp [hu0]
  · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
    let t : ℝ := -(u ⬝ᵥ v) / vecNormSq u
    have h0 : 0 ≤ vecNormSq (t • u + v) := vecNormSq_nonneg _
    have hexp :
        vecNormSq (t • u + v) =
          t ^ 2 * vecNormSq u + 2 * t * (u ⬝ᵥ v) + vecNormSq v := by
      rw [vecNormSq_def, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_comm v u,
        vecNormSq_def, vecNormSq_def]
      simp only [smul_eq_mul]
      ring
    rw [hexp] at h0
    have hmul := mul_nonneg hu_pos.le h0
    have hsimp :
        vecNormSq u * (t ^ 2 * vecNormSq u + 2 * t * (u ⬝ᵥ v) + vecNormSq v) =
          vecNormSq u * vecNormSq v - (u ⬝ᵥ v) ^ 2 := by
      dsimp only [t]
      field_simp [hu]
      ring
    linarith

private lemma sq_apply_le_vecNormSq (v : ι → ℝ) (i : ι) :
    (v i) ^ 2 ≤ vecNormSq v := by
  rw [sq, vecNormSq_apply]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)

private lemma abs_apply_le_sqrt_vecNormSq (v : ι → ℝ) (i : ι) :
    |v i| ≤ Real.sqrt (vecNormSq v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_apply_le_vecNormSq v i)

private lemma vecNormSq_sub_le (u v : ι → ℝ) :
    vecNormSq (u - v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  have h1 : 0 ≤ vecNormSq (u + v) := vecNormSq_nonneg (u + v)
  have hpar :
      vecNormSq (u - v) + vecNormSq (u + v) = 2 * vecNormSq u + 2 * vecNormSq v := by
    rw [vecNormSq_def, vecNormSq_def, vecNormSq_def, vecNormSq_def, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
    ring
  linarith

private lemma frobSq_nonneg (A : Matrix ι ι ℝ) :
    0 ≤ ∑ i : ι, vecNormSq (A i) :=
  Finset.sum_nonneg fun i _ ↦ vecNormSq_nonneg (A i)

private lemma vecNormSq_mulVec_le_frobSq (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecNormSq (A *ᵥ v) ≤ (∑ i : ι, vecNormSq (A i)) * vecNormSq v := by
  rw [vecNormSq_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change (A i ⬝ᵥ v) * (A i ⬝ᵥ v) ≤ vecNormSq (A i) * vecNormSq v
  rw [← sq]
  exact dotProduct_sq_le_vecNormSq_mul (A i) v

private lemma abs_entry_le_sum_abs (A : Matrix ι ι ℝ) (i j : ι) :
    |A i j| ≤ ∑ i' : ι, ∑ j' : ι, |A i' j'| :=
  (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (A i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (A i' j'))
      (Finset.mem_univ i))

private lemma frobSq_transpose_le_of_entry_bound
    (A : Matrix ι ι ℝ) {C : ℝ} (hC : ∀ i j : ι, |A i j| ≤ C) :
    ∑ i : ι, vecNormSq (Aᵀ i) ≤ (Fintype.card ι : ℝ) ^ 2 * C ^ 2 := by
  have hrow : ∀ i : ι, vecNormSq (Aᵀ i) ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
    intro i
    rw [vecNormSq_apply]
    calc
      ∑ j : ι, Aᵀ i j * Aᵀ i j = ∑ j : ι, |A j i| ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, sq_abs, sq]
      _ ≤ ∑ _j : ι, C ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hC j i) 2
      _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ i : ι, vecNormSq (Aᵀ i) ≤ ∑ _i : ι, ((Fintype.card ι : ℝ) * C ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (Fintype.card ι : ℝ) ^ 2 * C ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

private lemma dotProduct_transpose_mul_self (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = vecNormSq (B *ᵥ v) := by
  rw [vecNormSq_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, dotProduct_comm]

private lemma posDef_transpose_mul_self_of_coercive
    {B : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v)) :
    (Bᵀ * B).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_conjTranspose_mul_self B, fun v hv ↦ ?_⟩
  change 0 < v ⬝ᵥ ((Bᵀ * B) *ᵥ v)
  have hv_pos : 0 < vecNormSq v :=
    lt_of_le_of_ne (vecNormSq_nonneg v) (fun h ↦ hv ((vecNormSq_eq_zero_iff v).mp h.symm))
  exact lt_of_lt_of_le (mul_pos hc hv_pos) (hB v)

variable [DecidableEq ι]

private lemma vecNormSq_single_one (j : ι) :
    vecNormSq (Pi.single j (1 : ℝ)) = 1 := by
  rw [vecNormSq_apply]
  simp [Pi.single_apply]

private lemma mulVec_single_one_apply (A : Matrix ι ι ℝ) (i j : ι) :
    (A *ᵥ Pi.single j (1 : ℝ)) i = A i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma isUnit_of_coercive
    {B : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v)) :
    IsUnit B := by
  have hBTB : IsUnit (Bᵀ * B) := (posDef_transpose_mul_self_of_coercive hc hB).isUnit
  rw [Matrix.isUnit_iff_isUnit_det] at hBTB ⊢
  rw [Matrix.det_mul, Matrix.det_transpose] at hBTB
  exact isUnit_of_mul_isUnit_left hBTB

private lemma coercive_of_isUnit {B : Matrix ι ι ℝ} (hB : IsUnit B) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
  let M : ℝ := (∑ i : ι, vecNormSq (B⁻¹ i)) + 1
  have hM_pos : 0 < M := by linarith [frobSq_nonneg B⁻¹]
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun v ↦ ?_⟩
  have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((B.isUnit_iff_isUnit_det).mp hB)
  have hv : v = B⁻¹ *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec]
  have hle1 : vecNormSq v ≤ (∑ i : ι, vecNormSq (B⁻¹ i)) * vecNormSq (B *ᵥ v) := by
    conv_lhs => rw [hv]
    exact vecNormSq_mulVec_le_frobSq B⁻¹ (B *ᵥ v)
  have hle2 : vecNormSq v ≤ M * vecNormSq (B *ᵥ v) := by
    have := vecNormSq_nonneg (B *ᵥ v)
    dsimp only [M]
    nlinarith
  rw [dotProduct_transpose_mul_self]
  calc
    M⁻¹ * vecNormSq v ≤ M⁻¹ * (M * vecNormSq (B *ᵥ v)) :=
      mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr hM_pos.le)
    _ = vecNormSq (B *ᵥ v) := by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]

private lemma vecNormSq_marketClearingPrice_le
    {Bs : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ ((Bsᵀ * Bs) *ᵥ v))
    (t a : ι → ℝ) :
    vecNormSq (marketClearingPrice Bs t a) ≤ c⁻¹ * vecNormSq (t - a) := by
  have hU : IsUnit Bs := isUnit_of_coercive hc hB
  have hBinv : Bs * Bs⁻¹ = 1 := Matrix.mul_nonsing_inv Bs ((Bs.isUnit_iff_isUnit_det).mp hU)
  have hMul : Bs *ᵥ marketClearingPrice Bs t a = t - a := by
    rw [marketClearingPrice_def, Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec]
  have hcoerc := hB (marketClearingPrice Bs t a)
  rw [dotProduct_transpose_mul_self, hMul] at hcoerc
  calc
    vecNormSq (marketClearingPrice Bs t a) =
        c⁻¹ * (c * vecNormSq (marketClearingPrice Bs t a)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * vecNormSq (t - a) := mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hc.le)

end EuclideanBounds

/-! ### Telescoping Similarity Identity and Geometric Contraction -/

section TelescopingAndContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Regularized Bellman gain matrix $M_s = \lambda (\lambda I + Q_s + B_s^\top B_s)^{-1}$
intertwining the backward Riccati step $Q_{s-1}$ and the aim-price weight matrix $Z_s$. -/
noncomputable def lindyGainM (lam : ℝ) (QNext BNext : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  lam • (lindyHessian lam QNext BNext)⁻¹

/-- Right cancellation `lindyGainM lam QNext BNext * lindyHessian lam QNext BNext = lam • 1`
whenever the Bellman Hessian is invertible. -/
theorem lindyGainM_mul_lindyHessian
    (lam : ℝ) {QNext BNext : Matrix ι ι ℝ}
    (hH : IsUnit (lindyHessian lam QNext BNext)) :
    lindyGainM lam QNext BNext * lindyHessian lam QNext BNext = lam • (1 : Matrix ι ι ℝ) := by
  have hHinv : (lindyHessian lam QNext BNext)⁻¹ * lindyHessian lam QNext BNext = 1 :=
    Matrix.nonsing_inv_mul _ (((lindyHessian lam QNext BNext).isUnit_iff_isUnit_det).mp hH)
  rw [lindyGainM, Matrix.smul_mul, hHinv]

/-- Left cancellation `lindyHessian lam QNext BNext * lindyGainM lam QNext BNext = lam • 1`
whenever the Bellman Hessian is invertible. -/
theorem lindyHessian_mul_lindyGainM
    (lam : ℝ) {QNext BNext : Matrix ι ι ℝ}
    (hH : IsUnit (lindyHessian lam QNext BNext)) :
    lindyHessian lam QNext BNext * lindyGainM lam QNext BNext = lam • (1 : Matrix ι ι ℝ) := by
  have hHinv : lindyHessian lam QNext BNext * (lindyHessian lam QNext BNext)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (((lindyHessian lam QNext BNext).isUnit_iff_isUnit_det).mp hH)
  rw [lindyGainM, Matrix.mul_smul, hHinv]

/-- One-step intertwining identity between `lindyQStep`, `lindyWeightZ`, and `lindyGainM`:
$Q_{s-1} Z_s = M_s Q_s$. -/
theorem lindyQStep_mul_lindyWeightZ
    (lam : ℝ) {QNext BNext : Matrix ι ι ℝ}
    (hQB : IsUnit (QNext + BNextᵀ * BNext))
    (hH : IsUnit (lindyHessian lam QNext BNext)) :
    lindyQStep lam QNext BNext * lindyWeightZ QNext BNext =
      lindyGainM lam QNext BNext * QNext := by
  set M := QNext + BNextᵀ * BNext
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((M.isUnit_iff_isUnit_det).mp hQB)
  rw [lindyQStep_eq_smul_inv_mul lam hH, lindyWeightZ_def, lindyGainM, Matrix.smul_mul,
    Matrix.smul_mul]
  congr 1
  calc
    (lindyHessian lam QNext BNext)⁻¹ * M * (M⁻¹ * QNext) =
        (lindyHessian lam QNext BNext)⁻¹ * (M * M⁻¹) * QNext := by simp only [Matrix.mul_assoc]
    _ = (lindyHessian lam QNext BNext)⁻¹ * QNext := by rw [hMinv, Matrix.mul_one]

/-- Iterated intertwining identity along a backward Riccati trajectory:
$Q_k (Z_{k+1} \cdots Z_{k+m}) = (M_{k+1} \cdots M_{k+m}) Q_{k+m}$. -/
theorem mul_aimForwardProd_lindyWeightZ_eq
    (lam : ℝ) (Q B : ℕ → Matrix ι ι ℝ)
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (hQB : ∀ s : ℕ, IsUnit (Q (s + 1) + (B (s + 1))ᵀ * B (s + 1)))
    (hH : ∀ s : ℕ, IsUnit (lindyHessian lam (Q (s + 1)) (B (s + 1))))
    (k m : ℕ) :
    Q k * aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m =
      aimForwardProd (fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))) m * Q (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : k + m + 1 = k + 1 + m := by omega
    have hidx' : k + (m + 1) = k + 1 + m := by omega
    rw [aimForwardProd_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hQStep (k + m)]
    have hStep :
        lindyQStep lam (Q (k + m + 1)) (B (k + m + 1)) *
            lindyWeightZ (Q (k + 1 + m)) (B (k + 1 + m)) =
          lindyGainM lam (Q (k + 1 + m)) (B (k + 1 + m)) * Q (k + (m + 1)) := by
      rw [hidx, hidx']
      exact lindyQStep_mul_lindyWeightZ lam (by simpa [hidx] using hQB (k + m))
        (by simpa [hidx] using hH (k + m))
    rw [hStep, ← Matrix.mul_assoc, aimForwardProd_succ]

/-- Telescoping similarity identity expressing the forward product of aim-price weight matrices in
terms of the contracting Bellman gain matrices:
$Z_{k+1} \cdots Z_{k+m} = Q_k^{-1} (M_{k+1} \cdots M_{k+m}) Q_{k+m}$. -/
theorem aimForwardProd_lindyWeightZ_eq
    (lam : ℝ) (Q B : ℕ → Matrix ι ι ℝ)
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (hQB : ∀ s : ℕ, IsUnit (Q (s + 1) + (B (s + 1))ᵀ * B (s + 1)))
    (hH : ∀ s : ℕ, IsUnit (lindyHessian lam (Q (s + 1)) (B (s + 1))))
    {k : ℕ} (hQk : IsUnit (Q k)) (m : ℕ) :
    aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m =
      (Q k)⁻¹ *
        aimForwardProd (fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))) m *
        Q (k + m) := by
  have hQinv : (Q k)⁻¹ * Q k = 1 :=
    Matrix.nonsing_inv_mul (Q k) (((Q k).isUnit_iff_isUnit_det).mp hQk)
  have hmul := mul_aimForwardProd_lindyWeightZ_eq lam Q B hQStep hQB hH k m
  calc
    aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m =
        ((Q k)⁻¹ * Q k) *
          aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m := by
      rw [hQinv, Matrix.one_mul]
    _ = (Q k)⁻¹ * (Q k *
          aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m) := by
      rw [Matrix.mul_assoc]
    _ = (Q k)⁻¹ *
          aimForwardProd (fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))) m *
          Q (k + m) := by
      rw [hmul, Matrix.mul_assoc]

/-- Elementary Euclidean contraction bound for `lindyGainM`: whenever $\lambda > 0$, $c > 0$,
$Q_{\mathrm{next}} \succeq 0$, and $B_{\mathrm{next}}^\top B_{\mathrm{next}} \succeq c I$,
$\|M_{\mathrm{next}} v\|_2^2 \le (\lambda / (\lambda + c))^2 \|v\|_2^2$. -/
theorem vecNormSq_lindyGainM_mulVec_le
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {QNext BNext : Matrix ι ι ℝ} (hQ : QNext.PosSemidef)
    (hB : ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ ((BNextᵀ * BNext) *ᵥ v))
    (v : ι → ℝ) :
    vecNormSq (lindyGainM lam QNext BNext *ᵥ v) ≤
      (lam / (lam + c)) ^ 2 * vecNormSq v := by
  set H := lindyHessian lam QNext BNext
  have hH : IsUnit H := isUnit_lindyHessian hlam hQ BNext
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H ((H.isUnit_iff_isUnit_det).mp hH)
  set u := H⁻¹ *ᵥ v
  have hHu : H *ᵥ u = v := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hHinv, Matrix.one_mulVec]
  have hGain : lindyGainM lam QNext BNext *ᵥ v = lam • u := by
    rw [lindyGainM, Matrix.smul_mulVec]
  have hvu_lb : (lam + c) * vecNormSq u ≤ v ⬝ᵥ u := by
    have hdot :
        v ⬝ᵥ u = lam * vecNormSq u + u ⬝ᵥ (QNext *ᵥ u) + u ⬝ᵥ ((BNextᵀ * BNext) *ᵥ u) := by
      rw [← hHu, dotProduct_comm (H *ᵥ u) u]
      dsimp only [H]
      rw [lindyHessian_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
        vecNormSq_def]
    have hQu : 0 ≤ u ⬝ᵥ (QNext *ᵥ u) := hQ.dotProduct_mulVec_nonneg u
    have hBu := hB u
    linarith
  have hlc_pos : 0 < lam + c := by linarith
  have hsq : (lam + c) ^ 2 * vecNormSq u ≤ vecNormSq v := by
    by_cases hu0 : vecNormSq u = 0
    · rw [hu0, mul_zero]
      exact vecNormSq_nonneg v
    · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu0)
      have hcs := dotProduct_sq_le_vecNormSq_mul v u
      have hsq_both : ((lam + c) * vecNormSq u) ^ 2 ≤ (v ⬝ᵥ u) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hlc_pos.le hu_pos.le) hvu_lb 2
      have hprod : ((lam + c) ^ 2 * vecNormSq u) * vecNormSq u ≤ vecNormSq v * vecNormSq u := by
        have hrew : ((lam + c) * vecNormSq u) ^ 2 =
          ((lam + c) ^ 2 * vecNormSq u) * vecNormSq u := by
          ring
        linarith
      exact le_of_mul_le_mul_right hprod hu_pos
  rw [hGain, vecNormSq_smul, div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlc_pos)]
  calc
    lam ^ 2 * vecNormSq u * (lam + c) ^ 2 = lam ^ 2 * ((lam + c) ^ 2 * vecNormSq u) := by ring
    _ ≤ lam ^ 2 * vecNormSq v := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)

/-- Uniform Euclidean norm upper bound on `lindyQStep`: whenever $\lambda > 0$ and
$Q_{\mathrm{next}} \succeq 0$, $\|(\mathrm{lindyQStep}\ \lambda\ Q_{\mathrm{next}}\
B_{\mathrm{next}}) v\|_2^2 \le \lambda^2 \|v\|_2^2$. -/
theorem vecNormSq_lindyQStep_mulVec_le
    {lam : ℝ} (hlam : 0 < lam) {QNext : Matrix ι ι ℝ} (hQ : QNext.PosSemidef)
    (BNext : Matrix ι ι ℝ) (v : ι → ℝ) :
    vecNormSq (lindyQStep lam QNext BNext *ᵥ v) ≤ lam ^ 2 * vecNormSq v := by
  set H := lindyHessian lam QNext BNext
  have hH : IsUnit H := isUnit_lindyHessian hlam hQ BNext
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H ((H.isUnit_iff_isUnit_det).mp hH)
  set u := H⁻¹ *ᵥ v
  have hHu : H *ᵥ u = v := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hHinv, Matrix.one_mulVec]
  have hQv : lindyQStep lam QNext BNext *ᵥ v = lam • (v - lam • u) := by
    rw [lindyQStep_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, smul_sub, smul_smul, ← sq]
  have hQB : (QNext + BNextᵀ * BNext).PosSemidef :=
    hQ.add (Matrix.posSemidef_conjTranspose_mul_self BNext)
  have hvu : lam * vecNormSq u ≤ v ⬝ᵥ u := by
    have hdot : v ⬝ᵥ u = lam * vecNormSq u + u ⬝ᵥ ((QNext + BNextᵀ * BNext) *ᵥ u) := by
      rw [← hHu, dotProduct_comm (H *ᵥ u) u]
      dsimp only [H]
      rw [lindyHessian_eq_smul_one_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, vecNormSq_def]
    have hnn : 0 ≤ u ⬝ᵥ ((QNext + BNextᵀ * BNext) *ᵥ u) := hQB.dotProduct_mulVec_nonneg u
    linarith
  have hsub : vecNormSq (v - lam • u) ≤ vecNormSq v := by
    have hexp :
        vecNormSq (v - lam • u) =
          vecNormSq v - 2 * lam * (v ⬝ᵥ u) + lam ^ 2 * vecNormSq u := by
      rw [vecNormSq_def, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_comm u v,
        vecNormSq_def, vecNormSq_def]
      simp only [smul_eq_mul]
      ring
    have hu_nonneg : 0 ≤ vecNormSq u := vecNormSq_nonneg u
    nlinarith
  rw [hQv, vecNormSq_smul]
  exact mul_le_mul_of_nonneg_left hsub (sq_nonneg lam)

/-- Geometric contraction of forward products of Bellman gain matrices `lindyGainM`. -/
theorem vecNormSq_aimForwardProd_lindyGainM_mulVec_le
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Q B : ℕ → Matrix ι ι ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosSemidef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (k m : ℕ) (v : ι → ℝ) :
    vecNormSq (aimForwardProd (fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))) m *ᵥ v) ≤
      ((lam / (lam + c)) ^ m) ^ 2 * vecNormSq v := by
  induction m generalizing v with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    rw [aimForwardProd_succ, ← Matrix.mulVec_mulVec]
    have hstep :=
      vecNormSq_lindyGainM_mulVec_le hlam hc (hQPos (k + 1 + m)) (hBCoerc (k + 1 + m)) v
    calc
      vecNormSq
          (aimForwardProd (fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))) m *ᵥ
            (lindyGainM lam (Q (k + 1 + m)) (B (k + 1 + m)) *ᵥ v)) ≤
          ((lam / (lam + c)) ^ m) ^ 2 *
            vecNormSq (lindyGainM lam (Q (k + 1 + m)) (B (k + 1 + m)) *ᵥ v) := ih _
      _ ≤ ((lam / (lam + c)) ^ m) ^ 2 * ((lam / (lam + c)) ^ 2 * vecNormSq v) :=
        mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
      _ = ((lam / (lam + c)) ^ (m + 1)) ^ 2 * vecNormSq v := by rw [pow_succ]; ring

/-- Geometric decay bound for the forward product of aim-price weight matrices `lindyWeightZ`
acting on any vector $v$. -/
theorem vecNormSq_aimForwardProd_lindyWeightZ_mulVec_le
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Q B : ℕ → Matrix ι ι ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosSemidef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (k m : ℕ) (v : ι → ℝ) :
    vecNormSq (aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m *ᵥ v) ≤
      (∑ i : ι, vecNormSq ((Q k)⁻¹ i)) * lam ^ 2 * ((lam / (lam + c)) ^ m) ^ 2 * vecNormSq v := by
  have hQB : ∀ s : ℕ, (Q (s + 1) + (B (s + 1))ᵀ * B (s + 1)).PosDef := fun s ↦
    (posDef_transpose_mul_self_of_coercive hc (hBCoerc (s + 1))).posSemidef_add (hQPos (s + 1))
  have hH : ∀ s : ℕ, IsUnit (lindyHessian lam (Q (s + 1)) (B (s + 1))) := fun s ↦
    isUnit_lindyHessian hlam (hQPos (s + 1)) (B (s + 1))
  have hQk : IsUnit (Q k) := by
    rw [hQStep k]
    exact (posDef_lindyQStep hlam (hQPos (k + 1)) (hQB k)).isUnit
  rw [aimForwardProd_lindyWeightZ_eq lam Q B hQStep (fun s ↦ (hQB s).isUnit) hH hQk m,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 := vecNormSq_mulVec_le_frobSq (Q k)⁻¹
    (aimForwardProd (fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))) m *ᵥ
      (Q (k + m) *ᵥ v))
  have h2 := vecNormSq_aimForwardProd_lindyGainM_mulVec_le hlam hc Q B hQPos hBCoerc k m
    (Q (k + m) *ᵥ v)
  have h3 : vecNormSq (Q (k + m) *ᵥ v) ≤ lam ^ 2 * vecNormSq v := by
    rw [hQStep (k + m)]
    exact vecNormSq_lindyQStep_mulVec_le hlam (hQPos (k + m + 1)) (B (k + m + 1)) v
  have hfrob := frobSq_nonneg (Q k)⁻¹
  calc
    vecNormSq ((Q k)⁻¹ *ᵥ
        (aimForwardProd (fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))) m *ᵥ
          (Q (k + m) *ᵥ v))) ≤
        (∑ i : ι, vecNormSq ((Q k)⁻¹ i)) *
          (((lam / (lam + c)) ^ m) ^ 2 * vecNormSq (Q (k + m) *ᵥ v)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hfrob)
    _ ≤ (∑ i : ι, vecNormSq ((Q k)⁻¹ i)) *
          (((lam / (lam + c)) ^ m) ^ 2 * (lam ^ 2 * vecNormSq v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) hfrob
    _ = (∑ i : ι, vecNormSq ((Q k)⁻¹ i)) * lam ^ 2 * ((lam / (lam + c)) ^ m) ^ 2 *
          vecNormSq v := by ring

private lemma abs_aimForwardProd_lindyWeightZ_mulVec_le
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Q B : ℕ → Matrix ι ι ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosSemidef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (k m : ℕ) (v : ι → ℝ) (i : ι) :
    |(aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m *ᵥ v) i| ≤
      Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * Real.sqrt (vecNormSq v) *
        (lam / (lam + c)) ^ m := by
  have hρ_nonneg : 0 ≤ lam / (lam + c) := div_nonneg hlam.le (by linarith)
  have hsq :=
    vecNormSq_aimForwardProd_lindyWeightZ_mulVec_le hlam hc Q B hQPos hBCoerc hQStep k m v
  refine (abs_apply_le_sqrt_vecNormSq _ i).trans ((Real.sqrt_le_sqrt hsq).trans_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (frobSq_nonneg _) (sq_nonneg _)) (sq_nonneg _)),
    Real.sqrt_mul (mul_nonneg (frobSq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (frobSq_nonneg _), Real.sqrt_sq hlam.le,
    Real.sqrt_sq (pow_nonneg hρ_nonneg m)]
  ring

/-- Geometric convergence to zero of the forward product of aim-price weight matrices
$Z_{k+1} Z_{k+2} \cdots Z_{k+m} \to 0$ as $m \to \infty$ along any uniformly coercive
sensitivity sequence. -/
theorem tendsto_aimForwardProd_lindyWeightZ
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Q B : ℕ → Matrix ι ι ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosSemidef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (k : ℕ) :
    Filter.Tendsto
      (aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))))
      Filter.atTop (nhds 0) := by
  have hρ_nonneg : 0 ≤ lam / (lam + c) := div_nonneg hlam.le (by linarith)
  have hρ_lt : lam / (lam + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  let C : ℝ := Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam
  have hUpper : Filter.Tendsto (fun m : ℕ ↦ C * (lam / (lam + c)) ^ m) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).const_mul C
  refine squeeze_zero_norm (fun m ↦ ?_) hUpper
  rw [Real.norm_eq_abs, ← mulVec_single_one_apply
    (aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m) i j]
  have h :=
    abs_aimForwardProd_lindyWeightZ_mulVec_le hlam hc Q B hQPos hBCoerc hQStep k m
      (Pi.single j (1 : ℝ)) i
  rw [vecNormSq_single_one] at h
  simpa [C] using h

/-- Unconditional infinite-horizon `HasSum` identity for the forward-ordered aim-price weight
matrices: $\sum_{m=0}^\infty Z_{k+1} \cdots Z_{k+m} (I - Z_{k+1+m}) = I$. -/
theorem hasSum_aimForwardProd_lindyWeightZ_mul_one_sub
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Q B : ℕ → Matrix ι ι ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosSemidef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (k : ℕ) :
    HasSum
      (fun m ↦
        aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m *
          ((1 : Matrix ι ι ℝ) - lindyWeightZ (Q (k + 1 + m)) (B (k + 1 + m))))
      1 := by
  let Z : ℕ → Matrix ι ι ℝ := fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))
  have hLim := tendsto_aimForwardProd_lindyWeightZ hlam hc Q B hQPos hBCoerc hQStep k
  have hρ_nonneg : 0 ≤ lam / (lam + c) := div_nonneg hlam.le (by linarith)
  have hρ_lt : lam / (lam + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let C : ℝ := Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * (1 + lam / (lam + c))
  have hSum : Summable (fun m ↦ aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) := by
    refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left C) fun m ↦ ?_
    have hdiff :
        (aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) i j =
          aimForwardProd Z m i j - aimForwardProd Z (m + 1) i j := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← aimForwardProd_succ, Matrix.sub_apply]
    rw [Real.norm_eq_abs, hdiff]
    have hm :=
      abs_aimForwardProd_lindyWeightZ_mulVec_le hlam hc Q B hQPos hBCoerc hQStep k m
        (Pi.single j (1 : ℝ)) i
    have hm1 :=
      abs_aimForwardProd_lindyWeightZ_mulVec_le hlam hc Q B hQPos hBCoerc hQStep k (m + 1)
        (Pi.single j (1 : ℝ)) i
    rw [mulVec_single_one_apply, vecNormSq_single_one, Real.sqrt_one, mul_one] at hm hm1
    calc
      |aimForwardProd Z m i j - aimForwardProd Z (m + 1) i j| ≤
          |aimForwardProd Z m i j| + |aimForwardProd Z (m + 1) i j| := abs_sub _ _
      _ ≤ Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * (lam / (lam + c)) ^ m +
            Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * (lam / (lam + c)) ^ (m + 1) :=
        add_le_add hm hm1
      _ = C * (lam / (lam + c)) ^ m := by dsimp only [C]; rw [pow_succ]; ring
  exact hasSum_aimForwardProd_mul_one_sub hSum hLim

/-- Unconditional infinite-horizon `tsum` identity for the forward-ordered aim-price weight
matrices: $\sum_{m=0}^\infty Z_{k+1} \cdots Z_{k+m} (I - Z_{k+1+m}) = I$. -/
theorem tsum_aimForwardProd_lindyWeightZ_mul_one_sub
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Q B : ℕ → Matrix ι ι ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosSemidef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (k : ℕ) :
    (∑' m : ℕ,
      aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m *
        ((1 : Matrix ι ι ℝ) - lindyWeightZ (Q (k + 1 + m)) (B (k + 1 + m)))) = 1 :=
  (hasSum_aimForwardProd_lindyWeightZ_mul_one_sub hlam hc Q B hQPos hBCoerc hQStep k).tsum_eq

end TelescopingAndContraction

/-! ### Iterated Conditional Demand Predictions and Infinite-Series Aim-Price Convergence -/

section AimPriceInfiniteSeries
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- $m$-step iterated conditional expectation of future potential demand
$\mathbf{E}[d_{k+1+m} \mid I_k]$ generated by iterating `kalmanPredMean Ad μd` starting from
$a_{k+1}^d = \mathbf{E}[d_{k+1} \mid I_k]$. -/
def iterPredMean (Ad : Matrix ι ι ℝ) (μd a : ι → ℝ) : ℕ → ι → ℝ
  | 0 => a
  | m + 1 => kalmanPredMean Ad μd (iterPredMean Ad μd a m)

/-- Base case `iterPredMean Ad μd a 0 = a`. -/
@[simp, grind =] lemma iterPredMean_zero (Ad : Matrix ι ι ℝ) (μd a : ι → ℝ) :
    iterPredMean Ad μd a 0 = a := by rfl

/-- One-step recursion
`iterPredMean Ad μd a (m + 1) = kalmanPredMean Ad μd (iterPredMean Ad μd a m)`. -/
@[simp, grind =] lemma iterPredMean_succ (Ad : Matrix ι ι ℝ) (μd a : ι → ℝ) (m : ℕ) :
    iterPredMean Ad μd a (m + 1) = kalmanPredMean Ad μd (iterPredMean Ad μd a m) := by rfl

/-- `iterPredMean` coincides with the deterministic (zero-noise) `meanRevertingTrajectory`. -/
theorem iterPredMean_eq_meanRevertingTrajectory
    (Ad : Matrix ι ι ℝ) (μd a : ι → ℝ) (m : ℕ) :
    iterPredMean Ad μd a m = meanRevertingTrajectory Ad μd a (fun _ ↦ 0) m := by
  induction m with
  | zero => rw [iterPredMean_zero, meanRevertingTrajectory_zero]
  | succ m ih =>
    rw [iterPredMean_succ, meanRevertingTrajectory_succ, ih, kalmanPredMean_def,
      meanRevertingStep_def, add_zero]

/-- Closed-form centered deviation of `iterPredMean`:
$\mathbf{E}[d_{k+1+m} \mid I_k] - \mu^d = (A^d)^m (a_{k+1}^d - \mu^d)$. -/
theorem iterPredMean_sub_mean (Ad : Matrix ι ι ℝ) (μd a : ι → ℝ) (m : ℕ) :
    iterPredMean Ad μd a m - μd = (Ad ^ m) *ᵥ (a - μd) := by
  rw [iterPredMean_eq_meanRevertingTrajectory, meanRevertingTrajectory_zero_noise_sub_mean]

/-- Full infinite-horizon `HasSum` aim-price convergence theorem (Section 3.2, Theorem 2,
, Eq. (8) corrected forward factor order): along any uniformly
coercive sensitivity trajectory $B_s$ and bounded Riccati solution $(Q_s, R_s, \tau_s)$, the
forward-ordered weighted sum of future expected market-clearing prices converges unconditionally
to `lindyAimFromCoeffs (Q k) (R k) (τ k) aNext`. -/
theorem hasSum_lindyAimFromCoeffs
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R B : ℕ → Matrix ι ι ℝ) (τ : ℕ → ι → ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosDef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (hRStep : ∀ s : ℕ, R s = lindyRStep lam Ad (Q (s + 1)) (R (s + 1)) (B (s + 1)))
    (hτStep : ∀ s : ℕ, τ s =
      lindyTauStep lam Ad μd t (Q (s + 1)) (R (s + 1)) (τ (s + 1)) (B (s + 1)))
    (hRBound : ∃ C_R : ℝ, ∀ s : ℕ, ∀ i j : ι, |R s i j| ≤ C_R)
    (hτBound : ∃ C_τ : ℝ, ∀ s : ℕ, vecNormSq (τ s) ≤ C_τ)
    (aNext : ι → ℝ)
    (haBound : ∃ C_a : ℝ, ∀ m : ℕ, vecNormSq (iterPredMean Ad μd aNext m) ≤ C_a)
    (k : ℕ) :
    HasSum
      (fun m ↦
        (aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m *
            ((1 : Matrix ι ι ℝ) - lindyWeightZ (Q (k + 1 + m)) (B (k + 1 + m)))) *ᵥ
          marketClearingPrice (B (k + 1 + m)) t (iterPredMean Ad μd aNext m))
      (lindyAimFromCoeffs (Q k) (R k) (τ k) aNext) := by
  let Z : ℕ → Matrix ι ι ℝ := fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))
  let M : ℕ → Matrix ι ι ℝ := fun j ↦ lindyGainM lam (Q (k + 1 + j)) (B (k + 1 + j))
  let pBar : ℕ → ι → ℝ := fun m ↦
    marketClearingPrice (B (k + 1 + m)) t (iterPredMean Ad μd aNext m)
  let aim : ℕ → ι → ℝ := fun m ↦
    lindyAimFromCoeffs (Q (k + m)) (R (k + m)) (τ (k + m)) (iterPredMean Ad μd aNext m)
  have hQPSD : ∀ s : ℕ, (Q s).PosSemidef := fun s ↦ (hQPos s).posSemidef
  have hQBPos : ∀ s : ℕ, (Q (s + 1) + (B (s + 1))ᵀ * B (s + 1)).PosDef := fun s ↦
    (posDef_transpose_mul_self_of_coercive hc (hBCoerc (s + 1))).posSemidef_add (hQPSD (s + 1))
  have hH : ∀ s : ℕ, IsUnit (lindyHessian lam (Q (s + 1)) (B (s + 1))) := fun s ↦
    isUnit_lindyHessian hlam (hQPSD (s + 1)) (B (s + 1))
  have hRec : ∀ m : ℕ, aim m = ((1 : Matrix ι ι ℝ) - Z m) *ᵥ pBar m + Z m *ᵥ aim (m + 1) := by
    intro m
    have hidx : k + m + 1 = k + 1 + m := by omega
    have hidx' : k + (m + 1) = k + 1 + m := by omega
    dsimp only [aim, Z, pBar]
    rw [hQStep (k + m), hRStep (k + m), hτStep (k + m), hidx, hidx', iterPredMean_succ]
    exact lindyAimFromCoeffs_eq_one_sub_weightZ_add hlam.ne' Ad μd t
      (R (k + 1 + m)) (τ (k + 1 + m)) (by simpa [hidx] using (hQBPos (k + m)).isUnit)
      (by simpa [hidx] using hH (k + m)) (hQPos (k + 1 + m)).isUnit
      (isUnit_of_coercive hc (hBCoerc (k + 1 + m))) (iterPredMean Ad μd aNext m)
  rcases hRBound with ⟨C_R, hCR⟩
  rcases hτBound with ⟨C_τ, hCτ⟩
  rcases haBound with ⟨C_a, hCa⟩
  let Mp : ℝ := c⁻¹ * (2 * vecNormSq t + 2 * C_a)
  have hpBar_bound : ∀ m : ℕ, vecNormSq (pBar m) ≤ Mp := fun m ↦ by
    have hsub : vecNormSq (t - iterPredMean Ad μd aNext m) ≤ 2 * vecNormSq t + 2 * C_a := by
      linarith [vecNormSq_sub_le t (iterPredMean Ad μd aNext m), hCa m]
    exact (vecNormSq_marketClearingPrice_le hc (hBCoerc (k + 1 + m)) t _).trans
      (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hc.le))
  have hρ_nonneg : 0 ≤ lam / (lam + c) := div_nonneg hlam.le (by linarith)
  have hρ_lt : lam / (lam + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hSummable :
      Summable (fun m ↦ (aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) *ᵥ pBar m) := by
    refine Pi.summable.mpr fun i ↦ ?_
    let K_s : ℝ :=
      Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * Real.sqrt Mp * (1 + lam / (lam + c))
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left K_s) fun m ↦ ?_
    have hsplit :
        ((aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) *ᵥ pBar m) i =
          (aimForwardProd Z m *ᵥ pBar m) i - (aimForwardProd Z (m + 1) *ᵥ pBar m) i := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← aimForwardProd_succ, Matrix.sub_mulVec, Pi.sub_apply]
    rw [Real.norm_eq_abs, hsplit]
    have hsqrt_p := Real.sqrt_le_sqrt (hpBar_bound m)
    have hcoef_nn : 0 ≤ Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam :=
      mul_nonneg (Real.sqrt_nonneg _) hlam.le
    have hterm : ∀ n : ℕ,
        |(aimForwardProd Z n *ᵥ pBar m) i| ≤
          Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * Real.sqrt Mp *
            (lam / (lam + c)) ^ n := fun n ↦
      (abs_aimForwardProd_lindyWeightZ_mulVec_le hlam hc Q B hQPSD hBCoerc hQStep k n (pBar m)
        i).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_p hcoef_nn) (pow_nonneg hρ_nonneg n))
    calc
      |(aimForwardProd Z m *ᵥ pBar m) i - (aimForwardProd Z (m + 1) *ᵥ pBar m) i| ≤
          |(aimForwardProd Z m *ᵥ pBar m) i| + |(aimForwardProd Z (m + 1) *ᵥ pBar m) i| :=
        abs_sub _ _
      _ ≤ Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * Real.sqrt Mp *
            (lam / (lam + c)) ^ m +
          Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * lam * Real.sqrt Mp *
            (lam / (lam + c)) ^ (m + 1) := add_le_add (hterm m) (hterm (m + 1))
      _ = K_s * (lam / (lam + c)) ^ m := by dsimp only [K_s]; rw [pow_succ]; ring
  have hRem : Filter.Tendsto (fun N : ℕ ↦ aimForwardProd Z N *ᵥ aim N) Filter.atTop (nhds 0) := by
    let Cf : ℝ := (Fintype.card ι : ℝ) ^ 2 * C_R ^ 2
    let Mw : ℝ := 2 * C_τ + 2 * Cf * C_a
    have hw_bound :
        ∀ N : ℕ, vecNormSq (τ (k + N) - (R (k + N))ᵀ *ᵥ iterPredMean Ad μd aNext N) ≤ Mw := by
      intro N
      have h1 := vecNormSq_sub_le (τ (k + N)) ((R (k + N))ᵀ *ᵥ iterPredMean Ad μd aNext N)
      have h2 := vecNormSq_mulVec_le_frobSq (R (k + N))ᵀ (iterPredMean Ad μd aNext N)
      have h3 := mul_le_mul (frobSq_transpose_le_of_entry_bound (R (k + N)) (hCR (k + N)))
        (hCa N) (vecNormSq_nonneg _) (by positivity)
      dsimp only [Mw, Cf]
      linarith [hCτ (k + N)]
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    let K_r : ℝ := Real.sqrt (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * Real.sqrt Mw
    have hUpper : Filter.Tendsto (fun N : ℕ ↦ K_r * (lam / (lam +
      c)) ^ N) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).const_mul K_r
    refine squeeze_zero_norm (fun N ↦ ?_) hUpper
    rw [Real.norm_eq_abs]
    have htel :
        aimForwardProd Z N *ᵥ aim N =
          (Q k)⁻¹ *ᵥ (aimForwardProd M N *ᵥ
            (τ (k + N) - (R (k + N))ᵀ *ᵥ iterPredMean Ad μd aNext N)) := by
      rw [aimForwardProd_lindyWeightZ_eq lam Q B hQStep (fun s ↦ (hQBPos s).isUnit) hH
        (hQPos k).isUnit N, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [aim]
      rw [mulVec_lindyAimFromCoeffs (hQPos (k + N)).isUnit]
    rw [htel]
    have hvsq :
        vecNormSq ((Q k)⁻¹ *ᵥ (aimForwardProd M N *ᵥ
            (τ (k + N) - (R (k + N))ᵀ *ᵥ iterPredMean Ad μd aNext N))) ≤
          (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * ((lam / (lam + c)) ^ N) ^ 2 * Mw := by
      have hfrob := frobSq_nonneg (Q k)⁻¹
      calc
        vecNormSq ((Q k)⁻¹ *ᵥ (aimForwardProd M N *ᵥ
            (τ (k + N) - (R (k + N))ᵀ *ᵥ iterPredMean Ad μd aNext N))) ≤
            (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) *
              (((lam / (lam + c)) ^ N) ^ 2 *
                vecNormSq (τ (k + N) - (R (k + N))ᵀ *ᵥ iterPredMean Ad μd aNext N)) :=
          (vecNormSq_mulVec_le_frobSq (Q k)⁻¹ _).trans
            (mul_le_mul_of_nonneg_left
              (vecNormSq_aimForwardProd_lindyGainM_mulVec_le hlam hc Q B hQPSD hBCoerc k N _)
              hfrob)
        _ ≤ (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * (((lam / (lam + c)) ^ N) ^ 2 * Mw) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw_bound N) (sq_nonneg _)) hfrob
        _ = (∑ r : ι, vecNormSq ((Q k)⁻¹ r)) * ((lam / (lam + c)) ^ N) ^ 2 * Mw := by ring
    refine (abs_apply_le_sqrt_vecNormSq _ i).trans ((Real.sqrt_le_sqrt hvsq).trans_eq ?_)
    rw [Real.sqrt_mul (mul_nonneg (frobSq_nonneg _) (sq_nonneg _)),
      Real.sqrt_mul (frobSq_nonneg _), Real.sqrt_sq (pow_nonneg hρ_nonneg N)]
    dsimp only [K_r]
    ring
  refine hSummable.hasSum_iff_tendsto_nat.mpr ?_
  have hPart :
      ∀ N : ℕ,
        (∑ m ∈ Finset.range N, (aimForwardProd Z m * ((1 : Matrix ι ι ℝ) - Z m)) *ᵥ pBar m) =
          aim 0 - aimForwardProd Z N *ᵥ aim N := fun N ↦
    eq_sub_of_add_eq (aimPrice_finite_expansion Z pBar aim hRec N).symm
  simp_rw [hPart]
  have hAim0 : aim 0 = lindyAimFromCoeffs (Q k) (R k) (τ k) aNext := by simp [aim]
  rw [hAim0]
  simpa [sub_zero] using tendsto_const_nhds.sub hRem

/-- Infinite-horizon `tsum` aim-price representation coupled to `lindyAimFromCoeffs`,
`lindyWeightZ`, `marketClearingPrice`, and `iterPredMean`. -/
theorem tsum_lindyAimFromCoeffs
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (Q R B : ℕ → Matrix ι ι ℝ) (τ : ℕ → ι → ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosDef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ, c * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)))
    (hRStep : ∀ s : ℕ, R s = lindyRStep lam Ad (Q (s + 1)) (R (s + 1)) (B (s + 1)))
    (hτStep : ∀ s : ℕ, τ s =
      lindyTauStep lam Ad μd t (Q (s + 1)) (R (s + 1)) (τ (s + 1)) (B (s + 1)))
    (hRBound : ∃ C_R : ℝ, ∀ s : ℕ, ∀ i j : ι, |R s i j| ≤ C_R)
    (hτBound : ∃ C_τ : ℝ, ∀ s : ℕ, vecNormSq (τ s) ≤ C_τ)
    (aNext : ι → ℝ)
    (haBound : ∃ C_a : ℝ, ∀ m : ℕ, vecNormSq (iterPredMean Ad μd aNext m) ≤ C_a)
    (k : ℕ) :
    (∑' m : ℕ,
      (aimForwardProd (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (B (k + 1 + j))) m *
          ((1 : Matrix ι ι ℝ) - lindyWeightZ (Q (k + 1 + m)) (B (k + 1 + m)))) *ᵥ
        marketClearingPrice (B (k + 1 + m)) t (iterPredMean Ad μd aNext m)) =
      lindyAimFromCoeffs (Q k) (R k) (τ k) aNext :=
  (hasSum_lindyAimFromCoeffs hlam hc Ad μd t Q R B τ hQPos hBCoerc hQStep hRStep hτStep
    hRBound hτBound aNext haBound k).tsum_eq

/-- Stationary `HasSum` version of Theorem 2 Eq. (8): when the sensitivity matrix
$B_s \equiv B_0$ is constant and $(Q^*, R^*, \tau^*)$ is a stationary Riccati fixed point, the
weight factors commute and Eq. (8) holds verbatim with `aimPrefixProd`. -/
theorem hasSum_lindyAimFromCoeffs_stationary
    {lam : ℝ} (hlam : 0 < lam)
    (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {Qstar Rstar B₀ : Matrix ι ι ℝ} {τstar : ι → ℝ}
    (hQPos : Qstar.PosDef) (hB : IsUnit B₀)
    (hQFix : Qstar = lindyQStep lam Qstar B₀)
    (hRFix : Rstar = lindyRStep lam Ad Qstar Rstar B₀)
    (hτFix : τstar = lindyTauStep lam Ad μd t Qstar Rstar τstar B₀)
    (aNext : ι → ℝ)
    (haBound : ∃ C_a : ℝ, ∀ m : ℕ, vecNormSq (iterPredMean Ad μd aNext m) ≤ C_a) :
    HasSum
      (fun m ↦
        (((1 : Matrix ι ι ℝ) - lindyWeightZ Qstar B₀) *
            aimPrefixProd (fun _ ↦ lindyWeightZ Qstar B₀) m) *ᵥ
          marketClearingPrice B₀ t (iterPredMean Ad μd aNext m))
      (lindyAimFromCoeffs Qstar Rstar τstar aNext) := by
  rcases coercive_of_isUnit hB with ⟨c, hc, hBCoerc⟩
  have hRBound : ∃ C_R : ℝ, ∀ _s : ℕ, ∀ i j : ι, |Rstar i j| ≤ C_R :=
    ⟨∑ i : ι, ∑ j : ι, |Rstar i j|, fun _ i j ↦ abs_entry_le_sum_abs Rstar i j⟩
  have hτBound : ∃ C_τ : ℝ, ∀ _s : ℕ, vecNormSq τstar ≤ C_τ := ⟨vecNormSq τstar, fun _ ↦ le_rfl⟩
  have hHS := hasSum_lindyAimFromCoeffs hlam hc Ad μd t
    (fun _ ↦ Qstar) (fun _ ↦ Rstar) (fun _ ↦ B₀) (fun _ ↦ τstar)
    (fun _ ↦ hQPos) (fun _ ↦ hBCoerc) (fun _ ↦ hQFix) (fun _ ↦ hRFix) (fun _ ↦ hτFix)
    hRBound hτBound aNext haBound 0
  exact hHS.congr_fun fun m ↦ by rw [one_sub_mul_aimPrefixProd_const_eq]

/-- Stationary `tsum` version of Theorem 2 Eq. (8): for constant sensitivity
$B_0$ and stationary Riccati fixed point $(Q^*, R^*, \tau^*)$, the exact Eq. (8) infinite series
equals `lindyAimFromCoeffs Qstar Rstar τstar aNext`. -/
theorem tsum_lindyAimFromCoeffs_stationary
    {lam : ℝ} (hlam : 0 < lam)
    (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    {Qstar Rstar B₀ : Matrix ι ι ℝ} {τstar : ι → ℝ}
    (hQPos : Qstar.PosDef) (hB : IsUnit B₀)
    (hQFix : Qstar = lindyQStep lam Qstar B₀)
    (hRFix : Rstar = lindyRStep lam Ad Qstar Rstar B₀)
    (hτFix : τstar = lindyTauStep lam Ad μd t Qstar Rstar τstar B₀)
    (aNext : ι → ℝ)
    (haBound : ∃ C_a : ℝ, ∀ m : ℕ, vecNormSq (iterPredMean Ad μd aNext m) ≤ C_a) :
    lindyAimFromCoeffs Qstar Rstar τstar aNext =
      ∑' m : ℕ,
        (((1 : Matrix ι ι ℝ) - lindyWeightZ Qstar B₀) *
            aimPrefixProd (fun _ ↦ lindyWeightZ Qstar B₀) m) *ᵥ
          marketClearingPrice B₀ t (iterPredMean Ad μd aNext m) :=
  (hasSum_lindyAimFromCoeffs_stationary hlam Ad μd t hQPos hB hQFix hRFix hτFix aNext
    haBound).tsum_eq.symm

/-- `HasSum` specialization of `hasSum_lindyAimFromCoeffs` to the certainty-equivalent MPC
price-sensitivity rollout `mpcSensitivityRollout AB μB Bhat` (Section 3.2, Assumption 2 Eq. (6),
`optimal-policy.tex` lines 189–203). -/
theorem hasSum_lindyAimFromCoeffs_mpcRollout
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ)
    (Q R : ℕ → Matrix ι ι ℝ) (τ : ℕ → ι → ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosDef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ,
      c * vecNormSq v ≤
        v ⬝ᵥ (((mpcSensitivityRollout AB μB Bhat s)ᵀ *
          mpcSensitivityRollout AB μB Bhat s) *ᵥ v))
    (hQStep : ∀ s : ℕ,
      Q s = lindyQStep lam (Q (s + 1)) (mpcSensitivityRollout AB μB Bhat (s + 1)))
    (hRStep : ∀ s : ℕ,
      R s = lindyRStep lam Ad (Q (s + 1)) (R (s + 1)) (mpcSensitivityRollout AB μB Bhat (s + 1)))
    (hτStep : ∀ s : ℕ,
      τ s = lindyTauStep lam Ad μd t (Q (s + 1)) (R (s + 1)) (τ (s + 1))
        (mpcSensitivityRollout AB μB Bhat (s + 1)))
    (hRBound : ∃ C_R : ℝ, ∀ s : ℕ, ∀ i j : ι, |R s i j| ≤ C_R)
    (hτBound : ∃ C_τ : ℝ, ∀ s : ℕ, vecNormSq (τ s) ≤ C_τ)
    (aNext : ι → ℝ)
    (haBound : ∃ C_a : ℝ, ∀ m : ℕ, vecNormSq (iterPredMean Ad μd aNext m) ≤ C_a)
    (k : ℕ) :
    HasSum
      (fun m ↦
        (aimForwardProd
            (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (mpcSensitivityRollout AB μB Bhat (k + 1 +
              j))) m *
            ((1 : Matrix ι ι ℝ) -
              lindyWeightZ (Q (k + 1 + m)) (mpcSensitivityRollout AB μB Bhat (k + 1 + m)))) *ᵥ
          marketClearingPrice (mpcSensitivityRollout AB μB Bhat (k + 1 + m)) t
            (iterPredMean Ad μd aNext m))
      (lindyAimFromCoeffs (Q k) (R k) (τ k) aNext) :=
  hasSum_lindyAimFromCoeffs hlam hc Ad μd t Q R (mpcSensitivityRollout AB μB Bhat) τ
    hQPos hBCoerc hQStep hRStep hτStep hRBound hτBound aNext haBound k

/-- `tsum` specialization of `tsum_lindyAimFromCoeffs` to the certainty-equivalent MPC
price-sensitivity rollout `mpcSensitivityRollout AB μB Bhat`. -/
theorem tsum_lindyAimFromCoeffs_mpcRollout
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (AB : Matrix (ι × ι) (ι × ι) ℝ) (μB : ι × ι → ℝ) (Bhat : Matrix ι ι ℝ)
    (Q R : ℕ → Matrix ι ι ℝ) (τ : ℕ → ι → ℝ)
    (hQPos : ∀ s : ℕ, (Q s).PosDef)
    (hBCoerc : ∀ s : ℕ, ∀ v : ι → ℝ,
      c * vecNormSq v ≤
        v ⬝ᵥ (((mpcSensitivityRollout AB μB Bhat s)ᵀ *
          mpcSensitivityRollout AB μB Bhat s) *ᵥ v))
    (hQStep : ∀ s : ℕ,
      Q s = lindyQStep lam (Q (s + 1)) (mpcSensitivityRollout AB μB Bhat (s + 1)))
    (hRStep : ∀ s : ℕ,
      R s = lindyRStep lam Ad (Q (s + 1)) (R (s + 1)) (mpcSensitivityRollout AB μB Bhat (s + 1)))
    (hτStep : ∀ s : ℕ,
      τ s = lindyTauStep lam Ad μd t (Q (s + 1)) (R (s + 1)) (τ (s + 1))
        (mpcSensitivityRollout AB μB Bhat (s + 1)))
    (hRBound : ∃ C_R : ℝ, ∀ s : ℕ, ∀ i j : ι, |R s i j| ≤ C_R)
    (hτBound : ∃ C_τ : ℝ, ∀ s : ℕ, vecNormSq (τ s) ≤ C_τ)
    (aNext : ι → ℝ)
    (haBound : ∃ C_a : ℝ, ∀ m : ℕ, vecNormSq (iterPredMean Ad μd aNext m) ≤ C_a)
    (k : ℕ) :
    (∑' m : ℕ,
      (aimForwardProd
          (fun j ↦ lindyWeightZ (Q (k + 1 + j)) (mpcSensitivityRollout AB μB Bhat (k + 1 + j))) m *
          ((1 : Matrix ι ι ℝ) -
            lindyWeightZ (Q (k + 1 + m)) (mpcSensitivityRollout AB μB Bhat (k + 1 + m)))) *ᵥ
        marketClearingPrice (mpcSensitivityRollout AB μB Bhat (k + 1 + m)) t
          (iterPredMean Ad μd aNext m)) =
      lindyAimFromCoeffs (Q k) (R k) (τ k) aNext :=
  (hasSum_lindyAimFromCoeffs_mpcRollout hlam hc Ad μd t AB μB Bhat Q R τ
    hQPos hBCoerc hQStep hRStep hτStep hRBound hτBound aNext haBound k).tsum_eq

end AimPriceInfiniteSeries

/-! ### Symmetry Repair and Counterexample for $Z_s$ (`optimal-policy.tex` line 159) -/

section WeightMatrixSymmetry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sharp positive-definiteness repair for the Theorem 2 weight matrix $Z_s$: although
$Z_s = (Q_s + B_s^\top B_s)^{-1} Q_s$ need not be symmetric in general, the $Q_s$-weighted product
$Q_s Z_s = Q_s (Q_s + B_s^\top B_s)^{-1} Q_s$ is always symmetric positive definite whenever
$Q_s \succ 0$. -/
theorem posDef_mul_lindyWeightZ
    {Qs : Matrix ι ι ℝ} (hQ : Qs.PosDef) (Bs : Matrix ι ι ℝ) :
    (Qs * lindyWeightZ Qs Bs).PosDef := by
  set M := Qs + Bsᵀ * Bs
  have hM : M.PosDef := hQ.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self Bs)
  have hMinv_symm : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.isHermitian.isSymm.eq]
  have hMinv_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((M.isUnit_iff_isUnit_det).mp hM.isUnit)
  have hQsymm : Qs.IsSymm := hQ.isHermitian.isSymm
  have hSymm : (Qs * lindyWeightZ Qs Bs).IsSymm := by
    rw [lindyWeightZ_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      hQsymm.eq, hMinv_symm.eq, Matrix.mul_assoc]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hSymm, fun v hv ↦ ?_⟩
  change 0 < v ⬝ᵥ ((Qs * lindyWeightZ Qs Bs) *ᵥ v)
  set w := Qs *ᵥ v
  have hw : w ≠ 0 := by
    intro hw0
    have hpos : 0 < v ⬝ᵥ w := hQ.dotProduct_mulVec_pos hv
    rw [hw0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  set u := M⁻¹ *ᵥ w
  have hMu : M *ᵥ u = w := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hMinv_mul, Matrix.one_mulVec]
  have hu : u ≠ 0 := by
    intro hu0
    rw [hu0, Matrix.mulVec_zero] at hMu
    exact hw hMu.symm
  have heq : v ⬝ᵥ ((Qs * lindyWeightZ Qs Bs) *ᵥ v) = u ⬝ᵥ (M *ᵥ u) := by
    calc
      v ⬝ᵥ ((Qs * lindyWeightZ Qs Bs) *ᵥ v) = v ⬝ᵥ (Qs *ᵥ (M⁻¹ *ᵥ (Qs *ᵥ v))) := by
        rw [lindyWeightZ_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (Qs *ᵥ v) ⬝ᵥ (M⁻¹ *ᵥ (Qs *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQsymm.eq]
      _ = (M *ᵥ u) ⬝ᵥ u := by rw [hMu]
      _ = u ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  rw [heq]
  exact hM.dotProduct_mulVec_pos hu

end WeightMatrixSymmetry

/-! ### Explicit `Fin 2` Counterexamples for $Z_s$ Asymmetry and Eq. (8) Factor Order -/

section Fin2Counterexamples

private def cexB0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => -4

private def cexB1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -1 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => -4

private def cexB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -4

private def cexQ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 3 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 8

private noncomputable def cexR2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -(6 / 5 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -(8 / 5 : ℝ)

private noncomputable def cexAd : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def cexAB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p = (1, 0) ∧ q = (0, 1) then (1 : ℝ) else 0

private noncomputable def cexZ1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 75 / 99
    | 0, 1 => -(8 / 99 : ℝ)
    | 1, 0 => -(3 / 99 : ℝ)
    | 1, 1 => 32 / 99

private noncomputable def cexZ2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 3 / 4 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 / 3

private lemma cexQ2_posDef : cexQ2.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · refine Matrix.isHermitian_iff_isSymm.mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [cexQ2]
  · change 0 < v ⬝ᵥ (cexQ2 *ᵥ v)
    have hval : v ⬝ᵥ (cexQ2 *ᵥ v) = 3 * (v 0) ^ 2 + 8 * (v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, cexQ2]; ring
    rw [hval]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]

private lemma cexB0_coercive (v : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * vecNormSq v ≤ v ⬝ᵥ ((cexB0ᵀ * cexB0) *ᵥ v) := by
  have h1 : vecNormSq v = (v 0) ^ 2 + (v 1) ^ 2 := by
    simp [vecNormSq_apply, Fin.sum_univ_two, sq]
  have h2 : v ⬝ᵥ ((cexB0ᵀ * cexB0) *ᵥ v) =
      2 * (v 0) ^ 2 + 8 * (v 0) * (v 1) + 16 * (v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, cexB0]; ring
  rw [h1, h2]
  nlinarith [sq_nonneg (3 * v 0 + 8 * v 1), sq_nonneg (v 1)]

private lemma cexB1_coercive (v : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * vecNormSq v ≤ v ⬝ᵥ ((cexB1ᵀ * cexB1) *ᵥ v) := by
  have h1 : vecNormSq v = (v 0) ^ 2 + (v 1) ^ 2 := by
    simp [vecNormSq_apply, Fin.sum_univ_two, sq]
  have h2 : v ⬝ᵥ ((cexB1ᵀ * cexB1) *ᵥ v) =
      (v 0) ^ 2 + 2 * (v 0) * (v 1) + 17 * (v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, cexB1]; ring
  rw [h1, h2]
  nlinarith [sq_nonneg (v 0 + 2 * v 1), sq_nonneg (v 1)]

private lemma cexB2_coercive (v : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * vecNormSq v ≤ v ⬝ᵥ ((cexB2ᵀ * cexB2) *ᵥ v) := by
  have h1 : vecNormSq v = (v 0) ^ 2 + (v 1) ^ 2 := by
    simp [vecNormSq_apply, Fin.sum_univ_two, sq]
  have h2 : v ⬝ᵥ ((cexB2ᵀ * cexB2) *ᵥ v) = (v 0) ^ 2 + 16 * (v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, cexB2]; ring
  rw [h1, h2]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma cexHessian2_inv :
    (lindyHessian 12 cexQ2 cexB2)⁻¹ =
      Matrix.of fun | 0, 0 => (1 / 16 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 / 36 : ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lindyHessian_def, cexQ2, cexB2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma cexQ2_fix : lindyQStep 12 cexQ2 cexB2 = cexQ2 := by
  rw [lindyQStep_def, cexHessian2_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cexQ2] <;> norm_num

private lemma cexR2_fix : lindyRStep 12 cexAd cexQ2 cexR2 cexB2 = cexR2 := by
  rw [lindyRStep_def, cexHessian2_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexAd, cexR2, cexB2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num

private lemma cexTau_zero (Q R B : Matrix (Fin 2) (Fin 2) ℝ) :
    lindyTauStep 12 cexAd 0 0 Q R 0 B = 0 := by
  simp [lindyTauStep_def]

private lemma cexZ1_eq : lindyWeightZ cexQ2 cexB1 = cexZ1Mat := by
  have hMinv :
      (cexQ2 + cexB1ᵀ * cexB1)⁻¹ =
        Matrix.of fun
          | 0, 0 => (25 / 99 : ℝ)
          | 0, 1 => -(1 / 99 : ℝ)
          | 1, 0 => -(1 / 99 : ℝ)
          | 1, 1 => (4 / 99 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cexQ2, cexB1, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [lindyWeightZ_def, hMinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexQ2, cexZ1Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma cexZ2_eq : lindyWeightZ cexQ2 cexB2 = cexZ2Mat := by
  have hMinv :
      (cexQ2 + cexB2ᵀ * cexB2)⁻¹ =
        Matrix.of fun | 0, 0 => (1 / 4 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 / 24 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cexQ2, cexB2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [lindyWeightZ_def, hMinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexQ2, cexZ2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma cexB2_inv :
    cexB2⁻¹ = Matrix.of fun | 0, 0 => (-1 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -(1 / 4 : ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cexB2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cexAB_sq : cexAB ^ 2 = 0 := by
  rw [sq]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    simp [cexAB, Matrix.mul_apply]

private lemma cexRollout_one :
    detSensitivityStep cexAB (matVec cexB2) cexB0 = cexB1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [detSensitivityStep_apply, sensitivityVecStep_apply, cexAB, cexB0, cexB1, cexB2,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma cexRollout_two :
    detSensitivityStep cexAB (matVec cexB2) cexB1 = cexB2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [detSensitivityStep_apply, sensitivityVecStep_apply, cexAB, cexB1, cexB2,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma cexRollout_fix :
    detSensitivityStep cexAB (matVec cexB2) cexB2 = cexB2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [detSensitivityStep_apply, sensitivityVecStep_apply, cexAB, cexB2,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma cexRollout_apply (s : ℕ) :
    mpcSensitivityRollout cexAB (matVec cexB2) cexB0 s =
      match s with
      | 0 => cexB0
      | 1 => cexB1
      | _ + 2 => cexB2 := by
  induction s with
  | zero => exact mpcSensitivityRollout_zero _ _ _
  | succ s ih =>
    cases s with
    | zero => rw [mpcSensitivityRollout_succ, mpcSensitivityRollout_zero, cexRollout_one]
    | succ s =>
      cases s with
      | zero => rw [mpcSensitivityRollout_succ, ih, cexRollout_two]
      | succ s => rw [mpcSensitivityRollout_succ, ih, cexRollout_fix]

private lemma cexZ2Mat_pow (j : ℕ) :
    cexZ2Mat ^ j =
      Matrix.of fun
        | 0, 0 => (3 / 4 : ℝ) ^ j
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => (1 / 3 : ℝ) ^ j := by
  induction j with
  | zero => ext i k; fin_cases i <;> fin_cases k <;> simp
  | succ j ih =>
    rw [pow_succ, ih]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [cexZ2Mat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private lemma cexIterPredMean (a : Fin 2 → ℝ) (m : ℕ) :
    iterPredMean cexAd 0 a m = ((1 / 2 : ℝ) ^ m) • a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterPredMean_succ, ih, kalmanPredMean_def, cexAd, Matrix.mulVec_zero, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, pow_succ']

private lemma cexZ1Mat_not_isSymm : ¬ cexZ1Mat.IsSymm := by
  intro hsymm
  have h01 : cexZ1Mat 0 1 = cexZ1Mat 1 0 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm.eq 1) 0
  norm_num [cexZ1Mat] at h01

/-- Concrete `Fin 2` counterexample disproving the symmetry/positive-definiteness claim for
$Z_s = (Q_s + B_s^\top B_s)^{-1} Q_s$ in Section 3.2, Theorem 2 (`optimal-policy.tex` line 159):
even when $\lambda = 12 > 0$, $Q_s \succ 0$ is an exact stationary Riccati fixed point, and
$B_s$ is invertible with strictly negative diagonal sensitivities, $Z_s$ fails to be symmetric
and therefore fails to be `Matrix.PosDef`. -/
theorem exists_lindyWeightZ_not_isSymm_counterexample :
    ∃ (lam : ℝ) (Qs Bs : Matrix (Fin 2) (Fin 2) ℝ),
      0 < lam ∧
      Qs.PosDef ∧
      IsUnit Bs ∧
      (Qs + Bsᵀ * Bs).PosDef ∧
      (lindyQStep lam Qs Bs).PosDef ∧
      ¬ (lindyWeightZ Qs Bs).IsSymm ∧
      ¬ (lindyWeightZ Qs Bs).PosDef := by
  have hQB : (cexQ2 + cexB1ᵀ * cexB1).PosDef :=
    cexQ2_posDef.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self cexB1)
  refine ⟨12, cexQ2, cexB1, by norm_num, cexQ2_posDef,
    isUnit_of_coercive (by norm_num) cexB1_coercive, hQB,
    posDef_lindyQStep (by norm_num) cexQ2_posDef.posSemidef hQB, ?_, ?_⟩
  · rw [cexZ1_eq]; exact cexZ1Mat_not_isSymm
  · intro hpd; exact cexZ1Mat_not_isSymm (cexZ1_eq ▸ hpd.isHermitian.isSymm)

/-- Concrete `Fin 2` counterexample to the reversed matrix product order in Section 3.2, Theorem 2
Eq. (8) (, `optimal-policy.tex` line 157): under an exact Assumption 2 Eq. (6)
MPC sensitivity trajectory `B = mpcSensitivityRollout AB μB B₀` with Schur-stable `AB ^ 2 = 0`,
`Ad = (1/2) • I`, `lam = 12 > 0`, and an exact positive-definite infinite-horizon Riccati solution
`(Q, R, τ)`, both the forward-ordered series (`aimForwardProd`) and the printed reversed-ordered
series (`aimPrefixProd`) converge (`HasSum`), the forward-ordered series equals
`lindyAimFromCoeffs (Q 0) (R 0) (τ 0) aNext`, and the reversed-ordered series converges to a
strictly different vector (`-2/495` discrepancy in coordinate `0`). -/
theorem exists_eq_aim_reversed_product_counterexample :
    ∃ (lam : ℝ) (Ad B₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (μB : Fin 2 × Fin 2 → ℝ)
      (μd t aNext : Fin 2 → ℝ)
      (Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (τ : ℕ → Fin 2 → ℝ)
      (aimRev : Fin 2 → ℝ),
      let B := mpcSensitivityRollout AB μB B₀
      let Z : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ lindyWeightZ (Q (1 + j)) (B (1 + j))
      let pBar : ℕ → Fin 2 → ℝ := fun m ↦
        marketClearingPrice (B (1 + m)) t (iterPredMean Ad μd aNext m)
      0 < lam ∧
      AB ^ 2 = 0 ∧
      (∀ s : ℕ, IsUnit (B s)) ∧
      (∀ s : ℕ, (Q s).PosDef) ∧
      (∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1))) ∧
      (∀ s : ℕ, R s = lindyRStep lam Ad (Q (s + 1)) (R (s + 1)) (B (s + 1))) ∧
      (∀ s : ℕ, τ s = lindyTauStep lam Ad μd t (Q (s + 1)) (R (s + 1)) (τ (s + 1)) (B (s + 1))) ∧
      ¬ (Z 0).IsSymm ∧
      HasSum (fun m ↦ (aimForwardProd Z m * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z m)) *ᵥ pBar m)
        (lindyAimFromCoeffs (Q 0) (R 0) (τ 0) aNext) ∧
      HasSum (fun m ↦ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z m) * aimPrefixProd Z m) *ᵥ pBar m)
        aimRev ∧
      aimRev ≠ lindyAimFromCoeffs (Q 0) (R 0) (τ 0) aNext ∧
      (∑' m : ℕ, (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z m) * aimPrefixProd Z m) *ᵥ pBar m) ≠
        lindyAimFromCoeffs (Q 0) (R 0) (τ 0) aNext := by
  let lam : ℝ := 12
  let aNext : Fin 2 → ℝ := ![0, 1]
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun | 0 => lindyQStep lam cexQ2 cexB1 | _ + 1 => cexQ2
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun
    | 0 => lindyRStep lam cexAd cexQ2 cexR2 cexB1
    | _ + 1 => cexR2
  let τ : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := mpcSensitivityRollout cexAB (matVec cexB2) cexB0
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ lindyWeightZ (Q (1 + j)) (B (1 + j))
  let pBar : ℕ → Fin 2 → ℝ := fun m ↦
    marketClearingPrice (B (1 + m)) 0 (iterPredMean cexAd 0 aNext m)
  let aimRev : Fin 2 → ℝ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - cexZ1Mat) *ᵥ pBar 0 + ![-(2 / 495 : ℝ), 16 / 495]
  have hBCoerc : ∀ s : ℕ, ∀ v : Fin 2 → ℝ,
      (1 / 2 : ℝ) * vecNormSq v ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v) := by
    intro s v
    dsimp only [B]
    rw [cexRollout_apply s]
    match s with
    | 0 => exact cexB0_coercive v
    | 1 => exact cexB1_coercive v
    | _ + 2 => exact cexB2_coercive v
  have hBUnit : ∀ s : ℕ, IsUnit (B s) := fun s ↦ isUnit_of_coercive (by norm_num) (hBCoerc s)
  have hQPos : ∀ s : ℕ, (Q s).PosDef := by
    intro s
    cases s with
    | zero =>
      exact posDef_lindyQStep (by norm_num) cexQ2_posDef.posSemidef
        (cexQ2_posDef.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self cexB1))
    | succ _ => exact cexQ2_posDef
  have hQStep : ∀ s : ℕ, Q s = lindyQStep lam (Q (s + 1)) (B (s + 1)) := by
    intro s; dsimp only [B]; rw [cexRollout_apply (s + 1)]
    cases s with | zero => rfl | succ _ => exact cexQ2_fix.symm
  have hRStep : ∀ s : ℕ, R s = lindyRStep lam cexAd (Q (s + 1)) (R (s + 1)) (B (s + 1)) := by
    intro s; dsimp only [B]; rw [cexRollout_apply (s + 1)]
    cases s with | zero => rfl | succ _ => exact cexR2_fix.symm
  have hτStep : ∀ s : ℕ,
      τ s = lindyTauStep lam cexAd 0 0 (Q (s + 1)) (R (s + 1)) (τ (s + 1)) (B (s + 1)) := fun s ↦
    (cexTau_zero (Q (s + 1)) (R (s + 1)) (B (s + 1))).symm
  have hZ0 : Z 0 = cexZ1Mat := by dsimp only [Z, B]; rw [cexRollout_apply 1]; exact cexZ1_eq
  have hZsucc : ∀ j : ℕ, Z (j + 1) = cexZ2Mat := fun j ↦ by
    dsimp only [Z, B]
    have hidx : 1 + (j + 1) = j + 2 := by omega
    rw [hidx, cexRollout_apply (j + 2)]
    exact cexZ2_eq
  have hRBound : ∃ C_R : ℝ, ∀ s : ℕ, ∀ i j : Fin 2, |R s i j| ≤ C_R := by
    refine ⟨(∑ i : Fin 2, ∑ j : Fin 2, |R 0 i j|) + (∑ i : Fin 2, ∑ j : Fin 2, |cexR2 i j|),
      fun s i j ↦ ?_⟩
    have hnn0 : 0 ≤ ∑ i' : Fin 2, ∑ j' : Fin 2, |R 0 i' j'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hnn2 : 0 ≤ ∑ i' : Fin 2, ∑ j' : Fin 2, |cexR2 i' j'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    cases s with
    | zero => linarith [abs_entry_le_sum_abs (R 0) i j]
    | succ _ => linarith [abs_entry_le_sum_abs cexR2 i j]
  have hτBound : ∃ C_τ : ℝ, ∀ s : ℕ, vecNormSq (τ s) ≤ C_τ :=
    ⟨0, fun _ ↦ by simp [τ, vecNormSq_apply]⟩
  have haBound : ∃ C_a : ℝ, ∀ m : ℕ, vecNormSq (iterPredMean cexAd 0 aNext m) ≤ C_a := by
    refine ⟨1, fun m ↦ ?_⟩
    rw [cexIterPredMean, vecNormSq_smul]
    have ha1 : vecNormSq aNext = 1 := by simp [aNext, vecNormSq_apply, Fin.sum_univ_two]
    rw [ha1, mul_one]
    have hpow : ((1 / 2 : ℝ) ^ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]
  have hHSFwd :=
    hasSum_lindyAimFromCoeffs (show (0 : ℝ) < lam by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
      cexAd 0 0 Q R B τ hQPos hBCoerc hQStep hRStep hτStep hRBound hτBound aNext haBound 0
  have hPrefixSucc : ∀ j : ℕ, aimPrefixProd Z (j + 1) = cexZ2Mat ^ j * cexZ1Mat := by
    intro j
    induction j with
    | zero => simp [hZ0]
    | succ j ih => rw [aimPrefixProd_succ, hZsucc j, ih, ← Matrix.mul_assoc, ← pow_succ']
  have hpBarSucc : ∀ j : ℕ, pBar (j + 1) = ((1 / 2 : ℝ) ^ (j + 1)) • ![0, (1 / 4 : ℝ)] := by
    intro j
    dsimp only [pBar, B]
    have hidx : 1 + (j + 1) = j + 2 := by omega
    rw [hidx, cexRollout_apply (j + 2), cexIterPredMean, marketClearingPrice_def, cexB2_inv]
    ext i
    fin_cases i <;> simp [aNext, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hTail0 :
      ∀ j : ℕ,
        ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z (j + 1)) * aimPrefixProd Z (j + 1)) *ᵥ
          pBar (j + 1)) 0 = (-(2 / 99 : ℝ) * (1 / 8 : ℝ)) * (3 / 8 : ℝ) ^ j := by
    intro j
    rw [hZsucc j, hPrefixSucc j, hpBarSucc j, cexZ2Mat_pow j]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      cexZ2Mat, cexZ1Mat, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    have hpow : (1 / 2 : ℝ) ^ (j + 1) * (3 / 4 : ℝ) ^ j = (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ j := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    norm_num
    nlinarith [hpow]
  have hTail1 :
      ∀ j : ℕ,
        ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z (j + 1)) * aimPrefixProd Z (j + 1)) *ᵥ
          pBar (j + 1)) 1 = ((8 / 99 : ℝ) * (1 / 3 : ℝ)) * (1 / 6 : ℝ) ^ j := by
    intro j
    rw [hZsucc j, hPrefixSucc j, hpBarSucc j, cexZ2Mat_pow j]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      cexZ2Mat, cexZ1Mat, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    have hpow : (1 / 2 : ℝ) ^ (j + 1) * (1 / 3 : ℝ) ^ j = (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ j := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    norm_num
    nlinarith [hpow]
  have hHSTail :
      HasSum
        (fun j ↦
          (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z (j + 1)) * aimPrefixProd Z (j + 1)) *ᵥ pBar (j + 1))
        ![-(2 / 495 : ℝ), 16 / 495] := by
    rw [Pi.hasSum]
    intro i
    fin_cases i
    · change HasSum
        (fun j ↦ ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z (j + 1)) * aimPrefixProd Z (j + 1)) *ᵥ
          pBar (j + 1)) 0) (-(2 / 495 : ℝ))
      simp_rw [hTail0]
      have hg := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 3 / 8 by norm_num)
        (show (3 / 8 : ℝ) < 1 by norm_num)).mul_left (-(2 / 99 : ℝ) * (1 / 8 : ℝ))
      convert hg using 1
      norm_num
    · change HasSum
        (fun j ↦ ((((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z (j + 1)) * aimPrefixProd Z (j + 1)) *ᵥ
          pBar (j + 1)) 1) (16 / 495 : ℝ)
      simp_rw [hTail1]
      have hg := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 6 by norm_num)
        (show (1 / 6 : ℝ) < 1 by norm_num)).mul_left ((8 / 99 : ℝ) * (1 / 3 : ℝ))
      convert hg using 1
      norm_num
  have hHSRev :
      HasSum (fun m ↦ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Z m) * aimPrefixProd Z m) *ᵥ pBar m)
        aimRev := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, aimPrefixProd_zero, Matrix.mul_one, hZ0]
    dsimp only [aimRev]
    have hsub :
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) - cexZ1Mat) *ᵥ pBar 0 + ![-(2 / 495 : ℝ), 16 / 495]) -
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) - cexZ1Mat) *ᵥ pBar 0 =
          ![-(2 / 495 : ℝ), 16 / 495] := by abel
    rw [hsub]
    simpa [Nat.add_comm] using hHSTail
  have hAim0_val :
      lindyAimFromCoeffs (Q 0) (R 0) (τ 0) aNext =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) - cexZ1Mat) *ᵥ pBar 0 + ![-(4 / 495 : ℝ), 16 / 495] := by
    have hQB1 : IsUnit (cexQ2 + cexB1ᵀ * cexB1) :=
      (cexQ2_posDef.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self cexB1)).isUnit
    have hH1 : IsUnit (lindyHessian lam cexQ2 cexB1) :=
      isUnit_lindyHessian (by norm_num) cexQ2_posDef.posSemidef cexB1
    have hStep :=
      lindyAimFromCoeffs_eq_one_sub_weightZ_add (show lam ≠ 0 by norm_num) cexAd 0 0 cexR2 0
        hQB1 hH1 cexQ2_posDef.isUnit (isUnit_of_coercive (by norm_num) cexB1_coercive) aNext
    have hQ2Inv :
        cexQ2⁻¹ = Matrix.of (fun
          | 0, 0 => (1 / 3 : ℝ)
          | 0, 1 => 0
          | 1, 0 => 0
          | 1, 1 => (1 / 8 : ℝ)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cexQ2, Matrix.mul_apply, Fin.sum_univ_two]
    have hAim1 :
        lindyAimFromCoeffs cexQ2 cexR2 0 (kalmanPredMean cexAd 0 aNext) = ![0, (1 / 10 : ℝ)] := by
      rw [lindyAimFromCoeffs_def, hQ2Inv, kalmanPredMean_def, cexAd, Matrix.mulVec_zero, zero_add,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          Matrix.of_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, aNext,
          Matrix.cons_val_zero, Matrix.cons_val_one, cexR2] <;>
        norm_num
    have hZ1Aim1 : cexZ1Mat *ᵥ ![0, (1 / 10 : ℝ)] = ![-(4 / 495 : ℝ), 16 / 495] := by
      ext i
      fin_cases i <;>
        simp [cexZ1Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hp0 : marketClearingPrice cexB1 0 aNext = pBar 0 := by
      dsimp only [pBar, B]; rw [cexRollout_apply 1, iterPredMean_zero]
    change lindyAimFromCoeffs (lindyQStep lam cexQ2 cexB1)
      (lindyRStep lam cexAd cexQ2 cexR2 cexB1) 0 aNext = _
    rw [← cexTau_zero cexQ2 cexR2 cexB1, hStep, cexZ1_eq, hp0, hAim1, hZ1Aim1]
  have hNeq : aimRev ≠ lindyAimFromCoeffs (Q 0) (R 0) (τ 0) aNext := by
    intro heq
    rw [hAim0_val] at heq
    have h0 := congr_fun heq 0
    dsimp only [aimRev] at h0
    simp only [Pi.add_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  exact ⟨lam, cexAd, cexB0, cexAB, matVec cexB2, 0, 0, aNext, Q, R, τ, aimRev,
    by norm_num, cexAB_sq, hBUnit, hQPos, hQStep, hRStep, hτStep,
    by change ¬ (Z 0).IsSymm; rw [hZ0]; exact cexZ1Mat_not_isSymm,
    hHSFwd, hHSRev, hNeq, by rw [hHSRev.tsum_eq]; exact hNeq⟩

end Fin2Counterexamples

end Papers.arxiv_2309_12735
