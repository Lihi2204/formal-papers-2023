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

public import Papers.arxiv_2303_04251.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Neumann Perturbation Expansions and Bounds

Formalization of the Neumann-series perturbation results in Section 2.3 of Xiangmin Jiao,
*Optimal Solutions of Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with
Forward and Backward Stabilization* (`arXiv:2303.04251v1`) over `RCLike` scalar fields (`ℝ` and
`ℂ`) under standard Lean axioms: algebraic factorization and Neumann expansion
(`lem:total-perturb`, guarded by `‖δA * A⁻¹‖ < 1`), geometric norm bound (`lem:bound-perturb`),
and the Neumann expansion and bound used in `thm:cond-num-relation`.

## Main declarations

- `Papers.«arxiv-2303.04251».totalPerturb_inv_one_add_eq`
- `Papers.«arxiv-2303.04251».totalPerturb_neumann`
- `Papers.«arxiv-2303.04251».totalPerturb_neumann_of_l2_opNorm_inv_mul_lt_one`
- `Papers.«arxiv-2303.04251».totalPerturb_neumann_of_l2CondNumber_lt_one`
- `Papers.«arxiv-2303.04251».boundPerturb_neumann_of_norm_le`
- `Papers.«arxiv-2303.04251».boundPerturb_neumann`
- `Papers.«arxiv-2303.04251».inv_one_add_apply_sub_eq_neg_tsum`
- `Papers.«arxiv-2303.04251».norm_inv_one_add_apply_sub_le`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{lem:total-perturb}` (lines 703–724): `totalPerturb_inv_one_add_eq`,
    `totalPerturb_neumann`, `totalPerturb_neumann_of_l2_opNorm_inv_mul_lt_one`,
    `totalPerturb_neumann_of_l2CondNumber_lt_one`.
  - `\label{lem:bound-perturb}` (lines 728–746): `boundPerturb_neumann_of_norm_le`,
    `boundPerturb_neumann`.
  - `\label{thm:cond-num-relation}` (lines 774, 780): `inv_one_add_apply_sub_eq_neg_tsum`,
    `norm_inv_one_add_apply_sub_le`.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

/-! ### Section 2.3a: Total perturbation expansion and Neumann bound -/

section TotalPerturb

private lemma toEuclideanLin_mul_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (A * B) *ᵥ v.ofLp = A *ᵥ (B *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma toEuclideanLin_one_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 (Fin n)) : (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2
    (by change (1 : Matrix (Fin n) (Fin n) 𝕜) *ᵥ v.ofLp = v.ofLp; simp)

private lemma norm_toEuclideanLin_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ :=
  A.l2_opNorm_mulVec v

private lemma inv_toEuclideanLin_self {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), toEuclideanLin_one_apply]

private lemma toEuclideanLin_inv_self {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 (Fin n)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), toEuclideanLin_one_apply]

private lemma norm_one_le_one_matrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ‖(1 : Matrix (Fin n) (Fin n) 𝕜)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

private lemma norm_pow_le_norm_pow_matrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) : ∀ i : ℕ, ‖M ^ i‖ ≤ ‖M‖ ^ i
  | 0 => by simpa using norm_one_le_one_matrix
  | i + 1 => by
      rw [pow_succ, pow_succ]
      exact (norm_mul_le (M ^ i) M).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le_norm_pow_matrix M i) (norm_nonneg M))

private lemma l2_opNorm_pos_of_isUnit {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) : 0 < ‖A‖ ∧ 0 < ‖A⁻¹‖ := by
  have h1le : 1 ≤ ‖A‖ * ‖A⁻¹‖ := A.l2CondNumber_def ▸ one_le_l2CondNumber hA
  refine ⟨?_, ?_⟩ <;> by_contra hle
  · rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1le; linarith
  · rw [le_antisymm (not_lt.mp hle) (norm_nonneg A⁻¹), mul_zero] at h1le; linarith

private lemma l2_opNorm_inv_mul_eq_l2CondNumber_div {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (δA : Matrix (Fin n) (Fin n) 𝕜) :
    A.l2CondNumber * ‖δA‖ / ‖A‖ = ‖A⁻¹‖ * ‖δA‖ := by
  have hA_pos : 0 < ‖A‖ := (l2_opNorm_pos_of_isUnit hA).1
  rw [Matrix.l2CondNumber_def]; field_simp

private lemma isUnit_one_add_and_inv_norm_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : ‖M‖ < 1) :
    IsUnit (1 + M) ∧ ‖(1 + M)⁻¹‖ ≤ 1 / (1 - ‖M‖) := by
  have hle1 : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)‖ * ‖M‖ ≤ ‖M‖ :=
    mul_le_of_le_one_left (norm_nonneg M) norm_one_le_one_matrix
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)⁻¹‖ * ‖M‖ < 1 := by
    rw [inv_one]; exact hle1.trans_lt hM
  obtain ⟨hu, hle⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one h1
  refine ⟨hu, hle.trans ?_⟩
  rw [inv_one]
  exact div_le_div₀ zero_le_one (norm_one_le_one_matrix (n := n) (𝕜 := 𝕜))
    (sub_pos.mpr hM) (by linarith)

private lemma partial_sum_one_sub_mul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    ∀ N : ℕ, (1 - M) * (∑ i ∈ Finset.range N, M ^ i) = 1 - M ^ N
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, mul_add, partial_sum_one_sub_mul M N, sub_mul, one_mul,
        ← pow_succ']
      abel

private lemma neumann_partial_diff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hu : IsUnit (1 + M)) (N : ℕ) :
    (∑ i ∈ Finset.range N, (-M) ^ i) - (1 + M)⁻¹ = -((1 + M)⁻¹ * (-M) ^ N) := by
  have hdet : IsUnit (1 + M).det := (1 + M).isUnit_iff_isUnit_det.mp hu
  have hmul : (1 + M) * (∑ i ∈ Finset.range N, (-M) ^ i) = 1 - (-M) ^ N := by
    simpa [sub_neg_eq_add] using partial_sum_one_sub_mul (-M) N
  calc
    (∑ i ∈ Finset.range N, (-M) ^ i) - (1 + M)⁻¹
        = (1 + M)⁻¹ * ((1 + M) * (∑ i ∈ Finset.range N, (-M) ^ i)) - (1 + M)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul (1 + M) hdet, Matrix.one_mul]
    _ = (1 + M)⁻¹ * (1 - (-M) ^ N) - (1 + M)⁻¹ := by rw [hmul]
    _ = -((1 + M)⁻¹ * (-M) ^ N) := by rw [mul_sub, mul_one]; abel

private lemma hasSum_neumann_matrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : ‖M‖ < 1) :
    IsUnit (1 + M) ∧ HasSum (fun i : ℕ ↦ (-M) ^ i) (1 + M)⁻¹ := by
  obtain ⟨hu, _⟩ := isUnit_one_add_and_inv_norm_le hM
  refine ⟨hu, ?_⟩
  have hsumm : Summable (fun i : ℕ ↦ ‖(-M) ^ i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ (norm_pow_le_norm_pow_matrix (-M) i).trans_eq (by rw [norm_neg]))
      (summable_geometric_of_lt_one (norm_nonneg M) hM)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
  have htend0 : Tendsto (fun N : ℕ ↦ ‖(1 + M)⁻¹‖ * ‖M‖ ^ N) atTop (𝓝 0) := by
    simpa using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg M) hM)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htend0)
  rw [neumann_partial_diff hu N, norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_pow_le_norm_pow_matrix (-M) N).trans_eq (by rw [norm_neg])) (norm_nonneg _))

private lemma hasSum_neumann_toEuclideanLin {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : ‖M‖ < 1) (v : EuclideanSpace 𝕜 (Fin n)) :
    HasSum (fun i : ℕ ↦ ((-M) ^ i).toEuclideanLin v) ((1 + M)⁻¹.toEuclideanLin v) := by
  obtain ⟨hu, _⟩ := hasSum_neumann_matrix hM
  have hsumm : Summable (fun i : ℕ ↦ ‖((-M) ^ i).toEuclideanLin v‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ (norm_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_right
        ((norm_pow_le_norm_pow_matrix (-M) i).trans_eq (by rw [norm_neg])) (norm_nonneg v)))
      ((summable_geometric_of_lt_one (norm_nonneg M) hM).mul_right ‖v‖)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
  have hdiff : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, ((-M) ^ i).toEuclideanLin v) - (1 + M)⁻¹.toEuclideanLin v =
        -((1 + M)⁻¹ * (-M) ^ N).toEuclideanLin v := fun N ↦ by
    have hsum_lin : (∑ i ∈ Finset.range N, ((-M) ^ i).toEuclideanLin v) =
        (∑ i ∈ Finset.range N, (-M) ^ i).toEuclideanLin v := by
      induction N with
      | zero => simp
      | succ k hk => rw [Finset.sum_range_succ, hk, Finset.sum_range_succ, map_add]; rfl
    rw [hsum_lin, ← LinearMap.sub_apply, ← map_sub, neumann_partial_diff hu N, map_neg,
      LinearMap.neg_apply]
  have htend0 : Tendsto (fun N : ℕ ↦ ‖(1 + M)⁻¹‖ * ‖v‖ * ‖M‖ ^ N) atTop (𝓝 0) := by
    simpa using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg M) hM)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htend0)
  rw [hdiff N, norm_neg]
  exact ((norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le_norm_pow_matrix (-M) N).trans_eq (by rw [norm_neg])) (norm_nonneg _)))
    (norm_nonneg v))).trans_eq (by ring)

private lemma isUnit_one_add_mul_inv_of_norm_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hnorm : ‖δA * A⁻¹‖ < 1) : IsUnit (1 + δA * A⁻¹) :=
  (isUnit_one_add_and_inv_norm_le hnorm).1

private lemma isUnit_add_of_mul_inv_norm_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hnorm : ‖δA * A⁻¹‖ < 1) :
    IsUnit (A + δA) := by
  have hfac : (1 + δA * A⁻¹) * A = A + δA := by
    rw [add_mul, one_mul, Matrix.mul_assoc, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.mul_one]
  exact hfac ▸ (isUnit_one_add_mul_inv_of_norm_lt_one hnorm).mul hA

private lemma hasSum_inv_one_add_of_norm_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A δA : Matrix (Fin n) (Fin n) 𝕜) (hnorm : ‖δA * A⁻¹‖ < 1) :
    HasSum (fun i : ℕ ↦ (-δA * A⁻¹) ^ i) (1 + δA * A⁻¹)⁻¹ := by
  simpa [neg_mul] using (hasSum_neumann_matrix hnorm).2

/-- Algebraic factorization `A Δx = (1 + δA * A⁻¹)⁻¹ (δb - δA x)` for `(A + δA) (x + Δx) =
b + δb` when `IsUnit A` and `‖δA * A⁻¹‖ < 1`. -/
theorem totalPerturb_inv_one_add_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hnorm : ‖δA * A⁻¹‖ < 1)
    {x b Δx δb : EuclideanSpace 𝕜 (Fin n)} (hAx : A.toEuclideanLin x = b)
    (hpert : (A + δA).toEuclideanLin (x + Δx) = b + δb) :
    A.toEuclideanLin Δx = (1 + δA * A⁻¹)⁻¹.toEuclideanLin (δb - δA.toEuclideanLin x) := by
  have hu := isUnit_one_add_mul_inv_of_norm_lt_one hnorm
  have hlin : (A + δA).toEuclideanLin Δx = δb - δA.toEuclideanLin x := by
    have hsum : A.toEuclideanLin x + δA.toEuclideanLin x +
        (A + δA).toEuclideanLin Δx = b + δb := by
      rw [← LinearMap.add_apply, ← map_add, ← map_add, hpert]
    rw [hAx] at hsum
    exact eq_sub_of_add_eq' (by linear_combination (norm := abel) hsum)
  have hfac : A + δA = (1 + δA * A⁻¹) * A := by
    rw [add_mul, one_mul, Matrix.mul_assoc, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.mul_one]
  have hcomp :
      (1 + δA * A⁻¹).toEuclideanLin (A.toEuclideanLin Δx) = δb - δA.toEuclideanLin x := by
    rw [← toEuclideanLin_mul_apply, ← hfac, hlin]
  rw [← hcomp, inv_toEuclideanLin_self hu]

/-- **Lemma (`lem:total-perturb`)**: under `IsUnit A` and `‖δA * A⁻¹‖ < 1`, `(1 + δA * A⁻¹)` and
`(A + δA)` are nonsingular, `∑' i : ℕ, (-δA * A⁻¹) ^ i = (1 + δA * A⁻¹)⁻¹`, and
`A (x + Δx) = b + ∑' i : ℕ, ((-δA * A⁻¹) ^ i) (δb - δA x)`. -/
theorem totalPerturb_neumann {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hnorm : ‖δA * A⁻¹‖ < 1)
    {x b Δx δb : EuclideanSpace 𝕜 (Fin n)} (hAx : A.toEuclideanLin x = b)
    (hpert : (A + δA).toEuclideanLin (x + Δx) = b + δb) :
    IsUnit (1 + δA * A⁻¹) ∧ IsUnit (A + δA) ∧
      Summable (fun i : ℕ ↦ (-δA * A⁻¹) ^ i) ∧
      (1 + δA * A⁻¹)⁻¹ = ∑' i : ℕ, (-δA * A⁻¹) ^ i ∧
      A.toEuclideanLin (x + Δx) =
        b + ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x) := by
  have hsum_mat := hasSum_inv_one_add_of_norm_lt_one A δA hnorm
  have hvec_eq : ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x) =
      (1 + δA * A⁻¹)⁻¹.toEuclideanLin (δb - δA.toEuclideanLin x) := by
    simpa [neg_mul] using (hasSum_neumann_toEuclideanLin hnorm (δb - δA.toEuclideanLin x)).tsum_eq
  refine ⟨isUnit_one_add_mul_inv_of_norm_lt_one hnorm,
    isUnit_add_of_mul_inv_norm_lt_one hA hnorm, hsum_mat.summable, hsum_mat.tsum_eq.symm, ?_⟩
  rw [map_add, hAx, totalPerturb_inv_one_add_eq hA hnorm hAx hpert, hvec_eq]

/-- Variant of `totalPerturb_neumann` under `‖A⁻¹‖ * ‖δA‖ < 1`. -/
theorem totalPerturb_neumann_of_l2_opNorm_inv_mul_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (hδA : ‖A⁻¹‖ * ‖δA‖ < 1)
    {x b Δx δb : EuclideanSpace 𝕜 (Fin n)} (hAx : A.toEuclideanLin x = b)
    (hpert : (A + δA).toEuclideanLin (x + Δx) = b + δb) :
    IsUnit (1 + δA * A⁻¹) ∧ IsUnit (A + δA) ∧
      Summable (fun i : ℕ ↦ (-δA * A⁻¹) ^ i) ∧
      (1 + δA * A⁻¹)⁻¹ = ∑' i : ℕ, (-δA * A⁻¹) ^ i ∧
      A.toEuclideanLin (x + Δx) =
        b + ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x) :=
  totalPerturb_neumann hA ((norm_mul_le δA A⁻¹).trans_lt (by rwa [mul_comm])) hAx hpert

/-- Variant of `totalPerturb_neumann` under `A.l2CondNumber * ‖δA‖ / ‖A‖ < 1` on `[NeZero n]`.
-/
theorem totalPerturb_neumann_of_l2CondNumber_lt_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    (hcond : A.l2CondNumber * ‖δA‖ / ‖A‖ < 1)
    {x b Δx δb : EuclideanSpace 𝕜 (Fin n)} (hAx : A.toEuclideanLin x = b)
    (hpert : (A + δA).toEuclideanLin (x + Δx) = b + δb) :
    IsUnit (1 + δA * A⁻¹) ∧ IsUnit (A + δA) ∧
      Summable (fun i : ℕ ↦ (-δA * A⁻¹) ^ i) ∧
      (1 + δA * A⁻¹)⁻¹ = ∑' i : ℕ, (-δA * A⁻¹) ^ i ∧
      A.toEuclideanLin (x + Δx) =
        b + ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x) :=
  totalPerturb_neumann_of_l2_opNorm_inv_mul_lt_one hA
    (l2_opNorm_inv_mul_eq_l2CondNumber_div hA δA ▸ hcond) hAx hpert

/-- Geometric Neumann operator-application equality and bound: when `‖δA * A⁻¹‖ ≤ C` and
`C < 1`, the Neumann series `∑' i, ((-δA * A⁻¹) ^ i) v` is summable, equals
`(1 + δA * A⁻¹)⁻¹ v`, and has norm at most `(1 / (1 - C)) * ‖v‖`. -/
theorem boundPerturb_neumann_of_norm_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A δA : Matrix (Fin n) (Fin n) 𝕜) {C : ℝ} (hC : C < 1) (hM : ‖δA * A⁻¹‖ ≤ C)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    Summable (fun i : ℕ ↦ ((-δA * A⁻¹) ^ i).toEuclideanLin v) ∧
      (1 + δA * A⁻¹)⁻¹.toEuclideanLin v =
        ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin v ∧
      ‖∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin v‖ ≤ (1 / (1 - C)) * ‖v‖ := by
  have hlt : ‖δA * A⁻¹‖ < 1 := hM.trans_lt hC
  have hsum := hasSum_neumann_toEuclideanLin hlt v
  have htsum : (1 + δA * A⁻¹)⁻¹.toEuclideanLin v =
      ∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin v := by
    simpa [neg_mul] using hsum.tsum_eq.symm
  refine ⟨by simpa [neg_mul] using hsum.summable, htsum, ?_⟩
  rw [← htsum]
  have hinv := (isUnit_one_add_and_inv_norm_le hlt).2
  have hden := one_div_le_one_div_of_le (sub_pos.mpr hC) (sub_le_sub_left hM 1)
  exact (norm_toEuclideanLin_le _ v).trans (mul_le_mul_of_nonneg_right (hinv.trans hden)
    (norm_nonneg v))

/-- **Lemma (`lem:bound-perturb`)**: if `[NeZero n]`, `IsUnit A`, and
`A.l2CondNumber * ‖δA‖ / ‖A‖ < C` for `C < 1`, then `‖δA * A⁻¹‖ < C`, `0 < C`, the Neumann
series applied to `δb - δA x` is summable, and its norm is bounded by
`(1 / (1 - C)) * ‖δb - δA x‖`. -/
theorem boundPerturb_neumann {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {C : ℝ} (hC : C < 1)
    (hbound : A.l2CondNumber * ‖δA‖ / ‖A‖ < C) (x δb : EuclideanSpace 𝕜 (Fin n)) :
    ‖δA * A⁻¹‖ < C ∧ 0 < C ∧
      Summable (fun i : ℕ ↦ ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x)) ∧
      ‖∑' i : ℕ, ((-δA * A⁻¹) ^ i).toEuclideanLin (δb - δA.toEuclideanLin x)‖ ≤
        (1 / (1 - C)) * ‖δb - δA.toEuclideanLin x‖ := by
  have hnonneg : 0 ≤ A.l2CondNumber * ‖δA‖ / ‖A‖ :=
    div_nonneg (mul_nonneg (Matrix.l2CondNumber_nonneg A) (norm_nonneg δA)) (norm_nonneg A)
  have hM_lt : ‖δA * A⁻¹‖ < C := ((norm_mul_le _ _).trans_eq
    (by rw [mul_comm, ← l2_opNorm_inv_mul_eq_l2CondNumber_div hA δA])).trans_lt hbound
  obtain ⟨hsumm, -, hle⟩ :=
    boundPerturb_neumann_of_norm_le A δA hC hM_lt.le (δb - δA.toEuclideanLin x)
  exact ⟨hM_lt, hnonneg.trans_lt hbound, hsumm, hle⟩

end TotalPerturb

/-! ### Section 2.3b: Neumann perturbation identities for `thm:cond-num-relation` -/

section CondNumNeumann

private lemma inv_one_add_apply_sub_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hnorm : ‖δA * A⁻¹‖ < 1)
    (b : EuclideanSpace 𝕜 (Fin n)) :
    (1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b =
      -(1 + δA * A⁻¹)⁻¹.toEuclideanLin (δA.toEuclideanLin (A⁻¹.toEuclideanLin b)) := by
  have hu := isUnit_one_add_mul_inv_of_norm_lt_one hnorm
  have hleft : (1 + δA * A⁻¹).toEuclideanLin ((1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b) =
      -δA.toEuclideanLin (A⁻¹.toEuclideanLin b) := by
    rw [map_sub, toEuclideanLin_inv_self hu, map_add, LinearMap.add_apply,
      toEuclideanLin_one_apply, toEuclideanLin_mul_apply]; abel
  have hres := congr_arg (1 + δA * A⁻¹)⁻¹.toEuclideanLin hleft
  rwa [inv_toEuclideanLin_self hu, map_neg] at hres

/-- Neumann series identity `(1 + δA * A⁻¹)⁻¹ b - b = -∑' i, ((-δA * A⁻¹) ^ i) (δA (A⁻¹ b))`
used in `thm:cond-num-relation`. -/
theorem inv_one_add_apply_sub_eq_neg_tsum {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A δA : Matrix (Fin n) (Fin n) 𝕜} (hnorm : ‖δA * A⁻¹‖ < 1) (b : EuclideanSpace 𝕜 (Fin n)) :
    (1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b =
      -∑' i : ℕ,
        ((-δA * A⁻¹) ^ i).toEuclideanLin (δA.toEuclideanLin (A⁻¹.toEuclideanLin b)) := by
  have htsum := (boundPerturb_neumann_of_norm_le A δA hnorm le_rfl
    (δA.toEuclideanLin (A⁻¹.toEuclideanLin b))).2.1
  rw [← htsum, inv_one_add_apply_sub_eq hnorm b]

/-- Norm bound `‖(1 + δA * A⁻¹)⁻¹ b - b‖ ≤ (1 / (1 - C)) * ‖δA (A⁻¹ b)‖` used in
`thm:cond-num-relation`. -/
theorem norm_inv_one_add_apply_sub_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A δA : Matrix (Fin n) (Fin n) 𝕜) {C : ℝ} (hC : C < 1)
    (hnorm : ‖δA * A⁻¹‖ ≤ C) (b : EuclideanSpace 𝕜 (Fin n)) :
    ‖(1 + δA * A⁻¹)⁻¹.toEuclideanLin b - b‖ ≤
      (1 / (1 - C)) * ‖δA.toEuclideanLin (A⁻¹.toEuclideanLin b)‖ := by
  rw [inv_one_add_apply_sub_eq_neg_tsum (hnorm.trans_lt hC) b, norm_neg]
  exact (boundPerturb_neumann_of_norm_le A δA hC hnorm
    (δA.toEuclideanLin (A⁻¹.toEuclideanLin b))).2.2

end CondNumNeumann

end Papers.arxiv_2303_04251
