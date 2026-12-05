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

public import Papers.arxiv_2303_04251.PollutionConditionNumbers

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ground-Truth EFBS Transfer and Working-Precision Residual Amplification

Formalization of the ground-truth EFBS transfer (Section 2.3) and working-precision residual
amplification (Section 2.4, `def:fs-ebs`) of Xiangmin Jiao, *Optimal Solutions of Well-Posed
Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and Backward
Stabilization* (`arXiv:2303.04251v1`) over `RCLike` scalar fields (`ℝ` and `ℂ`) under standard
Lean axioms:

1. **Ground-truth EFBS transfer**: under strong correlation (`IsStronglyCorrelated`), small
   relative data error, and bounded perturbation `κ(A) ‖δA‖ / ‖A‖ ≤ C < 1`, EFS/EBS (and EFBS)
   on the perturbed ground-truth system `(A + δA, b + δb)` transfers to `(A, b)`.
2. **Working-precision residual amplification**: under `IsEssentiallyBackwardStable` at higher
   precision and componentwise rounding relative to `A⁻¹ b`, the working-precision residual
   satisfies `‖b - A xHat‖ = O(κ(A) εw ‖b‖)`, with explicit `2 × 2` lower-bound witnesses.

## Main declarations

- `Papers.«arxiv-2303.04251».groundTruth_efs_ebs`
- `Papers.«arxiv-2303.04251».norm_sub_isBigO_of_isComponentwiseRounded`
- `Papers.«arxiv-2303.04251».groundTruth_efbs_transfer`
- `Papers.«arxiv-2303.04251».norm_linearResidual_working_precision_isBigO`
- `Papers.«arxiv-2303.04251».norm_linearResidual_working_precision_of_isEFBS`
- `Papers.«arxiv-2303.04251».working_precision_residual_amplification_twoByTwo`
- `Papers.«arxiv-2303.04251».working_precision_residual_amplification_family`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - Ground-truth EFBS transfer (lines 805–825): `groundTruth_efs_ebs`,
    `groundTruth_efbs_transfer`.
  - `\label{def:fs-ebs}` and working-precision residual amplification (lines 834–866):
    `norm_sub_isBigO_of_isComponentwiseRounded`,
    `norm_linearResidual_working_precision_isBigO`,
    `norm_linearResidual_working_precision_of_isEFBS`,
    `working_precision_residual_amplification_twoByTwo`,
    `working_precision_residual_amplification_family`.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix Filter
open scoped Matrix.Norms.L2Operator Asymptotics Topology

/-! ### Section 2.3d: Ground-truth EFBS transfer -/

section GroundTruthTransfer

private lemma inv_toEuclideanLin_self {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 (Fin n)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]

private lemma norm_toEuclideanLin_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := A.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv (Fin n) 𝕜).symm (A *ᵥ v.ofLp) = A.toEuclideanLin v := rfl
  rwa [heq] at h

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

private lemma isBigO_of_ev_nonneg_le {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (C : ℝ)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i) (h : ∀ᶠ i in l, f i ≤ C * g i) :
    f =O[l] g := by
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hf, hg, h] with i hfi hgi hi
  rwa [Real.norm_of_nonneg hfi, Real.norm_of_nonneg hgi]

private lemma isBigO_norm_mul_of_div {ι : Type*} {l : Filter ι} {f s εw : ι → ℝ}
    (hs_ne : ∀ᶠ i in l, s i ≠ 0) (h : (fun i ↦ f i / s i) =O[l] εw) :
    f =O[l] fun i ↦ εw i * s i := by
  refine (Asymptotics.isBigO_congr ?_ EventuallyEq.rfl).mp (h.mul (Asymptotics.isBigO_refl s l))
  filter_upwards [hs_ne] with i hi; exact div_mul_cancel₀ _ hi

private lemma isBigO_add_norm_of_div_isBigO_one {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {v d : ι → E} (hv_ne : ∀ᶠ i in l, v i ≠ 0)
    (hd : (fun i ↦ ‖d i‖ / ‖v i‖) =O[l] fun _ ↦ (1 : ℝ)) :
    (fun i ↦ ‖v i + d i‖) =O[l] fun i ↦ ‖v i‖ := by
  obtain ⟨B, hB⟩ := hd.bound
  refine isBigO_of_ev_nonneg_le (1 + B) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hB, hv_ne] with i hi_B hi_v
  have hv_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hi_v
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hv_pos.le), norm_one, mul_one] at hi_B
  exact (norm_add_le _ _).trans (by linarith [(div_le_iff₀ hv_pos).mp hi_B])

private lemma groundTruth_perturbation_isBigO {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    [NeZero n] {l : Filter ι} {A δA : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b δb x Δx : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ} {C K : ℝ}
    (hunit : ∀ᶠ i in l, IsUnit (A i)) (hAx : ∀ᶠ i in l, (A i).toEuclideanLin (x i) = b i)
    (hb_ne : ∀ᶠ i in l, b i ≠ 0)
    (hpert : ∀ᶠ i in l, (A i + δA i).toEuclideanLin (x i + Δx i) = b i + δb i)
    (hC : C < 1) (hbound : ∀ᶠ i in l, (A i).l2CondNumber * ‖δA i‖ / ‖A i‖ ≤ C)
    (hstrong : IsStronglyCorrelated l A b δA εw) (hδb : (fun i ↦ ‖δb i‖ / ‖b i‖) =O[l] εw)
    (hK : ∀ᶠ i in l, linearIntrinsicCondRhs (A i) (b i) ≤ K) :
    (fun i ↦ ‖Δx i‖ / ‖x i‖) =O[l] εw := by
  rw [isStronglyCorrelated_iff] at hstrong
  have hC_pos : 0 < 1 - C := sub_pos.mpr hC
  let K' := max K 1
  refine (isBigO_of_ev_nonneg_le (K' / (1 - C)) (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun _ ↦ by positivity) ?_).trans (hδb.add hstrong)
  filter_upwards [hunit, hAx, hb_ne, hpert, hbound, hK] with i hi_u hi_Ax hi_b hi_p hi_bd hi_K
  have hx_eq : x i = (A i)⁻¹.toEuclideanLin (b i) := by rw [← hi_Ax, inv_toEuclideanLin_self hi_u]
  have hx_pos : 0 < ‖x i‖ := norm_pos_iff.mpr fun hx0 ↦ hi_b (by rw [← hi_Ax, hx0, map_zero])
  have hb_pos : 0 < ‖b i‖ := norm_pos_iff.mpr hi_b
  have hM_le : ‖δA i * (A i)⁻¹‖ ≤ C := ((norm_mul_le _ _).trans_eq (by
    rw [mul_comm, l2_opNorm_inv_mul_eq_l2CondNumber_div hi_u (δA i)])).trans hi_bd
  have hM_lt : ‖δA i * (A i)⁻¹‖ < 1 := hM_le.trans_lt hC
  have hbd := boundPerturb_neumann_of_norm_le (A i) (δA i) hC hM_le
    (δb i - (δA i).toEuclideanLin (x i))
  have hres_le : ‖(A i).toEuclideanLin (Δx i)‖ ≤
      (1 / (1 - C)) * ‖δb i - (δA i).toEuclideanLin (x i)‖ := by
    rw [totalPerturb_inv_one_add_eq hi_u hM_lt hi_Ax hi_p, hbd.2.1]
    exact hbd.2.2
  have hΔx_le : ‖Δx i‖ ≤ ‖(A i)⁻¹‖ * ((1 / (1 - C)) *
      (‖δb i‖ + ‖(δA i).toEuclideanLin (x i)‖)) := by
    have h1 : ‖Δx i‖ ≤ ‖(A i)⁻¹‖ * ‖(A i).toEuclideanLin (Δx i)‖ := by
      conv_lhs => rw [← inv_toEuclideanLin_self hi_u (Δx i)]
      exact norm_toEuclideanLin_le _ _
    exact h1.trans (mul_le_mul_of_nonneg_left (hres_le.trans
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (div_nonneg zero_le_one hC_pos.le)))
      (norm_nonneg _))
  have hκ_le : ‖(A i)⁻¹‖ * ‖b i‖ / ‖x i‖ ≤ K' := by
    have hκ_eq := linearIntrinsicCondRhs_eq hi_u hi_b
    rw [← hx_eq] at hκ_eq; exact (hκ_eq ▸ hi_K).trans (le_max_left K 1)
  have hmul_b : ‖δb i‖ + ‖(δA i).toEuclideanLin (x i)‖ =
      ‖b i‖ * (‖δb i‖ / ‖b i‖ + ‖(δA i).toEuclideanLin (x i)‖ / ‖b i‖) := by
    have hb0 : ‖b i‖ ≠ 0 := hb_pos.ne'; field_simp
  rw [← hx_eq]
  exact ((div_le_div_of_nonneg_right hΔx_le hx_pos.le).trans_eq (by rw [hmul_b]; ring)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ_le hC_pos.le) (by positivity))

private lemma norm_add_sandwich_of_div_le_half {E : Type*} [SeminormedAddCommGroup E]
    {v d : E} (hv : 0 < ‖v‖) (hd : ‖d‖ / ‖v‖ ≤ 1 / 2) :
    0 < ‖v + d‖ ∧ ‖v + d‖ ≤ (3 / 2) * ‖v‖ := by
  have hle := (div_le_iff₀ hv).mp hd
  have htri := norm_add_le (v + d) (-d)
  simp only [add_neg_cancel_right, norm_neg] at htri
  exact ⟨lt_of_lt_of_le (by linarith) (by linarith), (norm_add_le v d).trans (by linarith)⟩

/-- **Ground-truth EFS and EBS transfer**: under strong correlation,
`‖δb‖ / ‖b‖ = O(εw)`, `κ(A) ‖δA‖ / ‖A‖ ≤ C < 1`, uniform `linearIntrinsicCondRhs A b ≤ K`,
and `xHat` solving `(A + δA) xHat = (b + δb) + e` with `‖xHat - (x + Δx)‖ / ‖x + Δx‖ = O(εw)`
and `‖e‖ / ‖b + δb‖ = O(εw)` as `εw → 0`, both `IsEssentiallyForwardStable l A b xHat εw` and
`IsEssentiallyBackwardStable l (A + δA) b xHat εw` hold. -/
theorem groundTruth_efs_ebs {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {l : Filter ι} {A δA : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b δb x xHat Δx e : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ} {C K : ℝ}
    (hunit : ∀ᶠ i in l, IsUnit (A i)) (hAx : ∀ᶠ i in l, (A i).toEuclideanLin (x i) = b i)
    (hb_ne : ∀ᶠ i in l, b i ≠ 0)
    (hpert : ∀ᶠ i in l, (A i + δA i).toEuclideanLin (x i + Δx i) = b i + δb i)
    (hsol : ∀ᶠ i in l, (A i + δA i).toEuclideanLin (xHat i) = b i + δb i + e i)
    (hC : C < 1) (hbound : ∀ᶠ i in l, (A i).l2CondNumber * ‖δA i‖ / ‖A i‖ ≤ C)
    (hstrong : IsStronglyCorrelated l A b δA εw) (hδb : (fun i ↦ ‖δb i‖ / ‖b i‖) =O[l] εw)
    (hK : ∀ᶠ i in l, linearIntrinsicCondRhs (A i) (b i) ≤ K)
    (hxHat : (fun i ↦ ‖xHat i - (x i + Δx i)‖ / ‖x i + Δx i‖) =O[l] εw)
    (he : (fun i ↦ ‖e i‖ / ‖b i + δb i‖) =O[l] εw) (hεw : Tendsto εw l (𝓝 0)) :
    (fun i ↦ ‖Δx i‖ / ‖x i‖) =O[l] εw ∧ (fun i ↦ ‖xHat i - x i‖ / ‖x i‖) =O[l] εw ∧
      IsEssentiallyForwardStable l A b xHat εw ∧
      (fun i ↦ ‖(A i + δA i).toEuclideanLin (xHat i) - b i‖ / ‖b i‖) =O[l] εw ∧
      IsEssentiallyBackwardStable l (fun i ↦ A i + δA i) b xHat εw := by
  have hΔx := groundTruth_perturbation_isBigO hunit hAx hb_ne hpert hC hbound hstrong hδb hK
  have hΔx_small : ∀ᶠ i in l, ‖Δx i‖ / ‖x i‖ ≤ 1 / 2 :=
    (hΔx.trans_tendsto hεw).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hδb_small : ∀ᶠ i in l, ‖δb i‖ / ‖b i‖ ≤ 1 / 2 :=
    (hδb.trans_tendsto hεw).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hx_bound : (fun i ↦ ‖xHat i - x i‖ / ‖x i‖) =O[l] εw := by
    refine (isBigO_of_ev_nonneg_le 1 (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ by positivity) ?_).trans
      ((hxHat.const_mul_left (3 / 2)).add hΔx)
    filter_upwards [hAx, hΔx_small, hb_ne] with i hi_Ax hi_small hi_b
    have hx_pos : 0 < ‖x i‖ := norm_pos_iff.mpr fun hx0 ↦ hi_b (by rw [← hi_Ax, hx0, map_zero])
    obtain ⟨hxdx_pos, hxdx_upper⟩ := norm_add_sandwich_of_div_le_half hx_pos hi_small
    have htri : ‖xHat i - x i‖ ≤ ‖xHat i - (x i + Δx i)‖ + ‖Δx i‖ :=
      (congr_arg norm (by abel : xHat i - x i = (xHat i - (x i + Δx i)) + Δx i)).trans_le
        (norm_add_le _ _)
    have h1 := div_le_div_of_nonneg_right htri hx_pos.le
    have hprod : ‖xHat i - (x i + Δx i)‖ / ‖x i‖ =
        (‖xHat i - (x i + Δx i)‖ / ‖x i + Δx i‖) * (‖x i + Δx i‖ / ‖x i‖) := by
      have h0 : ‖x i + Δx i‖ ≠ 0 := hxdx_pos.ne'; field_simp
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hx_pos).mpr hxdx_upper)
      (div_nonneg (norm_nonneg (xHat i - (x i + Δx i))) (norm_nonneg (x i + Δx i)))
    rw [one_mul]; rw [add_div, hprod] at h1; linarith
  have hefs : IsEssentiallyForwardStable l A b xHat εw := by
    rw [isEssentiallyForwardStable_iff]
    refine (Asymptotics.isBigO_congr ?_ ?_).mp (isBigO_norm_mul_of_div ?_ hx_bound)
    · filter_upwards [hunit, hAx] with i hi_u hi_Ax; rw [← hi_Ax, inv_toEuclideanLin_self hi_u]
    · filter_upwards [hunit, hAx] with i hi_u hi_Ax; rw [← hi_Ax, inv_toEuclideanLin_self hi_u]
    · filter_upwards [hAx, hb_ne] with i hi_Ax hi_b
      exact (norm_pos_iff.mpr fun hx0 ↦ hi_b (by rw [← hi_Ax, hx0, map_zero])).ne'
  have hb_bound : (fun i ↦ ‖(A i + δA i).toEuclideanLin (xHat i) - b i‖ / ‖b i‖) =O[l] εw := by
    refine (isBigO_of_ev_nonneg_le 1 (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ by positivity) ?_).trans
      (hδb.add (he.const_mul_left (3 / 2)))
    filter_upwards [hsol, hδb_small, hb_ne] with i hi_s hi_small hi_b
    have hb_pos : 0 < ‖b i‖ := norm_pos_iff.mpr hi_b
    obtain ⟨hbdb_pos, hbdb_upper⟩ := norm_add_sandwich_of_div_le_half hb_pos hi_small
    have htri : ‖(A i + δA i).toEuclideanLin (xHat i) - b i‖ ≤ ‖δb i‖ + ‖e i‖ := by
      rw [show (A i + δA i).toEuclideanLin (xHat i) - b i = δb i + e i by rw [hi_s]; abel]
      exact norm_add_le _ _
    have h1 := div_le_div_of_nonneg_right htri hb_pos.le
    have hprod : ‖e i‖ / ‖b i‖ = (‖e i‖ / ‖b i + δb i‖) * (‖b i + δb i‖ / ‖b i‖) := by
      have h0 : ‖b i + δb i‖ ≠ 0 := hbdb_pos.ne'; field_simp
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb_pos).mpr hbdb_upper)
      (div_nonneg (norm_nonneg (e i)) (norm_nonneg (b i + δb i)))
    rw [one_mul]; rw [add_div, hprod] at h1; linarith
  have hebs : IsEssentiallyBackwardStable l (fun i ↦ A i + δA i) b xHat εw := by
    rw [isEssentiallyBackwardStable_iff]
    refine (Asymptotics.isBigO_congr ?_ EventuallyEq.rfl).mp (isBigO_norm_mul_of_div ?_ hb_bound)
    · filter_upwards with i; rw [Matrix.linearResidual_def, norm_sub_rev]
    · filter_upwards [hb_ne] with i hi_b; exact (norm_pos_iff.mpr hi_b).ne'
  exact ⟨hΔx, hx_bound, hefs, hb_bound, hebs⟩

/-- Componentwise working-precision rounding implies normwise rounding
`‖xTilde - xHat‖ = O(εw * ‖xExact‖)`. -/
theorem norm_sub_isBigO_of_isComponentwiseRounded {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {l : Filter ι} {xExact xHat xTilde : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ}
    (hround : IsComponentwiseRounded l xExact xHat xTilde εw) :
    (fun i ↦ ‖xTilde i - xHat i‖) =O[l] fun i ↦ εw i * ‖xExact i‖ := by
  rw [isComponentwiseRounded_iff] at hround
  by_cases hn : n = 0
  · subst hn
    have h0 : ∀ i, xTilde i - xHat i = 0 :=
      fun i ↦ WithLp.ofLp_injective 2 (funext fun j ↦ Fin.elim0 j)
    simp_rw [h0, norm_zero]
    exact Asymptotics.isBigO_zero _ _
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    choose c hc_pos hc using fun j : Fin n ↦ (hround j).exists_pos
    let M : ℝ := (Finset.univ : Finset (Fin n)).sup' hne c
    have hM_pos : 0 < M := lt_of_lt_of_le (hc_pos ⟨0, Nat.pos_of_ne_zero hn⟩)
      (Finset.le_sup' c (Finset.mem_univ _))
    have hev_all : ∀ᶠ i in l, ∀ j : Fin n,
        ‖(xTilde i - xHat i).ofLp j‖ ≤ M * (‖εw i‖ * ‖(xExact i).ofLp j‖) := by
      rw [eventually_all]; intro j; filter_upwards [(hc j).bound] with i hi
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
        Real.norm_of_nonneg (norm_nonneg _)] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' c (Finset.mem_univ j))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [hev_all] with i hi
    have hsq : ‖xTilde i - xHat i‖ ^ 2 ≤ (M * (‖εw i‖ * ‖xExact i‖)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
      calc
        ∑ j : Fin n, ‖(xTilde i - xHat i).ofLp j‖ ^ 2
            ≤ ∑ j : Fin n, (M * (‖εw i‖ * ‖(xExact i).ofLp j‖)) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hi j) 2
        _ = M ^ 2 * (‖εw i‖ ^ 2 * ∑ j : Fin n, ‖(xExact i).ofLp j‖ ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hnn : 0 ≤ M * (‖εw i‖ * ‖xExact i‖) := mul_nonneg hM_pos.le (by positivity)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (xTilde i - xHat i)]

/-- **Ground-truth EFBS transfer**: if `(xHat, xTilde)` satisfies `IsEFBS` for `(A + δA, b + δb)`
under strong correlation, `‖δb‖ / ‖b‖ = O(εw)`, `κ(A) ‖δA‖ / ‖A‖ ≤ C < 1`,
`linearIntrinsicCondRhs A b ≤ K`, and `εw = O(1)`, then
`IsEssentiallyForwardStable l A b xHat εw`,
`IsEssentiallyBackwardStable l (fun i ↦ A i + δA i) b xTilde εw`, and
`IsEssentiallyBackwardStable l A b xTilde εw` hold (and full `IsEFBS l A b xHat xTilde εw` holds
under componentwise rounding relative to `A⁻¹ b`). -/
theorem groundTruth_efbs_transfer {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [NeZero n]
    {l : Filter ι} {A δA : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b δb x xHat xTilde Δx : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ} {C K : ℝ}
    (hunit : ∀ᶠ i in l, IsUnit (A i)) (hAx : ∀ᶠ i in l, (A i).toEuclideanLin (x i) = b i)
    (hb_ne : ∀ᶠ i in l, b i ≠ 0)
    (hpert : ∀ᶠ i in l, (A i + δA i).toEuclideanLin (x i + Δx i) = b i + δb i)
    (hC : C < 1) (hbound : ∀ᶠ i in l, (A i).l2CondNumber * ‖δA i‖ / ‖A i‖ ≤ C)
    (hstrong : IsStronglyCorrelated l A b δA εw) (hδb : (fun i ↦ ‖δb i‖ / ‖b i‖) =O[l] εw)
    (hK : ∀ᶠ i in l, linearIntrinsicCondRhs (A i) (b i) ≤ K)
    (hεw_bd : εw =O[l] fun _ ↦ (1 : ℝ))
    (hefbs_gt : IsEFBS l (fun i ↦ A i + δA i) (fun i ↦ b i + δb i) xHat xTilde εw) :
    IsEssentiallyForwardStable l A b xHat εw ∧
      IsEssentiallyBackwardStable l (fun i ↦ A i + δA i) b xTilde εw ∧
      IsEssentiallyBackwardStable l A b xTilde εw ∧
      (IsComponentwiseRounded l (fun i ↦ (A i)⁻¹.toEuclideanLin (b i)) xHat xTilde εw →
        IsEFBS l A b xHat xTilde εw) := by
  rw [isEFBS_iff, isEssentiallyForwardStable_iff, isEssentiallyBackwardStable_iff] at hefbs_gt
  obtain ⟨hround_gt, hefs_gt, hebs_gt⟩ := hefbs_gt
  have hΔx := groundTruth_perturbation_isBigO hunit hAx hb_ne hpert hC hbound hstrong hδb hK
  have hunit_add : ∀ᶠ i in l, IsUnit (A i + δA i) := by
    filter_upwards [hunit, hbound] with i hi_u hi_bd
    exact Matrix.isUnit_add_of_l2_opNorm_inv_mul_lt_one hi_u
      ((l2_opNorm_inv_mul_eq_l2CondNumber_div hi_u (δA i) ▸ hi_bd).trans_lt hC)
  have hx_gt : ∀ᶠ i in l, (A i + δA i)⁻¹.toEuclideanLin (b i + δb i) = x i + Δx i := by
    filter_upwards [hunit_add, hpert] with i hi_ua hi_p
    rw [← hi_p, inv_toEuclideanLin_self hi_ua]
  have hx_ne : ∀ᶠ i in l, x i ≠ 0 := by
    filter_upwards [hAx, hb_ne] with i hi_Ax hi_b h0; exact hi_b (by rw [← hi_Ax, h0, map_zero])
  have hnorm_x_comp := isBigO_add_norm_of_div_isBigO_one hx_ne (hΔx.trans hεw_bd)
  have hnorm_b_comp := isBigO_add_norm_of_div_isBigO_one hb_ne (hδb.trans hεw_bd)
  have hΔx_norm : (fun i ↦ ‖Δx i‖) =O[l] fun i ↦ εw i * ‖x i‖ :=
    isBigO_norm_mul_of_div (hx_ne.mono fun _ h ↦ (norm_pos_iff.mpr h).ne') hΔx
  have hδb_norm : (fun i ↦ ‖δb i‖) =O[l] fun i ↦ εw i * ‖b i‖ :=
    isBigO_norm_mul_of_div (hb_ne.mono fun _ h ↦ (norm_pos_iff.mpr h).ne') hδb
  have hxHat_gt : (fun i ↦ ‖xHat i - (x i + Δx i)‖) =O[l] fun i ↦ εw i * ‖x i‖ := by
    have h1 : (fun i ↦ ‖xHat i - (x i + Δx i)‖) =O[l] fun i ↦ εw i * ‖x i + Δx i‖ := by
      refine (Asymptotics.isBigO_congr ?_ ?_).mp hefs_gt <;>
        · filter_upwards [hx_gt] with i hi; rw [hi]
    exact h1.trans ((Asymptotics.isBigO_refl εw l).mul hnorm_x_comp)
  have hxHat_x : (fun i ↦ ‖xHat i - x i‖) =O[l] fun i ↦ εw i * ‖x i‖ := by
    refine (isBigO_of_ev_nonneg_le 1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ by positivity) ?_).trans (hxHat_gt.add hΔx_norm)
    filter_upwards with i
    rw [one_mul, show xHat i - x i = (xHat i - (x i + Δx i)) + Δx i by abel]
    exact norm_add_le _ _
  have hefs_out : IsEssentiallyForwardStable l A b xHat εw := by
    rw [isEssentiallyForwardStable_iff]
    refine (Asymptotics.isBigO_congr ?_ ?_).mp hxHat_x <;>
      · filter_upwards [hunit, hAx] with i hi_u hi_Ax; rw [← hi_Ax, inv_toEuclideanLin_self hi_u]
  have hebs_pert_out : IsEssentiallyBackwardStable l (fun i ↦ A i + δA i) b xTilde εw := by
    rw [isEssentiallyBackwardStable_iff]
    refine (isBigO_of_ev_nonneg_le 1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ by positivity) ?_).trans
      ((hebs_gt.trans ((Asymptotics.isBigO_refl εw l).mul hnorm_b_comp)).add hδb_norm)
    filter_upwards with i
    rw [one_mul, show (A i + δA i).linearResidual (b i) (xTilde i) =
      (A i + δA i).linearResidual (b i + δb i) (xTilde i) - δb i by
        rw [Matrix.linearResidual_def, Matrix.linearResidual_def]; abel]
    exact norm_sub_le _ _
  have hebs_orig_out : IsEssentiallyBackwardStable l A b xTilde εw := by
    rw [isEssentiallyBackwardStable_iff]
    have hxTilde_round : (fun i ↦ ‖xTilde i - xHat i‖) =O[l] fun i ↦ εw i * ‖x i‖ := by
      refine (norm_sub_isBigO_of_isComponentwiseRounded hround_gt).trans ?_
      refine (Asymptotics.isBigO_congr ?_ EventuallyEq.rfl).mpr
        ((Asymptotics.isBigO_refl εw l).mul hnorm_x_comp)
      filter_upwards [hx_gt] with i hi; rw [hi]
    have hxTilde_x : (fun i ↦ ‖xTilde i - x i‖) =O[l] fun i ↦ εw i * ‖x i‖ := by
      refine (isBigO_of_ev_nonneg_le 1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ by positivity) ?_).trans (hxTilde_round.add hxHat_x)
      filter_upwards with i
      rw [one_mul, show xTilde i - x i = (xTilde i - xHat i) + (xHat i - x i) by abel]
      exact norm_add_le _ _
    have hδA_diff : (fun i ↦ ‖(δA i).toEuclideanLin (xTilde i - x i)‖) =O[l]
        fun i ↦ εw i * ‖b i‖ := by
      obtain ⟨M, hM_pos, hM⟩ := hxTilde_x.exists_pos
      refine Asymptotics.isBigO_iff.mpr ⟨max C 0 * M, ?_⟩
      filter_upwards [hM.bound, hunit, hAx, hbound] with i hi_M hi_u hi_Ax hi_bd
      have hAinv_pos : 0 < ‖(A i)⁻¹‖ := (l2_opNorm_pos_of_isUnit hi_u).2
      have hx_le : ‖x i‖ ≤ ‖(A i)⁻¹‖ * ‖b i‖ := by
        conv_lhs => rw [← inv_toEuclideanLin_self hi_u (x i), hi_Ax]
        exact norm_toEuclideanLin_le _ _
      have hδA_le : ‖δA i‖ ≤ max C 0 / ‖(A i)⁻¹‖ := (le_div_iff₀' hAinv_pos).mpr
        ((by rwa [← l2_opNorm_inv_mul_eq_l2CondNumber_div hi_u (δA i)] :
          ‖(A i)⁻¹‖ * ‖δA i‖ ≤ C).trans (le_max_left C 0))
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
        Real.norm_of_nonneg (norm_nonneg _)] at hi_M
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
      have h0 : ‖(A i)⁻¹‖ ≠ 0 := hAinv_pos.ne'
      calc
        ‖(δA i).toEuclideanLin (xTilde i - x i)‖ ≤ ‖δA i‖ * ‖xTilde i - x i‖ :=
          norm_toEuclideanLin_le _ _
        _ ≤ (max C 0 / ‖(A i)⁻¹‖) * (M * (‖εw i‖ * (‖(A i)⁻¹‖ * ‖b i‖))) :=
          mul_le_mul hδA_le (hi_M.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            hx_le (norm_nonneg _)) hM_pos.le)) (norm_nonneg _)
            (div_nonneg (le_max_right C 0) hAinv_pos.le)
        _ = max C 0 * M * (‖εw i‖ * ‖b i‖) := by field_simp
    have hδAx : (fun i ↦ ‖(δA i).toEuclideanLin (x i)‖) =O[l] fun i ↦ εw i * ‖b i‖ := by
      rw [isStronglyCorrelated_iff] at hstrong
      refine (Asymptotics.isBigO_congr ?_ EventuallyEq.rfl).mp
        (hstrong.mul (Asymptotics.isBigO_refl (fun i ↦ ‖b i‖) l))
      filter_upwards [hunit, hAx, hb_ne] with i hi_u hi_Ax hi_b
      have hx_inv : (A i)⁻¹.toEuclideanLin (b i) = x i := by
        rw [← hi_Ax, inv_toEuclideanLin_self hi_u]
      rw [hx_inv]
      exact div_mul_cancel₀ _ (norm_pos_iff.mpr hi_b).ne'
    rw [isEssentiallyBackwardStable_iff] at hebs_pert_out
    refine (isBigO_of_ev_nonneg_le 1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ by positivity) ?_).trans
      ((hebs_pert_out.add hδAx).add hδA_diff)
    filter_upwards with i
    have hres_eq : (A i).linearResidual (b i) (xTilde i) =
        (A i + δA i).linearResidual (b i) (xTilde i) + (δA i).toEuclideanLin (x i) +
          (δA i).toEuclideanLin (xTilde i - x i) := by
      rw [Matrix.linearResidual_def, Matrix.linearResidual_def, Matrix.toEuclideanLin.map_add,
        LinearMap.add_apply, map_sub]
      abel
    rw [one_mul, hres_eq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine ⟨hefs_out, hebs_pert_out, hebs_orig_out, fun hround_orig ↦ ?_⟩
  rw [isEFBS_iff]; exact ⟨hround_orig, hefs_out, hebs_orig_out⟩

end GroundTruthTransfer

/-! ### Section 2.4: Working-precision residual amplification (`def:fs-ebs`) -/

section WorkingPrecisionResidual

private lemma diagonal_fin2_l2_opNorm {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ‖(Matrix.diagonal ![(a : 𝕜), (b : 𝕜)])‖ = max a b := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · change ‖(a : 𝕜)‖ ≤ max a b
      rw [RCLike.norm_ofReal, abs_of_nonneg ha]; exact le_max_left a b
    · change ‖(b : 𝕜)‖ ≤ max a b
      rw [RCLike.norm_ofReal, abs_of_nonneg hb]; exact le_max_right a b
  · rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      have h1 : ‖(b : 𝕜)‖ ≤ ‖![(a : 𝕜), (b : 𝕜)]‖ := norm_le_pi_norm ![(a : 𝕜), (b : 𝕜)] 1
      rwa [RCLike.norm_ofReal, abs_of_nonneg hb] at h1
    · rw [max_eq_left hba]
      have h0 : ‖(a : 𝕜)‖ ≤ ‖![(a : 𝕜), (b : 𝕜)]‖ := norm_le_pi_norm ![(a : 𝕜), (b : 𝕜)] 0
      rwa [RCLike.norm_ofReal, abs_of_nonneg ha] at h0

/-- **Working-precision residual amplification**: if `[NeZero n]`, `A i` is eventually
nonsingular, `xTilde` is EBS, and `xHat` is componentwise rounded from `xTilde` relative to
`x_* = A⁻¹ b`, then `‖b - A xHat‖ = O(κ(A) εw ‖b‖)`. -/
theorem norm_linearResidual_working_precision_isBigO {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    [NeZero n] {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b xHat xTilde : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ}
    (hunit : ∀ᶠ i in l, IsUnit (A i)) (hebs : IsEssentiallyBackwardStable l A b xTilde εw)
    (hround : IsComponentwiseRounded l (fun i ↦ (A i)⁻¹.toEuclideanLin (b i)) xHat xTilde εw) :
    (fun i ↦ ‖(A i).linearResidual (b i) (xHat i)‖) =O[l]
      fun i ↦ (A i).l2CondNumber * εw i * ‖b i‖ := by
  rw [isEssentiallyBackwardStable_iff] at hebs
  have hebs_amp : (fun i ↦ ‖(A i).linearResidual (b i) (xTilde i)‖) =O[l]
      fun i ↦ (A i).l2CondNumber * εw i * ‖b i‖ := by
    refine hebs.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [hunit] with i hi_u
    rw [one_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg (b i)),
      Real.norm_of_nonneg (Matrix.l2CondNumber_nonneg (A i))]
    exact (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Matrix.one_le_l2CondNumber hi_u)).trans_eq (by ring)
  have hAdiff : (fun i ↦ ‖(A i).toEuclideanLin (xTilde i - xHat i)‖) =O[l]
      fun i ↦ (A i).l2CondNumber * εw i * ‖b i‖ := by
    obtain ⟨M, hM_pos, hM⟩ := (norm_sub_isBigO_of_isComponentwiseRounded hround).exists_pos
    refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [hM.bound] with i hi_M
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
      Real.norm_of_nonneg (norm_nonneg _)] at hi_M
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
      Real.norm_of_nonneg (Matrix.l2CondNumber_nonneg (A i)),
      Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖(A i).toEuclideanLin (xTilde i - xHat i)‖ ≤ ‖A i‖ * ‖xTilde i - xHat i‖ :=
        norm_toEuclideanLin_le _ _
      _ ≤ ‖A i‖ * (M * (‖εw i‖ * (‖(A i)⁻¹‖ * ‖b i‖))) :=
        mul_le_mul_of_nonneg_left (hi_M.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _)) hM_pos.le))
          (norm_nonneg _)
      _ = M * ((A i).l2CondNumber * ‖εw i‖ * ‖b i‖) := by rw [Matrix.l2CondNumber_def]; ring
  refine (isBigO_of_ev_nonneg_le 1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ by positivity) ?_).trans (hebs_amp.add hAdiff)
  filter_upwards with i
  rw [one_mul, show (A i).linearResidual (b i) (xHat i) =
    (A i).linearResidual (b i) (xTilde i) + (A i).toEuclideanLin (xTilde i - xHat i) by
      rw [Matrix.linearResidual_def, Matrix.linearResidual_def, map_sub]; abel]
  exact norm_add_le _ _

/-- `IsEFBS` corollary of `norm_linearResidual_working_precision_isBigO`. -/
theorem norm_linearResidual_working_precision_of_isEFBS {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    [NeZero n] {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) 𝕜}
    {b xHat xTilde : ι → EuclideanSpace 𝕜 (Fin n)} {εw : ι → ℝ}
    (hunit : ∀ᶠ i in l, IsUnit (A i)) (hefbs : IsEFBS l A b xHat xTilde εw) :
    (fun i ↦ ‖(A i).linearResidual (b i) (xHat i)‖) =O[l]
      fun i ↦ (A i).l2CondNumber * εw i * ‖b i‖ :=
  norm_linearResidual_working_precision_isBigO hunit
    (isEFBS_iff.mp hefbs).2.2 (isEFBS_iff.mp hefbs).1

private lemma twoByTwo_sheared_cond {𝕜 : Type*} [RCLike 𝕜] {σ : ℝ} (hσ : 1 ≤ σ) :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(σ : 𝕜), (σ : 𝕜)], ![1, -1]]
    IsUnit A ∧ A.l2CondNumber = σ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(σ : 𝕜), (σ : 𝕜)], ![1, -1]]
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  have hσ0 : (σ : 𝕜) ≠ 0 := by exact_mod_cast hσ_pos.ne'
  have hdet_ne : A.det ≠ 0 := by
    have hdet : A.det = -((2 : 𝕜) * (σ : 𝕜)) := by rw [det_fin_two]; simp [A]; ring
    rw [hdet, neg_ne_zero]; exact mul_ne_zero two_ne_zero hσ0
  have hunitA : IsUnit A := A.isUnit_iff_isUnit_det.mpr hdet_ne.isUnit
  let Ainv : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of ![![(((2 * σ)⁻¹ : ℝ) : 𝕜), ((2⁻¹ : ℝ) : 𝕜)],
      ![(((2 * σ)⁻¹ : ℝ) : 𝕜), (-2⁻¹ : ℝ)]]
  have hAinv : A⁻¹ = Ainv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [A, Ainv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, Fin.isValue, ↓reduceIte] <;>
      push_cast <;> field_simp <;> ring
  have hAH : Aᴴ = Matrix.of ![![(σ : 𝕜), 1], ![(σ : 𝕜), -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, RCLike.conj_ofReal]
  have hAAH : A * Aᴴ = Matrix.diagonal ![((2 * σ ^ 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, hAH]
    fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply, Fin.isValue, ↓reduceIte] <;>
      push_cast <;> ring
  have hAinvH : Ainvᴴ =
      Matrix.of ![![(((2 * σ)⁻¹ : ℝ) : 𝕜), (((2 * σ)⁻¹ : ℝ) : 𝕜)],
        ![((2⁻¹ : ℝ) : 𝕜), ((-2⁻¹ : ℝ) : 𝕜)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ainv, RCLike.conj_ofReal]
  have hAinvHAinv : A⁻¹ᴴ * A⁻¹ =
      Matrix.diagonal ![(((2 * σ ^ 2)⁻¹ : ℝ) : 𝕜), ((2⁻¹ : ℝ) : 𝕜)] := by
    rw [hAinv, hAinvH]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Ainv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply, Fin.isValue, ↓reduceIte] <;>
      push_cast <;> field_simp <;> ring
  have hnormA_sq : ‖A‖ ^ 2 = 2 * σ ^ 2 := by
    calc
      ‖A‖ ^ 2 = ‖Aᴴ‖ * ‖Aᴴ‖ := by rw [l2_opNorm_conjTranspose, sq]
      _ = ‖A * Aᴴ‖ := by rw [← l2_opNorm_conjTranspose_mul_self Aᴴ, conjTranspose_conjTranspose]
      _ = ‖Matrix.diagonal ![((2 * σ ^ 2 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]‖ := by rw [hAAH]
      _ = max (2 * σ ^ 2) 2 := diagonal_fin2_l2_opNorm (by positivity) zero_le_two
      _ = 2 * σ ^ 2 := max_eq_left (by nlinarith [hσ])
  have hnormAinv_sq : ‖A⁻¹‖ ^ 2 = 2⁻¹ := by
    calc
      ‖A⁻¹‖ ^ 2 = ‖A⁻¹ᴴ * A⁻¹‖ := by rw [sq, l2_opNorm_conjTranspose_mul_self]
      _ = ‖Matrix.diagonal ![(((2 * σ ^ 2)⁻¹ : ℝ) : 𝕜), ((2⁻¹ : ℝ) : 𝕜)]‖ := by
        rw [hAinvHAinv]
      _ = max ((2 * σ ^ 2)⁻¹) 2⁻¹ := diagonal_fin2_l2_opNorm (by positivity) (by norm_num)
      _ = 2⁻¹ := max_eq_right (inv_anti₀ (by norm_num) (by nlinarith [hσ]))
  have hcond_sq : A.l2CondNumber ^ 2 = σ ^ 2 := by
    rw [Matrix.l2CondNumber_def, mul_pow, hnormA_sq, hnormAinv_sq]; ring
  exact ⟨hunitA, by nlinarith [Matrix.l2CondNumber_nonneg A, hσ_pos]⟩

/-- **Explicit `2 × 2` working-precision residual amplification**: for `1 ≤ σ` and `0 ≤ ε`, there
exist nonsingular `A` with `A.l2CondNumber = σ`, exact solution `x_*` (`b - A x_* = 0`), and
`xHat` rounded componentwise within `ε` of `x_*` such that
`‖A.linearResidual b xHat‖ / ‖b‖ ≥ (1 / 2) * A.l2CondNumber * ε`. -/
theorem working_precision_residual_amplification_twoByTwo {𝕜 : Type*} [RCLike 𝕜] {σ ε : ℝ}
    (hσ : 1 ≤ σ) (hε : 0 ≤ ε) :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(σ : 𝕜), (σ : 𝕜)], ![1, -1]]
    let xExact : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, -1]
    let b : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 2]
    let xHat : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(1 + ε : 𝕜), -1]
    IsUnit A ∧ A.l2CondNumber = σ ∧ A.toEuclideanLin xExact = b ∧
      A.linearResidual b xExact = 0 ∧
      (∀ j : Fin 2, ‖(xExact - xHat).ofLp j‖ ≤ ε * ‖xExact.ofLp j‖) ∧
      ‖xHat - xExact‖ ≤ ε * ‖xExact‖ ∧
      (1 / 2 : ℝ) * A.l2CondNumber * ε ≤ ‖A.linearResidual b xHat‖ / ‖b‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(σ : 𝕜), (σ : 𝕜)], ![1, -1]]
  let xExact : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, -1]
  let b : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 2]
  let xHat : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(1 + ε : 𝕜), -1]
  obtain ⟨hunitA, hcond⟩ := twoByTwo_sheared_cond (𝕜 := 𝕜) hσ
  have hAx : A.toEuclideanLin xExact = b := by
    apply WithLp.ofLp_injective 2; ext i; change (A *ᵥ xExact.ofLp) i = b.ofLp i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · simp [A, xExact, b]
    · simp [A, xExact, b]; norm_num
  have hres_exact : A.linearResidual b xExact = 0 := Matrix.linearResidual_eq_zero_iff.mpr hAx
  have hcomp : ∀ j : Fin 2, ‖(xExact - xHat).ofLp j‖ ≤ ε * ‖xExact.ofLp j‖ := fun j ↦ by
    fin_cases j
    · change ‖(1 : 𝕜) - (1 + (ε : 𝕜))‖ ≤ ε * ‖(1 : 𝕜)‖
      rw [sub_add_cancel_left, norm_neg, RCLike.norm_ofReal, abs_of_nonneg hε]; simp
    · change ‖(-1 : 𝕜) - (-1 : 𝕜)‖ ≤ ε * ‖(-1 : 𝕜)‖; simpa using hε
  have hdiff_norm : ‖xHat - xExact‖ = ε := by
    have hsub : xHat - xExact = WithLp.toLp 2 ![(ε : 𝕜), 0] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [xHat, xExact]
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, RCLike.norm_ofReal, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [abs_of_nonneg hε, Real.sqrt_sq hε]
  have hfwd : ‖xHat - xExact‖ ≤ ε * ‖xExact‖ := by
    rw [hdiff_norm, show ‖xExact‖ = Real.sqrt 2 by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [xExact]]
    exact le_mul_of_one_le_right hε
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have hb_norm : ‖b‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [b]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hres_hat : A.linearResidual b xHat =
      WithLp.toLp 2 ![(-(σ * ε : ℝ) : 𝕜), (-(ε : ℝ) : 𝕜)] := by
    apply WithLp.ofLp_injective 2; ext i
    rw [Matrix.linearResidual_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [A, b, xHat, RCLike.ofReal_mul] <;> ring
  have hres_norm_ge : σ * ε ≤ ‖A.linearResidual b xHat‖ := by
    have hsq : (σ * ε) ^ 2 ≤ ‖A.linearResidual b xHat‖ ^ 2 := by
      rw [hres_hat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg,
        RCLike.norm_ofReal]
      rw [sq_abs, sq_abs]; linarith [sq_nonneg ε]
    nlinarith [norm_nonneg (A.linearResidual b xHat), mul_nonneg (zero_le_one.trans hσ) hε]
  exact ⟨hunitA, hcond, hAx, hres_exact, hcomp, hfwd, by rw [hcond, hb_norm]; linarith⟩

/-- Explicit `atTop` `2 × 2` family satisfying `IsEFBS` with `b - A xTilde = 0` and `κ(A) → ∞`
whose working-precision residual satisfies `(1 / 2) * κ(A) * εw ≤ ‖b - A xHat‖ / ‖b‖`. -/
theorem working_precision_residual_amplification_family {𝕜 : Type*} [RCLike 𝕜] :
    let A : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
      fun k ↦ Matrix.of ![![((k : ℝ) + 2 : 𝕜), ((k : ℝ) + 2 : 𝕜)], ![1, -1]]
    let xExact : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, -1]
    let b : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 2]
    let εw : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹ ^ 2
    let xHat : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun k ↦ WithLp.toLp 2 ![(1 + εw k : 𝕜), -1]
    (∀ k, IsUnit (A k) ∧ (A k).l2CondNumber = (k : ℝ) + 2 ∧
      (A k).linearResidual b xExact = 0 ∧
      (1 / 2 : ℝ) * (A k).l2CondNumber * εw k ≤ ‖(A k).linearResidual b (xHat k)‖ / ‖b‖) ∧
      Tendsto (fun k ↦ (A k).l2CondNumber) atTop atTop ∧
      IsEFBS atTop A (fun _ ↦ b) xHat (fun _ ↦ xExact) εw := by
  dsimp only
  let A : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
    fun k ↦ Matrix.of ![![((k : ℝ) + 2 : 𝕜), ((k : ℝ) + 2 : 𝕜)], ![1, -1]]
  let A' : ℕ → Matrix (Fin 2) (Fin 2) 𝕜 :=
    fun k ↦ Matrix.of ![![(((k : ℝ) + 2 : ℝ) : 𝕜), (((k : ℝ) + 2 : ℝ) : 𝕜)], ![1, -1]]
  have hA_eq : ∀ k, A k = A' k := fun k ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> (dsimp only [A, A']; push_cast; rfl)
  let xExact : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, -1]
  let b : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 2]
  let εw : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹ ^ 2
  let xHat : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun k ↦ WithLp.toLp 2 ![(1 + εw k : 𝕜), -1]
  have hk2_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 2 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hεw_nn : ∀ k : ℕ, 0 ≤ εw k := fun k ↦ by positivity
  have hw := fun k ↦ working_precision_residual_amplification_twoByTwo (𝕜 := 𝕜)
    (hk2_ge1 k) (hεw_nn k)
  dsimp only at hw
  have htend : Tendsto (fun k ↦ (A k).l2CondNumber) atTop atTop := by
    have hcond : ∀ k, (A k).l2CondNumber = (k : ℝ) + 2 := fun k ↦ by
      rw [show (A k) = A' k from hA_eq k]; exact (hw k).2.1
    simp_rw [hcond]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hx_inv : ∀ k, (A k)⁻¹.toEuclideanLin b = xExact := fun k ↦ by
    dsimp only [b, xExact]
    rw [show A k = A' k from hA_eq k, ← (hw k).2.2.1, inv_toEuclideanLin_self (hw k).1]
  have hefbs : IsEFBS atTop A (fun _ ↦ b) xHat (fun _ ↦ xExact) εw := by
    rw [isEFBS_iff, isComponentwiseRounded_iff, isEssentiallyForwardStable_iff,
      isEssentiallyBackwardStable_iff]
    refine ⟨fun j ↦ Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ ?_⟩,
      Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ ?_⟩,
      Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ ?_⟩⟩
    · rw [hx_inv k, Real.norm_of_nonneg (norm_nonneg _), one_mul, norm_mul,
        Real.norm_of_nonneg (hεw_nn k), Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [xExact, xHat]
      exact (hw k).2.2.2.2.1 j
    · rw [hx_inv k, Real.norm_of_nonneg (norm_nonneg _), one_mul, norm_mul,
        Real.norm_of_nonneg (hεw_nn k), Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [xExact, xHat]
      exact (hw k).2.2.2.2.2.1
    · dsimp only [b, xExact]
      rw [show A k = A' k from hA_eq k, (hw k).2.2.2.1, norm_zero, norm_zero, one_mul]
      exact norm_nonneg _
  refine ⟨fun k ↦ ?_, htend, hefbs⟩
  change IsUnit (A k) ∧ (A k).l2CondNumber = (k : ℝ) + 2 ∧
    (A k).linearResidual b xExact = 0 ∧
    (1 / 2 : ℝ) * (A k).l2CondNumber * εw k ≤ ‖(A k).linearResidual b (xHat k)‖ / ‖b‖
  rw [hA_eq k]
  exact ⟨(hw k).1, (hw k).2.1, (hw k).2.2.2.1, (hw k).2.2.2.2.2.2⟩

end WorkingPrecisionResidual

end Papers.arxiv_2303_04251
