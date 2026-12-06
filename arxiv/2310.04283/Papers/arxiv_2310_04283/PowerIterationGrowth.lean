module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v1), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04283.PowerIterationDeflation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Corrected Growth Constant and Power-Iteration Helpers

This module establishes the uniform corrected growth constant `𝒢'` dominating the paper's `𝒢`,
sign-invariance identities for Hotelling deflation and power iteration, the general-eigengap
power-iteration convergence bound, and the geometric tail sum bound for eigenvalues `j > k`.

## Main declarations

* `Papers.arxiv_2310_04283.correctedGrowthMax`: the uniform corrected growth constant
  `𝒢' = max_{k < K} (1 + c₀ λ_k* / 𝒯_k)`.
* `Papers.arxiv_2310_04283.powerIterGrowthConst_le_correctedGrowthConst` and
  `Papers.arxiv_2310_04283.powerIterGrowthMax_le_correctedGrowthMax`: comparison showing
  `𝒢_k ≤ 𝒢'_k` and `𝒢 ≤ 𝒢'`.
* `Papers.arxiv_2310_04283.deflateStep_neg`,
  `Papers.arxiv_2310_04283.powerIterUnnorm_neg`, and
  `Papers.arxiv_2310_04283.powerIter_neg`: sign-invariance of deflation and oddness of power
  iteration.
* `Papers.arxiv_2310_04283.norm_powerIter_sub_alignedUnitVec_le_of_abs_le` and
  `Papers.arxiv_2310_04283.sum_filter_gt_lamStar_pow_le`: convergence of power iteration under
  an absolute spectral cap `B` and tail exponential summation over `j > k`.
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators

/-! ### Uniform Corrected Growth Constant and Sign-Flip Identities -/

/-- The uniform corrected growth constant `𝒢' = max_{k < K} (1 + c₀ λ_k* / 𝒯_k)` (with floor `1`
when `K = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def correctedGrowthMax {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) (K : ℕ) : ℝ :=
  if h : 0 < K then
    (Finset.range K).sup' (Finset.nonempty_range_iff.mpr h.ne') (correctedGrowthConst S c₀)
  else 1

/-- When `0 ≤ c₀`, `1 ≤ correctedGrowthMax S c₀ K`. -/
theorem one_le_correctedGrowthMax {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (K : ℕ) : 1 ≤ correctedGrowthMax S c₀ K := by
  unfold correctedGrowthMax
  split_ifs with h
  · exact (one_le_correctedGrowthConst S hc₀ 0).trans
      (Finset.le_sup' (correctedGrowthConst S c₀) (Finset.mem_range.mpr h))
  · exact le_rfl

/-- Strict positivity of `correctedGrowthMax S c₀ K` when `0 ≤ c₀`. -/
theorem correctedGrowthMax_pos {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (K : ℕ) :
    0 < correctedGrowthMax S c₀ K :=
  zero_lt_one.trans_le (one_le_correctedGrowthMax S hc₀ K)

/-- For every `k < K`, `correctedGrowthConst S c₀ k ≤ correctedGrowthMax S c₀ K`. -/
theorem correctedGrowthConst_le_correctedGrowthMax {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ)
    {k K : ℕ} (hk : k < K) :
    correctedGrowthConst S c₀ k ≤ correctedGrowthMax S c₀ K := by
  have hK : 0 < K := Nat.zero_lt_of_lt hk
  simp only [correctedGrowthMax, hK, dite_true]
  exact Finset.le_sup' (correctedGrowthConst S c₀) (Finset.mem_range.mpr hk)

/-- When `K = 0`, `correctedGrowthMax S c₀ 0 = 1`. -/
theorem correctedGrowthMax_zero {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) :
    correctedGrowthMax S c₀ 0 = 1 := by
  change (if h : 0 < (0 : ℕ) then
      (Finset.range 0).sup' (Finset.nonempty_range_iff.mpr h.ne') (correctedGrowthConst S c₀)
    else 1) = 1
  simp

/-- For `0 < K`, `correctedGrowthMax S c₀ K ≤ b` iff `correctedGrowthConst S c₀ k ≤ b` for all
`k < K`. -/
theorem correctedGrowthMax_le_iff {d K : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) (hK : 0 < K)
    {b : ℝ} :
    correctedGrowthMax S c₀ K ≤ b ↔ ∀ k < K, correctedGrowthConst S c₀ k ≤ b := by
  have hmax : correctedGrowthMax S c₀ K =
      (Finset.range K).sup' (Finset.nonempty_range_iff.mpr hK.ne')
        (correctedGrowthConst S c₀) := by
    simp [correctedGrowthMax, hK]
  rw [hmax, Finset.sup'_le_iff]
  simp

/-- The paper's per-step growth constant `𝒢_k` is bounded by `correctedGrowthConst S c₀ k`. -/
theorem powerIterGrowthConst_le_correctedGrowthConst {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (k : ℕ) :
    powerIterGrowthConst S c₀ k ≤ correctedGrowthConst S c₀ k := by
  by_cases hk : k + 1 < d
  · have hkd : k < d := Nat.lt_of_succ_lt hk
    rw [powerIterGrowthConst_of_lt S c₀ hk, correctedGrowthConst_of_lt S c₀ hkd]
    have hgap : S.eigengap ⟨k, hkd⟩ = S.lamStar ⟨k, hkd⟩ - S.lamStar ⟨k + 1, hk⟩ := by
      rw [SpectrumSetup.eigengap_eq_sub_lamStarExt, S.lamStarExt_coe ⟨k + 1, hk⟩]
    rw [hgap]
    have hgap_pos : 0 < S.lamStar ⟨k, hkd⟩ - S.lamStar ⟨k + 1, hk⟩ :=
      sub_pos.mpr (S.strictAnti_lamStar (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have hnum : S.lamStar ⟨k, hkd⟩ * S.lamStar ⟨k + 1, hk⟩ ≤ S.lamStar ⟨k, hkd⟩ :=
      mul_le_of_le_one_right (S.lamStar_nonneg _) (S.lamStar_le_one _)
    have hdiv :
        (S.lamStar ⟨k, hkd⟩ * S.lamStar ⟨k + 1, hk⟩) /
            (S.lamStar ⟨k, hkd⟩ - S.lamStar ⟨k + 1, hk⟩) ≤
          S.lamStar ⟨k, hkd⟩ / (S.lamStar ⟨k, hkd⟩ - S.lamStar ⟨k + 1, hk⟩) :=
      div_le_div_of_nonneg_right hnum hgap_pos.le
    calc 1 + c₀ * (S.lamStar ⟨k, hkd⟩ * S.lamStar ⟨k + 1, hk⟩) /
            (S.lamStar ⟨k, hkd⟩ - S.lamStar ⟨k + 1, hk⟩)
        = 1 + c₀ * ((S.lamStar ⟨k, hkd⟩ * S.lamStar ⟨k + 1, hk⟩) /
            (S.lamStar ⟨k, hkd⟩ - S.lamStar ⟨k + 1, hk⟩)) := by ring
      _ ≤ 1 + c₀ * (S.lamStar ⟨k, hkd⟩ / (S.lamStar ⟨k, hkd⟩ - S.lamStar ⟨k + 1, hk⟩)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv hc₀)
  · rw [powerIterGrowthConst_of_le S c₀ (not_lt.mp hk)]
    exact one_le_correctedGrowthConst S hc₀ k

/-- The paper's uniform growth constant `𝒢` is bounded by `correctedGrowthMax S c₀ K`. -/
theorem powerIterGrowthMax_le_correctedGrowthMax {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (K : ℕ) :
    powerIterGrowthMax S c₀ K ≤ correctedGrowthMax S c₀ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [powerIterGrowthMax_zero]; exact one_le_correctedGrowthMax S hc₀ 0
  · rw [powerIterGrowthMax_le_iff S c₀ hK]
    intro k hk
    exact (powerIterGrowthConst_le_correctedGrowthConst S hc₀ k).trans
      (correctedGrowthConst_le_correctedGrowthMax S c₀ hk)

/-- Hotelling deflation is invariant under sign flips of the deflating vector. -/
theorem deflateStep_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    deflateStep M (-v) = deflateStep M v := by
  ext i j
  rw [deflateStep_def, deflateStep_def, rayleighQuotient_def, rayleighQuotient_def]
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg,
    rankOne_apply, PiLp.neg_apply, neg_mul_neg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- Unnormalized power iteration is odd in the initial vector. -/
theorem powerIterUnnorm_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powerIterUnnorm M (-x₀) t = -powerIterUnnorm M x₀ t := by
  induction t with
  | zero => simp
  | succ t ih => simp [powerIterUnnorm_succ, ih]

/-- Normalized power iteration is odd in the initial vector. -/
theorem powerIter_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powerIter M (-x₀) t = -powerIter M x₀ t := by
  rcases t with _ | t
  · simp [powerIter_zero]
  · rw [powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos M (-x₀) (by omega),
      powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos M x₀ (by omega),
      powerIterUnnorm_neg, norm_neg, smul_neg]

/-! ### Alignment and Spectral-Tail Summation Helpers -/

/-- Double sign-alignment invariance for Euclidean distance:
`‖alignedUnitVec v (alignedUnitVec a₀ uStar) - alignedUnitVec a₀ uStar‖ =`
`‖v - alignedUnitVec a₀ v‖`. -/
theorem norm_alignedUnitVec_self_sub_eq {d : ℕ}
    (v a₀ uStar : EuclideanSpace ℝ (Fin d)) :
    ‖alignedUnitVec v (alignedUnitVec a₀ uStar) - alignedUnitVec a₀ uStar‖ =
      ‖v - alignedUnitVec a₀ v‖ := by
  rw [norm_sub_alignedUnitVec_comm v a₀]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_alignedUnitVec, norm_alignedUnitVec,
    norm_alignedUnitVec, inner_alignedUnitVec_eq_abs, inner_alignedUnitVec_eq_abs,
    alignedUnitVec_def a₀ uStar]
  split_ifs <;> simp [inner_neg_right]

/-- Sign-aligned `t`-step power-iteration convergence bound when all non-leading eigenvalues satisfy
`|σ j| ≤ B` and `0 < σ i₀`. -/
theorem norm_powerIter_sub_alignedUnitVec_le_of_abs_le {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ)
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (a j) = σ j • a j)
    (i₀ : Fin d) (hσ₀ : 0 < σ i₀) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j : Fin d, j ≠ i₀ → |σ j| ≤ B)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (halign : c₀⁻¹ ≤ |⟪x₀, a i₀⟫|) (t : ℕ) :
    ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ≤
      2 * c₀ * (B / σ i₀) ^ t := by
  have hinner_unnorm : ∀ j : Fin d, ⟪powerIterUnnorm M x₀ t, a j⟫ = σ j ^ t * ⟪x₀, a j⟫ :=
    fun j ↦ by
      rw [powerIterUnnorm_eq_sum_of_eigenbasis M a σ heig x₀ t, sum_inner, Finset.sum_eq_single j]
      · simp [inner_smul_left, a.orthonormal.1 j]
      · intro k _ hkj; simp [inner_smul_left, a.orthonormal.2 hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have hnorm_sq_ge : (σ i₀ ^ t * c₀⁻¹) ^ 2 ≤ ‖powerIterUnnorm M x₀ t‖ ^ 2 := by
    rw [norm_sq_powerIterUnnorm_eq_sum M a σ heig x₀ t, mul_pow]
    have hsq : (c₀⁻¹) ^ 2 ≤ ⟪x₀, a i₀⟫ ^ 2 := by
      rw [← sq_abs ⟪x₀, a i₀⟫]; exact pow_le_pow_left₀ (by positivity) halign 2
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun j : Fin d ↦ (σ j ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2)
        (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
  have hlow_pos : 0 < σ i₀ ^ t * c₀⁻¹ := mul_pos (pow_pos hσ₀ t) (inv_pos.mpr hc₀)
  have hnorm_pos : 0 < ‖powerIterUnnorm M x₀ t‖ := by
    nlinarith [norm_nonneg (powerIterUnnorm M x₀ t), sq_pos_of_pos hlow_pos]
  have hnorm_unit : ‖powerIter M x₀ t‖ = 1 :=
    norm_powerIter M (norm_pos_iff.mp hnorm_pos) (Or.inr hx₀)
  have hparseval (w : EuclideanSpace ℝ (Fin d)) :
      ⟪w, a i₀⟫ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, ⟪w, a j⟫ ^ 2 = ‖w‖ ^ 2 := by
    have h0 := a.sum_sq_norm_inner_right w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
    simpa [real_inner_comm, Real.norm_eq_abs, sq_abs] using h0
  have hparseval_xt :
      1 - ⟪powerIter M x₀ t, a i₀⟫ ^ 2 =
        ∑ j ∈ Finset.univ.erase i₀, ⟪powerIter M x₀ t, a j⟫ ^ 2 := by
    have h := hparseval (powerIter M x₀ t); rw [hnorm_unit, one_pow] at h; linarith
  have hparseval_x0 : ∑ j ∈ Finset.univ.erase i₀, ⟪x₀, a j⟫ ^ 2 ≤ 1 := by
    have h := hparseval x₀; rw [hx₀, one_pow] at h; linarith [sq_nonneg ⟪x₀, a i₀⟫]
  have hsin_sq : 1 - ⟪powerIter M x₀ t, a i₀⟫ ^ 2 ≤ c₀ ^ 2 * (B / σ i₀) ^ (2 * t) := by
    rw [hparseval_xt]
    calc ∑ j ∈ Finset.univ.erase i₀, ⟪powerIter M x₀ t, a j⟫ ^ 2
        ≤ ∑ j ∈ Finset.univ.erase i₀, c₀ ^ 2 * (B / σ i₀) ^ (2 * t) * ⟪x₀, a j⟫ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [powerIter_eq_norm_inv_smul_powerIterUnnorm M hx₀ t, inner_smul_left,
            RCLike.conj_to_real, hinner_unnorm j]
          have hσj_sq : (σ j ^ t) ^ 2 ≤ (B ^ t) ^ 2 := by
            rw [← sq_abs (σ j ^ t), abs_pow]
            exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) t)
              (pow_le_pow_left₀ (abs_nonneg _) (hbound j (Finset.ne_of_mem_erase hj)) t) 2
          have hinv_sq : (‖powerIterUnnorm M x₀ t‖⁻¹) ^ 2 ≤ ((σ i₀ ^ t * c₀⁻¹) ^ 2)⁻¹ := by
            rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hlow_pos) hnorm_sq_ge
          calc (‖powerIterUnnorm M x₀ t‖⁻¹ * (σ j ^ t * ⟪x₀, a j⟫)) ^ 2
              = (‖powerIterUnnorm M x₀ t‖⁻¹) ^ 2 * ((σ j ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2) := by ring
            _ ≤ ((σ i₀ ^ t * c₀⁻¹) ^ 2)⁻¹ * ((B ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2) :=
                mul_le_mul hinv_sq (mul_le_mul_of_nonneg_right hσj_sq (sq_nonneg _))
                  (by positivity) (by positivity)
            _ = c₀ ^ 2 * (B / σ i₀) ^ (2 * t) * ⟪x₀, a j⟫ ^ 2 := by
                rw [pow_mul', div_pow]; field_simp [hσ₀.ne', hc₀.ne']
      _ = c₀ ^ 2 * (B / σ i₀) ^ (2 * t) * ∑ j ∈ Finset.univ.erase i₀, ⟪x₀, a j⟫ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ c₀ ^ 2 * (B / σ i₀) ^ (2 * t) :=
          (mul_le_mul_of_nonneg_left hparseval_x0 (by positivity)).trans_eq (mul_one _)
  have hsq_le : ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ^ 2 ≤
      2 * c₀ ^ 2 * (B / σ i₀) ^ (2 * t) := by
    rw [norm_sub_alignedUnitVec_comm]
    have hunit_align : ‖alignedUnitVec (powerIter M x₀ t) (a i₀)‖ = 1 := by
      rw [norm_alignedUnitVec, hnorm_unit]
    have h1 := (norm_sub_sq_le_two_mul_one_sub_inner_sq hunit_align (a.orthonormal.1 i₀)
      (inner_alignedUnitVec_nonneg (powerIter M x₀ t) (a i₀))).2
    rw [inner_alignedUnitVec_eq_abs, sq_abs] at h1
    linarith
  have hrhs_nonneg : 0 ≤ 2 * c₀ * (B / σ i₀) ^ t := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp ?_
  calc ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ^ 2
      ≤ 2 * c₀ ^ 2 * (B / σ i₀) ^ (2 * t) := hsq_le
    _ ≤ 4 * c₀ ^ 2 * (B / σ i₀) ^ (2 * t) := by
        have hnn : 0 ≤ c₀ ^ 2 * (B / σ i₀) ^ (2 * t) := by positivity
        linarith
    _ = (2 * c₀ * (B / σ i₀) ^ t) ^ 2 := by rw [pow_mul']; ring

/-- Exponential tail eigenvalue summation bound: under `(log λ_j* - log λ_{j+1}*)⁻¹ ≤ t`,
`∑_{j > k} (λ_j* / λ_k*)^{2t} ≤ 2 (λ_{k+1}* / λ_k*)^{2t}`. -/
theorem sum_filter_gt_lamStar_pow_le {d : ℕ} (S : SpectrumSetup d) {k t : ℕ}
    (hk : k < d)
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
        (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t) ≤
      2 * (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ (2 * t) := by
  have hk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  by_cases hk1 : k + 1 < d
  · set m := d - (k + 1)
    have hm_pos : 1 ≤ m := by omega
    let p : ℕ → ℝ := fun i ↦ if hi : i < m then S.lamStar ⟨d - 1 - i, by omega⟩ else 1
    have hp_pos : ∀ i < m, 0 < p i := fun i hi ↦ by
      dsimp only [p]; rw [dite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; exact S.lamStar_pos _
    have hlog2_le : Real.log (2 * (1 : ℝ)) ≤ 1 := by
      rw [mul_one, ← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have hp_log : ∀ i < m - 1,
        Real.log (2 * (1 : ℝ)) ≤ ((2 * t : ℕ) : ℝ) * (Real.log (p (i + 1)) - Real.log (p i)) := by
      intro i hi
      have him : i < m := by omega
      have hi1m : i + 1 < m := by omega
      have hj_eq : d - 1 - (i + 1) + 1 = d - 1 - i := by omega
      have hj_lt : d - 1 - (i + 1) + 1 < d := by omega
      have hj0_lt : d - 1 - (i + 1) < d := Nat.lt_of_succ_lt hj_lt
      have hi_eq : (⟨d - 1 - i, by omega⟩ : Fin d) = ⟨d - 1 - (i + 1) + 1, hj_lt⟩ := by
        ext; exact hj_eq.symm
      dsimp only [p]
      rw [dite_eq_left_iff.mpr (fun h ↦ absurd hi1m h),
        dite_eq_left_iff.mpr (fun h ↦ absurd him h), hi_eq]
      set a := S.lamStar ⟨d - 1 - (i + 1), hj0_lt⟩
      set b := S.lamStar ⟨d - 1 - (i + 1) + 1, hj_lt⟩
      have hsub_pos : 0 < Real.log a - Real.log b :=
        sub_pos.mpr (Real.log_lt_log (S.lamStar_pos _)
          (S.strictAnti_lamStar (Fin.mk_lt_mk.mpr (by omega))))
      have htail := ht_tail (d - 1 - (i + 1)) hj_lt
      have h1_le : 1 ≤ (t : ℝ) * (Real.log a - Real.log b) := by
        calc 1 = (Real.log a - Real.log b)⁻¹ * (Real.log a - Real.log b) :=
            (inv_mul_cancel₀ hsub_pos.ne').symm
          _ ≤ (t : ℝ) * (Real.log a - Real.log b) :=
            mul_le_mul_of_nonneg_right htail hsub_pos.le
      have ht_le : (t : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
      have h2t : (t : ℝ) * (Real.log a - Real.log b) ≤
          ((2 * t : ℕ) : ℝ) * (Real.log a - Real.log b) :=
        mul_le_mul_of_nonneg_right ht_le hsub_pos.le
      exact hlog2_le.trans (h1_le.trans h2t)
    have hgeo := sum_geo_pow_le_two_mul_of_log_le hm_pos zero_lt_one hp_pos hp_log
    simp only [one_pow, div_one] at hgeo
    have hp_last : p (m - 1) = S.lamStarExt (k + 1) := by
      have hm1 : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
      have hidx : (⟨d - 1 - (m - 1), by omega⟩ : Fin d) = ⟨k + 1, hk1⟩ := by
        ext; dsimp only; omega
      dsimp only [p]
      rw [dite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), hidx]
      exact (S.lamStarExt_coe ⟨k + 1, hk1⟩).symm
    have hsum_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), S.lamStar j ^ (2 * t) =
          ∑ i ∈ Finset.range m, p i ^ (2 * t) := by
      refine Finset.sum_nbij' (fun j ↦ d - 1 - j.1)
        (fun i ↦ ⟨d - 1 - i, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hkj := (Finset.mem_filter.mp hj).2
        have hjd := j.2
        exact Finset.mem_range.mpr (by omega)
      · intro i hi
        have him := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro j hj
        have hkj := (Finset.mem_filter.mp hj).2
        have hjd := j.2
        ext; dsimp only; omega
      · intro i hi
        have him := Finset.mem_range.mp hi
        dsimp only; omega
      · intro j hj
        have hkj := (Finset.mem_filter.mp hj).2
        have hjd := j.2
        have hm1 : d - 1 - j.1 < m := by omega
        have hidx : (⟨d - 1 - (d - 1 - j.1), by omega⟩ : Fin d) = j := by
          ext; dsimp only; omega
        dsimp only [p]
        rw [dite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), hidx]
    have hsum_lam :
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), S.lamStar j ^ (2 * t) ≤
          2 * S.lamStarExt (k + 1) ^ (2 * t) := by
      rw [hsum_eq, ← hp_last]; exact hgeo
    have hden_pos : 0 < S.lamStar ⟨k, hk⟩ ^ (2 * t) := pow_pos hk_pos (2 * t)
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
          (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t)
        = (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1), S.lamStar j ^ (2 * t)) /
            S.lamStar ⟨k, hk⟩ ^ (2 * t) := by
          simp_rw [div_pow, ← Finset.sum_div]
      _ ≤ (2 * S.lamStarExt (k + 1) ^ (2 * t)) / S.lamStar ⟨k, hk⟩ ^ (2 * t) :=
          div_le_div_of_nonneg_right hsum_lam hden_pos.le
      _ = 2 * (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ (2 * t) := by
          rw [div_pow]; ring
  · have hemp : Finset.univ.filter (fun j : Fin d ↦ k < j.1) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      have := j.2; omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) hk_pos.le) _)

/-- When `0 ≤ ⟪v, u⟫`, sign-alignment leaves `v` unchanged: `alignedUnitVec v u = v`. -/
theorem alignedUnitVec_eq_self_of_inner_nonneg {d : ℕ}
    {v u : EuclideanSpace ℝ (Fin d)} (h : 0 ≤ ⟪v, u⟫) :
    alignedUnitVec v u = v := by
  rw [alignedUnitVec_def, ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]

end Papers.arxiv_2310_04283
