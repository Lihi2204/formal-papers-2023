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

public import Papers.arxiv_2310_04283.PowerIterationMain

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Iteration Complexity Corollaries for Power-Iteration Deflation (Remark 5, Corollary 4.2, Remark 6)

This module formalizes the simplified sufficient conditions (Remark 5), the target `ε`-accuracy
iteration complexity theorem (Corollary 4.2), and the constant-gap
`O(K + log(K / ε))` scaling bound (Remark 6) for power-iteration Hotelling's deflation in
`arXiv:2310.04283v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_04283.powerIter_deflation_remark5_conditions` and
  `Papers.arxiv_2310_04283.powerIter_deflation_error_bound_remark5`: Remark 5 sufficient
  logarithmic conditions on `t` implying the hypotheses and error bounds of
  `powerIter_deflation_error_bound`.
* `Papers.arxiv_2310_04283.powerIter_deflation_eps_accuracy_aligned` and
  `powerIter_deflation_eps_accuracy`: Corollary 4.2 guaranteeing `‖v_k - u_k‖₂ ≤ ε` and `‖v_k -
  u_k*‖₂ ≤ ε`
  (with explicit constant `11`, unconditionally in sign-aligned form and literally under
  `0 ≤ ⟪x₀ k, u_k⟫`).
* `Papers.arxiv_2310_04283.powerIter_deflation_eps_accuracy_of_le_one`: specialization of
  Corollary 4.2 to `ε ≤ 1` without `min ε 1`.
* `Papers.arxiv_2310_04283.powerIter_deflation_eps_accuracy_of_const_gap` and
  `Papers.arxiv_2310_04283.powerIter_deflation_eps_accuracy_of_const_gap_of_le_one`: Remark 6
  `O(K + log(K / ε))` iteration complexity lower bound under a uniform spectral log-gap `L > 0`.

## Source correspondence

* Remark 5 (`example_paper.tex:442-449`, `1169-1177`):
  `powerIter_deflation_remark5_conditions`, `powerIter_deflation_error_bound_remark5`.
* Corollary 4.2:
  `powerIter_deflation_eps_accuracy_aligned`, `powerIter_deflation_eps_accuracy`,
  `powerIter_deflation_eps_accuracy_of_le_one`.
* Remark 6 (`example_paper.tex:462-465`):
  `powerIter_deflation_eps_accuracy_of_const_gap`,
  `powerIter_deflation_eps_accuracy_of_const_gap_of_le_one`.

## Formalization Notes

* Propagating the corrected Lemma 4.8 growth constant (`correctedGrowthMax` `𝒢'` instead of `𝒢`)
  and restoring `min ε 1 * 𝒯_{K,min}` inside the logarithm yields an explicit constant `11` in
  Corollary 4.2.
* Achieving `‖v_k - u_k‖₂ ≤ ε` literally (rather than only up to sign alignment
  `alignedUnitVec (v_k) u_k`) requires matching the initialization sign `0 ≤ ⟪x₀ k, u_k⟫`,
  as demonstrated by `counterexample_cor_power_iteration2_unaligned_sign`.
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators

private theorem log_eight_le_three : Real.log 8 ≤ (3 : ℝ) := by
  have hexp : (8 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2.7 : ℝ) ^ (3 : ℕ) ≤ Real.exp 1 ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1 3
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    linarith
  rw [← Real.log_exp 3]
  exact Real.log_le_log (by norm_num) hexp

private theorem spectralLogGap_pos {d : ℕ} (S : SpectrumSetup d) {k : ℕ} (hk : k < d) :
    0 < Real.log (7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1)) -
      Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩) := by
  have hk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hk1_nn : 0 ≤ S.lamStarExt (k + 1) := S.lamStarExt_nonneg (k + 1)
  have hlt : S.lamStarExt (k + 1) < S.lamStar ⟨k, hk⟩ := by
    have hgap := S.eigengap_pos ⟨k, hk⟩
    rw [S.eigengap_eq_sub_lamStarExt ⟨k, hk⟩] at hgap
    linarith
  exact sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))

private theorem spectralLogRatio_eq_sub {d : ℕ} (S : SpectrumSetup d) {k : ℕ} (hk : k < d) :
    Real.log ((7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1)) /
        (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩)) =
      Real.log (7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1)) -
        Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩) := by
  have hk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hk1_nn : 0 ≤ S.lamStarExt (k + 1) := S.lamStarExt_nonneg (k + 1)
  exact Real.log_div (by linarith) (by linarith)

private theorem pow_eight_mul_ratio_pow_le_one {m t : ℕ} {C a b : ℝ} (hC : 0 < C)
    (ha : 0 < a) (hb : 0 < b)
    (hlog : (m : ℝ) * 3 + Real.log C ≤ (t : ℝ) * Real.log (a / b)) :
    (8 : ℝ) ^ m * (b / a) ^ t * C ≤ 1 := by
  have h8_le_exp : (8 : ℝ) ^ m ≤ Real.exp ((m : ℝ) * 3) := by
    have hlog8 : Real.log ((8 : ℝ) ^ m) ≤ (m : ℝ) * 3 := by
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left log_eight_le_three (Nat.cast_nonneg _)
    calc (8 : ℝ) ^ m
        = Real.exp (Real.log ((8 : ℝ) ^ m)) := (Real.exp_log (pow_pos (by norm_num) m)).symm
      _ ≤ Real.exp ((m : ℝ) * 3) := Real.exp_le_exp.mpr hlog8
  have hexp : Real.exp ((m : ℝ) * 3) * C ≤ (a / b) ^ t := by
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add, Real.exp_log hC] at h
    have hright : Real.exp ((t : ℝ) * Real.log (a / b)) = (a / b) ^ t := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]
    exact h.trans_eq hright
  have h8ab : (8 : ℝ) ^ m * C ≤ (a / b) ^ t :=
    (mul_le_mul_of_nonneg_right h8_le_exp hC.le).trans hexp
  have hba_pos : 0 < (b / a) ^ t := pow_pos (div_pos hb ha) t
  have hprod_one : (a / b) ^ t * (b / a) ^ t = 1 := by
    rw [← mul_pow, show (a / b) * (b / a) = 1 by field_simp [ha.ne', hb.ne'], one_pow]
  calc (8 : ℝ) ^ m * (b / a) ^ t * C
      = ((8 : ℝ) ^ m * C) * (b / a) ^ t := by ring
    _ ≤ (a / b) ^ t * (b / a) ^ t := mul_le_mul_of_nonneg_right h8ab hba_pos.le
    _ = 1 := hprod_one

private lemma pow_eight_mul_spectral_ratio_pow_le_one {d : ℕ} (S : SpectrumSetup d)
    {k' m t : ℕ} (hk'd : k' < d) {C : ℝ} (hC : 0 < C)
    (hlog : (m : ℝ) * 3 + Real.log C ≤
      (t : ℝ) * (Real.log (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1)) -
        Real.log (7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩))) :
    (8 : ℝ) ^ m * ((7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩) /
      (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1))) ^ t * C ≤ 1 := by
  have hk_pos : 0 < S.lamStar ⟨k', hk'd⟩ := S.lamStar_pos ⟨k', hk'd⟩
  have hk1_nn : 0 ≤ S.lamStarExt (k' + 1) := S.lamStarExt_nonneg (k' + 1)
  have ha_pos : 0 < 7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1) := by linarith
  have hb_pos : 0 < 7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩ := by linarith
  rw [← Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
  exact pow_eight_mul_ratio_pow_le_one hC ha_pos hb_pos hlog

/-! ### Remark 5: Simplified Logarithmic Conditions for Theorem 4.1 -/

/-- **Remark 5** (`example_paper.tex:442-449`, `1169-1177`): the single per-step logarithmic lower
bound on `t` in terms of `2 * 𝒢'` and `3 * (K - 1 - k) + log(140 c₀ K / 𝒯_{K,min}²)` implies both
the inductive logarithmic hypothesis (`ht_log`) and the geometric-sum hypothesis (`ht_sum`) of
`powerIter_deflation_error_bound`. -/
theorem powerIter_deflation_remark5_conditions {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℕ)
    (ht_rem5 : ∀ k (hk : k < K),
      max (Real.log (2 * correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) * 3 +
            Real.log (140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2)) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ)) :
    (∀ k (hk : k < K), ∀ k' (hk' : k' < k),
      Real.log (2 * correctedGrowthConst S c₀ k) ≤
        (t : ℝ) * Real.log
          ((7 * S.lamStar ⟨k', lt_trans hk' (lt_of_lt_of_le hk hK)⟩ +
              S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' (lt_of_lt_of_le hk hK)⟩) /
            (S.lamStar ⟨k', lt_trans hk' (lt_of_lt_of_le hk hK)⟩ +
              7 * S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' (lt_of_lt_of_le hk hK)⟩))) ∧
    (∑ k' ∈ Finset.range (K - 1),
      (8 : ℝ) ^ (K - 1 - k') *
        (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
        ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
          (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t ≤
      S.minEigengap K / (140 * c₀)) := by
  have hd : 0 < d := lt_of_lt_of_le hKpos hK
  have hmin_pos : 0 < S.minEigengap K := S.minEigengap_pos hKpos hd
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  refine ⟨fun k hk k' hk' ↦ ?_, ?_⟩
  · have hk'K : k' < K := lt_trans hk' hk
    have hk'd : k' < d := lt_of_lt_of_le hk'K hK
    have hk'1d : k' + 1 < d := Nat.lt_of_le_of_lt hk' (lt_of_lt_of_le hk hK)
    have hgap_pos := spectralLogGap_pos S hk'd
    have hmul := (div_le_iff₀ hgap_pos).mp (ht_rem5 k' hk'K)
    have hG_le : Real.log (2 * correctedGrowthConst S c₀ k) ≤
        Real.log (2 * correctedGrowthMax S c₀ K) := by
      refine Real.log_le_log (mul_pos zero_lt_two (correctedGrowthConst_pos S hc₀.le k)) ?_
      exact mul_le_mul_of_nonneg_left (correctedGrowthConst_le_correctedGrowthMax S c₀ hk)
        zero_le_two
    have hratio_eq :
        (7 * S.lamStar ⟨k', lt_trans hk' (lt_of_lt_of_le hk hK)⟩ +
            S.lamStar ⟨k' + 1, hk'1d⟩) /
          (S.lamStar ⟨k', lt_trans hk' (lt_of_lt_of_le hk hK)⟩ +
            7 * S.lamStar ⟨k' + 1, hk'1d⟩) =
          (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1)) /
            (7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩) := by
      rw [S.lamStarExt_coe ⟨k' + 1, hk'1d⟩]; ring
    rw [hratio_eq, spectralLogRatio_eq_sub S hk'd]
    exact hG_le.trans ((le_max_left _ _).trans hmul)
  · have hterm_le : ∀ k' ∈ Finset.range (K - 1),
        (8 : ℝ) ^ (K - 1 - k') *
          (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
          ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
            (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t ≤
          (S.minEigengap K / (140 * c₀)) / (K : ℝ) := fun k' hk' ↦ by
      have hk'lt : k' < K - 1 := Finset.mem_range.mp hk'
      have hk'K : k' < K := lt_of_lt_of_le hk'lt (Nat.sub_le K 1)
      have hk'd : k' < d := lt_of_lt_of_le hk'K hK
      have hmul := (div_le_iff₀ (spectralLogGap_pos S hk'd)).mp (ht_rem5 k' hk'K)
      have hconst_pos : 0 < 140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2 := by positivity
      have h8ba_mul := pow_eight_mul_spectral_ratio_pow_le_one S hk'd hconst_pos
        ((le_max_right _ _).trans hmul)
      have h8ba : (8 : ℝ) ^ (K - 1 - k') *
          ((7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩) /
            (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1))) ^ t ≤
          S.minEigengap K ^ 2 / (140 * c₀ * (K : ℝ)) := by
        refine ((le_div_iff₀ hconst_pos).mpr h8ba_mul).trans_eq ?_
        field_simp [hmin_pos.ne', hc₀.ne', hK_pos.ne']
      have hlam_ratio :
          S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1)) ≤
            1 / S.minEigengap K := by
        rw [S.lamStarExt_coe ⟨k', hk'd⟩, ← S.eigengap_eq_sub_lamStarExt ⟨k', hk'd⟩]
        exact div_le_div₀ zero_le_one (S.lamStar_le_one ⟨k', hk'd⟩) hmin_pos
          (S.minEigengap_le_eigengap hk'K)
      have hlam_nn : 0 ≤ S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1)) := by
        rw [S.lamStarExt_coe ⟨k', hk'd⟩, ← S.eigengap_eq_sub_lamStarExt ⟨k', hk'd⟩]
        exact div_nonneg (S.lamStar_nonneg _) (S.eigengap_nonneg _)
      rw [← S.lamStarExt_coe ⟨k', hk'd⟩] at h8ba
      calc (8 : ℝ) ^ (K - 1 - k') *
            (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
            ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
              (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t
          = ((8 : ℝ) ^ (K - 1 - k') *
              ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
                (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t) *
              (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) := by ring
        _ ≤ (S.minEigengap K ^ 2 / (140 * c₀ * (K : ℝ))) * (1 / S.minEigengap K) :=
            mul_le_mul h8ba hlam_ratio hlam_nn (by positivity)
        _ = (S.minEigengap K / (140 * c₀)) / (K : ℝ) := by
            field_simp [hmin_pos.ne', hc₀.ne', hK_pos.ne']
    calc ∑ k' ∈ Finset.range (K - 1),
          (8 : ℝ) ^ (K - 1 - k') *
            (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
            ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
              (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t
        ≤ ∑ _k' ∈ Finset.range (K - 1), (S.minEigengap K / (140 * c₀)) / (K : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = ((K - 1 : ℕ) : ℝ) * ((S.minEigengap K / (140 * c₀)) / (K : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((S.minEigengap K / (140 * c₀)) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K 1)) (by positivity)
      _ = S.minEigengap K / (140 * c₀) := by field_simp [hK_pos.ne']

/-- **Theorem 4.1 under Remark 5 Conditions**: combining `powerIter_deflation_remark5_conditions`
and `powerIter_deflation_error_bound` yields all four conclusions of Theorem 4.1 directly from the
single Remark 5 iteration lower bound and `ht_tail`. -/
theorem powerIter_deflation_error_bound_remark5 {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫|)
    (ht_rem5 : ∀ k (hk : k < K),
      max (Real.log (2 * correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) * 3 +
            Real.log (140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2)) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ))
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ)) :
    let v := powerIterDeflation S x₀ t
    ∀ k (hkK : k < K),
      let hk : k < d := lt_of_lt_of_le hkK hK
      let u_k := empiricalTopEigenvector S v k
      let v'_k := alignedUnitVec (v k) u_k
      let r_k := (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩) /
        (7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1))
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
          (1 / 8 : ℝ) * S.minEigengap K ∧
        ‖v'_k - u_k‖ ≤ 2 * c₀ * r_k ^ t ∧
        ‖alignedUnitVec (v k) (S.uStar ⟨k, hk⟩) - S.uStar ⟨k, hk⟩‖ ≤
          3 * ∑ k' ∈ Finset.range (k + 1),
            (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
              (5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
                  empiricalTopEigenvector S v k'‖ +
                (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) ∧
        ‖v k - S.uStar ⟨k, hk⟩‖ ≤
          3 * ∑ k' ∈ Finset.range (k + 1),
            (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
              (5 * ‖empiricalPcaError S v k'‖ +
                (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
  have hcond := powerIter_deflation_remark5_conditions S hKpos hK hc₀ t ht_rem5
  exact powerIter_deflation_error_bound S hK x₀ t hx₀ hc₀ halign hcond.1 ht_tail hcond.2

/-! ### Corollary 4.2: Target `ε`-Accuracy Iteration Complexity -/

private theorem one_le_c0_of_align {d K : ℕ} (S : SpectrumSetup d)
    (v x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (hKpos : 0 < K) (hK : K ≤ d)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S v k⟫|) :
    1 ≤ c₀ := by
  have h0d : 0 < d := lt_of_lt_of_le hKpos hK
  have hcs := abs_real_inner_le_norm (x₀ 0) (empiricalTopEigenvector S v 0)
  rw [hx₀ 0 hKpos, norm_empiricalTopEigenvector S v h0d, mul_one] at hcs
  calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀.ne').symm
    _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left ((halign 0 hKpos).trans hcs) hc₀.le
    _ = c₀ := mul_one c₀

private theorem two_le_correctedGrowthMax {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) {c₀ : ℝ} (hc₀1 : 1 ≤ c₀) :
    2 ≤ correctedGrowthMax S c₀ K := by
  have hd : 0 < d := lt_of_lt_of_le hKpos hK
  have hc₀_nn : 0 ≤ c₀ := zero_le_one.trans hc₀1
  have h0_le : 2 ≤ correctedGrowthConst S c₀ 0 := by
    rw [correctedGrowthConst_of_lt S c₀ hd]
    have h1 : 1 ≤ S.lamStar ⟨0, hd⟩ / S.eigengap ⟨0, hd⟩ :=
      (one_le_div (S.eigengap_pos ⟨0, hd⟩)).mpr (S.eigengap_le_lamStar ⟨0, hd⟩)
    nlinarith
  exact h0_le.trans (correctedGrowthConst_le_correctedGrowthMax S c₀ hKpos)

private lemma corollary42_cor_log_bounds {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) {ε c₀ : ℝ} (hε : 0 < ε) (hc₀1 : 1 ≤ c₀) (k : ℕ) :
    let X : ℝ := c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K)
    let M : ℝ := max (Real.log (correctedGrowthMax S c₀ K)) (((K - 1 - k : ℕ) : ℝ) + Real.log X)
    1 ≤ X ∧ 0 ≤ Real.log X ∧ Real.log 2 ≤ M ∧
      Real.log (2 * correctedGrowthMax S c₀ K) ≤ 11 * M ∧
      ((K - 1 - k : ℕ) : ℝ) * 3 + Real.log (140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2) ≤ 11 * M ∧
      ((K - 1 - k : ℕ) : ℝ) * 3 +
          Real.log (51 * c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2)) ≤ 11 * M ∧
      Real.log (2 * c₀ / ε) ≤ 11 * M := by
  intro X M
  have hd : 0 < d := lt_of_lt_of_le hKpos hK
  have hmin_pos : 0 < S.minEigengap K := S.minEigengap_pos hKpos hd
  have hmin_le1 : S.minEigengap K ≤ 1 := S.minEigengap_le_one hKpos hd
  have hmε_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hmε_le1 : min ε 1 ≤ 1 := min_le_right ε 1
  have hmε_leε : min ε 1 ≤ ε := min_le_left ε 1
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hKpos
  have hcK1 : 1 ≤ c₀ * (K : ℝ) := one_le_mul_of_one_le_of_one_le hc₀1 hK1
  have hden_le1 : min ε 1 * S.minEigengap K ≤ 1 :=
    (mul_le_of_le_one_left hmin_pos.le hmε_le1).trans hmin_le1
  have hden_pos : 0 < min ε 1 * S.minEigengap K := mul_pos hmε_pos hmin_pos
  have hX1 : 1 ≤ X := (one_le_div hden_pos).mpr (hden_le1.trans hcK1)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
  have h2G : 2 ≤ correctedGrowthMax S c₀ K := two_le_correctedGrowthMax S hKpos hK hc₀1
  have hlog2_leG : Real.log 2 ≤ Real.log (correctedGrowthMax S c₀ K) :=
    Real.log_le_log zero_lt_two h2G
  have hlog2_leM : Real.log 2 ≤ M := hlog2_leG.trans (le_max_left _ _)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hM_nn : 0 ≤ M := hlog2_nn.trans hlog2_leM
  have hrem_leM : ((K - 1 - k : ℕ) : ℝ) + Real.log X ≤ M := le_max_right _ _
  have h2G_bound : Real.log (2 * correctedGrowthMax S c₀ K) ≤ 11 * M := by
    rw [Real.log_mul two_ne_zero (zero_lt_two.trans_le h2G).ne']
    have hGM : Real.log (correctedGrowthMax S c₀ K) ≤ M := le_max_left _ _
    linarith
  have hnum_sq : c₀ * (K : ℝ) ≤ (c₀ * (K : ℝ)) ^ 2 := by nlinarith
  have hmε_sq_leε : min ε 1 ^ 2 ≤ ε :=
    calc min ε 1 ^ 2 = min ε 1 * min ε 1 := sq _
      _ ≤ ε * 1 := mul_le_mul hmε_leε hmε_le1 hmε_pos.le hε.le
      _ = ε := mul_one _
  have hratio_le_Xsq : c₀ * (K : ℝ) / S.minEigengap K ^ 2 ≤ X ^ 2 := by
    dsimp only [X]; rw [div_pow]
    have hden : (min ε 1 * S.minEigengap K) ^ 2 ≤ S.minEigengap K ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hmε_pos.le hmε_le1)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (div_le_div_of_nonneg_right hnum_sq (sq_nonneg _))
  have hratio_eps_le_Xsq : c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2) ≤ X ^ 2 := by
    dsimp only [X]; rw [div_pow]
    have hden : (min ε 1 * S.minEigengap K) ^ 2 ≤ ε * S.minEigengap K ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hmε_sq_leε (sq_nonneg _)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (div_le_div_of_nonneg_right hnum_sq (sq_nonneg _))
  have h140 : ((K - 1 - k : ℕ) : ℝ) * 3 +
      Real.log (140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2) ≤ 11 * M := by
    have heq : 140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2 =
        140 * (c₀ * (K : ℝ) / S.minEigengap K ^ 2) := by ring
    have hprod : 140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2 ≤ (2 : ℝ) ^ 8 * X ^ 2 := by
      rw [heq]
      exact mul_le_mul (by norm_num) hratio_le_Xsq (by positivity) (by norm_num)
    have hlog := Real.log_le_log (by positivity) hprod
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [hrem_leM, hlog2_leM]
  have h51 : ((K - 1 - k : ℕ) : ℝ) * 3 +
      Real.log (51 * c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2)) ≤ 11 * M := by
    have heq : 51 * c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2) =
        51 * (c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2)) := by ring
    have hprod : 51 * c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2) ≤ (2 : ℝ) ^ 6 * X ^ 2 := by
      rw [heq]
      exact mul_le_mul (by norm_num) hratio_eps_le_Xsq (by positivity) (by norm_num)
    have hlog := Real.log_le_log (by positivity) hprod
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hcast_nn : (0 : ℝ) ≤ ((K - 1 - k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [hrem_leM, hlog2_leM, hM_nn]
  have h2c0 : Real.log (2 * c₀ / ε) ≤ 11 * M := by
    have hc_le_X : c₀ / ε ≤ X := by
      dsimp only [X]
      have hnum : c₀ ≤ c₀ * (K : ℝ) := le_mul_of_one_le_right (zero_le_one.trans hc₀1) hK1
      have hden : min ε 1 * S.minEigengap K ≤ ε :=
        (mul_le_of_le_one_right hmε_pos.le hmin_le1).trans hmε_leε
      rw [div_le_div_iff₀ hε (mul_pos hmε_pos hmin_pos)]
      exact mul_le_mul hnum hden (by positivity) (by positivity)
    have hprod : 2 * c₀ / ε ≤ 2 * X := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hc_le_X zero_le_two
    have hlog := (Real.log_le_log (by positivity) hprod).trans_eq
      (Real.log_mul two_ne_zero (zero_lt_one.trans_le hX1).ne')
    have hXM : Real.log X ≤ M :=
      (le_add_of_nonneg_left (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((K - 1 - k : ℕ) : ℝ))).trans hrem_leM
    linarith [hlog2_leM, hM_nn]
  exact ⟨hX1, hlogX_nn, hlog2_leM, h2G_bound, h140, h51, h2c0⟩

private lemma corollary42_sum_le_eps {d K : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hKpos : 0 < K) (hK : K ≤ d) (t : ℕ)
    {ε c₀ : ℝ} (hε : 0 < ε) (hc₀1 : 1 ≤ c₀)
    (ht : ∀ k (hk : k < K),
      11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ))
    (hfrob_all : ∀ k', k' < K →
      frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.minEigengap K)
    (hconv_all : ∀ k' (hk' : k' < K),
      ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
          empiricalTopEigenvector S v k'‖ ≤
        2 * c₀ * ((7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', lt_of_lt_of_le hk' hK⟩) /
          (7 * S.lamStar ⟨k', lt_of_lt_of_le hk' hK⟩ + S.lamStarExt (k' + 1))) ^ t)
    {k : ℕ} (hkK : k < K) :
    3 * ∑ k' ∈ Finset.range (k + 1),
      (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, lt_of_lt_of_le hkK hK⟩) *
        (5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
            empiricalTopEigenvector S v k'‖ +
          (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
            (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) ≤
      ε := by
  have hd : 0 < d := lt_of_lt_of_le hKpos hK
  have hk : k < d := lt_of_lt_of_le hkK hK
  have hmin_pos : 0 < S.minEigengap K := S.minEigengap_pos hKpos hd
  have hmin_le1 : S.minEigengap K ≤ 1 := S.minEigengap_le_one hKpos hd
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hterm_le : ∀ k' ∈ Finset.range (k + 1),
      (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
        (5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
            empiricalTopEigenvector S v k'‖ +
          (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
            (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) ≤
      ε / (3 * (K : ℝ)) := fun k' hk' ↦ by
    have hk'K : k' < K := lt_of_lt_of_le (Finset.mem_range.mp hk') hkK
    have hk'd : k' < d := lt_of_lt_of_le hk'K hK
    have hfrob_k' := hfrob_all k' hk'K
    have hconv_k' := hconv_all k' hk'K
    have hgap_k' : frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.eigengap ⟨k', hk'd⟩ :=
      hfrob_k'.trans (mul_le_mul_of_nonneg_left (S.minEigengap_le_eigengap hk'K) (by norm_num))
    obtain ⟨hr_pos, _, hstar_le, _⟩ := deflatedRatio_le_weighted S v hk'd hgap_k'
    have hk_pos : 0 < S.lamStar ⟨k', hk'd⟩ := S.lamStar_pos ⟨k', hk'd⟩
    have hk1_nn : 0 ≤ S.lamStarExt (k' + 1) := S.lamStarExt_nonneg (k' + 1)
    set r_k' : ℝ := (7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩) /
      (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1))
    have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀1
    have hconst_pos : 0 < 51 * c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2) := by positivity
    have hlog_le : ((K - 1 - k' : ℕ) : ℝ) * 3 +
        Real.log (51 * c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2)) ≤
        (t : ℝ) * (Real.log (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1)) -
          Real.log (7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩)) :=
      (corollary42_cor_log_bounds S hKpos hK hε hc₀1 k').2.2.2.2.2.1.trans
        ((div_le_iff₀ (spectralLogGap_pos S hk'd)).mp (ht k' hk'K))
    have hmul := pow_eight_mul_spectral_ratio_pow_le_one S hk'd hconst_pos hlog_le
    have hr_pow_51 :
        (8 : ℝ) ^ (K - 1 - k') * (51 * c₀ / S.minEigengap K ^ 2) * r_k' ^ t ≤
          ε / (K : ℝ) := by
      calc (8 : ℝ) ^ (K - 1 - k') * (51 * c₀ / S.minEigengap K ^ 2) * r_k' ^ t
          = (ε / (K : ℝ)) * ((8 : ℝ) ^ (K - 1 - k') * r_k' ^ t *
              (51 * c₀ * (K : ℝ) / (ε * S.minEigengap K ^ 2))) := by
            field_simp [hε.ne', hK_pos.ne', hmin_pos.ne']
        _ ≤ (ε / (K : ℝ)) * 1 := mul_le_mul_of_nonneg_left hmul (div_nonneg hε.le hK_pos.le)
        _ = ε / (K : ℝ) := mul_one _
    have hrpow_star : (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t ≤ r_k' ^ t := by
      rw [S.lamStarExt_coe ⟨k', hk'd⟩]
      exact pow_le_pow_left₀ (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) hstar_le t
    have hmin_le_gap : S.minEigengap K ≤ S.lamStarExt k' - S.lamStarExt (k' + 1) := by
      rw [S.lamStarExt_coe ⟨k', hk'd⟩, ← S.eigengap_eq_sub_lamStarExt ⟨k', hk'd⟩]
      exact S.minEigengap_le_eigengap hk'K
    have hinv_min : (1 : ℝ) ≤ 1 / S.minEigengap K := (one_le_div hmin_pos).mpr hmin_le1
    have hr_nn : 0 ≤ r_k' ^ t := pow_nonneg (div_nonneg (by linarith) (by linarith)) t
    have hinner_term :
        5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
            empiricalTopEigenvector S v k'‖ +
          (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
            (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t ≤
          (17 * c₀ / S.minEigengap K) * r_k' ^ t := by
      have h1 : 5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
          empiricalTopEigenvector S v k'‖ ≤ 10 * c₀ * r_k' ^ t := by
        linarith [hconv_k']
      have h1' : 10 * c₀ * r_k' ^ t ≤ (10 * c₀ / S.minEigengap K) * r_k' ^ t := by
        have hnn : 0 ≤ 10 * c₀ * r_k' ^ t := mul_nonneg (by positivity) hr_nn
        have := mul_le_mul_of_nonneg_left hinv_min hnn
        refine (by linarith :
          10 * c₀ * r_k' ^ t ≤ (10 * c₀ * r_k' ^ t) * (1 / S.minEigengap K))
          |>.trans_eq (by ring)
      have h2 : (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
          (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t ≤
          (7 * c₀ / S.minEigengap K) * r_k' ^ t :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) hmin_pos hmin_le_gap)
          hrpow_star (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) (S.lamStarExt_nonneg _)) t)
          (div_nonneg (by positivity) hmin_pos.le)
      calc 5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
              empiricalTopEigenvector S v k'‖ +
            (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
              (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t
          ≤ (10 * c₀ / S.minEigengap K) * r_k' ^ t +
              (7 * c₀ / S.minEigengap K) * r_k' ^ t := add_le_add (h1.trans h1') h2
        _ = (17 * c₀ / S.minEigengap K) * r_k' ^ t := by ring
    have h8_le : (8 : ℝ) ^ (k - k') ≤ (8 : ℝ) ^ (K - 1 - k') :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlam_ratio : S.lamStarExt k' / S.lamStar ⟨k, hk⟩ ≤ 1 / S.minEigengap K := by
      rw [S.lamStarExt_coe ⟨k', hk'd⟩]
      exact div_le_div₀ zero_le_one (S.lamStar_le_one ⟨k', hk'd⟩) hmin_pos
        (S.minEigengap_le_lamStar hkK)
    have hlam_nn : 0 ≤ S.lamStarExt k' / S.lamStar ⟨k, hk⟩ :=
      div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le
    have hpref : (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) ≤
        (8 : ℝ) ^ (K - 1 - k') * (1 / S.minEigengap K) :=
      mul_le_mul h8_le hlam_ratio hlam_nn (by positivity)
    have hterm_nn : 0 ≤ 5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
        empiricalTopEigenvector S v k'‖ +
        (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
          (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t := by
      have hgap_nn : 0 ≤ S.lamStarExt k' - S.lamStarExt (k' + 1) := hmin_pos.le.trans hmin_le_gap
      exact add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
        (mul_nonneg (div_nonneg (by positivity) hgap_nn)
          (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) (S.lamStarExt_nonneg _)) t))
    calc (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
          (5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
              empiricalTopEigenvector S v k'‖ +
            (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
              (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t)
        ≤ ((8 : ℝ) ^ (K - 1 - k') * (1 / S.minEigengap K)) *
            ((17 * c₀ / S.minEigengap K) * r_k' ^ t) :=
          mul_le_mul hpref hinner_term hterm_nn
            (mul_nonneg (pow_nonneg (by norm_num) _) (div_nonneg zero_le_one hmin_pos.le))
      _ = ((8 : ℝ) ^ (K - 1 - k') * (51 * c₀ / S.minEigengap K ^ 2) * r_k' ^ t) / 3 := by
          field_simp [hmin_pos.ne']; ring
      _ ≤ (ε / (K : ℝ)) / 3 := div_le_div_of_nonneg_right hr_pow_51 (by norm_num)
      _ = ε / (3 * (K : ℝ)) := by ring
  calc 3 * ∑ k' ∈ Finset.range (k + 1),
        (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
          (5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
              empiricalTopEigenvector S v k'‖ +
            (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
              (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t)
      ≤ 3 * ∑ _k' ∈ Finset.range (k + 1), (ε / (3 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
    _ = 3 * (((k + 1 : ℕ) : ℝ) * (ε / (3 * (K : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * ((K : ℝ) * (ε / (3 * (K : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hkK)) (by positivity))
          (by norm_num)
    _ = ε := by field_simp [hK_pos.ne']

/-- **Corollary 4.2 (Sign-Aligned Form)**: under the standing
assumptions of Theorem 4.1 (`0 < K ≤ d`, `0 < ε`, unit initializations `‖x₀ k‖ = 1` with
`|⟪x₀ k, u_k⟫| ≥ c₀⁻¹`), if `t` satisfies the logarithmic lower bound with explicit constant `11`
and `ht_tail`, then for all `k < K`:
* `‖Σ_k - Σ_k*‖_F ≤ (1 / 8) 𝒯_{K,min}`,
* `‖alignedUnitVec (v k) u_k - u_k‖ ≤ ε`, and
* `‖alignedUnitVec (v k) u_k* - u_k*‖ ≤ ε`. -/
theorem powerIter_deflation_eps_accuracy_aligned {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1) {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫|)
    (ht : ∀ k (hk : k < K),
      11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ))
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ)) :
    let v := powerIterDeflation S x₀ t
    ∀ k (hkK : k < K),
      let hk : k < d := lt_of_lt_of_le hkK hK
      let u_k := empiricalTopEigenvector S v k
      let v'_k := alignedUnitVec (v k) u_k
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
          (1 / 8 : ℝ) * S.minEigengap K ∧
        ‖v'_k - u_k‖ ≤ ε ∧
        ‖alignedUnitVec (v k) (S.uStar ⟨k, hk⟩) - S.uStar ⟨k, hk⟩‖ ≤ ε := by
  intro v
  have hc₀1 : 1 ≤ c₀ := one_le_c0_of_align S v x₀ hKpos hK hx₀ hc₀ halign
  have ht_rem5 : ∀ k (hk : k < K),
      max (Real.log (2 * correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) * 3 +
            Real.log (140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2)) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ) := fun k hk ↦ by
    have hlogs := corollary42_cor_log_bounds S hKpos hK hε hc₀1 k
    have hnum := max_le hlogs.2.2.2.1 hlogs.2.2.2.2.1
    exact (div_le_div_of_nonneg_right hnum (spectralLogGap_pos S (lt_of_lt_of_le hk hK)).le).trans
      (ht k hk)
  have hthm := powerIter_deflation_error_bound_remark5 S hKpos hK x₀ t hx₀ hc₀ halign ht_rem5
    ht_tail
  have hr_pow_2c0 : ∀ k' (hk' : k' < K),
      let r_k' := (7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', lt_of_lt_of_le hk' hK⟩) /
        (7 * S.lamStar ⟨k', lt_of_lt_of_le hk' hK⟩ + S.lamStarExt (k' + 1))
      2 * c₀ * r_k' ^ t ≤ ε := fun k' hk' ↦ by
    have hk'd : k' < d := lt_of_lt_of_le hk' hK
    have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀1
    have hconst_pos : 0 < 2 * c₀ / ε := by positivity
    have hlog_le : ((0 : ℕ) : ℝ) * 3 + Real.log (2 * c₀ / ε) ≤
        (t : ℝ) * (Real.log (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1)) -
          Real.log (7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩)) := by
      simpa using (corollary42_cor_log_bounds S hKpos hK hε hc₀1 k').2.2.2.2.2.2.trans
        ((div_le_iff₀ (spectralLogGap_pos S hk'd)).mp (ht k' hk'))
    have hmul := pow_eight_mul_spectral_ratio_pow_le_one S hk'd hconst_pos hlog_le
    simp only [pow_zero, one_mul] at hmul
    calc 2 * c₀ * ((7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩) /
          (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1))) ^ t
        = ε * (((7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', hk'd⟩) /
            (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStarExt (k' + 1))) ^ t * (2 * c₀ / ε)) := by
          field_simp [hε.ne']
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hmul hε.le
      _ = ε := mul_one ε
  intro k hkK
  obtain ⟨hfrob_k, hconv_k, halign_k, _⟩ := hthm k hkK
  refine ⟨hfrob_k, hconv_k.trans (hr_pow_2c0 k hkK), halign_k.trans ?_⟩
  exact corollary42_sum_le_eps S v hKpos hK t hε hc₀1 ht
    (fun k' hk' ↦ (hthm k' hk').1) (fun k' hk' ↦ (hthm k' hk').2.1) hkK

/-- **Corollary 4.2**: under the hypotheses of
`powerIter_deflation_eps_accuracy_aligned` together with the consistent sign-orientation
initialization condition `0 ≤ ⟪x₀ k, u_k⟫` for all `k < K`, power iteration agrees with its
sign-aligned iterate (`v k = alignedUnitVec (v k) u_k`) and satisfies both `‖v k - u_k‖ ≤ ε`
and `‖v k - u_k*‖ ≤ ε` for every `k < K`. -/
theorem powerIter_deflation_eps_accuracy {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1) {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫|)
    (hpos : ∀ k < K, 0 ≤ ⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫)
    (ht : ∀ k (hk : k < K),
      11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ))
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ)) :
    let v := powerIterDeflation S x₀ t
    ∀ k (hkK : k < K),
      let hk : k < d := lt_of_lt_of_le hkK hK
      let u_k := empiricalTopEigenvector S v k
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
          (1 / 8 : ℝ) * S.minEigengap K ∧
        v k = alignedUnitVec (v k) u_k ∧
        ‖v k - u_k‖ ≤ ε ∧
        ‖v k - S.uStar ⟨k, hk⟩‖ ≤ ε := by
  intro v
  have hcor := powerIter_deflation_eps_accuracy_aligned S hKpos hK x₀ t hx₀ hε hc₀ halign ht ht_tail
  have hinner_nn : ∀ k' (hk' : k' < K),
      0 ≤ ⟪v k', empiricalTopEigenvector S v k'⟫ := fun k' hk' ↦ by
    have hk'd : k' < d := lt_of_lt_of_le hk' hK
    have hfrob_k' := (hcor k' hk').1
    have hgap_k' : frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.eigengap ⟨k', hk'd⟩ :=
      hfrob_k'.trans (mul_le_mul_of_nonneg_left (S.minEigengap_le_eigengap hk') (by norm_num))
    have htop_pos : 0 < empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk'd) k' :=
      deflatedTopEigenvalue_pos S v hk'd hgap_k'
    have hv_eq : v k' = powerIter (empiricalDeflation S.sigma v k') (x₀ k') t :=
      powerIterDeflation_apply S x₀ t k'
    rw [hv_eq]
    rcases t with _ | t'
    · rw [powerIter_zero]; exact hpos k' hk'
    · rw [powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos _ _ (by omega), inner_smul_left,
        RCLike.conj_to_real,
        inner_powerIterUnnorm_eigenvector
          (isHermitian_empiricalDeflation S.isHermitian_sigma v k') (x₀ k')
          (toEuclideanLin_empiricalTopEigenvector S v hk'd) (t' + 1)]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonneg (pow_nonneg htop_pos.le (t' + 1)) (hpos k' hk'))
  have halign_eq : ∀ k' (hk' : k' < K),
      alignedUnitVec (v k') (empiricalTopEigenvector S v k') = v k' := fun k' hk' ↦
    alignedUnitVec_eq_self_of_inner_nonneg (hinner_nn k' hk')
  have hc₀1 : 1 ≤ c₀ := one_le_c0_of_align S v x₀ hKpos hK hx₀ hc₀ halign
  have ht_rem5 : ∀ k' (hk' : k' < K),
      max (Real.log (2 * correctedGrowthMax S c₀ K))
          (((K - 1 - k' : ℕ) : ℝ) * 3 +
            Real.log (140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2)) /
        (Real.log (7 * S.lamStar ⟨k', lt_of_lt_of_le hk' hK⟩ + S.lamStarExt (k' + 1)) -
          Real.log (7 * S.lamStarExt (k' + 1) + S.lamStar ⟨k', lt_of_lt_of_le hk' hK⟩)) ≤
        (t : ℝ) := fun k' hk' ↦ by
    have hlogs := corollary42_cor_log_bounds S hKpos hK hε hc₀1 k'
    have hnum := max_le hlogs.2.2.2.1 hlogs.2.2.2.2.1
    exact (div_le_div_of_nonneg_right hnum (spectralLogGap_pos S (lt_of_lt_of_le hk' hK)).le).trans
      (ht k' hk')
  have hthm := powerIter_deflation_error_bound_remark5 S hKpos hK x₀ t hx₀ hc₀ halign ht_rem5
    ht_tail
  intro k hkK
  have hk : k < d := lt_of_lt_of_le hkK hK
  obtain ⟨hfrob_k, hconv_k, _⟩ := hcor k hkK
  have hv_self : v k = alignedUnitVec (v k) (empiricalTopEigenvector S v k) :=
    (halign_eq k hkK).symm
  have hvu_le : ‖v k - empiricalTopEigenvector S v k‖ ≤ ε := by
    rwa [← hv_self] at hconv_k
  obtain ⟨_, _, _, hlit_k⟩ := hthm k hkK
  have hsum_eq :
      ∑ k' ∈ Finset.range (k + 1),
        (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
          (5 * ‖empiricalPcaError S v k'‖ +
            (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
              (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) =
      ∑ k' ∈ Finset.range (k + 1),
        (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
          (5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
              empiricalTopEigenvector S v k'‖ +
            (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
              (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk'K : k' < K := lt_of_lt_of_le (Finset.mem_range.mp hk') hkK
    rw [empiricalPcaError_def, halign_eq k' hk'K]
  have hlit_le_eps : ‖v k - S.uStar ⟨k, hk⟩‖ ≤ ε := by
    rw [hsum_eq] at hlit_k
    exact hlit_k.trans (corollary42_sum_le_eps S v hKpos hK t hε hc₀1 ht
      (fun k' hk' ↦ (hcor k' hk').1) (fun k' hk' ↦ (hthm k' hk').2.1) hkK)
  exact ⟨hfrob_k, hv_self, hvu_le, hlit_le_eps⟩

/-- Specialization of Corollary 4.2 (`powerIter_deflation_eps_accuracy`) to `ε ≤ 1`, matching
the paper formula `(K - 1 - k) + log(c₀ K / (ε 𝒯_{K,min}))` directly without `min ε 1`. -/
theorem powerIter_deflation_eps_accuracy_of_le_one {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1) {ε c₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc₀ : 0 < c₀)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫|)
    (hpos : ∀ k < K, 0 ≤ ⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫)
    (ht : ∀ k (hk : k < K),
      11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (ε * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ))
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ)) :
    let v := powerIterDeflation S x₀ t
    ∀ k (hkK : k < K),
      let hk : k < d := lt_of_lt_of_le hkK hK
      let u_k := empiricalTopEigenvector S v k
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
          (1 / 8 : ℝ) * S.minEigengap K ∧
        v k = alignedUnitVec (v k) u_k ∧
        ‖v k - u_k‖ ≤ ε ∧
        ‖v k - S.uStar ⟨k, hk⟩‖ ≤ ε := by
  have ht' : ∀ k (hk : k < K),
      11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ) := by
    simpa only [min_eq_left hε1] using ht
  exact powerIter_deflation_eps_accuracy S hKpos hK x₀ t hx₀ hε hc₀ halign hpos ht' ht_tail

/-! ### Remark 6: Uniform Spectral-Gap `O(K + log(K / ε))` Iteration Complexity -/

/-- **Remark 6** (`example_paper.tex:462-465`): when a uniform spectral log-gap `L > 0` lower
bounds `log(7 λ_k* + λ_{k+1}*) - log(7 λ_{k+1}* + λ_k*)` for all `k < K`, the iteration
requirement simplifies to
`t ≥ (11 / L) * (max (log 𝒢') (log(c₀ / 𝒯_{K,min})) + K + log(K / min ε 1))`
(scaling as `O(K + log(K / ε))` when spectral constants are fixed, saving a `log K` factor over
Corollary 3.2). -/
theorem powerIter_deflation_eps_accuracy_of_const_gap {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1) {ε c₀ L : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀) (hL : 0 < L)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫|)
    (hpos : ∀ k < K, 0 ≤ ⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫)
    (hgap_lb : ∀ k (hk : k < K),
      L ≤ Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
        Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩))
    (ht : (11 / L) *
        (max (Real.log (correctedGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
          ((K : ℝ) + Real.log ((K : ℝ) / min ε 1))) ≤
        (t : ℝ))
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ)) :
    let v := powerIterDeflation S x₀ t
    ∀ k (hkK : k < K),
      let hk : k < d := lt_of_lt_of_le hkK hK
      let u_k := empiricalTopEigenvector S v k
      ‖v k - u_k‖ ≤ ε ∧ ‖v k - S.uStar ⟨k, hk⟩‖ ≤ ε := by
  intro v
  have hd : 0 < d := lt_of_lt_of_le hKpos hK
  have hmin_pos : 0 < S.minEigengap K := S.minEigengap_pos hKpos hd
  have hmε_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hmε_le1 : min ε 1 ≤ 1 := min_le_right ε 1
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hKpos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hlog_ratio_nn : 0 ≤ Real.log ((K : ℝ) / min ε 1) :=
    Real.log_nonneg ((one_le_div hmε_pos).mpr (hmε_le1.trans hK1))
  have ht' : ∀ k (hk : k < K),
      11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (t : ℝ) := fun k hk ↦ by
    have hlog_split : Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K)) =
        Real.log (c₀ / S.minEigengap K) + Real.log ((K : ℝ) / min ε 1) := by
      rw [← Real.log_mul (div_pos hc₀ hmin_pos).ne' (div_pos hK_pos hmε_pos).ne']
      congr 1; ring
    have hK_sub_le : ((K - 1 - k : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
    have h1 : Real.log (correctedGrowthMax S c₀ K) ≤
        max (Real.log (correctedGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
          ((K : ℝ) + Real.log ((K : ℝ) / min ε 1)) := by
      linarith [le_max_left (Real.log (correctedGrowthMax S c₀ K))
        (Real.log (c₀ / S.minEigengap K)), hK_pos.le, hlog_ratio_nn]
    have h2 : ((K - 1 - k : ℕ) : ℝ) +
          Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K)) ≤
        max (Real.log (correctedGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
          ((K : ℝ) + Real.log ((K : ℝ) / min ε 1)) := by
      rw [hlog_split]
      linarith [le_max_right (Real.log (correctedGrowthMax S c₀ K))
        (Real.log (c₀ / S.minEigengap K)), hK_sub_le]
    have hnum_le : 11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) ≤
        11 * (max (Real.log (correctedGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
          ((K : ℝ) + Real.log ((K : ℝ) / min ε 1))) :=
      mul_le_mul_of_nonneg_left (max_le h1 h2) (by norm_num)
    have hdiv_le : 11 * max (Real.log (correctedGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩)) ≤
        (11 / L) * (max (Real.log (correctedGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
          ((K : ℝ) + Real.log ((K : ℝ) / min ε 1))) := by
      have hmax_nn : 0 ≤ 11 * (max (Real.log (correctedGrowthMax S c₀ K))
          (Real.log (c₀ / S.minEigengap K)) + ((K : ℝ) + Real.log ((K : ℝ) / min ε 1))) := by
        have hG_nn : 0 ≤ Real.log (correctedGrowthMax S c₀ K) :=
          Real.log_nonneg (one_le_correctedGrowthMax S hc₀.le K)
        have hle := hG_nn.trans (le_max_left _ (Real.log (c₀ / S.minEigengap K)))
        linarith
      exact (div_le_div_of_nonneg_right hnum_le
          (spectralLogGap_pos S (lt_of_lt_of_le hk hK)).le).trans
        ((div_le_div_of_nonneg_left hmax_nn hL (hgap_lb k hk)).trans_eq (by ring))
    exact hdiv_le.trans ht
  intro k hkK
  have hres := powerIter_deflation_eps_accuracy S hKpos hK x₀ t hx₀ hε hc₀ halign hpos ht'
    ht_tail k hkK
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- Specialization of `powerIter_deflation_eps_accuracy_of_const_gap` to `ε ≤ 1`, writing
`K + log(K / ε)` without `min ε 1`. -/
theorem powerIter_deflation_eps_accuracy_of_const_gap_of_le_one {d K : ℕ} (S : SpectrumSetup d)
    (hKpos : 0 < K) (hK : K ≤ d) (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1) {ε c₀ L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc₀ : 0 < c₀)
    (hL : 0 < L)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫|)
    (hpos : ∀ k < K, 0 ≤ ⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫)
    (hgap_lb : ∀ k (hk : k < K),
      L ≤ Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩ + S.lamStarExt (k + 1)) -
        Real.log (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, lt_of_lt_of_le hk hK⟩))
    (ht : (11 / L) *
        (max (Real.log (correctedGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
          ((K : ℝ) + Real.log ((K : ℝ) / ε))) ≤
        (t : ℝ))
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ)) :
    let v := powerIterDeflation S x₀ t
    ∀ k (hkK : k < K),
      let hk : k < d := lt_of_lt_of_le hkK hK
      let u_k := empiricalTopEigenvector S v k
      ‖v k - u_k‖ ≤ ε ∧ ‖v k - S.uStar ⟨k, hk⟩‖ ≤ ε := by
  have ht' : (11 / L) *
      (max (Real.log (correctedGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
        ((K : ℝ) + Real.log ((K : ℝ) / min ε 1))) ≤
      (t : ℝ) := by
    simpa only [min_eq_left hε1] using ht
  exact powerIter_deflation_eps_accuracy_of_const_gap S hKpos hK x₀ t hx₀ hε hc₀ hL halign
    hpos hgap_lb ht' ht_tail

end Papers.arxiv_2310_04283
