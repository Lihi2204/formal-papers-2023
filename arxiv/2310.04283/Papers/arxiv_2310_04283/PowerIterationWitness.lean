module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v2), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04283.PowerIterationComplexity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Power-Law Growth Comparison, Sign-Alignment Counterexample, and Joint 3D Witness

This module completes the formalization of Section 4 of `arXiv:2310.04283v2` under standard Lean
axioms by providing:

## Main declarations

* `Papers.arxiv_2310_04283.powerIterGrowthMax_powerLaw_le`,
  `Papers.arxiv_2310_04283.powerLaw_correctedGrowthConst_le`, and
  `Papers.arxiv_2310_04283.correctedGrowthMax_powerLaw_le`: Remark 7 power-law bound
  `𝒢 ≤ 1 + c₀` for the paper's `powerIterGrowthMax` (`λ_k* = (k + 1)^{-γ}`, `γ ≥ 1`), alongside
  the comparison for the corrected per-step growth constant `𝒢'_k = 1 + c₀ λ_k* / (λ_k* - λ_{k+1}*)`
  (`𝒢'_k ≤ 1 + c₀ (k + 2)^γ`, exact equality `1 + c₀ (k + 2)` at `γ = 1`, strict separation
  `1 + c₀ < 𝒢'_k` for `0 < c₀`, and `𝒢' ≤ (1 + c₀) (K + 1)^γ`).
* `Papers.arxiv_2310_04283.counterexample_cor_power_iteration2_unaligned_sign`: explicit
  3-dimensional counterexample on `exampleSpectrumSetupFinThree` (`K = 2`, `c₀ = 2`, `ε = 1 / 10`,
  `t = 400`) showing that all hypotheses of Corollary 4.2 without sign alignment `0 ≤ ⟪x₀ k, u_k⟫`
  hold while `v₀ = -u₀*` gives `‖v₀ - u₀‖ = 2 > 1 / 10` and `‖v₀ - u₀*‖ = 2 > 1 / 10` (whereas the
  sign-aligned distance vanishes).
* `Papers.arxiv_2310_04283.exampleSpectrumSetupFinThree_powerIter_witness`: joint intended-domain
  non-vacuity witness on `exampleSpectrumSetupFinThree` (`d = 3`, `K = 2`, `c₀ = 2`, `ε = 1 / 10`,
  `t = 400`, `L = 2 / 5`) simultaneously satisfying Remark 5, Corollary 4.2, Remark 6, and Theorem
  4.1 with strictly positive numerical errors `0 < ‖empiricalPcaError S v k‖` for all `k < 2`.

## Source correspondence

* Remark 7 (`example_paper.tex:474-475`): `powerIterGrowthMax_powerLaw_le`,
  `powerLaw_correctedGrowthConst_le`, `correctedGrowthMax_powerLaw_le`.
* Corollary 4.2:
  `counterexample_cor_power_iteration2_unaligned_sign`.
* Theorem 4.1, Remark 5, Corollary 4.2, Remark 6 non-vacuity:
  `exampleSpectrumSetupFinThree_powerIter_witness`.

## Formalization Notes

* In Remark 7 (`example_paper.tex:474-475`), the bound `𝒢 ≤ c₀ + 1` holds literally for
  `powerIterGrowthMax` (`powerLaw_growth_constant_le`, `powerIterGrowthMax_powerLaw_le`), which
  is retained in Theorem 4.1, Remark 5, Corollary 4.2, and Remark 6; the auxiliary growth constant
  `correctedGrowthConst` (`𝒢'_k`) appearing internally in Lemma 4.8 grows as `1 + c₀ (k + 2)^γ`
  and strictly exceeds `1 + c₀` for `c₀ > 0` (`powerLaw_correctedGrowthConst_le`).
* In Corollary 4.2, obtaining `‖v_k - u_k‖₂ ≤ ε` literally (rather
  than up to a sign flip `alignedUnitVec (v_k) u_k`) requires the consistent sign initialization
  `0 ≤ ⟪x₀ k, u_k⟫` (`counterexample_cor_power_iteration2_unaligned_sign`).
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators

/-! ### Remark 7: Power-Law Bounds for `𝒢` and Comparison with `𝒢'` -/

/-- Power-law specialization of Remark 7 (`example_paper.tex:474-475`) for a `SpectrumSetup d`
whose eigenvalues satisfy `S.lamStar j = ((j.1 + 1 : ℝ) ^ γ)⁻¹` (`1 ≤ γ`): for any `K ≤ d` and
`0 ≤ c₀`, `powerIterGrowthMax S c₀ K ≤ 1 + c₀`. -/
theorem powerIterGrowthMax_powerLaw_le {d K : ℕ} (S : SpectrumSetup d) {c₀ γ : ℝ}
    (hc₀ : 0 ≤ c₀) (hγ : 1 ≤ γ) (hK : K ≤ d)
    (hpow : ∀ j : Fin d, S.lamStar j = ((j.1 + 1 : ℝ) ^ γ)⁻¹) :
    powerIterGrowthMax S c₀ K ≤ 1 + c₀ := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · rw [powerIterGrowthMax_zero]; linarith
  · rw [powerIterGrowthMax_le_iff S c₀ hKpos]
    intro k hk
    by_cases hk1 : k + 1 < d
    · have hkd : k < d := Nat.lt_of_succ_lt hk1
      rw [powerIterGrowthConst_of_lt S c₀ hk1, hpow ⟨k, hkd⟩, hpow ⟨k + 1, hk1⟩]
      have hcast : ((⟨k + 1, hk1⟩ : Fin d).1 + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
      simp only [hcast]
      exact (powerLaw_growth_constant_le hc₀ hγ k).2
    · rw [powerIterGrowthConst_of_le S c₀ (not_lt.mp hk1)]
      linarith

/-- **Remark 7 (`example_paper.tex:474-475`) for the Corrected Growth Constant**: under power-law
eigenvalue decay `lam_k = ((k + 1) ^ γ)⁻¹` (`γ ≥ 1`, `0 ≤ c₀`), the corrected per-step growth
constant `1 + c₀ * lam_k / (lam_k - lam_{k+1})` satisfies:
1. `1 + c₀ * lam_k / (lam_k - lam_{k+1}) ≤ 1 + c₀ * (k + 2) ^ γ`,
2. exact equality `1 + c₀ * (k + 2)` when `γ = 1`,
3. strict separation `1 + c₀ < 1 + c₀ * lam_k / (lam_k - lam_{k+1})` when `0 < c₀`, and
4. `1 + c₀ * (k + 2) ^ γ ≤ (1 + c₀) * (K + 1) ^ γ` whenever `k < K`. -/
theorem powerLaw_correctedGrowthConst_le {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 1 ≤ γ) (k : ℕ) :
    let lam_k := (((k + 1 : ℝ)) ^ γ)⁻¹
    let lam_k1 := (((k + 2 : ℝ)) ^ γ)⁻¹
    1 + c₀ * (lam_k / (lam_k - lam_k1)) ≤ 1 + c₀ * (k + 2 : ℝ) ^ γ ∧
      (γ = 1 → 1 + c₀ * (lam_k / (lam_k - lam_k1)) = 1 + c₀ * (k + 2 : ℝ)) ∧
      (0 < c₀ → 1 + c₀ < 1 + c₀ * (lam_k / (lam_k - lam_k1))) ∧
      (∀ K : ℕ, k < K → 1 + c₀ * (k + 2 : ℝ) ^ γ ≤ (1 + c₀) * (K + 1 : ℝ) ^ γ) := by
  dsimp only
  have hdiff_ge : 1 ≤ (k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ := by
    simpa only [inv_inv] using (powerLaw_growth_constant_le hc₀ hγ k).1
  have hp1 : 0 < (k + 1 : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
  have hp2 : 0 < (k + 2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
  have hsub_pos : 0 < (k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ := lt_of_lt_of_le zero_lt_one hdiff_ge
  have hquot_eq :
      ((k + 1 : ℝ) ^ γ)⁻¹ / (((k + 1 : ℝ) ^ γ)⁻¹ - ((k + 2 : ℝ) ^ γ)⁻¹) =
        (k + 2 : ℝ) ^ γ / ((k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ) := by
    field_simp [hp1.ne', hp2.ne', hsub_pos.ne']
  rw [hquot_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiv_le : (k + 2 : ℝ) ^ γ / ((k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ) ≤ (k + 2 : ℝ) ^ γ :=
      div_le_self hp2.le hdiff_ge
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv_le hc₀)
  · rintro rfl
    simp only [Real.rpow_one]
    have h1 : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
    rw [h1, div_one]
  · intro hc₀_pos
    have hlt_num : (k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ < (k + 2 : ℝ) ^ γ := by linarith
    have hone_lt : 1 < (k + 2 : ℝ) ^ γ / ((k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ) :=
      (one_lt_div hsub_pos).mpr hlt_num
    linarith [mul_lt_mul_of_pos_left hone_lt hc₀_pos]
  · intro K hkK
    have hk2_le : (k + 2 : ℝ) ≤ (K + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (by omega : k + 1 < K + 1)
    have hrpow_le : (k + 2 : ℝ) ^ γ ≤ (K + 1 : ℝ) ^ γ :=
      Real.rpow_le_rpow (by positivity) hk2_le (zero_le_one.trans hγ)
    have hone_le : (1 : ℝ) ≤ (K + 1 : ℝ) ^ γ :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos K) (zero_le_one.trans hγ)
    calc 1 + c₀ * (k + 2 : ℝ) ^ γ
        ≤ (K + 1 : ℝ) ^ γ + c₀ * (K + 1 : ℝ) ^ γ :=
          add_le_add hone_le (mul_le_mul_of_nonneg_left hrpow_le hc₀)
      _ = (1 + c₀) * (K + 1 : ℝ) ^ γ := by ring

/-- Power-law specialization of `correctedGrowthMax` for a `SpectrumSetup d` whose eigenvalues
satisfy `S.lamStar j = ((j.1 + 1 : ℝ) ^ γ)⁻¹` (`1 ≤ γ`): for any `K ≤ d` and `0 ≤ c₀`,
`correctedGrowthMax S c₀ K ≤ (1 + c₀) * (K + 1 : ℝ) ^ γ`. -/
theorem correctedGrowthMax_powerLaw_le {d K : ℕ} (S : SpectrumSetup d) {c₀ γ : ℝ}
    (hc₀ : 0 ≤ c₀) (hγ : 1 ≤ γ) (hK : K ≤ d)
    (hpow : ∀ j : Fin d, S.lamStar j = ((j.1 + 1 : ℝ) ^ γ)⁻¹) :
    correctedGrowthMax S c₀ K ≤ (1 + c₀) * (K + 1 : ℝ) ^ γ := by
  have hone_le_rpow : (1 : ℝ) ≤ (K + 1 : ℝ) ^ γ :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_pos K) (zero_le_one.trans hγ)
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · rw [correctedGrowthMax_zero]
    calc (1 : ℝ) ≤ 1 + c₀ := by linarith
      _ ≤ (1 + c₀) * ((0 : ℕ) + 1 : ℝ) ^ γ :=
          le_mul_of_one_le_right (by linarith) hone_le_rpow
  · rw [correctedGrowthMax_le_iff S c₀ hKpos]
    intro k hk
    have hkd : k < d := lt_of_lt_of_le hk hK
    rw [correctedGrowthConst_of_lt S c₀ hkd, S.eigengap_eq_sub_lamStarExt ⟨k, hkd⟩]
    by_cases hk1 : k + 1 < d
    · rw [S.lamStarExt_coe ⟨k + 1, hk1⟩, hpow ⟨k, hkd⟩, hpow ⟨k + 1, hk1⟩]
      have hbd := powerLaw_correctedGrowthConst_le hc₀ hγ k
      have hcast : ((⟨k + 1, hk1⟩ : Fin d).1 + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
      have hlam_eq :
          1 + c₀ * ((((⟨k, hkd⟩ : Fin d).1 + 1 : ℝ) ^ γ)⁻¹ /
              ((((⟨k, hkd⟩ : Fin d).1 + 1 : ℝ) ^ γ)⁻¹ -
                (((⟨k + 1, hk1⟩ : Fin d).1 + 1 : ℝ) ^ γ)⁻¹)) =
            1 + c₀ * (((k + 1 : ℝ) ^ γ)⁻¹ /
              (((k + 1 : ℝ) ^ γ)⁻¹ - ((k + 2 : ℝ) ^ γ)⁻¹)) := by
        simp only [hcast]
      rw [hlam_eq]
      exact hbd.1.trans (hbd.2.2.2 K hk)
    · rw [S.lamStarExt_of_le (not_lt.mp hk1), sub_zero,
        div_self (S.lamStar_pos ⟨k, hkd⟩).ne', mul_one]
      exact le_mul_of_one_le_right (by linarith) hone_le_rpow

/-! ### Numeric Log Bounds and 3-Dimensional Spectral Helpers -/

private theorem real_log_le_of_le_pow {x : ℝ} {n : ℕ} (hx : 0 < x)
    (hpow : x ≤ (2.7 : ℝ) ^ n) : Real.log x ≤ (n : ℝ) := by
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : x ≤ Real.exp (n : ℝ) := by
    have hpow' : (2.7 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h27 n
    rw [← Real.exp_nat_mul, mul_one] at hpow'
    exact hpow.trans hpow'
  rw [← Real.log_exp (n : ℝ)]
  exact Real.log_le_log hx hexp

private theorem one_half_le_log_five_thirds : (1 / 2 : ℝ) ≤ Real.log (5 / 3) := by
  have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hlt : Real.exp (1 / 2 : ℝ) < (5 / 3 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hexp_sq
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hlt
  rw [Real.log_exp] at hlog
  exact hlog.le

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 :=
  one_half_le_log_five_thirds.trans (Real.log_le_log (by norm_num) (by norm_num))

private theorem exampleFinThree_lamStar_vals :
    exampleSpectrumSetupFinThree.lamStar ⟨0, by decide⟩ = 1 ∧
      exampleSpectrumSetupFinThree.lamStar ⟨1, by decide⟩ = (1 / 2 : ℝ) ∧
      exampleSpectrumSetupFinThree.lamStar ⟨2, by decide⟩ = (1 / 4 : ℝ) := by
  let S := exampleSpectrumSetupFinThree
  have heig := exampleSpectrumSetupFinThree_eigengap_values
  have h0 : S.lamStar ⟨0, by decide⟩ = 1 := S.lamStar_zero (by decide)
  have hg0 : S.eigengap ⟨0, by decide⟩ = 1 / 2 := heig.1
  rw [SpectrumSetup.eigengap_eq_sub_lamStarExt, S.lamStarExt_coe ⟨1, by decide⟩, h0] at hg0
  have h1 : S.lamStar ⟨1, by decide⟩ = 1 / 2 := by linarith
  have hg2 : S.eigengap ⟨2, by decide⟩ = 1 / 4 := heig.2.2.1
  rw [SpectrumSetup.eigengap_eq_sub_lamStarExt, S.lamStarExt_of_le (by decide), sub_zero] at hg2
  exact ⟨h0, h1, hg2⟩

private theorem exampleFinThree_powerIterGrowthMax :
    powerIterGrowthMax exampleSpectrumSetupFinThree 2 2 = 3 := by
  let S := exampleSpectrumSetupFinThree
  have hv := exampleFinThree_lamStar_vals
  have h0 : powerIterGrowthConst S 2 0 = 3 := by
    rw [powerIterGrowthConst_of_lt S 2 (by decide : 0 + 1 < 3), hv.1, hv.2.1]
    norm_num
  have h1 : powerIterGrowthConst S 2 1 = 2 := by
    rw [powerIterGrowthConst_of_lt S 2 (by decide : 1 + 1 < 3), hv.2.1, hv.2.2]
    norm_num
  refine le_antisymm ((powerIterGrowthMax_le_iff S 2 (by decide)).mpr fun k hk ↦ ?_)
    (h0 ▸ powerIterGrowthConst_le_powerIterGrowthMax S 2 (by decide : 0 < 2))
  rcases k with _ | _ | _
  · exact h0.le
  · linarith
  · omega

private theorem exampleFinThree_spectralLogGap {k : ℕ} (hk : k < 2) :
    Real.log (7 * exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩ +
        exampleSpectrumSetupFinThree.lamStarExt (k + 1)) -
      Real.log (7 * exampleSpectrumSetupFinThree.lamStarExt (k + 1) +
        exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩) =
      Real.log (5 / 3) := by
  let S := exampleSpectrumSetupFinThree
  have hv := exampleFinThree_lamStar_vals
  rcases k with _ | _ | _
  · have hl0 : S.lamStar ⟨0, by omega⟩ = 1 := hv.1
    have he1 : S.lamStarExt 1 = 1 / 2 := by
      rw [S.lamStarExt_coe ⟨1, by decide⟩]; exact hv.2.1
    rw [hl0, he1, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · have hl1 : S.lamStar ⟨1, by omega⟩ = 1 / 2 := hv.2.1
    have he2 : S.lamStarExt 2 = 1 / 4 := by
      rw [S.lamStarExt_coe ⟨2, by decide⟩]; exact hv.2.2
    rw [hl1, he2, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · omega

private theorem exampleFinThree_tailLogGap {j : ℕ} (hj : j + 1 < 3) :
    Real.log (exampleSpectrumSetupFinThree.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) -
      Real.log (exampleSpectrumSetupFinThree.lamStar ⟨j + 1, hj⟩) = Real.log 2 := by
  let S := exampleSpectrumSetupFinThree
  have hv := exampleFinThree_lamStar_vals
  rcases j with _ | _ | _
  · have hl0 : S.lamStar ⟨0, Nat.lt_of_succ_lt hj⟩ = 1 := hv.1
    have hl1 : S.lamStar ⟨1, hj⟩ = 1 / 2 := hv.2.1
    rw [hl0, hl1, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · have hl1 : S.lamStar ⟨1, Nat.lt_of_succ_lt hj⟩ = 1 / 2 := hv.2.1
    have hl2 : S.lamStar ⟨2, hj⟩ = 1 / 4 := hv.2.2
    rw [hl1, hl2, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · omega

private theorem exampleFinThree_ht_bounds :
    (∀ k (hk : k < 2),
      max (Real.log (2 * powerIterGrowthMax exampleSpectrumSetupFinThree 2 2))
          (((2 - 1 - k : ℕ) : ℝ) * 3 +
            Real.log (140 * 2 * (2 : ℝ) / exampleSpectrumSetupFinThree.minEigengap 2 ^ 2)) /
        (Real.log (7 * exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩ +
            exampleSpectrumSetupFinThree.lamStarExt (k + 1)) -
          Real.log (7 * exampleSpectrumSetupFinThree.lamStarExt (k + 1) +
            exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩)) ≤
        (400 : ℝ)) ∧
    (∀ k (hk : k < 2),
      11 * max (Real.log (powerIterGrowthMax exampleSpectrumSetupFinThree 2 2))
          (((2 - 1 - k : ℕ) : ℝ) +
            Real.log (2 * (2 : ℝ) /
              (min (1 / 10 : ℝ) 1 * exampleSpectrumSetupFinThree.minEigengap 2))) /
        (Real.log (7 * exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩ +
            exampleSpectrumSetupFinThree.lamStarExt (k + 1)) -
          Real.log (7 * exampleSpectrumSetupFinThree.lamStarExt (k + 1) +
            exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩)) ≤
        (400 : ℝ)) ∧
    (∀ k (hk : k < 2),
      (2 / 5 : ℝ) ≤ Real.log (7 * exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩ +
          exampleSpectrumSetupFinThree.lamStarExt (k + 1)) -
        Real.log (7 * exampleSpectrumSetupFinThree.lamStarExt (k + 1) +
          exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩)) ∧
    ((11 / (2 / 5 : ℝ)) *
        (max (Real.log (powerIterGrowthMax exampleSpectrumSetupFinThree 2 2))
            (Real.log (2 / exampleSpectrumSetupFinThree.minEigengap 2)) +
          ((2 : ℝ) + Real.log ((2 : ℝ) / min (1 / 10 : ℝ) 1))) ≤
        (400 : ℝ)) ∧
    (∀ j : ℕ, ∀ hj : j + 1 < 3,
      (Real.log (exampleSpectrumSetupFinThree.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) -
        Real.log (exampleSpectrumSetupFinThree.lamStar ⟨j + 1, hj⟩))⁻¹ ≤ (400 : ℝ)) := by
  have hmin : exampleSpectrumSetupFinThree.minEigengap 2 = 1 / 4 :=
    exampleSpectrumSetupFinThree_eigengap_values.2.2.2
  have hG : powerIterGrowthMax exampleSpectrumSetupFinThree 2 2 = 3 :=
    exampleFinThree_powerIterGrowthMax
  have hlog3 : Real.log 3 ≤ 2 := real_log_le_of_le_pow (by norm_num) (by norm_num)
  have hlog6 : Real.log 6 ≤ 2 := real_log_le_of_le_pow (by norm_num) (by norm_num)
  have hlog8 : Real.log 8 ≤ 3 := real_log_le_of_le_pow (by norm_num) (by norm_num)
  have hlog20 : Real.log 20 ≤ 4 := real_log_le_of_le_pow (by norm_num) (by norm_num)
  have hlog160 : Real.log 160 ≤ 6 := real_log_le_of_le_pow (by norm_num) (by norm_num)
  have hlog8960 : Real.log 8960 ≤ 10 := real_log_le_of_le_pow (by norm_num) (by norm_num)
  have hgap53 : (1 / 2 : ℝ) ≤ Real.log (5 / 3) := one_half_le_log_five_thirds
  have hgap25 : (2 / 5 : ℝ) ≤ Real.log (5 / 3) := by linarith
  have hgap_pos : (0 : ℝ) < Real.log (5 / 3) := by linarith
  have hrem5 : ∀ k (hk : k < 2),
      max (Real.log (2 * powerIterGrowthMax exampleSpectrumSetupFinThree 2 2))
          (((2 - 1 - k : ℕ) : ℝ) * 3 +
            Real.log (140 * 2 * (2 : ℝ) / exampleSpectrumSetupFinThree.minEigengap 2 ^ 2)) /
        (Real.log (7 * exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩ +
            exampleSpectrumSetupFinThree.lamStarExt (k + 1)) -
          Real.log (7 * exampleSpectrumSetupFinThree.lamStarExt (k + 1) +
            exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩)) ≤
        (400 : ℝ) := by
    intro k hk
    rw [exampleFinThree_spectralLogGap hk, hG, hmin]
    have hnum_eval : (2 : ℝ) * 3 = 6 := by norm_num
    have hbig_eval : 140 * 2 * (2 : ℝ) / (1 / 4 : ℝ) ^ 2 = 8960 := by norm_num
    have hk_le : ((2 - 1 - k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : 2 - 1 - k ≤ 1)
    have hnum_le : max (Real.log 6) (((2 - 1 - k : ℕ) : ℝ) * 3 + Real.log 8960) ≤ 13 :=
      max_le (by linarith) (by linarith)
    rw [hnum_eval, hbig_eval]
    have hdiv := div_le_div₀ (by positivity) hnum_le (by norm_num : (0 : ℝ) < 1 / 2) hgap53
    linarith
  have hcor42 : ∀ k (hk : k < 2),
      11 * max (Real.log (powerIterGrowthMax exampleSpectrumSetupFinThree 2 2))
          (((2 - 1 - k : ℕ) : ℝ) +
            Real.log (2 * (2 : ℝ) /
              (min (1 / 10 : ℝ) 1 * exampleSpectrumSetupFinThree.minEigengap 2))) /
        (Real.log (7 * exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩ +
            exampleSpectrumSetupFinThree.lamStarExt (k + 1)) -
          Real.log (7 * exampleSpectrumSetupFinThree.lamStarExt (k + 1) +
            exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩)) ≤
        (400 : ℝ) := by
    intro k hk
    rw [exampleFinThree_spectralLogGap hk, hG, hmin]
    have hbig_eval :
        2 * (2 : ℝ) / (min (1 / 10 : ℝ) 1 * (1 / 4 : ℝ)) = 160 := by norm_num
    have hk_le : ((2 - 1 - k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : 2 - 1 - k ≤ 1)
    have hnum_le : 11 * max (Real.log 3) (((2 - 1 - k : ℕ) : ℝ) + Real.log 160) ≤ 77 := by
      have hm : max (Real.log 3) (((2 - 1 - k : ℕ) : ℝ) + Real.log 160) ≤ 7 :=
        max_le (by linarith) (by linarith)
      linarith
    rw [hbig_eval]
    have hdiv := div_le_div₀ (by norm_num) hnum_le (by norm_num : (0 : ℝ) < 2 / 5) hgap25
    linarith
  have hgap_lb : ∀ k (hk : k < 2),
      (2 / 5 : ℝ) ≤ Real.log (7 * exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩ +
          exampleSpectrumSetupFinThree.lamStarExt (k + 1)) -
        Real.log (7 * exampleSpectrumSetupFinThree.lamStarExt (k + 1) +
          exampleSpectrumSetupFinThree.lamStar ⟨k, by omega⟩) := by
    intro k hk; rw [exampleFinThree_spectralLogGap hk]; exact hgap25
  have hrem6 :
      (11 / (2 / 5 : ℝ)) *
          (max (Real.log (powerIterGrowthMax exampleSpectrumSetupFinThree 2 2))
              (Real.log (2 / exampleSpectrumSetupFinThree.minEigengap 2)) +
            ((2 : ℝ) + Real.log ((2 : ℝ) / min (1 / 10 : ℝ) 1))) ≤
        (400 : ℝ) := by
    rw [hG, hmin]
    have hev1 : (2 : ℝ) / (1 / 4 : ℝ) = 8 := by norm_num
    have hev2 : (2 : ℝ) / min (1 / 10 : ℝ) 1 = 20 := by norm_num
    rw [hev1, hev2]
    have hm : max (Real.log 3) (Real.log 8) ≤ 3 := max_le (by linarith) hlog8
    linarith
  have htail : ∀ j : ℕ, ∀ hj : j + 1 < 3,
      (Real.log (exampleSpectrumSetupFinThree.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) -
        Real.log (exampleSpectrumSetupFinThree.lamStar ⟨j + 1, hj⟩))⁻¹ ≤ (400 : ℝ) := by
    intro j hj
    rw [exampleFinThree_tailLogGap hj]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) one_half_le_log_two
    linarith
  exact ⟨hrem5, hcor42, hgap_lb, hrem6, htail⟩

private theorem empiricalTopEigenvector_eq_uStar_of_eq {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (heq : empiricalDeflation S.sigma v k = idealDeflation S k) :
    empiricalTopEigenvector S v k = S.uStar ⟨k, hk⟩ := by
  have hd : 0 < d := Nat.zero_lt_of_lt hk
  have hdk := sinTheta_empiricalTopEigenvector_uStar_le S v hk (by
    rw [heq, sub_self, frobNorm_zero]
    exact mul_nonneg (by norm_num) (S.eigengap_nonneg ⟨k, hk⟩))
  rw [heq, sub_self, frobNorm_zero, mul_zero] at hdk
  let u := empiricalTopEigenvector S v k
  let us := S.uStar ⟨k, hk⟩
  have hu_norm : ‖u‖ = 1 := norm_empiricalTopEigenvector S v hk
  have hus_norm : ‖us‖ = 1 := S.uStar.orthonormal.1 ⟨k, hk⟩
  have hcs := abs_real_inner_le_norm us u
  rw [hus_norm, hu_norm, mul_one] at hcs
  have hsq_le : ⟪us, u⟫ ^ 2 ≤ 1 := by
    rw [← sq_abs ⟪us, u⟫]
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (one_pow 2)
  have hsqrt : Real.sqrt (1 - ⟪us, u⟫ ^ 2) = 0 := le_antisymm hdk (Real.sqrt_nonneg _)
  rw [Real.sqrt_eq_zero (sub_nonneg.mpr hsq_le)] at hsqrt
  have hsq1 : ⟪u, us⟫ ^ 2 = 1 := by rw [real_inner_comm]; linarith only [hsqrt]
  have hnn : 0 ≤ ⟪u, us⟫ := inner_empiricalTopEigenvector_uStar_nonneg S v hk
  have heq1 : ⟪u, us⟫ = 1 := by nlinarith only [hsq1, hnn]
  have hdist : ‖u - us‖ = 0 := by
    refine (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp ?_
    rw [norm_sub_sq_of_unit hu_norm hus_norm, heq1]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp hdist)

private theorem norm_four_fifths_three_fifths {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (horth : ⟪a, b⟫ = 0) :
    ‖(4 / 5 : ℝ) • a + (3 / 5 : ℝ) • b‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, ha, hb, horth]
  norm_num

/-! ### Corollary 4.2 Sign-Alignment Counterexample -/

/-- Counterexample showing that the consistent sign-orientation condition `0 ≤ ⟪x₀ k, u_k⟫` in
Corollary 4.2 (`powerIter_deflation_eps_accuracy`) is necessary for `‖v k - u_k‖ ≤ ε` and
`‖v k - u_k*‖ ≤ ε`: on `exampleSpectrumSetupFinThree` with `K = 2`, `c₀ = 2`, `ε = 1 / 10`,
`t = 400`, and `x₀ 0 = -u₀*`, `x₀ 1 = u₁*`, all remaining hypotheses of Corollary 4.2 hold (and the
sign-aligned error vanishes identically), yet `v₀ = -u₀*` gives `‖v₀ - u₀‖ = 2 > 1 / 10` and
`‖v₀ - u₀*‖ = 2 > 1 / 10`. -/
theorem counterexample_cor_power_iteration2_unaligned_sign :
    let S := exampleSpectrumSetupFinThree
    let K : ℕ := 2
    let c₀ : ℝ := 2
    let ε : ℝ := 1 / 10
    let t : ℕ := 400
    let x₀ : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if k = 0 then -S.uStar 0 else S.uStar 1
    let v := powerIterDeflation S x₀ t
    (∀ k < K, ‖x₀ k‖ = 1) ∧
    (∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S v k⟫|) ∧
    (∀ k (hk : k < K),
      11 * max (Real.log (powerIterGrowthMax S c₀ K))
          (((K - 1 - k : ℕ) : ℝ) +
            Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
        (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) +
            S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩)) ≤
        (t : ℝ)) ∧
    (∀ j : ℕ, ∀ hj : j + 1 < 3,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) -
        Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤ (t : ℝ)) ∧
    v 0 = -S.uStar 0 ∧
    empiricalTopEigenvector S v 0 = S.uStar 0 ∧
    v 1 = S.uStar 1 ∧
    empiricalTopEigenvector S v 1 = S.uStar 1 ∧
    ‖v 0 - empiricalTopEigenvector S v 0‖ = 2 ∧
    ‖v 0 - S.uStar 0‖ = 2 ∧
    ε < ‖v 0 - empiricalTopEigenvector S v 0‖ ∧
    (∀ k < K,
      ‖alignedUnitVec (v k) (empiricalTopEigenvector S v k) -
        empiricalTopEigenvector S v k‖ = 0) := by
  dsimp only
  let S := exampleSpectrumSetupFinThree
  let x₀ : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k = 0 then -S.uStar 0 else S.uStar 1
  let v := powerIterDeflation S x₀ 400
  have he0 : ‖S.uStar 0‖ = 1 := S.uStar.orthonormal.1 0
  have he1 : ‖S.uStar 1‖ = 1 := S.uStar.orthonormal.1 1
  have hx₀ : ∀ k < 2, ‖x₀ k‖ = 1 := fun k hk ↦ by
    rcases k with _ | _ | _
    · simp [x₀, he0]
    · simp [x₀, he1]
    · omega
  have hv0 : v 0 = -S.uStar 0 := by
    dsimp only [v]
    rw [powerIterDeflation_apply, empiricalDeflation_zero]
    have hx00 : x₀ 0 = -S.uStar 0 := rfl
    rw [hx00, powerIter_neg, powerIter_self_of_eigenvector S.sigma
      (S.toEuclideanLin_sigma_uStar 0) he0 (S.lamStar_pos 0) 400]
  have hu0 : empiricalTopEigenvector S v 0 = S.uStar 0 :=
    empiricalTopEigenvector_eq_uStar_of_eq S v (by decide)
      ((empiricalDeflation_zero S.sigma v).trans (idealDeflation_zero S).symm)
  have hdef1 : empiricalDeflation S.sigma v 1 = idealDeflation S 1 := by
    rw [empiricalDeflation_succ, empiricalDeflation_zero, hv0, deflateStep_neg,
      idealDeflation_succ_of_lt S (by decide), idealDeflation_zero]
    rfl
  have hu1 : empiricalTopEigenvector S v 1 = S.uStar 1 :=
    empiricalTopEigenvector_eq_uStar_of_eq S v (by decide) hdef1
  have hv1 : v 1 = S.uStar 1 := by
    dsimp only [v]
    rw [powerIterDeflation_apply, hdef1]
    have hx01 : x₀ 1 = S.uStar 1 := rfl
    have heig1 : (idealDeflation S 1).toEuclideanLin (S.uStar 1) = S.lamStar 1 • S.uStar 1 := by
      simpa using toEuclideanLin_idealDeflation_uStar S 1 1
    rw [hx01]
    exact powerIter_self_of_eigenvector (idealDeflation S 1) heig1 he1 (S.lamStar_pos 1) 400
  have halign : ∀ k < 2, (2 : ℝ)⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S v k⟫| := by
    intro k hk
    rcases k with _ | _ | _
    · rw [hu0]
      have hx00 : x₀ 0 = -S.uStar 0 := rfl
      rw [hx00, inner_neg_left, real_inner_self_eq_norm_mul_norm, he0]
      norm_num
    · rw [hu1]
      have hx01 : x₀ 1 = S.uStar 1 := rfl
      rw [hx01, real_inner_self_eq_norm_mul_norm, he1]
      norm_num
    · omega
  have hbounds := exampleFinThree_ht_bounds
  have hdist0 : ‖v 0 - S.uStar 0‖ = 2 := by
    rw [hv0, show -S.uStar 0 - S.uStar 0 = (-2 : ℝ) • S.uStar 0 by module, norm_smul,
      Real.norm_eq_abs, he0]
    norm_num
  have hdist_u0 : ‖v 0 - empiricalTopEigenvector S v 0‖ = 2 := by rw [hu0]; exact hdist0
  have haligned_zero : ∀ k < 2,
      ‖alignedUnitVec (v k) (empiricalTopEigenvector S v k) -
        empiricalTopEigenvector S v k‖ = 0 := by
    intro k hkK
    rcases k with _ | _ | _
    · rw [hv0, hu0, alignedUnitVec_def]
      have hneg : ¬ (0 : ℝ) ≤ ⟪-S.uStar 0, S.uStar 0⟫ := by
        rw [inner_neg_left, real_inner_self_eq_norm_mul_norm, he0]; norm_num
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hneg), neg_neg, sub_self, norm_zero]
    · rw [hv1, hu1, alignedUnitVec_def]
      have hpos : (0 : ℝ) ≤ ⟪S.uStar 1, S.uStar 1⟫ := by
        rw [real_inner_self_eq_norm_mul_norm, he1]; norm_num
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hpos hc), sub_self, norm_zero]
    · omega
  refine ⟨hx₀, halign, hbounds.2.1, hbounds.2.2.2.2, hv0, hu0, hv1, hu1, hdist_u0, hdist0, ?_,
    haligned_zero⟩
  linarith [hdist_u0]

/-! ### Joint 3D Non-Vacuity Witness for Theorem 4.1, Remark 5, Corollary 4.2, Remark 6 -/

/-- Joint intended-domain non-vacuity witness on `exampleSpectrumSetupFinThree` (`d = 3`, `K = 2`,
`c₀ = 2`, `ε = 1 / 10`, `t = 400`, `L = 2 / 5`): the non-eigenvector initializations
`x₀ 0 = (4/5) • u₀* + (3/5) • u₁*` and `x₀ 1 = (4/5) • u₁* + (3/5) • u₂*` jointly satisfy all
standing, alignment (`c₀⁻¹ ≤ |⟪x₀ k, u_k⟫|` and `0 ≤ ⟪x₀ k, u_k⟫`), Remark 5, Corollary 4.2, and
Remark 6 hypotheses while producing strictly positive numerical sub-routine errors
`0 < ‖empiricalPcaError S v k‖` at every step `k < 2` and achieving
`‖v k - u_k‖ ≤ 1 / 10` and `‖v k - u_k*‖ ≤ 1 / 10` for all `k < 2`. -/
theorem exampleSpectrumSetupFinThree_powerIter_witness :
    let S := exampleSpectrumSetupFinThree
    let K : ℕ := 2
    let c₀ : ℝ := 2
    let ε : ℝ := 1 / 10
    let t : ℕ := 400
    let L : ℝ := 2 / 5
    ∃ x₀ : ℕ → EuclideanSpace ℝ (Fin 3),
      let v := powerIterDeflation S x₀ t
      (∀ k < K, ‖x₀ k‖ = 1) ∧
      (∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S v k⟫|) ∧
      (∀ k < K, 0 ≤ ⟪x₀ k, empiricalTopEigenvector S v k⟫) ∧
      (∀ k (hk : k < K),
        max (Real.log (2 * powerIterGrowthMax S c₀ K))
            (((K - 1 - k : ℕ) : ℝ) * 3 +
              Real.log (140 * c₀ * (K : ℝ) / S.minEigengap K ^ 2)) /
          (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩ + S.lamStarExt (k + 1)) -
            Real.log (7 * S.lamStarExt (k + 1) +
              S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩)) ≤
          (t : ℝ)) ∧
      (∀ k (hk : k < K),
        11 * max (Real.log (powerIterGrowthMax S c₀ K))
            (((K - 1 - k : ℕ) : ℝ) +
              Real.log (c₀ * (K : ℝ) / (min ε 1 * S.minEigengap K))) /
          (Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩ + S.lamStarExt (k + 1)) -
            Real.log (7 * S.lamStarExt (k + 1) +
              S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩)) ≤
          (t : ℝ)) ∧
      (∀ k (hk : k < K),
        L ≤ Real.log (7 * S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩ + S.lamStarExt (k + 1)) -
          Real.log (7 * S.lamStarExt (k + 1) +
            S.lamStar ⟨k, lt_of_lt_of_le hk (by decide)⟩)) ∧
      ((11 / L) *
          (max (Real.log (powerIterGrowthMax S c₀ K)) (Real.log (c₀ / S.minEigengap K)) +
            ((K : ℝ) + Real.log ((K : ℝ) / min ε 1))) ≤
          (t : ℝ)) ∧
      (∀ j : ℕ, ∀ hj : j + 1 < 3,
        (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) -
          Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤ (t : ℝ)) ∧
      (∀ k < K, 0 < ‖empiricalPcaError S v k‖) ∧
      (∀ k (hkK : k < K),
        let u_k := empiricalTopEigenvector S v k
        frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
            (1 / 8 : ℝ) * S.minEigengap K ∧
          ‖v k - u_k‖ ≤ ε ∧
          ‖v k - S.uStar ⟨k, lt_of_lt_of_le hkK (by decide)⟩‖ ≤ ε) := by
  dsimp only
  let S := exampleSpectrumSetupFinThree
  let e := S.uStar
  let x₀ : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    if k = 0 then (4 / 5 : ℝ) • e 0 + (3 / 5 : ℝ) • e 1
    else (4 / 5 : ℝ) • e 1 + (3 / 5 : ℝ) • e 2
  let t : ℕ := 400
  let v := powerIterDeflation S x₀ t
  have he_norm : ∀ i : Fin 3, ‖e i‖ = 1 := e.orthonormal.1
  have he_orth : ∀ {i j : Fin 3}, i ≠ j → ⟪e i, e j⟫ = 0 := fun h ↦ e.orthonormal.2 h
  have hx0_norm : ‖x₀ 0‖ = 1 := by
    change ‖(4 / 5 : ℝ) • e 0 + (3 / 5 : ℝ) • e 1‖ = 1
    exact norm_four_fifths_three_fifths (he_norm 0) (he_norm 1)
      (he_orth (by decide : (0 : Fin 3) ≠ 1))
  have hx1_norm : ‖x₀ 1‖ = 1 := by
    change ‖(4 / 5 : ℝ) • e 1 + (3 / 5 : ℝ) • e 2‖ = 1
    exact norm_four_fifths_three_fifths (he_norm 1) (he_norm 2)
      (he_orth (by decide : (1 : Fin 3) ≠ 2))
  have hx₀ : ∀ k < 2, ‖x₀ k‖ = 1 := fun k hk ↦ by
    rcases k with _ | _ | _
    · exact hx0_norm
    · exact hx1_norm
    · omega
  have hx0_e0 : ⟪x₀ 0, e 0⟫ = 4 / 5 := by
    change ⟪(4 / 5 : ℝ) • e 0 + (3 / 5 : ℝ) • e 1, e 0⟫ = 4 / 5
    simp [inner_add_left, inner_smul_left, he_norm 0, he_orth (by decide : (1 : Fin 3) ≠ 0)]
  have hx0_e1 : ⟪x₀ 0, e 1⟫ = 3 / 5 := by
    change ⟪(4 / 5 : ℝ) • e 0 + (3 / 5 : ℝ) • e 1, e 1⟫ = 3 / 5
    simp [inner_add_left, inner_smul_left, he_norm 1, he_orth (by decide : (0 : Fin 3) ≠ 1)]
  have hx0_e2 : ⟪x₀ 0, e 2⟫ = 0 := by
    change ⟪(4 / 5 : ℝ) • e 0 + (3 / 5 : ℝ) • e 1, e 2⟫ = 0
    simp [inner_add_left, inner_smul_left,
      he_orth (by decide : (0 : Fin 3) ≠ 2), he_orth (by decide : (1 : Fin 3) ≠ 2)]
  have hx1_e1 : ⟪x₀ 1, e 1⟫ = 4 / 5 := by
    change ⟪(4 / 5 : ℝ) • e 1 + (3 / 5 : ℝ) • e 2, e 1⟫ = 4 / 5
    simp [inner_add_left, inner_smul_left, he_norm 1, he_orth (by decide : (2 : Fin 3) ≠ 1)]
  have hx1_e2 : ⟪x₀ 1, e 2⟫ = 3 / 5 := by
    change ⟪(4 / 5 : ℝ) • e 1 + (3 / 5 : ℝ) • e 2, e 2⟫ = 3 / 5
    simp [inner_add_left, inner_smul_left, he_norm 2, he_orth (by decide : (1 : Fin 3) ≠ 2)]
  have hl0 : S.lamStar 0 = 1 := exampleFinThree_lamStar_vals.1
  have hl1 : S.lamStar 1 = (1 / 2 : ℝ) := exampleFinThree_lamStar_vals.2.1
  have hl2 : S.lamStar 2 = (1 / 4 : ℝ) := exampleFinThree_lamStar_vals.2.2
  have hu0 : empiricalTopEigenvector S v 0 = e 0 :=
    empiricalTopEigenvector_eq_uStar_of_eq S v (by decide)
      ((empiricalDeflation_zero S.sigma v).trans (idealDeflation_zero S).symm)
  have hv0_eq : v 0 = powerIter S.sigma (x₀ 0) t := by
    dsimp only [v]; rw [powerIterDeflation_apply, empiricalDeflation_zero]
  have hunn0_e0 : ⟪powerIterUnnorm S.sigma (x₀ 0) t, e 0⟫ = 4 / 5 := by
    rw [inner_powerIterUnnorm_eigenvector S.isHermitian_sigma (x₀ 0)
      (S.toEuclideanLin_sigma_uStar 0) t, hx0_e0, hl0, one_pow, one_mul]
  have hunn0_e1 : ⟪powerIterUnnorm S.sigma (x₀ 0) t, e 1⟫ = (1 / 2 : ℝ) ^ t * (3 / 5) := by
    rw [inner_powerIterUnnorm_eigenvector S.isHermitian_sigma (x₀ 0)
      (S.toEuclideanLin_sigma_uStar 1) t, hx0_e1, hl1]
  have hunn0_e2 : ⟪powerIterUnnorm S.sigma (x₀ 0) t, e 2⟫ = 0 := by
    rw [inner_powerIterUnnorm_eigenvector S.isHermitian_sigma (x₀ 0)
      (S.toEuclideanLin_sigma_uStar 2) t, hx0_e2, mul_zero]
  have hunn0_ne : powerIterUnnorm S.sigma (x₀ 0) t ≠ 0 := by
    intro h0
    have h := hunn0_e0
    rw [h0, inner_zero_left] at h
    norm_num at h
  have hunn0_pos : 0 < ‖powerIterUnnorm S.sigma (x₀ 0) t‖ := norm_pos_iff.mpr hunn0_ne
  have hv0_unit : ‖v 0‖ = 1 := by
    rw [hv0_eq]; exact norm_powerIter S.sigma hunn0_ne (Or.inr hx0_norm)
  have hv0_unnorm_form :
      v 0 = ‖powerIterUnnorm S.sigma (x₀ 0) t‖⁻¹ • powerIterUnnorm S.sigma (x₀ 0) t := by
    rw [hv0_eq, powerIter_eq_norm_inv_smul_powerIterUnnorm S.sigma hx0_norm t]
  have hv0_e0_pos : 0 < ⟪v 0, e 0⟫ := by
    rw [hv0_unnorm_form, inner_smul_left, RCLike.conj_to_real, hunn0_e0]
    exact mul_pos (inv_pos.mpr hunn0_pos) (by norm_num)
  have hv0_e1_pos : 0 < ⟪v 0, e 1⟫ := by
    rw [hv0_unnorm_form, inner_smul_left, RCLike.conj_to_real, hunn0_e1]
    exact mul_pos (inv_pos.mpr hunn0_pos) (by positivity)
  have hv0_e2 : ⟪v 0, e 2⟫ = 0 := by
    rw [hv0_unnorm_form, inner_smul_left, RCLike.conj_to_real, hunn0_e2, mul_zero]
  have hδ0_pos : 0 < ‖empiricalPcaError S v 0‖ := by
    have hne : empiricalPcaError S v 0 ≠ 0 := by
      intro h0
      have hinner : ⟪empiricalPcaError S v 0, e 1⟫ = 0 := by rw [h0, inner_zero_left]
      rw [empiricalPcaError_def, hu0, inner_sub_left, he_orth (by decide : (0 : Fin 3) ≠ 1),
        sub_zero] at hinner
      linarith
    exact norm_pos_iff.mpr hne
  have hv0_conv : ‖v 0 - e 0‖ ≤ 2 * (2 : ℝ) * ((1 / 2 : ℝ) / 1) ^ t := by
    have hbound : ∀ j : Fin 3, j ≠ 0 → |S.lamStar j| ≤ S.lamStar 1 := by
      intro j hj
      rw [abs_of_nonneg (S.lamStar_nonneg j)]
      exact S.antitone_lamStar (Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)))
    have hc := (norm_powerIter_sub_alignedUnitVec_le S.sigma e S.lamStar
      S.toEuclideanLin_sigma_uStar 0 1 (S.lamStar_pos 0) (S.lamStar_nonneg 1) hbound
      hx0_norm (by norm_num : (0 : ℝ) < 2)
      (by rw [hx0_e0]; norm_num) t).2.2
    have halign_self : alignedUnitVec (e 0) (powerIter S.sigma (x₀ 0) t) = e 0 := by
      apply alignedUnitVec_eq_self_of_inner_nonneg
      rw [real_inner_comm, ← hv0_eq]
      exact hv0_e0_pos.le
    rw [halign_self, ← hv0_eq, hl0, hl1] at hc
    exact hc
  have hδ0_le : ‖empiricalPcaError S v 0‖ ≤ (1 / 1024 : ℝ) := by
    rw [empiricalPcaError_def, hu0]
    refine hv0_conv.trans ?_
    have hpow : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 12 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 12 ≤ t)
    have h4 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [div_one, h4]
    calc 4 * (1 / 2 : ℝ) ^ t
        ≤ 4 * (1 / 2 : ℝ) ^ 12 := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 1 / 1024 := by norm_num
  have hfrob1 : frobNorm (empiricalDeflation S.sigma v 1 - idealDeflation S 1) ≤
      (5 / 1024 : ℝ) := by
    have hprop := frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit S v (k := 0)
      (by decide) hv0_unit (hδ0_le.trans (by norm_num))
    have hsub0 : e 0 - S.uStar ⟨0, by decide⟩ = 0 := sub_eq_zero.mpr rfl
    have hl0' : S.lamStar ⟨0, by decide⟩ = 1 := hl0
    rw [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero, hu0, hsub0,
      norm_zero, hl0'] at hprop
    linarith
  have hfrob1_quarter : frobNorm (empiricalDeflation S.sigma v 1 - idealDeflation S 1) ≤
      (1 / 4 : ℝ) * S.eigengap ⟨1, by decide⟩ := by
    have hg1 : S.eigengap ⟨1, by decide⟩ = 1 / 4 :=
      exampleSpectrumSetupFinThree_eigengap_values.2.1
    rw [hg1]; linarith
  have hu1_diff : ‖empiricalTopEigenvector S v 1 - e 1‖ ≤ (5 / 128 : ℝ) := by
    have hdk := norm_empiricalTopEigenvector_sub_uStar_le S v (k := 1) (by decide) hfrob1_quarter
    have hg1 : S.eigengap ⟨1, by decide⟩ = 1 / 4 :=
      exampleSpectrumSetupFinThree_eigengap_values.2.1
    rw [hg1] at hdk
    exact hdk.trans (by linarith)
  have hx1_u1_ge : (1 / 2 : ℝ) ≤ ⟪x₀ 1, empiricalTopEigenvector S v 1⟫ := by
    have hcs := abs_real_inner_le_norm (x₀ 1) (empiricalTopEigenvector S v 1 - e 1)
    rw [hx1_norm, one_mul] at hcs
    have hlo : -(5 / 128 : ℝ) ≤ ⟪x₀ 1, empiricalTopEigenvector S v 1 - e 1⟫ :=
      (neg_le_of_abs_le (hcs.trans hu1_diff))
    rw [inner_sub_right, hx1_e1] at hlo
    linarith
  have hpos_align : ∀ k < 2, 0 ≤ ⟪x₀ k, empiricalTopEigenvector S v k⟫ := fun k hk ↦ by
    rcases k with _ | _ | _
    · rw [hu0, hx0_e0]; norm_num
    · linarith
    · omega
  have halign : ∀ k < 2, (2 : ℝ)⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S v k⟫| := fun k hk ↦ by
    rcases k with _ | _ | _
    · rw [hu0, hx0_e0]; norm_num
    · rw [abs_of_nonneg (hpos_align 1 (by decide))]; linarith
    · omega
  have hδ1_pos : 0 < ‖empiricalPcaError S v 1‖ := by
    let M1 := empiricalDeflation S.sigma v 1
    let u1 := empiricalTopEigenvector S v 1
    let lam1 := empiricalTopEigenvalue S v (by decide) 1
    have hM1_herm : M1.IsHermitian := isHermitian_empiricalDeflation S.isHermitian_sigma v 1
    have hM1_e2 : M1.toEuclideanLin (e 2) = (1 / 4 : ℝ) • e 2 := by
      change (deflateStep S.sigma (v 0)).toEuclideanLin (e 2) = (1 / 4 : ℝ) • e 2
      rw [toEuclideanLin_deflateStep, S.toEuclideanLin_sigma_uStar 2, hv0_e2, mul_zero, zero_smul,
        sub_zero, hl2]
    have hfrob1_eighth : frobNorm (M1 - idealDeflation S 1) ≤
        (1 / 8 : ℝ) * S.eigengap ⟨1, by decide⟩ := by
      have hg1 : S.eigengap ⟨1, by decide⟩ = 1 / 4 :=
        exampleSpectrumSetupFinThree_eigengap_values.2.1
      rw [hg1]; exact hfrob1.trans (by norm_num)
    have hlam1_ge : (15 / 32 : ℝ) ≤ lam1 := by
      have hw := deflatedTopEigenvalue_ge_weighted S v (k := 1) (by decide) hfrob1_eighth
      have hl1' : S.lamStar ⟨1, by decide⟩ = 1 / 2 := hl1
      have he2 : S.lamStarExt 2 = 1 / 4 := by
        rw [S.lamStarExt_coe ⟨2, by decide⟩]; exact hl2
      rw [hl1', he2] at hw
      linarith
    have hu1_e2 : ⟪u1, e 2⟫ = 0 := by
      have hSymm : M1.toEuclideanLin.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr hM1_herm
      have heig_u1 : M1.toEuclideanLin u1 = lam1 • u1 :=
        toEuclideanLin_empiricalTopEigenvector S v (k := 1) (by decide)
      have h1 : ⟪M1.toEuclideanLin u1, e 2⟫ = lam1 * ⟪u1, e 2⟫ := by
        rw [heig_u1, inner_smul_left, RCLike.conj_to_real]
      have h2 : ⟪M1.toEuclideanLin u1, e 2⟫ = (1 / 4 : ℝ) * ⟪u1, e 2⟫ := by
        rw [hSymm u1 (e 2), hM1_e2, inner_smul_right]
      have hmul : (lam1 - 1 / 4) * ⟪u1, e 2⟫ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
    have hunn1_e2 : ⟪powerIterUnnorm M1 (x₀ 1) t, e 2⟫ = (1 / 4 : ℝ) ^ t * (3 / 5) := by
      rw [inner_powerIterUnnorm_eigenvector hM1_herm (x₀ 1) hM1_e2 t, hx1_e2]
    have hunn1_pos_e2 : 0 < ⟪powerIterUnnorm M1 (x₀ 1) t, e 2⟫ := by
      rw [hunn1_e2]; positivity
    have hunn1_ne : powerIterUnnorm M1 (x₀ 1) t ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hunn1_pos_e2; exact lt_irrefl 0 hunn1_pos_e2
    have hv1_e2_pos : 0 < ⟪v 1, e 2⟫ := by
      have hv1_eq : v 1 = powerIter M1 (x₀ 1) t := by
        dsimp only [v, M1]; exact powerIterDeflation_apply S x₀ t 1
      rw [hv1_eq, powerIter_eq_norm_inv_smul_powerIterUnnorm M1 hx1_norm t,
        inner_smul_left, RCLike.conj_to_real]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hunn1_ne)) hunn1_pos_e2
    have hne : empiricalPcaError S v 1 ≠ 0 := by
      intro h0
      have hinner : ⟪empiricalPcaError S v 1, e 2⟫ = 0 := by rw [h0, inner_zero_left]
      rw [empiricalPcaError_def, inner_sub_left, hu1_e2, sub_zero] at hinner
      linarith
    exact norm_pos_iff.mpr hne
  have hδ_pos : ∀ k < 2, 0 < ‖empiricalPcaError S v k‖ := fun k hk ↦ by
    rcases k with _ | _ | _
    · exact hδ0_pos
    · exact hδ1_pos
    · omega
  have hbounds := exampleFinThree_ht_bounds
  have hcor := powerIter_deflation_eps_accuracy S (by decide : 0 < 2) (by decide : 2 ≤ 3) x₀ t
    hx₀ (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 2) halign hpos_align
    hbounds.2.1 hbounds.2.2.2.2
  refine ⟨x₀, hx₀, halign, hpos_align, hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.1,
    hbounds.2.2.2.2, hδ_pos, fun k hkK ↦ ?_⟩
  have hk := hcor k hkK
  exact ⟨hk.1, hk.2.2.1, hk.2.2.2⟩

end Papers.arxiv_2310_04283
