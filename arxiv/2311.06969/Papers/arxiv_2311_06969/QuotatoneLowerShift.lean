module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, David McCune, Jennifer M.
   Wilson, "Proportional Consistency of Apportionment Methods", arXiv:2311.06969 (v1),
   https://arxiv.org/abs/2311.06969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06969.QuotatoneCounterexamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional Consistency Counterexample for Small-Shift and Hill–Huntington Quotatone Methods

This module formalizes the second quotatone counterexample (`λ = 4 / 5`) showing that quotatone
methods based on stationary rounding rules `f(k) = k + s` with `s ∈ [0, 1 / 2]` and on the
Hill–Huntington rounding rule fail proportional consistency, from Jones, McCune, and Wilson,
*Proportional Consistency of Apportionment Methods* (`arXiv:2311.06969v1`), working under standard
Lean axioms.

## Main declarations

- `limit2`, `limit2_stationary`, `limit2_hillHuntington`: upper bounds on state 2's allocation
  (0-indexed) on `quotatoneCounterVec2` at house sizes `≤ 137` and `≤ 175`.
- `quota2_eq_175`, `quota2_eq_140`, `quota2_not_isPropConsistent`: evaluation of the quotatone
  apportionment at house sizes `175` and `140` and failure of proportional consistency at
  `λ = 4 / 5`.
- `quota2_eq_175_stationary`, `quota2_eq_140_stationary`, `quota2_not_isPropConsistent_stationary`,
  `quota2_eq_175_hillHuntington`, `quota2_eq_140_hillHuntington`,
  `quota2_not_isPropConsistent_hillHuntington`: specialized corollaries for stationary rules
  (`s ∈ [0, 1 / 2]`) and the Hill–Huntington rule.

## Source correspondence

- Lemma 5 (`\label{limit2}`): `limit2`, `limit2_stationary`, `limit2_hillHuntington` in the
  Stationary Quotatone Methods section.
- Proposition 12 (`\label{quota2}`): `quota2_eq_175`, `quota2_eq_140`,
  `quota2_not_isPropConsistent` and specializations in the Stationary Quotatone Methods section.
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Counterexample 2: Stationary Rules with `s ∈ [0, 1 / 2]` and Hill–Huntington -/

private lemma popProp_v2_eq (i : Fin 5) :
    popProp quotatoneCounterVec2 i = ![57535, 56825, 4027, 3318, 3295] i / 125000 := by
  rw [popProp_quotatoneCounterVec2, quotatoneCounterVec2_def]

private lemma v2_seq_four_le_three {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule)
    {seq : ℕ → Fin 5 → ℕ} (hseq : IsQuotatoneSeq f quotatoneCounterVec2 seq)
    {H m : ℕ} (hm : 1 ≤ m) (hle : m + 1 ≤ seq H 4) :
    m + 1 ≤ seq H 3 := by
  refine seq_le_of_pop_lt (by decide) quotatoneCounterVec2_pos (limit2Rule_mono hf)
    (fun k hk ↦ limit2Rule_pos_of_pos hf hk) hseq ?_ hm hle
  norm_num [quotatoneCounterVec2_def]

private lemma v2_174_lowerEligibleSet_eq :
    lowerEligibleSet quotatoneCounterVec2 174 ![80, 79, 5, 5, 5] =
      lowerLookaheadSet quotatoneCounterVec2 174 2 ![80, 79, 5, 5, 5] := by
  let h : Fin 5 → ℕ := ![80, 79, 5, 5, 5]
  have hdef1 : lowerDeficitSum quotatoneCounterVec2 174 1 h = 0 := by
    rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_five]
    have hfl0' : ⌊(((174 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 80 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl1 : ⌊(((174 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 79 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl2 : ⌊(((174 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 2⌋₊ = 5 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl3 : ⌊(((174 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 3⌋₊ = 4 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl4 : ⌊(((174 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 4⌋₊ = 4 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    rw [hfl0', hfl1, hfl2, hfl3, hfl4]
    norm_num [h]
  have hdef2 : lowerDeficitSum quotatoneCounterVec2 174 2 h = 2 := by
    rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_five]
    have hfl0 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 81 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl1 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 80 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl2 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 2⌋₊ = 5 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl3 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 3⌋₊ = 4 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    have hfl4 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 4⌋₊ = 4 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
    rw [hfl0, hfl1, hfl2, hfl3, hfl4]
    norm_num [h]
  have h_ex : ∃ α : ℕ, 1 ≤ α ∧ α ≤ lowerDeficitSum quotatoneCounterVec2 174 α h :=
    ⟨2, by decide, by omega⟩
  have hfind : Nat.find h_ex = 2 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by decide, by omega⟩, fun k hk ↦ ?_⟩
    interval_cases k
    · omega
    · rw [hdef1]; omega
  rw [lowerEligibleSet_eq_of_exists h_ex, hfind]

private lemma limit2_part1 {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule)
    {seq : ℕ → Fin 5 → ℕ} (hseq : IsQuotatoneSeq f quotatoneCounterVec2 seq)
    {H : ℕ} (hH : H ≤ 137) :
    seq H 2 ≤ 4 := by
  have hv := quotatoneCounterVec2_pos
  by_contra hnot
  have h5 : 5 ≤ seq H 2 := by omega
  obtain ⟨K, hKH, hK2, hK12, h2_elig, hmax⟩ := exists_step_eq_of_le hseq h5
  have hK136 : K ≤ 136 := by omega
  have hK124 : 124 ≤ K := by
    have hc : 5 ≤ ⌈quota quotatoneCounterVec2 (K + 1) 2⌉₊ :=
      le_trans (by omega) (le_ceil_of_isQuotatoneSeq (by decide) hv hseq (K + 1) 2)
    have hlt := Nat.lt_ceil.mp hc
    rw [quota_def, popProp_v2_eq] at hlt
    have hK1_lt : (124 : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; norm_num at hlt; linarith
    have hK1_nat : 124 < K + 1 := by exact_mod_cast hK1_lt
    omega
  have hK4_range : seq K 4 = 3 ∨ seq K 4 = 4 := by
    have hlo : 3 ≤ seq K 4 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq K 4)
      rw [Nat.le_floor_iff (quota_nonneg hv K 4), quota_def, popProp_v2_eq]
      have hKR : (124 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK124
      norm_num; linarith
    have hhi : seq K 4 ≤ 4 := by
      refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 4) (Nat.ceil_le.mpr ?_)
      rw [quota_def, popProp_v2_eq]
      have hKR : (K : ℝ) ≤ 136 := by exact_mod_cast hK136
      norm_num; linarith
    omega
  rcases hK4_range with hK4_3 | hK4_4
  · have hpri4 : quotatoneCounterVec2 2 * f (seq K 4) <
        quotatoneCounterVec2 4 * f (seq K 2) := by
      rw [hK4_3, hK2]
      refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
        (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
        norm_num [quotatoneCounterVec2_def]
    have h4_not_elig : (4 : Fin 5) ∉ eligibleSet quotatoneCounterVec2 K (seq K) := fun h4e ↦
      absurd (hmax 4 h4e) (not_le_of_gt hpri4)
    have h4U : (4 : Fin 5) ∈ upperEligibleSet quotatoneCounterVec2 K (seq K) := by
      rw [mem_upperEligibleSet_iff, hK4_3, popProp_v2_eq]
      have hKR : (124 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK124
      norm_num; linarith
    have h4_notL : (4 : Fin 5) ∉ lowerEligibleSet quotatoneCounterVec2 K (seq K) := fun h4L ↦
      h4_not_elig ((mem_eligibleSet_iff _ _ _ _).mpr ⟨h4L, h4U⟩)
    have hL_ne : lowerEligibleSet quotatoneCounterVec2 K (seq K) ≠ Finset.univ := fun huniv ↦
      h4_notL (huniv ▸ Finset.mem_univ 4)
    obtain ⟨h_ex, hLeq, hα1, _, _, m, hm_le⟩ :=
      exists_alphaMin_le_ceil_of_lowerEligibleSet_ne_univ (by decide) hv
        (sum_eq_of_isQuotatoneSeq hseq K) hL_ne
    have h2L : (2 : Fin 5) ∈ lowerLookaheadSet quotatoneCounterVec2 K (Nat.find h_ex) (seq K) := by
      have h2L0 := (mem_eligibleSet_iff _ _ _ _).mp h2_elig |>.1
      rwa [hLeq] at h2L0
    rw [mem_lowerLookaheadSet_iff, hK2] at h2L
    have hKα_ge : 156 ≤ K + Nat.find h_ex := by
      have h5le : (5 : ℝ) ≤ ((K : ℝ) + (Nat.find h_ex : ℝ)) * popProp quotatoneCounterVec2 2 :=
        le_trans (by norm_num) (le_trans (Nat.cast_le.mpr h2L)
          (Nat.floor_le (mul_nonneg (by positivity) (popProp_pos hv 2).le)))
      rw [popProp_v2_eq] at h5le
      have hgt155 : (155 : ℝ) < (K : ℝ) + (Nat.find h_ex : ℝ) := by norm_num at h5le; linarith
      have hgt155_nat : 155 < K + Nat.find h_ex := by exact_mod_cast hgt155
      omega
    have hKα_le : K + Nat.find h_ex ≤ 151 := by
      have hm_ceil : seq K m ≤ ⌈quota quotatoneCounterVec2 K m⌉₊ :=
        le_ceil_of_isQuotatoneSeq (by decide) hv hseq K m
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm_le hm_ceil ⊢
      · have hlt3 : ((seq K 0 : ℝ) - quota quotatoneCounterVec2 K 0) /
            popProp quotatoneCounterVec2 0 < 3 :=
          (ceil_sub_quota_div_lt_inv_popProp hv hm_ceil).trans (by rw [popProp_v2_eq]; norm_num)
        have hα3 : Nat.find h_ex ≤ 3 := le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
        omega
      · have hlt3 : ((seq K 1 : ℝ) - quota quotatoneCounterVec2 K 1) /
            popProp quotatoneCounterVec2 1 < 3 :=
          (ceil_sub_quota_div_lt_inv_popProp hv hm_ceil).trans (by rw [popProp_v2_eq]; norm_num)
        have hα3 : Nat.find h_ex ≤ 3 := le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
        omega
      · have hlt1 : ((seq K 2 : ℝ) - quota quotatoneCounterVec2 K 2) /
            popProp quotatoneCounterVec2 2 < ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_one, div_lt_one (popProp_pos hv 2), hK2, quota_def, popProp_v2_eq]
          have hKR : (124 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK124
          norm_num; linarith
        have hα1' : Nat.find h_ex ≤ 1 := le_trans hm_le (Nat.ceil_le.mpr hlt1.le)
        omega
      · have hK3_range : seq K 3 = 3 ∨ seq K 3 = 4 := by
          have hlo : 3 ≤ seq K 3 := by
            refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq K 3)
            rw [Nat.le_floor_iff (quota_nonneg hv K 3), quota_def, popProp_v2_eq]
            have hKR : (124 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK124
            norm_num; linarith
          have hhi : seq K 3 ≤ 4 := by
            refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 3)
              (Nat.ceil_le.mpr ?_)
            rw [quota_def, popProp_v2_eq]
            have hKR : (K : ℝ) ≤ 136 := by exact_mod_cast hK136
            norm_num; linarith
          omega
        rcases hK3_range with hK3_3 | hK3_4
        · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 3) (K := K) (h := seq K) (by
            rw [hK3_3, quota_def, popProp_v2_eq]
            have hKR : (124 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK124
            norm_num; linarith)
          rw [hz] at hm_le; omega
        · have hlt_151 : ((seq K 3 : ℝ) - quota quotatoneCounterVec2 K 3) /
              popProp quotatoneCounterVec2 3 < ((151 - K : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), hK3_4, quota_def, popProp_v2_eq]
            norm_num; linarith
          have hα_sub : Nat.find h_ex ≤ 151 - K := le_trans hm_le (Nat.ceil_le.mpr hlt_151.le)
          omega
      · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 4) (K := K) (h := seq K) (by
          rw [hK4_3, quota_def, popProp_v2_eq]
          have hKR : (124 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK124
          norm_num; linarith)
        rw [hz] at hm_le; omega
    omega
  · have hK3_4 : 4 ≤ seq K 3 := v2_seq_four_le_three hf hseq (by decide) (by omega)
    have hm := isHouseMonotoneSeq_of_isQuotatoneSeq hseq
    have hK1_le : K + 1 ≤ 137 := by omega
    have h137_0 : 63 ≤ seq 137 0 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 137 0)
      rw [Nat.le_floor_iff (quota_nonneg hv 137 0), quota_def, popProp_v2_eq]; norm_num
    have h137_1 : 62 ≤ seq 137 1 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 137 1)
      rw [Nat.le_floor_iff (quota_nonneg hv 137 1), quota_def, popProp_v2_eq]; norm_num
    have h137_2 : 5 ≤ seq 137 2 :=
      le_trans (by omega) (mono_of_isHouseMonotoneSeq hm hK1_le 2)
    have h137_3 : 4 ≤ seq 137 3 :=
      le_trans hK3_4 (mono_of_isHouseMonotoneSeq hm (by omega : K ≤ 137) 3)
    have h137_4 : 4 ≤ seq 137 4 :=
      le_trans (by omega) (mono_of_isHouseMonotoneSeq hm (by omega : K ≤ 137) 4)
    have hsum137 := sum_eq_of_isQuotatoneSeq hseq 137
    rw [Fin.sum_univ_five] at hsum137
    omega

private lemma limit2_part2 {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule)
    {seq : ℕ → Fin 5 → ℕ} (hseq : IsQuotatoneSeq f quotatoneCounterVec2 seq)
    {H : ℕ} (hH : H ≤ 175) :
    seq H 2 ≤ 5 := by
  have hv := quotatoneCounterVec2_pos
  by_contra hnot
  have h6 : 6 ≤ seq H 2 := by omega
  obtain ⟨K, hKH, hK2, hK12, h2_elig, hmax⟩ := exists_step_eq_of_le hseq h6
  have hK174 : K ≤ 174 := by omega
  have hK155 : 155 ≤ K := by
    have hc : 6 ≤ ⌈quota quotatoneCounterVec2 (K + 1) 2⌉₊ :=
      le_trans (by omega) (le_ceil_of_isQuotatoneSeq (by decide) hv hseq (K + 1) 2)
    have hlt := Nat.lt_ceil.mp hc
    rw [quota_def, popProp_v2_eq] at hlt
    have hK1_lt : (155 : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; norm_num at hlt; linarith
    have hK1_nat : 155 < K + 1 := by exact_mod_cast hK1_lt
    omega
  have hK4_range : seq K 4 = 4 ∨ seq K 4 = 5 := by
    have hlo : 4 ≤ seq K 4 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq K 4)
      rw [Nat.le_floor_iff (quota_nonneg hv K 4), quota_def, popProp_v2_eq]
      have hKR : (155 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK155
      norm_num; linarith
    have hhi : seq K 4 ≤ 5 := by
      refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 4) (Nat.ceil_le.mpr ?_)
      rw [quota_def, popProp_v2_eq]
      have hKR : (K : ℝ) ≤ 174 := by exact_mod_cast hK174
      norm_num; linarith
    omega
  rcases hK4_range with hK4_4 | hK4_5
  · have hpri4 : quotatoneCounterVec2 2 * f (seq K 4) <
        quotatoneCounterVec2 4 * f (seq K 2) := by
      rw [hK4_4, hK2]
      refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
        (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
        norm_num [quotatoneCounterVec2_def]
    have h4_not_elig : (4 : Fin 5) ∉ eligibleSet quotatoneCounterVec2 K (seq K) := fun h4e ↦
      absurd (hmax 4 h4e) (not_le_of_gt hpri4)
    have h4U : (4 : Fin 5) ∈ upperEligibleSet quotatoneCounterVec2 K (seq K) := by
      rw [mem_upperEligibleSet_iff, hK4_4, popProp_v2_eq]
      have hKR : (155 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK155
      norm_num; linarith
    have h4_notL : (4 : Fin 5) ∉ lowerEligibleSet quotatoneCounterVec2 K (seq K) := fun h4L ↦
      h4_not_elig ((mem_eligibleSet_iff _ _ _ _).mpr ⟨h4L, h4U⟩)
    have hL_ne : lowerEligibleSet quotatoneCounterVec2 K (seq K) ≠ Finset.univ := fun huniv ↦
      h4_notL (huniv ▸ Finset.mem_univ 4)
    obtain ⟨h_ex, hLeq, hα1, hα_le, _, m, hm_le⟩ :=
      exists_alphaMin_le_ceil_of_lowerEligibleSet_ne_univ (by decide) hv
        (sum_eq_of_isQuotatoneSeq hseq K) hL_ne
    let α := Nat.find h_ex
    have hα_le' : α ≤ lowerDeficitSum quotatoneCounterVec2 K α (seq K) := hα_le
    have h2L : (2 : Fin 5) ∈ lowerLookaheadSet quotatoneCounterVec2 K α (seq K) := by
      have h2L0 := (mem_eligibleSet_iff _ _ _ _).mp h2_elig |>.1
      rwa [hLeq] at h2L0
    rw [mem_lowerLookaheadSet_iff, hK2] at h2L
    have hKα_ge : 187 ≤ K + α := by
      have h6le : (6 : ℝ) ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2 :=
        le_trans (by norm_num) (le_trans (Nat.cast_le.mpr h2L)
          (Nat.floor_le (mul_nonneg (by positivity) (popProp_pos hv 2).le)))
      rw [popProp_v2_eq] at h6le
      have hgt186 : (186 : ℝ) < (K : ℝ) + (α : ℝ) := by norm_num at h6le; linarith
      have hgt186_nat : 186 < K + α := by exact_mod_cast hgt186
      omega
    have hm3 : m = 3 ∧ seq K 3 = 5 := by
      have hm_ceil : seq K m ≤ ⌈quota quotatoneCounterVec2 K m⌉₊ :=
        le_ceil_of_isQuotatoneSeq (by decide) hv hseq K m
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm_le hm_ceil ⊢
      · have hlt3 : ((seq K 0 : ℝ) - quota quotatoneCounterVec2 K 0) /
            popProp quotatoneCounterVec2 0 < 3 :=
          (ceil_sub_quota_div_lt_inv_popProp hv hm_ceil).trans (by rw [popProp_v2_eq]; norm_num)
        have hα3 : α ≤ 3 := le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
        omega
      · have hlt3 : ((seq K 1 : ℝ) - quota quotatoneCounterVec2 K 1) /
            popProp quotatoneCounterVec2 1 < 3 :=
          (ceil_sub_quota_div_lt_inv_popProp hv hm_ceil).trans (by rw [popProp_v2_eq]; norm_num)
        have hα3 : α ≤ 3 := le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
        omega
      · have hlt1 : ((seq K 2 : ℝ) - quota quotatoneCounterVec2 K 2) /
            popProp quotatoneCounterVec2 2 < ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_one, div_lt_one (popProp_pos hv 2), hK2, quota_def, popProp_v2_eq]
          have hKR : (155 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK155
          norm_num; linarith
        have hα1' : α ≤ 1 := le_trans hm_le (Nat.ceil_le.mpr hlt1.le)
        omega
      · have hK3_range : seq K 3 = 4 ∨ seq K 3 = 5 := by
          have hlo : 4 ≤ seq K 3 := by
            refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq K 3)
            rw [Nat.le_floor_iff (quota_nonneg hv K 3), quota_def, popProp_v2_eq]
            have hKR : (155 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK155
            norm_num; linarith
          have hhi : seq K 3 ≤ 5 := by
            refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 3)
              (Nat.ceil_le.mpr ?_)
            rw [quota_def, popProp_v2_eq]
            have hKR : (K : ℝ) ≤ 174 := by exact_mod_cast hK174
            norm_num; linarith
          omega
        rcases hK3_range with hK3_4 | hK3_5
        · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 3) (K := K) (h := seq K) (by
            rw [hK3_4, quota_def, popProp_v2_eq]
            have hKR : (155 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK155
            norm_num; linarith)
          rw [hz] at hm_le; omega
        · exact ⟨by decide, hK3_5⟩
      · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 4) (K := K) (h := seq K) (by
          rw [hK4_4, quota_def, popProp_v2_eq]
          have hKR : (155 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK155
          norm_num; linarith)
        rw [hz] at hm_le; omega
    obtain ⟨rfl, hK3_5⟩ := hm3
    have hKα_le : K + α ≤ 189 := by
      have hlt_189 : ((seq K 3 : ℝ) - quota quotatoneCounterVec2 K 3) /
          popProp quotatoneCounterVec2 3 < ((189 - K : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), hK3_5, quota_def, popProp_v2_eq]
        norm_num; linarith
      have hα_sub : α ≤ 189 - K := le_trans hm_le (Nat.ceil_le.mpr hlt_189.le)
      omega
    have hKαR_lo : (187 : ℝ) ≤ (K : ℝ) + (α : ℝ) := by exact_mod_cast hKα_ge
    have hKαR_hi : (K : ℝ) + (α : ℝ) ≤ 189 := by exact_mod_cast hKα_le
    have hfl0 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ = 86 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num; linarith)]
      norm_num; constructor <;> linarith
    have hfl1 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ = 85 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num; linarith)]
      norm_num; constructor <;> linarith
    have hfl2 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2⌋₊ = 6 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num; linarith)]
      norm_num; constructor <;> linarith
    have hfl3 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 3⌋₊ ≤ 5 := by
      rw [← Nat.lt_succ_iff, popProp_v2_eq, Nat.floor_lt (by norm_num; linarith)]
      norm_num; linarith
    have hfl4 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4⌋₊ = 4 := by
      rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num; linarith)]
      norm_num; constructor <;> linarith
    have hsum_K := sum_eq_of_isQuotatoneSeq hseq K
    rw [Fin.sum_univ_five, hK2, hK3_5, hK4_4] at hsum_K
    have hdef_val : lowerDeficitSum quotatoneCounterVec2 K α (seq K) ≤ 186 - K := by
      rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_five, hfl0, hfl1, hfl2, hfl4,
        hK2, hK3_5, hK4_4]
      have h0le : seq K 0 ≤ 86 := le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 0)
        (Nat.ceil_le.mpr (by
          rw [quota_def, popProp_v2_eq]
          have hKR : (K : ℝ) ≤ 174 := by exact_mod_cast hK174
          norm_num; linarith))
      have h1le : seq K 1 ≤ 85 := le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq K 1)
        (Nat.ceil_le.mpr (by
          rw [quota_def, popProp_v2_eq]
          have hKR : (K : ℝ) ≤ 174 := by exact_mod_cast hK174
          norm_num; linarith))
      omega
    omega
  · have hK3_5 : 5 ≤ seq K 3 := v2_seq_four_le_three hf hseq (by decide) (by omega)
    by_cases hK173 : K ≤ 173
    · have hm := isHouseMonotoneSeq_of_isQuotatoneSeq hseq
      have h174_0 : 80 ≤ seq 174 0 := by
        refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 0)
        rw [Nat.le_floor_iff (quota_nonneg hv 174 0), quota_def, popProp_v2_eq]; norm_num
      have h174_1 : 79 ≤ seq 174 1 := by
        refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 1)
        rw [Nat.le_floor_iff (quota_nonneg hv 174 1), quota_def, popProp_v2_eq]; norm_num
      have h174_2 : 6 ≤ seq 174 2 :=
        le_trans (by omega) (mono_of_isHouseMonotoneSeq hm (by omega : K + 1 ≤ 174) 2)
      have h174_3 : 5 ≤ seq 174 3 :=
        le_trans hK3_5 (mono_of_isHouseMonotoneSeq hm (by omega : K ≤ 174) 3)
      have h174_4 : 5 ≤ seq 174 4 :=
        le_trans (by omega) (mono_of_isHouseMonotoneSeq hm (by omega : K ≤ 174) 4)
      have hsum174 := sum_eq_of_isQuotatoneSeq hseq 174
      rw [Fin.sum_univ_five] at hsum174
      omega
    · have hK174' : K = 174 := by omega
      subst hK174'
      have h0 := floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 0
      have h1 := floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 1
      have h3 := le_ceil_of_isQuotatoneSeq (by decide) hv hseq 174 3
      have hfl0 : ⌊quota quotatoneCounterVec2 174 0⌋₊ = 80 := by
        rw [Nat.floor_eq_iff (quota_nonneg hv 174 0), quota_def, popProp_v2_eq]; norm_num
      have hfl1 : ⌊quota quotatoneCounterVec2 174 1⌋₊ = 79 := by
        rw [Nat.floor_eq_iff (quota_nonneg hv 174 1), quota_def, popProp_v2_eq]; norm_num
      have hc3 : ⌈quota quotatoneCounterVec2 174 3⌉₊ = 5 := by
        rw [Nat.ceil_eq_iff (by decide), quota_def, popProp_v2_eq]; norm_num
      rw [hfl0] at h0; rw [hfl1] at h1; rw [hc3] at h3
      have hsum174 := sum_eq_of_isQuotatoneSeq hseq 174
      rw [Fin.sum_univ_five, hK2, hK4_5] at hsum174
      have h174_eq : seq 174 = ![80, 79, 5, 5, 5] := by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] <;>
          omega
      have h2L : (2 : Fin 5) ∈ lowerEligibleSet quotatoneCounterVec2 174 (seq 174) :=
        (mem_eligibleSet_iff _ _ _ _).mp h2_elig |>.1
      rw [h174_eq, v2_174_lowerEligibleSet_eq, mem_lowerLookaheadSet_iff] at h2L
      have hfl2 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 2⌋₊ = 5 := by
        rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
      rw [hfl2] at h2L
      norm_num at h2L

/-- Upper bounds on state 2's allocation (0-indexed) on `quotatoneCounterVec2` for stationary
rules (`s ∈ [0, 1 / 2]`) and the Hill–Huntington rule: `h 2 ≤ 4` for `H ≤ 137`, and `h 2 ≤ 5`
for `H ≤ 175`. -/
theorem limit2 {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule)
    {H : ℕ} {h : Fin 5 → ℕ}
    (hh : h ∈ quotatoneMethod f ![57535, 56825, 4027, 3318, 3295] H) :
    (H ≤ 137 → h 2 ≤ 4) ∧ (H ≤ 175 → h 2 ≤ 5) := by
  rw [← quotatoneCounterVec2_def, mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  exact ⟨fun h137 ↦ limit2_part1 hf hseq h137, fun h175 ↦ limit2_part2 hf hseq h175⟩

/-- Specialization of the state-2 upper bounds on `quotatoneCounterVec2` to `stationaryRule s` for
`s ∈ [0, 1 / 2]`. -/
theorem limit2_stationary {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    {H : ℕ} {h : Fin 5 → ℕ}
    (hh : h ∈ quotatoneMethod (stationaryRule s) ![57535, 56825, 4027, 3318, 3295] H) :
    (H ≤ 137 → h 2 ≤ 4) ∧ (H ≤ 175 → h 2 ≤ 5) :=
  limit2 (Or.inl ⟨s, hs, rfl⟩) hh

/-- Specialization of the state-2 upper bounds on `quotatoneCounterVec2` to
`hillHuntingtonRule`. -/
theorem limit2_hillHuntington {H : ℕ} {h : Fin 5 → ℕ}
    (hh : h ∈ quotatoneMethod hillHuntingtonRule ![57535, 56825, 4027, 3318, 3295] H) :
    (H ≤ 137 → h 2 ≤ 4) ∧ (H ≤ 175 → h 2 ≤ 5) :=
  limit2 (Or.inr rfl) hh

private lemma lowerEligibleSet_eq_univ_v2_136_139 {K : ℕ} {h : Fin 5 → ℕ}
    (hcases : (K = 136 ∧ h = ![63, 62, 4, 4, 3]) ∨ (K = 137 ∧ h = ![63, 63, 4, 4, 3]) ∨
      (K = 138 ∧ h = ![63, 63, 4, 4, 4]) ∨ (K = 139 ∧ h = ![64, 63, 4, 4, 4])) :
    lowerEligibleSet quotatoneCounterVec2 K h = Finset.univ := by
  have hv := quotatoneCounterVec2_pos
  have hsum : ∑ i, h i = K := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [Fin.sum_univ_five]
  have hK_range : 136 ≤ K ∧ K ≤ 139 := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  by_contra hne
  obtain ⟨h_ex, _, hα1, hα_le, _, m, hm_le⟩ :=
    exists_alphaMin_le_ceil_of_lowerEligibleSet_ne_univ (by decide) hv hsum hne
  let α := Nat.find h_ex
  have hα_le' : α ≤ lowerDeficitSum quotatoneCounterVec2 K α h := hα_le
  have hKα_le : K + α ≤ 152 := by
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm_le ⊢
    · have hlt3 : ((h 0 : ℝ) - quota quotatoneCounterVec2 K 0) /
          popProp quotatoneCounterVec2 0 < 3 := by
        have h0_le : h 0 ≤ ⌈quota quotatoneCounterVec2 K 0⌉₊ := by
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · simp only [Matrix.cons_val_zero]
              exact Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
        exact (ceil_sub_quota_div_lt_inv_popProp hv h0_le).trans (by rw [popProp_v2_eq]; norm_num)
      have hα3 : α ≤ 3 := le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
      omega
    · have hlt3 : ((h 1 : ℝ) - quota quotatoneCounterVec2 K 1) /
          popProp quotatoneCounterVec2 1 < 3 := by
        have h1_le : h 1 ≤ ⌈quota quotatoneCounterVec2 K 1⌉₊ := by
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
              exact Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
        exact (ceil_sub_quota_div_lt_inv_popProp hv h1_le).trans (by rw [popProp_v2_eq]; norm_num)
      have hα3 : α ≤ 3 := le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
      omega
    · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 2) (K := K) (h := h) (by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rw [quota_def, popProp_v2_eq]; norm_num)
      rw [hz] at hm_le; omega
    · have hlt_151 : ((h 3 : ℝ) - quota quotatoneCounterVec2 K 3) /
          popProp quotatoneCounterVec2 3 < ((151 - K : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rw [quota_def, popProp_v2_eq]; norm_num
      have hα_sub : α ≤ 151 - K := le_trans hm_le (Nat.ceil_le.mpr hlt_151.le)
      omega
    · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 4) (K := 136)
          (h := ![63, 62, 4, 4, 3]) (by rw [quota_def, popProp_v2_eq]; norm_num)
        rw [hz] at hm_le; omega
      · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 4) (K := 137)
          (h := ![63, 63, 4, 4, 3]) (by rw [quota_def, popProp_v2_eq]; norm_num)
        rw [hz] at hm_le; omega
      · have hlt_14 : ((![63, 63, 4, 4, 4] 4 : ℝ) - quota quotatoneCounterVec2 138 4) /
            popProp quotatoneCounterVec2 4 < 14 := by
          rw [quota_def, popProp_v2_eq]; norm_num
        have hα_14 : α ≤ 14 := le_trans hm_le (Nat.ceil_le.mpr hlt_14.le)
        omega
      · have hlt_13 : ((![64, 63, 4, 4, 4] 4 : ℝ) - quota quotatoneCounterVec2 139 4) /
            popProp quotatoneCounterVec2 4 < 13 := by
          rw [quota_def, popProp_v2_eq]; norm_num
        have hα_13 : α ≤ 13 := le_trans hm_le (Nat.ceil_le.mpr hlt_13.le)
        omega
  have hdef_lt : lowerDeficitSum quotatoneCounterVec2 K α h < α := by
    have hKαR : (K : ℝ) + (α : ℝ) ≤ 152 := by exact_mod_cast hKα_le
    have hfl2 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2⌋₊ ≤ 4 := by
      rw [← Nat.lt_succ_iff, popProp_v2_eq, Nat.floor_lt (by norm_num; positivity)]
      norm_num; linarith
    have hfl3 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 3⌋₊ ≤ 4 := by
      rw [← Nat.lt_succ_iff, popProp_v2_eq, Nat.floor_lt (by norm_num; positivity)]
      norm_num; linarith
    have hfl4 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4⌋₊ ≤ 4 := by
      rw [← Nat.lt_succ_iff, popProp_v2_eq, Nat.floor_lt (by norm_num; positivity)]
      norm_num; linarith
    have h2ge : 4 ≤ h 2 := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have h3ge : 4 ≤ h 3 := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have h4ge : K + α ≤ 151 → ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4⌋₊ ≤ h 4 := by
      intro h151
      have h151R : (K : ℝ) + (α : ℝ) ≤ 151 := by exact_mod_cast h151
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← Nat.lt_succ_iff, popProp_v2_eq, Nat.floor_lt (by norm_num; positivity)]
        norm_num at h151R ⊢; linarith
      · rw [← Nat.lt_succ_iff, popProp_v2_eq, Nat.floor_lt (by norm_num; positivity)]
        norm_num at h151R ⊢; linarith
      · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        exact hfl4
      · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        exact hfl4
    have h4not : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4⌋₊ ≤ h 4 := by
      by_cases h151 : K + α ≤ 151
      · exact h4ge h151
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm_le ⊢
          · have : α ≤ 3 := by
              have h0_le : ![63, 62, 4, 4, 3] 0 ≤ ⌈quota quotatoneCounterVec2 136 0⌉₊ :=
                Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
              have hlt3 : ((![63, 62, 4, 4, 3] 0 : ℝ) - quota quotatoneCounterVec2 136 0) /
                  popProp quotatoneCounterVec2 0 < 3 :=
                (ceil_sub_quota_div_lt_inv_popProp hv h0_le).trans (by rw [popProp_v2_eq]; norm_num)
              exact le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
            omega
          · have : α ≤ 3 := by
              have h1_le : ![63, 62, 4, 4, 3] 1 ≤ ⌈quota quotatoneCounterVec2 136 1⌉₊ :=
                Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
              have hlt3 : ((![63, 62, 4, 4, 3] 1 : ℝ) - quota quotatoneCounterVec2 136 1) /
                  popProp quotatoneCounterVec2 1 < 3 :=
                (ceil_sub_quota_div_lt_inv_popProp hv h1_le).trans (by rw [popProp_v2_eq]; norm_num)
              exact le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
            omega
          · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 2) (K := 136)
              (h := ![63, 62, 4, 4, 3]) (by rw [quota_def, popProp_v2_eq]; norm_num)
            rw [hz] at hm_le; omega
          · have hlt_15 : ((![63, 62, 4, 4, 3] 3 : ℝ) - quota quotatoneCounterVec2 136 3) /
                popProp quotatoneCounterVec2 3 < 15 := by
              rw [quota_def, popProp_v2_eq]; norm_num
            have hα15' : α ≤ 15 := le_trans hm_le (Nat.ceil_le.mpr hlt_15.le)
            omega
          · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 4) (K := 136)
              (h := ![63, 62, 4, 4, 3]) (by rw [quota_def, popProp_v2_eq]; norm_num)
            rw [hz] at hm_le; omega
        · exfalso
          fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm_le ⊢
          · have : α ≤ 3 := by
              have h0_le : ![63, 63, 4, 4, 3] 0 ≤ ⌈quota quotatoneCounterVec2 137 0⌉₊ :=
                Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
              have hlt3 : ((![63, 63, 4, 4, 3] 0 : ℝ) - quota quotatoneCounterVec2 137 0) /
                  popProp quotatoneCounterVec2 0 < 3 :=
                (ceil_sub_quota_div_lt_inv_popProp hv h0_le).trans (by rw [popProp_v2_eq]; norm_num)
              exact le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
            omega
          · have : α ≤ 3 := by
              have h1_le : ![63, 63, 4, 4, 3] 1 ≤ ⌈quota quotatoneCounterVec2 137 1⌉₊ :=
                Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
              have hlt3 : ((![63, 63, 4, 4, 3] 1 : ℝ) - quota quotatoneCounterVec2 137 1) /
                  popProp quotatoneCounterVec2 1 < 3 :=
                (ceil_sub_quota_div_lt_inv_popProp hv h1_le).trans (by rw [popProp_v2_eq]; norm_num)
              exact le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
            omega
          · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 2) (K := 137)
              (h := ![63, 63, 4, 4, 3]) (by rw [quota_def, popProp_v2_eq]; norm_num)
            rw [hz] at hm_le; omega
          · have hlt_14 : ((![63, 63, 4, 4, 3] 3 : ℝ) - quota quotatoneCounterVec2 137 3) /
                popProp quotatoneCounterVec2 3 < 14 := by
              rw [quota_def, popProp_v2_eq]; norm_num
            have hα14' : α ≤ 14 := le_trans hm_le (Nat.ceil_le.mpr hlt_14.le)
            omega
          · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 4) (K := 137)
              (h := ![63, 63, 4, 4, 3]) (by rw [quota_def, popProp_v2_eq]; norm_num)
            rw [hz] at hm_le; omega
        · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
          exact hfl4
        · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
          exact hfl4
    have hdef_le01 : lowerDeficitSum quotatoneCounterVec2 K α h =
        (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0) +
        (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1) := by
      rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_five]
      have hz2 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2⌋₊ - h 2 = 0 := by omega
      have hz3 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 3⌋₊ - h 3 = 0 := by omega
      have hz4 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4⌋₊ - h 4 = 0 := by omega
      rw [hz2, hz3, hz4]
      omega
    rw [hdef_le01]
    by_cases hα_small : α ≤ 2
    · have hα_cases : α = 1 ∨ α = 2 := by omega
      rcases hα_cases with hα_eq | hα_eq <;> rw [hα_eq]
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h0 : ⌊(((136 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((136 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 62 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
        · have h0 : ⌊(((137 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((137 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 62 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
        · have h0 : ⌊(((138 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((138 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
        · have h0 : ⌊(((139 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 64 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((139 : ℕ) : ℝ) + (1 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
      · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h0 : ⌊(((136 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((136 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 62 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
        · have h0 : ⌊(((137 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((137 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
        · have h0 : ⌊(((138 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 64 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((138 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 63 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
        · have h0 : ⌊(((139 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 0⌋₊ = 64 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          have h1 : ⌊(((139 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 64 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [h0, h1]; norm_num
    · have hα3 : 3 ≤ α := by omega
      have hαR : (3 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα3
      have h0bound : ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 : ℕ) : ℝ) <
          (α : ℝ) := by
        have hfl : (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ : ℝ) ≤
            ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0 :=
          Nat.floor_le (by rw [popProp_v2_eq]; norm_num; positivity)
        by_cases hle0 : h 0 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊
        · rw [Nat.cast_sub hle0]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · rw [popProp_v2_eq] at hfl ⊢; norm_num at hKαR hfl ⊢; linarith
        · have hz0 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 = 0 := by omega
          rw [hz0]; norm_num; linarith
      have h1bound : ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 : ℕ) : ℝ) <
          (α : ℝ) := by
        have hfl : (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ : ℝ) ≤
            ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1 :=
          Nat.floor_le (by rw [popProp_v2_eq]; norm_num; positivity)
        by_cases hle1 : h 1 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊
        · rw [Nat.cast_sub hle1]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · rw [popProp_v2_eq] at hfl ⊢; norm_num at hKαR hfl ⊢; linarith
        · have hz1 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 = 0 := by omega
          rw [hz1]; norm_num; linarith
      have h01bound :
          ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 : ℕ) : ℝ) +
          ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 : ℕ) : ℝ) < (α : ℝ) := by
        by_cases hle0 : h 0 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊
        · by_cases hle1 : h 1 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊
          · rw [Nat.cast_sub hle0, Nat.cast_sub hle1]
            have hfl0' : (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ : ℝ) ≤
                ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0 :=
              Nat.floor_le (by rw [popProp_v2_eq]; norm_num; positivity)
            have hfl1' : (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ : ℝ) ≤
                ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1 :=
              Nat.floor_le (by rw [popProp_v2_eq]; norm_num; positivity)
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                  Matrix.tail_cons]
                simp only [popProp_v2_eq] at hfl0' hfl1' ⊢
                norm_num at hKαR hfl0' hfl1' ⊢; linarith
          · have hz1 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 = 0 := by
              omega
            rw [hz1, Nat.cast_zero, add_zero]
            exact h0bound
        · have hz0 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 = 0 := by
            omega
          rw [hz0, Nat.cast_zero, zero_add]
          exact h1bound
      exact_mod_cast h01bound
  omega

private lemma lowerEligibleSet_eq_univ_v2_173_174 {K : ℕ} {h : Fin 5 → ℕ}
    (hcases : (K = 173 ∧ h = ![80, 79, 5, 5, 4]) ∨ (K = 174 ∧ h = ![80, 80, 5, 5, 4])) :
    lowerEligibleSet quotatoneCounterVec2 K h = Finset.univ := by
  have hv := quotatoneCounterVec2_pos
  have hsum : ∑ i, h i = K := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Fin.sum_univ_five]
  by_contra hne
  obtain ⟨h_ex, _, hα1, hα_le, _, m, hm_le⟩ :=
    exists_alphaMin_le_ceil_of_lowerEligibleSet_ne_univ (by decide) hv hsum hne
  let α := Nat.find h_ex
  have hα_le' : α ≤ lowerDeficitSum quotatoneCounterVec2 K α h := hα_le
  have hKα_le : K + α ≤ 189 := by
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm_le ⊢
    · have h0_le : h 0 ≤ ⌈quota quotatoneCounterVec2 K 0⌉₊ := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · simp only [Matrix.cons_val_zero]
            exact Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
      have hlt3 : ((h 0 : ℝ) - quota quotatoneCounterVec2 K 0) /
          popProp quotatoneCounterVec2 0 < 3 :=
        (ceil_sub_quota_div_lt_inv_popProp hv h0_le).trans (by rw [popProp_v2_eq]; norm_num)
      have hα3 : α ≤ 3 := le_trans hm_le (Nat.ceil_le.mpr hlt3.le)
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · have hlt3 : α ≤ 3 := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1_le : ![80, 79, 5, 5, 4] 1 ≤ ⌈quota quotatoneCounterVec2 173 1⌉₊ :=
            Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
          have hlt : ((![80, 79, 5, 5, 4] 1 : ℝ) - quota quotatoneCounterVec2 173 1) /
              popProp quotatoneCounterVec2 1 < 3 :=
            (ceil_sub_quota_div_lt_inv_popProp hv h1_le).trans (by rw [popProp_v2_eq]; norm_num)
          exact le_trans hm_le (Nat.ceil_le.mpr hlt.le)
        · have h1_le : ![80, 80, 5, 5, 4] 1 ≤ ⌈quota quotatoneCounterVec2 174 1⌉₊ :=
            Nat.lt_ceil.mpr (by rw [quota_def, popProp_v2_eq]; norm_num)
          have hlt : ((![80, 80, 5, 5, 4] 1 : ℝ) - quota quotatoneCounterVec2 174 1) /
              popProp quotatoneCounterVec2 1 < 3 :=
            (ceil_sub_quota_div_lt_inv_popProp hv h1_le).trans (by rw [popProp_v2_eq]; norm_num)
          exact le_trans hm_le (Nat.ceil_le.mpr hlt.le)
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 2) (K := K) (h := h) (by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · rw [quota_def, popProp_v2_eq]; norm_num)
      rw [hz] at hm_le; omega
    · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hlt : ((![80, 79, 5, 5, 4] 3 : ℝ) - quota quotatoneCounterVec2 173 3) /
            popProp quotatoneCounterVec2 3 < 16 := by
          rw [quota_def, popProp_v2_eq]; norm_num
        have hα16 : α ≤ 16 := le_trans hm_le (Nat.ceil_le.mpr hlt.le)
        omega
      · have hlt : ((![80, 80, 5, 5, 4] 3 : ℝ) - quota quotatoneCounterVec2 174 3) /
            popProp quotatoneCounterVec2 3 < 15 := by
          rw [quota_def, popProp_v2_eq]; norm_num
        have hα15 : α ≤ 15 := le_trans hm_le (Nat.ceil_le.mpr hlt.le)
        omega
    · have hz := ceil_sub_quota_div_eq_zero_of_le hv (i := 4) (K := K) (h := h) (by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · rw [quota_def, popProp_v2_eq]; norm_num)
      rw [hz] at hm_le; omega
  have hdef_lt : lowerDeficitSum quotatoneCounterVec2 K α h < α := by
    by_cases h186 : K + α ≤ 186
    · have h186R : (K : ℝ) + (α : ℝ) ≤ 186 := by exact_mod_cast h186
      have hfl2 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2⌋₊ ≤ 5 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2 :=
          mul_nonneg (by positivity) (popProp_pos hv 2).le
        rw [← Nat.lt_succ_iff, Nat.floor_lt hnn, popProp_v2_eq]; norm_num; linarith
      have hfl3 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 3⌋₊ ≤ 5 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 3 :=
          mul_nonneg (by positivity) (popProp_pos hv 3).le
        rw [← Nat.lt_succ_iff, Nat.floor_lt hnn, popProp_v2_eq]; norm_num; linarith
      have hfl4 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4⌋₊ ≤ 4 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4 :=
          mul_nonneg (by positivity) (popProp_pos hv 4).le
        rw [← Nat.lt_succ_iff, Nat.floor_lt hnn, popProp_v2_eq]; norm_num; linarith
      have hdef01 : lowerDeficitSum quotatoneCounterVec2 K α h =
          (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0) +
          (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1) := by
        rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_five]
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
            omega
      rw [hdef01]
      have hαR : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα1
      have hfl0' : (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ : ℝ) ≤
          ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0 :=
        Nat.floor_le (mul_nonneg (by positivity) (popProp_pos hv 0).le)
      have hfl1' : (⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ : ℝ) ≤
          ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1 :=
        Nat.floor_le (mul_nonneg (by positivity) (popProp_pos hv 1).le)
      have h0b : ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 : ℕ) : ℝ) <
          (α : ℝ) := by
        by_cases hle0 : h 0 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊
        · rw [Nat.cast_sub hle0]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · rw [popProp_v2_eq] at hfl0' ⊢; norm_num at h186R hfl0' ⊢; linarith
        · have hz0 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 = 0 := by
            omega
          rw [hz0, Nat.cast_zero]; exact lt_of_lt_of_le zero_lt_one hαR
      have h1b : ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 : ℕ) : ℝ) <
          (α : ℝ) := by
        by_cases hle1 : h 1 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊
        · rw [Nat.cast_sub hle1]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · rw [popProp_v2_eq] at hfl1' ⊢; norm_num at h186R hfl1' ⊢; linarith
        · have hz1 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 = 0 := by
            omega
          rw [hz1, Nat.cast_zero]; exact lt_of_lt_of_le zero_lt_one hαR
      have h01b :
          ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 : ℕ) : ℝ) +
          ((⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 : ℕ) : ℝ) < (α : ℝ) := by
        by_cases hle0 : h 0 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊
        · by_cases hle1 : h 1 ≤ ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊
          · rw [Nat.cast_sub hle0, Nat.cast_sub hle1]
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                  Matrix.tail_cons]
                simp only [popProp_v2_eq] at hfl0' hfl1' ⊢
                norm_num at h186R hfl0' hfl1' ⊢; linarith
          · have hz1 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ - h 1 = 0 := by
              omega
            rw [hz1, Nat.cast_zero, add_zero]
            exact h0b
        · have hz0 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ - h 0 = 0 := by
            omega
          rw [hz0, Nat.cast_zero, zero_add]
          exact h1b
      exact_mod_cast h01b
    · have h187 : 187 ≤ K + α := by omega
      have h187R : (187 : ℝ) ≤ (K : ℝ) + (α : ℝ) := by exact_mod_cast h187
      have h189R : (K : ℝ) + (α : ℝ) ≤ 189 := by exact_mod_cast hKα_le
      have hfl0 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0⌋₊ = 86 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 0 :=
          mul_nonneg (by positivity) (popProp_pos hv 0).le
        rw [Nat.floor_eq_iff hnn, popProp_v2_eq]; norm_num; constructor <;> linarith
      have hfl1 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1⌋₊ = 85 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 1 :=
          mul_nonneg (by positivity) (popProp_pos hv 1).le
        rw [Nat.floor_eq_iff hnn, popProp_v2_eq]; norm_num; constructor <;> linarith
      have hfl2 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2⌋₊ = 6 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 2 :=
          mul_nonneg (by positivity) (popProp_pos hv 2).le
        rw [Nat.floor_eq_iff hnn, popProp_v2_eq]; norm_num; constructor <;> linarith
      have hfl3 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 3⌋₊ ≤ 5 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 3 :=
          mul_nonneg (by positivity) (popProp_pos hv 3).le
        rw [← Nat.lt_succ_iff, Nat.floor_lt hnn, popProp_v2_eq]; norm_num; linarith
      have hfl4 : ⌊((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4⌋₊ = 4 := by
        have hnn : 0 ≤ ((K : ℝ) + (α : ℝ)) * popProp quotatoneCounterVec2 4 :=
          mul_nonneg (by positivity) (popProp_pos hv 4).le
        rw [Nat.floor_eq_iff hnn, popProp_v2_eq]; norm_num; constructor <;> linarith
      rw [lowerDeficitSum_eq_sum_univ, Fin.sum_univ_five, hfl0, hfl1, hfl2, hfl4]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
          omega
  omega

/-- On `quotatoneCounterVec2` at house size `175`, the quotatone method for `stationaryRule s`
(`s ∈ [0, 1 / 2]`) or `hillHuntingtonRule` returns uniquely `![80, 80, 5, 5, 5]`. -/
theorem quota2_eq_175 {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule) :
    quotatoneMethod f ![57535, 56825, 4027, 3318, 3295] 175 = {![80, 80, 5, 5, 5]} := by
  rw [← quotatoneCounterVec2_def]
  have hv := quotatoneCounterVec2_pos
  refine quotatone_eq_singleton_of_forall_eq (limit2Rule_nonneg hf) (by decide) hv
    175 ![80, 80, 5, 5, 5] ?_
  intro h hh
  rw [mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  have h174_2 : seq 174 2 = 5 := by
    have hle := (limit2 hf ((mem_quotatoneMethod_iff _ _ _ _).mpr ⟨seq, hseq, rfl⟩)).2
      (by decide : 174 ≤ 175)
    have hge : 5 ≤ seq 174 2 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 2)
      rw [Nat.le_floor_iff (quota_nonneg hv 174 2), quota_def, popProp_v2_eq]; norm_num
    omega
  have h174_0ge : 80 ≤ seq 174 0 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 0)
    rw [Nat.le_floor_iff (quota_nonneg hv 174 0), quota_def, popProp_v2_eq]; norm_num
  have h174_1ge : 79 ≤ seq 174 1 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 1)
    rw [Nat.le_floor_iff (quota_nonneg hv 174 1), quota_def, popProp_v2_eq]; norm_num
  have h174_3ge : 4 ≤ seq 174 3 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 3)
    rw [Nat.le_floor_iff (quota_nonneg hv 174 3), quota_def, popProp_v2_eq]; norm_num
  have h174_4ge : 4 ≤ seq 174 4 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 174 4)
    rw [Nat.le_floor_iff (quota_nonneg hv 174 4), quota_def, popProp_v2_eq]; norm_num
  have h174_0le : seq 174 0 ≤ 81 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 174 0) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h174_1le : seq 174 1 ≤ 80 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 174 1) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h174_3le : seq 174 3 ≤ 5 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 174 3) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h174_4le : seq 174 4 ≤ 5 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 174 4) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h174_4le3 : seq 174 4 ≤ seq 174 3 := by
    by_cases h5 : seq 174 4 = 5
    · have h35 := v2_seq_four_le_three (H := 174) (m := 4) hf hseq (by decide) (by omega)
      omega
    · have h4eq4 : seq 174 4 = 4 := by omega
      omega
  have h173_0le : seq 173 0 ≤ 80 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 173 0) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h173_1le : seq 173 1 ≤ 79 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 173 1) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have hnot_both : ¬(seq 174 0 = 81 ∧ seq 174 1 = 80) := by
    rintro ⟨h0, h1⟩
    obtain ⟨i, _, _, hupd⟩ := hseq.2 173
    fin_cases i
    · have := congrFun hupd 1; rw [Function.update_of_ne (by decide)] at this
      change seq 174 1 = seq 173 1 at this; omega
    · have := congrFun hupd 0; rw [Function.update_of_ne (by decide)] at this
      change seq 174 0 = seq 173 0 at this; omega
    · have := congrFun hupd 0; rw [Function.update_of_ne (by decide)] at this
      change seq 174 0 = seq 173 0 at this; omega
    · have := congrFun hupd 0; rw [Function.update_of_ne (by decide)] at this
      change seq 174 0 = seq 173 0 at this; omega
    · have := congrFun hupd 0; rw [Function.update_of_ne (by decide)] at this
      change seq 174 0 = seq 173 0 at this; omega
  have hsum174 := sum_eq_of_isQuotatoneSeq hseq 174
  rw [Fin.sum_univ_five, h174_2] at hsum174
  have hcases174 : seq 174 = ![80, 79, 5, 5, 5] ∨ seq 174 = ![80, 80, 5, 5, 4] ∨
      seq 174 = ![81, 79, 5, 5, 4] := by
    have hsum_rem : seq 174 0 + seq 174 1 + seq 174 3 + seq 174 4 = 169 := by omega
    by_cases h4eq5 : seq 174 4 = 5
    · have h3eq5 : seq 174 3 = 5 := by omega
      have h0eq80 : seq 174 0 = 80 := by omega
      have h1eq79 : seq 174 1 = 79 := by omega
      left; ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
    · have h4eq4 : seq 174 4 = 4 := by omega
      by_cases h3eq5 : seq 174 3 = 5
      · by_cases h0eq80 : seq 174 0 = 80
        · have h1eq80 : seq 174 1 = 80 := by omega
          right; left; ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
        · have h0eq81 : seq 174 0 = 81 := by omega
          have h1eq79 : seq 174 1 = 79 := by omega
          right; right; ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
      · exfalso
        have h3eq4 : seq 174 3 = 4 := by omega
        have h0eq81 : seq 174 0 = 81 := by omega
        have h1eq80 : seq 174 1 = 80 := by omega
        exact hnot_both ⟨h0eq81, h1eq80⟩
  rcases hcases174 with h174_a | h174_b | h174_c
  · have hstep : seq 175 = Function.update (seq 174) 1 (seq 174 1 + 1) := by
      refine step_winner_eq hseq fun j hj ↦ ?_
      have h1_elig : (1 : Fin 5) ∈ eligibleSet quotatoneCounterVec2 174 (seq 174) := by
        rw [mem_eligibleSet_iff, h174_a, v2_174_lowerEligibleSet_eq,
          mem_lowerLookaheadSet_iff, mem_upperEligibleSet_iff]
        refine ⟨?_, ?_⟩
        · have hfl1 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 1⌋₊ = 80 := by
            rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
          rw [hfl1]; norm_num
        · rw [popProp_v2_eq]; norm_num
      fin_cases j <;> dsimp only at hj ⊢
      · right
        refine ⟨1, h1_elig, ?_⟩
        rw [h174_a]
        refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
          (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
          norm_num [quotatoneCounterVec2_def]
      · exact absurd rfl hj
      · left
        rw [mem_eligibleSet_iff, h174_a, v2_174_lowerEligibleSet_eq, mem_lowerLookaheadSet_iff]
        have hfl2 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 2⌋₊ = 5 := by
          rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
        simp only [Fin.reduceFinMk, hfl2]; norm_num
      · left
        rw [mem_eligibleSet_iff, h174_a, v2_174_lowerEligibleSet_eq, mem_lowerLookaheadSet_iff]
        have hfl3 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 3⌋₊ = 4 := by
          rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
        simp only [Fin.reduceFinMk, hfl3]; norm_num
      · left
        rw [mem_eligibleSet_iff, h174_a, v2_174_lowerEligibleSet_eq, mem_lowerLookaheadSet_iff]
        have hfl4 : ⌊(((174 : ℕ) : ℝ) + (2 : ℕ)) * popProp quotatoneCounterVec2 4⌋₊ = 4 := by
          rw [popProp_v2_eq, Nat.floor_eq_iff (by norm_num)]; norm_num
        simp only [Fin.reduceFinMk, hfl4]; norm_num
    rw [hstep, h174_a]
    ext i; fin_cases i <;> rfl
  · have hL : lowerEligibleSet quotatoneCounterVec2 174 (seq 174) = Finset.univ := by
      rw [h174_b]
      exact lowerEligibleSet_eq_univ_v2_173_174 (Or.inr ⟨rfl, rfl⟩)
    have h4_elig : (4 : Fin 5) ∈ eligibleSet quotatoneCounterVec2 174 (seq 174) := by
      rw [mem_eligibleSet_iff, hL, mem_upperEligibleSet_iff, h174_b]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [popProp_v2_eq]; norm_num
    have hstep : seq 175 = Function.update (seq 174) 4 (seq 174 4 + 1) := by
      refine step_winner_eq hseq fun j hj ↦ ?_
      fin_cases j <;> dsimp only at hj ⊢
      · right; refine ⟨4, h4_elig, ?_⟩; rw [h174_b]
        refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
          (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
          norm_num [quotatoneCounterVec2_def]
      · left; rw [mem_eligibleSet_iff, h174_b, mem_upperEligibleSet_iff, popProp_v2_eq]; norm_num
      · right; refine ⟨4, h4_elig, ?_⟩; rw [h174_b]
        refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
          (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
          norm_num [quotatoneCounterVec2_def]
      · left; rw [mem_eligibleSet_iff, h174_b, mem_upperEligibleSet_iff, popProp_v2_eq]; norm_num
      · exact absurd rfl hj
    rw [hstep, h174_b]
    ext i; fin_cases i <;> rfl
  · exfalso
    obtain ⟨i, hi_elig, hmax, hupd⟩ := hseq.2 173
    have h173_eq : seq 173 = ![80, 79, 5, 5, 4] := by
      have hi0 : i = 0 := by
        by_contra hne0
        have h0_eq := congrFun hupd 0
        rw [Function.update_of_ne (Ne.symm hne0), h174_c] at h0_eq
        norm_num at h0_eq
        omega
      subst hi0
      have h0' := congrFun hupd 0
      rw [Function.update_self, h174_c] at h0'
      ext k
      fin_cases k <;> dsimp only
      · change 81 = seq 173 0 + 1 at h0'; change seq 173 0 = 80; omega
      · have hk := congrFun hupd 1; rw [Function.update_of_ne (by decide), h174_c] at hk
        norm_num at hk ⊢; omega
      · have hk := congrFun hupd 2; rw [Function.update_of_ne (by decide), h174_c] at hk
        norm_num at hk ⊢; omega
      · have hk := congrFun hupd 3; rw [Function.update_of_ne (by decide), h174_c] at hk
        norm_num at hk ⊢; omega
      · have hk := congrFun hupd 4; rw [Function.update_of_ne (by decide), h174_c] at hk
        norm_num at hk ⊢; omega
    have hL : lowerEligibleSet quotatoneCounterVec2 173 (seq 173) = Finset.univ := by
      rw [h173_eq]
      exact lowerEligibleSet_eq_univ_v2_173_174 (Or.inl ⟨rfl, rfl⟩)
    have h4_elig : (4 : Fin 5) ∈ eligibleSet quotatoneCounterVec2 173 (seq 173) := by
      rw [mem_eligibleSet_iff, hL, mem_upperEligibleSet_iff, h173_eq]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [popProp_v2_eq]; norm_num
    have h0_chosen : seq 173 0 < seq 174 0 := by rw [h173_eq, h174_c]; decide
    have hi0 : i = 0 := by
      by_contra hne0
      rw [hupd, Function.update_of_ne (Ne.symm hne0)] at h0_chosen
      exact lt_irrefl _ h0_chosen
    subst hi0
    have hpri := hmax 4 h4_elig
    have hlt : quotatoneCounterVec2 0 * f (seq 173 4) <
        quotatoneCounterVec2 4 * f (seq 173 0) := by
      rw [h173_eq]
      refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
        (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
        norm_num [quotatoneCounterVec2_def]
    linarith

/-- On `quotatoneCounterVec2` at house size `140`, the quotatone method for `stationaryRule s`
(`s ∈ [0, 1 / 2]`) or `hillHuntingtonRule` returns uniquely `![64, 63, 5, 4, 4]`. -/
theorem quota2_eq_140 {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule) :
    quotatoneMethod f ![57535, 56825, 4027, 3318, 3295] 140 = {![64, 63, 5, 4, 4]} := by
  rw [← quotatoneCounterVec2_def]
  have hv := quotatoneCounterVec2_pos
  refine quotatone_eq_singleton_of_forall_eq (limit2Rule_nonneg hf) (by decide) hv
    140 ![64, 63, 5, 4, 4] ?_
  intro h hh
  rw [mem_quotatoneMethod_iff] at hh
  obtain ⟨seq, hseq, rfl⟩ := hh
  have hm := isHouseMonotoneSeq_of_isQuotatoneSeq hseq
  have h137_2 : seq 137 2 = 4 := by
    have hle := (limit2 hf ((mem_quotatoneMethod_iff _ _ _ _).mpr ⟨seq, hseq, rfl⟩)).1
      (by decide : 137 ≤ 137)
    have hge : 4 ≤ seq 137 2 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 137 2)
      rw [Nat.le_floor_iff (quota_nonneg hv 137 2), quota_def, popProp_v2_eq]; norm_num
    omega
  have h137_0ge : 63 ≤ seq 137 0 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 137 0)
    rw [Nat.le_floor_iff (quota_nonneg hv 137 0), quota_def, popProp_v2_eq]; norm_num
  have h137_1ge : 62 ≤ seq 137 1 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 137 1)
    rw [Nat.le_floor_iff (quota_nonneg hv 137 1), quota_def, popProp_v2_eq]; norm_num
  have h137_3ge : 3 ≤ seq 137 3 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 137 3)
    rw [Nat.le_floor_iff (quota_nonneg hv 137 3), quota_def, popProp_v2_eq]; norm_num
  have h137_4ge : 3 ≤ seq 137 4 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 137 4)
    rw [Nat.le_floor_iff (quota_nonneg hv 137 4), quota_def, popProp_v2_eq]; norm_num
  have h137_0le : seq 137 0 ≤ 64 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 137 0) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h137_1le : seq 137 1 ≤ 63 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 137 1) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h137_3le : seq 137 3 ≤ 4 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 137 3) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h137_4le : seq 137 4 ≤ 4 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 137 4) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h137_4le3 : seq 137 4 ≤ seq 137 3 := by
    by_cases h4 : seq 137 4 = 4
    · have h34 := v2_seq_four_le_three (H := 137) (m := 3) hf hseq (by decide) (by omega)
      omega
    · omega
  have h137_0ne64 : seq 137 0 ≠ 64 := by
    intro h0_64
    have h136_0le : seq 136 0 ≤ 63 := by
      refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 136 0) (Nat.ceil_le.mpr ?_)
      rw [quota_def, popProp_v2_eq]; norm_num
    have h136_1le : seq 136 1 ≤ 62 := by
      refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 136 1) (Nat.ceil_le.mpr ?_)
      rw [quota_def, popProp_v2_eq]; norm_num
    obtain ⟨i, hi_elig, hmax, hupd⟩ := hseq.2 136
    have hi0 : i = 0 := by
      by_contra hne0
      have h0 := congrFun hupd 0
      rw [Function.update_of_ne (Ne.symm hne0), h0_64] at h0
      omega
    subst hi0
    have h137_1 : seq 137 1 ≤ 62 := by
      have h1 := congrFun hupd 1
      rw [Function.update_of_ne (by decide)] at h1
      change seq 137 1 = seq 136 1 at h1
      omega
    have hsum137 := sum_eq_of_isQuotatoneSeq hseq 137
    rw [Fin.sum_univ_five, h0_64, h137_2] at hsum137
    have h137_3 : seq 137 3 = 4 := by omega
    have h137_4 : seq 137 4 = 3 := by omega
    have h136_eq : seq 136 = ![63, 62, 4, 4, 3] := by
      ext k
      have hk0 := congrFun hupd 0
      fin_cases k <;> dsimp only
      · rw [Function.update_self, h0_64] at hk0; norm_num at hk0 ⊢; omega
      · have hk := congrFun hupd 1; rw [Function.update_of_ne (by decide)] at hk
        change seq 137 1 = seq 136 1 at hk; norm_num; omega
      · have hk := congrFun hupd 2; rw [Function.update_of_ne (by decide)] at hk
        change seq 137 2 = seq 136 2 at hk; norm_num; omega
      · have hk := congrFun hupd 3; rw [Function.update_of_ne (by decide)] at hk
        change seq 137 3 = seq 136 3 at hk; norm_num; omega
      · have hk := congrFun hupd 4; rw [Function.update_of_ne (by decide)] at hk
        change seq 137 4 = seq 136 4 at hk; norm_num; omega
    have hL : lowerEligibleSet quotatoneCounterVec2 136 (seq 136) = Finset.univ := by
      rw [h136_eq]
      exact lowerEligibleSet_eq_univ_v2_136_139 (Or.inl ⟨rfl, rfl⟩)
    have h4_elig : (4 : Fin 5) ∈ eligibleSet quotatoneCounterVec2 136 (seq 136) := by
      rw [mem_eligibleSet_iff, hL, mem_upperEligibleSet_iff, h136_eq]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [popProp_v2_eq]; norm_num
    have hpri := hmax 4 h4_elig
    have hlt : quotatoneCounterVec2 0 * f (seq 136 4) <
        quotatoneCounterVec2 4 * f (seq 136 0) := by
      rw [h136_eq]
      refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
        (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
        norm_num [quotatoneCounterVec2_def]
    linarith
  have h137_0 : seq 137 0 = 63 := by omega
  have hsum137 := sum_eq_of_isQuotatoneSeq hseq 137
  rw [Fin.sum_univ_five, h137_0, h137_2] at hsum137
  have h137_cases : seq 137 = ![63, 63, 4, 4, 3] ∨ seq 137 = ![63, 62, 4, 4, 4] := by
    by_cases h4eq3 : seq 137 4 = 3
    · have h3eq4 : seq 137 3 = 4 := by omega
      have h1eq63 : seq 137 1 = 63 := by omega
      left; ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
    · have h4eq4 : seq 137 4 = 4 := by omega
      have h3eq4 : seq 137 3 = 4 := by omega
      have h1eq62 : seq 137 1 = 62 := by omega
      right; ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
  have h138_lb : 63 ≤ seq 138 0 ∧ 62 ≤ seq 138 1 ∧ 4 ≤ seq 138 2 ∧
      4 ≤ seq 138 3 ∧ 4 ≤ seq 138 4 := by
    rcases h137_cases with h137_a | h137_b
    · have hL : lowerEligibleSet quotatoneCounterVec2 137 (seq 137) = Finset.univ := by
        rw [h137_a]
        exact lowerEligibleSet_eq_univ_v2_136_139 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h4_elig : (4 : Fin 5) ∈ eligibleSet quotatoneCounterVec2 137 (seq 137) := by
        rw [mem_eligibleSet_iff, hL, mem_upperEligibleSet_iff, h137_a]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [popProp_v2_eq]; norm_num
      have hstep : seq 138 = Function.update (seq 137) 4 (seq 137 4 + 1) := by
        refine step_winner_eq hseq fun j hj ↦ ?_
        fin_cases j <;> dsimp only at hj ⊢
        · right; refine ⟨4, h4_elig, ?_⟩; rw [h137_a]
          refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
            (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
            norm_num [quotatoneCounterVec2_def]
        · left; rw [mem_eligibleSet_iff, h137_a, mem_upperEligibleSet_iff, popProp_v2_eq]
          norm_num
        · right; refine ⟨4, h4_elig, ?_⟩; rw [h137_a]
          refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
            (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
            norm_num [quotatoneCounterVec2_def]
        · left; rw [mem_eligibleSet_iff, h137_a, mem_upperEligibleSet_iff, popProp_v2_eq]
          norm_num
        · exact absurd rfl hj
      rw [hstep, h137_a]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        exact le_trans (by rw [h137_b]; decide) (mono_of_isHouseMonotoneSeq hm (by decide) _)
  have h140_0ge : 64 ≤ seq 140 0 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 140 0)
    rw [Nat.le_floor_iff (quota_nonneg hv 140 0), quota_def, popProp_v2_eq]; norm_num
  have h140_1ge : 63 ≤ seq 140 1 := by
    refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 140 1)
    rw [Nat.le_floor_iff (quota_nonneg hv 140 1), quota_def, popProp_v2_eq]; norm_num
  have h140_2ge : 4 ≤ seq 140 2 := le_trans h138_lb.2.2.1 (mono_of_isHouseMonotoneSeq hm
    (by decide) 2)
  have h140_3ge : 4 ≤ seq 140 3 := le_trans h138_lb.2.2.2.1 (mono_of_isHouseMonotoneSeq hm
    (by decide) 3)
  have h140_4ge : 4 ≤ seq 140 4 := le_trans h138_lb.2.2.2.2 (mono_of_isHouseMonotoneSeq hm
    (by decide) 4)
  have h140_3le : seq 140 3 ≤ 4 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 140 3) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h140_4le : seq 140 4 ≤ 4 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 140 4) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have h140_3 : seq 140 3 = 4 := by omega
  have h140_4 : seq 140 4 = 4 := by omega
  have h140_2le : seq 140 2 ≤ 5 := by
    refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 140 2) (Nat.ceil_le.mpr ?_)
    rw [quota_def, popProp_v2_eq]; norm_num
  have hsum140 := sum_eq_of_isQuotatoneSeq hseq 140
  rw [Fin.sum_univ_five, h140_3, h140_4] at hsum140
  by_cases h140_2eq5 : seq 140 2 = 5
  · ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
  · exfalso
    have h140_2eq4 : seq 140 2 = 4 := by omega
    have h139_2eq4 : seq 139 2 = 4 := by
      have := mono_of_isHouseMonotoneSeq hm (by decide : 139 ≤ 140) 2
      have := mono_of_isHouseMonotoneSeq hm (by decide : 138 ≤ 139) 2
      omega
    have h139_3eq4 : seq 139 3 = 4 := by
      have := mono_of_isHouseMonotoneSeq hm (by decide : 139 ≤ 140) 3
      have := mono_of_isHouseMonotoneSeq hm (by decide : 138 ≤ 139) 3
      omega
    have h139_4eq4 : seq 139 4 = 4 := by
      have := mono_of_isHouseMonotoneSeq hm (by decide : 139 ≤ 140) 4
      have := mono_of_isHouseMonotoneSeq hm (by decide : 138 ≤ 139) 4
      omega
    have h139_0ge : 63 ≤ seq 139 0 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 139 0)
      rw [Nat.le_floor_iff (quota_nonneg hv 139 0), quota_def, popProp_v2_eq]; norm_num
    have h139_1ge : 63 ≤ seq 139 1 := by
      refine le_trans ?_ (floor_le_of_isQuotatoneSeq (by decide) hv hseq 139 1)
      rw [Nat.le_floor_iff (quota_nonneg hv 139 1), quota_def, popProp_v2_eq]; norm_num
    have hsum139 := sum_eq_of_isQuotatoneSeq hseq 139
    rw [Fin.sum_univ_five, h139_2eq4, h139_3eq4, h139_4eq4] at hsum139
    by_cases h139_0eq64 : seq 139 0 = 64
    · have h139_1eq63 : seq 139 1 = 63 := by omega
      have h139_eq : seq 139 = ![64, 63, 4, 4, 4] := by
        ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
      have hL : lowerEligibleSet quotatoneCounterVec2 139 (seq 139) = Finset.univ := by
        rw [h139_eq]
        exact lowerEligibleSet_eq_univ_v2_136_139 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      have h2_elig : (2 : Fin 5) ∈ eligibleSet quotatoneCounterVec2 139 (seq 139) := by
        rw [mem_eligibleSet_iff, hL, mem_upperEligibleSet_iff, h139_eq]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [popProp_v2_eq]; norm_num
      obtain ⟨i, _, hmax, hupd⟩ := hseq.2 139
      have h2_stay : seq 140 2 = seq 139 2 := by rw [h140_2eq4, h139_2eq4]
      have hi_ne2 : i ≠ 2 := by
        rintro rfl
        have := congrFun hupd 2; rw [Function.update_self] at this
        change seq 140 2 = seq 139 2 + 1 at this; omega
      have hi01 : i = 0 ∨ i = 1 := by
        fin_cases i <;> dsimp only
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hi_ne2
        · have := congrFun hupd 3; simp only [Fin.reduceFinMk] at this
          rw [Function.update_self] at this
          change seq 140 3 = seq 139 3 + 1 at this; omega
        · have := congrFun hupd 4; simp only [Fin.reduceFinMk] at this
          rw [Function.update_self] at this
          change seq 140 4 = seq 139 4 + 1 at this; omega
      have hpri := hmax 2 h2_elig
      rcases hi01 with rfl | rfl
      · have hlt : quotatoneCounterVec2 0 * f (seq 139 2) <
            quotatoneCounterVec2 2 * f (seq 139 0) := by
          rw [h139_eq]
          refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
            (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
            norm_num [quotatoneCounterVec2_def]
        linarith
      · have hlt : quotatoneCounterVec2 1 * f (seq 139 2) <
            quotatoneCounterVec2 2 * f (seq 139 1) := by
          rw [h139_eq]
          refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
            (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
            norm_num [quotatoneCounterVec2_def]
        linarith
    · have h139_0eq63 : seq 139 0 = 63 := by omega
      have h139_1eq64 : seq 139 1 = 64 := by omega
      have h138_1le : seq 138 1 ≤ 63 := by
        refine le_trans (le_ceil_of_isQuotatoneSeq (by decide) hv hseq 138 1) (Nat.ceil_le.mpr ?_)
        rw [quota_def, popProp_v2_eq]; norm_num
      have h138_2eq4 : seq 138 2 = 4 := by
        have := mono_of_isHouseMonotoneSeq hm (by decide : 138 ≤ 139) 2; omega
      have h138_3eq4 : seq 138 3 = 4 := by
        have := mono_of_isHouseMonotoneSeq hm (by decide : 138 ≤ 139) 3; omega
      have h138_4eq4 : seq 138 4 = 4 := by
        have := mono_of_isHouseMonotoneSeq hm (by decide : 138 ≤ 139) 4; omega
      have hsum138 := sum_eq_of_isQuotatoneSeq hseq 138
      rw [Fin.sum_univ_five, h138_2eq4, h138_3eq4, h138_4eq4] at hsum138
      have h138_0le : seq 138 0 ≤ 63 := by
        have := mono_of_isHouseMonotoneSeq hm (by decide : 138 ≤ 139) 0; omega
      have h138_eq : seq 138 = ![63, 63, 4, 4, 4] := by
        ext i; fin_cases i <;> dsimp only <;> norm_num <;> omega
      have hL : lowerEligibleSet quotatoneCounterVec2 138 (seq 138) = Finset.univ := by
        rw [h138_eq]
        exact lowerEligibleSet_eq_univ_v2_136_139 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have h2_elig : (2 : Fin 5) ∈ eligibleSet quotatoneCounterVec2 138 (seq 138) := by
        rw [mem_eligibleSet_iff, hL, mem_upperEligibleSet_iff, h138_eq]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [popProp_v2_eq]; norm_num
      obtain ⟨i, _, hmax, hupd⟩ := hseq.2 138
      have hi1 : i = 1 := by
        by_contra hne1
        have := congrFun hupd 1; rw [Function.update_of_ne (Ne.symm hne1), h138_eq] at this
        norm_num at this; change seq 139 1 = 63 at this; omega
      subst hi1
      have hpri := hmax 2 h2_elig
      have hlt : quotatoneCounterVec2 1 * f (seq 138 2) <
          quotatoneCounterVec2 2 * f (seq 138 1) := by
        rw [h138_eq]
        refine limit2Rule_priority_lt hf (by norm_num [quotatoneCounterVec2_def])
          (by norm_num [quotatoneCounterVec2_def]) ?_ ?_ ?_ <;>
          norm_num [quotatoneCounterVec2_def]
      linarith

/-- Quotatone methods associated with `stationaryRule s` (`s ∈ [0, 1 / 2]`) or
`hillHuntingtonRule` are not proportionally consistent. -/
theorem quota2_not_isPropConsistent {f : ℕ → ℝ}
    (hf : (∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), f = stationaryRule s) ∨ f = hillHuntingtonRule) :
    ¬ IsPropConsistent (quotatoneMethod f) := by
  intro hpc
  rw [isPropConsistent_def] at hpc
  have h175 : ![80, 80, 5, 5, 5] ∈ quotatoneMethod f quotatoneCounterVec2 175 := by
    rw [quotatoneCounterVec2_def, quota2_eq_175 hf]
    exact Set.mem_singleton _
  have h140 : ![64, 64, 4, 4, 4] ∈ quotatoneMethod f quotatoneCounterVec2 140 := by
    refine hpc quotatoneCounterVec2 175 ![80, 80, 5, 5, 5] (by decide) quotatoneCounterVec2_pos
      quotatoneCounterVec2_antitone (by decide) h175 (4 / 5) 140 ![64, 64, 4, 4, 4]
      (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num
  rw [quotatoneCounterVec2_def, quota2_eq_140 hf, Set.mem_singleton_iff] at h140
  have h1 := congrFun h140 1
  norm_num at h1

/-- For `s ∈ [0, 1 / 2]`, the quotatone method for `stationaryRule s` on `quotatoneCounterVec2`
at house size `175` returns uniquely `![80, 80, 5, 5, 5]`. -/
theorem quota2_eq_175_stationary {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    quotatoneMethod (stationaryRule s) ![57535, 56825, 4027, 3318, 3295] 175 =
      {![80, 80, 5, 5, 5]} :=
  quota2_eq_175 (Or.inl ⟨s, hs, rfl⟩)

/-- For `s ∈ [0, 1 / 2]`, the quotatone method for `stationaryRule s` on `quotatoneCounterVec2`
at house size `140` returns uniquely `![64, 63, 5, 4, 4]`. -/
theorem quota2_eq_140_stationary {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    quotatoneMethod (stationaryRule s) ![57535, 56825, 4027, 3318, 3295] 140 =
      {![64, 63, 5, 4, 4]} :=
  quota2_eq_140 (Or.inl ⟨s, hs, rfl⟩)

/-- For `s ∈ [0, 1 / 2]`, the quotatone method associated with `stationaryRule s` is not
proportionally consistent. -/
theorem quota2_not_isPropConsistent_stationary {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ¬ IsPropConsistent (quotatoneMethod (stationaryRule s)) :=
  quota2_not_isPropConsistent (Or.inl ⟨s, hs, rfl⟩)

/-- The quotatone method for `hillHuntingtonRule` on `quotatoneCounterVec2` at house size `175`
returns uniquely `![80, 80, 5, 5, 5]`. -/
theorem quota2_eq_175_hillHuntington :
    quotatoneMethod hillHuntingtonRule ![57535, 56825, 4027, 3318, 3295] 175 =
      {![80, 80, 5, 5, 5]} :=
  quota2_eq_175 (Or.inr rfl)

/-- The quotatone method for `hillHuntingtonRule` on `quotatoneCounterVec2` at house size `140`
returns uniquely `![64, 63, 5, 4, 4]`. -/
theorem quota2_eq_140_hillHuntington :
    quotatoneMethod hillHuntingtonRule ![57535, 56825, 4027, 3318, 3295] 140 =
      {![64, 63, 5, 4, 4]} :=
  quota2_eq_140 (Or.inr rfl)

/-- The quotatone method associated with `hillHuntingtonRule` is not proportionally consistent. -/
theorem quota2_not_isPropConsistent_hillHuntington :
    ¬ IsPropConsistent (quotatoneMethod hillHuntingtonRule) :=
  quota2_not_isPropConsistent (Or.inr rfl)

end Papers.arxiv_2311_06969
