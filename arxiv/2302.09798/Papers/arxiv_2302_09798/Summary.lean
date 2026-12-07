module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v1,
   https://arxiv.org/abs/2302.09798v1, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.CodeN5
public import Papers.arxiv_2302_09798.CodeNp4
public import Papers.arxiv_2302_09798.GeneralInsertions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 5 Summary Theorem and Table 1 Optimal Redundancy Regimes

This module assembles the Section 5 asymptotic optimal redundancy bounds for `N ∈ {5, 6}`
(`L1059–1060`), the unlabelled five-regime summary theorem (`RC_2insertion.tex:1064–1077`), and
the Table 1 (`\label{tb_comparison}`) `2`-insertion reconstruction code summary for all `n ≥ 4`
and `N ≥ 1`, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.09798».optimalInsertionRedundancy_n5_n6_lower`: `log₂ n - log₂ 6 ≤ ρ(n, 2, N)`
  for `4 ≤ n` and `1 ≤ N ≤ 6` (`L1059–1060`).
* `Papers.«arxiv-2302.09798».optimalInsertionRedundancy_n5_n6_asymptotic`: tight
  `log₂ n + O(log₂ log₂ n)` upper and lower bounds for `4 ≤ n` and `N ∈ {5, 6}` (`L1069`).
* `Papers.«arxiv-2302.09798».thm_section5_summary`, `table1_twoInsertion_summary`: complete
  five-regime asymptotic classification of `Set.optimalInsertionRedundancy (ZMod 2) n 2 N` for all
  `N ≥ 1` (`L1064–1077`, `\label{tb_comparison}`).

## Source correspondence

* `RC_2insertion.tex`: L100–129 (`\label{tb_comparison}`),
  L1059–1060, L1064–1077.
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Asymptotic bounds for `N ∈ {5, 6}` (`L1059–1060`, `L1069`) -/

/-- Lower bound `log₂ n - log₂ 6 ≤ ρ(n, 2, N)` (`L1059–1060`) for `4 ≤ n` and `1 ≤ N ≤ 6`. -/
theorem optimalInsertionRedundancy_n5_n6_lower {n N : ℕ} (hn : 4 ≤ n) (hN1 : 1 ≤ N)
    (hN6 : N ≤ 6) :
    Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N :=
  (prop_summary1_1_to_6 hn hN1 hN6).1

/-- Explicit `log₂ n + 14 * log₂ log₂ n + O(1)` optimal redundancy bounds for `4 ≤ n` and
`N ∈ {5, 6}` (`L1069`). -/
theorem optimalInsertionRedundancy_n5_n6_asymptotic {n N : ℕ} (hn : 4 ≤ n)
    (hN : N = 5 ∨ N = 6) :
    Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
        Real.logb 2 (n : ℝ) + 14 * Real.logb 2 (Real.logb 2 (n : ℝ)) +
          (20 + 2 * Real.logb 2 3 + 14 * Real.logb 2 25) := by
  refine ⟨optimalInsertionRedundancy_n5_n6_lower hn (by omega) (by omega), ?_⟩
  have hant : Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
      Set.optimalInsertionRedundancy (ZMod 2) n 2 5 :=
    Set.optimalInsertionRedundancy_antitone (ZMod 2) n 2 (by omega)
  have h5 := rmk_extension_redundancy (by omega : 1 ≤ n)
  dsimp only at h5
  have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast (by omega : 0 < n))]
    have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (by omega : Nat.clog 2 n - 1 < Nat.clog 2 n)
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.clog_pos (by decide) (by omega)), Nat.cast_one]
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by linarith
  have hlogn_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h4 : Real.logb 2 (4 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    have h4_eq : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    linarith
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hnp1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hlog_np1 : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (by omega : 0 < n + 1)) hnp1_le
    rw [Real.logb_mul (by norm_num) (by exact_mod_cast (by omega : n ≠ 0)),
      Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hm_le : 7 * ((Nat.clog 2 n + 4 : ℕ) : ℝ) + 1 ≤ 25 * Real.logb 2 (n : ℝ) := by
    push_cast
    linarith
  have hm_pos : (0 : ℝ) < 7 * ((Nat.clog 2 n + 4 : ℕ) : ℝ) + 1 := by positivity
  have hlog_m : Real.logb 2 (7 * ((Nat.clog 2 n + 4 : ℕ) : ℝ) + 1) ≤
      Real.logb 2 25 + Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm_pos hm_le
    rw [Real.logb_mul (by norm_num) hlogn_pos.ne'] at h1
    exact h1
  linarith

/-! ### 2. Section 5 summary theorem (`L1064–1077`) and Table 1 (`\label{tb_comparison}`) -/

/-- Unlabelled Section 5 Summary Theorem (`RC_2insertion.tex:1064–1077`) and Table 1
`\label{tb_comparison}` (`2`-IRC column): complete five-regime asymptotic characterization of
`Set.optimalInsertionRedundancy (ZMod 2) n 2 N` for `4 ≤ n`:
1. `1 ≤ N ≤ 4`: `Θ(log₂ n)` (`log₂ n - log₂ 6 ≤ ρ ≤ 7 log₂ n + log₂ 12`).
2. `N ∈ {5, 6}`: `log₂ n + O(log₂ log₂ n)` (`log₂ n - log₂ 6 ≤ ρ ≤ log₂ n + 14 log₂ log₂ n + C`).
3. `6 < N ≤ n + 3`: `log₂ n + Θ(1)` (`log₂ n - log₂ 6 ≤ ρ ≤ log₂(n + 1)`).
4. `n + 4 ≤ N ≤ 2 * n + 4`: `log₂ log₂ n + Θ(1)`
   (`log₂(max 1 (⌊log₂ n⌋ / 4)) - 1 ≤ ρ` for `16 ≤ n`, and `ρ ≤ log₂(3 log₂ n + 16) + 2`).
5. `2 * n + 4 < N`: `ρ = 0`. -/
theorem thm_section5_summary (n N : ℕ) :
    (4 ≤ n → 1 ≤ N → N ≤ 4 →
      Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
          7 * Real.logb 2 (n : ℝ) + Real.logb 2 12) ∧
    (4 ≤ n → (N = 5 ∨ N = 6) →
      Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
          Real.logb 2 (n : ℝ) + 14 * Real.logb 2 (Real.logb 2 (n : ℝ)) +
            (20 + 2 * Real.logb 2 3 + 14 * Real.logb 2 25)) ∧
    (4 ≤ n → 6 < N → N ≤ n + 3 →
      Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤ Real.logb 2 ((n : ℝ) + 1)) ∧
    (4 ≤ n → n + 4 ≤ N → N ≤ 2 * n + 4 →
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
          Real.logb 2 (3 * Real.logb 2 (n : ℝ) + 16) + 2 ∧
        (16 ≤ n →
          Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
            Set.optimalInsertionRedundancy (ZMod 2) n 2 N)) ∧
    (2 * n + 4 < N → Set.optimalInsertionRedundancy (ZMod 2) n 2 N = 0) := by
  refine ⟨fun hn hN1 hN4 ↦ prop_summary1_1_to_6 hn hN1 (by omega),
    fun hn hN ↦ optimalInsertionRedundancy_n5_n6_asymptotic hn hN,
    fun hn hN1 hN2 ↦ ⟨(prop_summary1_7_to_np3 hn hN1 hN2).2.1,
      (prop_summary1_7_to_np3 hn hN1 hN2).2.2⟩,
    fun hn hN1 hN2 ↦ ?_,
    fun hN ↦ prop_summary1_gt_2np4 n hN⟩
  rcases show N = n + 4 ∨ N = n + 5 ∨ n + 5 < N by omega with rfl | rfl | hgt
  · exact optimalInsertionRedundancy_np4_np5_asymptotic hn (Or.inl rfl)
  · exact optimalInsertionRedundancy_np4_np5_asymptotic hn (Or.inr rfl)
  · obtain ⟨_, hup, hlo⟩ := prop_summary1_n5_to_2np4 hn hgt hN2
    have hlogn_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h4 : Real.logb 2 (4 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      have h4_eq : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      linarith
    have hmax : (max n 2 : ℝ) = (n : ℝ) := max_eq_left (by exact_mod_cast (by omega : 2 ≤ n))
    have hmono : Real.logb 2 (Real.logb 2 (max n 2) + 5) ≤
        Real.logb 2 (3 * Real.logb 2 (n : ℝ) + 16) := by
      refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
      · rw [hmax]; linarith
      · rw [hmax]; linarith
    exact ⟨hup.trans (by linarith), hlo⟩

/-- Table 1 (`\label{tb_comparison}`) `2`-IRC comparison theorem: exact five-regime redundancy
bounds together with the general `t`-insertion bound `N > n^{t-1}/(t-1)! + O_t(n^{t-2})` for
`(n, 2; B^{I(1)})`-codes (`\label{thm_tinsertion}`, `L1092–1093`). -/
theorem table1_twoInsertion_summary (n N : ℕ) :
    ((4 ≤ n → 1 ≤ N → N ≤ 4 →
        Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
            7 * Real.logb 2 (n : ℝ) + Real.logb 2 12) ∧
      (4 ≤ n → (N = 5 ∨ N = 6) →
        Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
            Real.logb 2 (n : ℝ) + 14 * Real.logb 2 (Real.logb 2 (n : ℝ)) +
              (20 + 2 * Real.logb 2 3 + 14 * Real.logb 2 25)) ∧
      (4 ≤ n → 6 < N → N ≤ n + 3 →
        Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤ Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤ Real.logb 2 ((n : ℝ) + 1)) ∧
      (4 ≤ n → n + 4 ≤ N → N ≤ 2 * n + 4 →
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
            Real.logb 2 (3 * Real.logb 2 (n : ℝ) + 16) + 2 ∧
          (16 ≤ n →
            Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
              Set.optimalInsertionRedundancy (ZMod 2) n 2 N)) ∧
      (2 * n + 4 < N → Set.optimalInsertionRedundancy (ZMod 2) n 2 N = 0)) ∧
    (∀ {t P : ℕ}, 3 ≤ n → 2 ≤ t →
      (n : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) +
          ((t + 3 * (t - 1) + distTwoBoundCoeff t : ℕ) : ℝ) *
            (1 + (t : ℝ)) ^ (t - 2) * (n : ℝ) ^ (t - 2) < (N : ℝ) →
      ∀ (c : ZMod (1 + P)) (d : ZMod 2),
        Set.IsInsertionReconstructionCode
          (@Set.caiInsertionReconstructionCode (ZMod 2) bitLinearOrder _ n P c d) t N) :=
  ⟨thm_section5_summary n N,
    fun hn ht hN c d ↦ caiCode_isInsertionReconstructionCode_t hn ht c d hN⟩

end Papers.arxiv_2302_09798
