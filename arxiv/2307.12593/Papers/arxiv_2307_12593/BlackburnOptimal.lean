module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v1),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_12593.FourLetterMaximal
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Parameter Selection for Blackburn's Construction

This module formalizes Lemma 1 (`\label{lemma:nhalves}`, `lines 853–871`), Proposition 12
(`\label{proposition:blackburn_optimalsize}`, `lines 873–925`), and Remark 2 (`lines 885–890`)
of Stanovnik, Moškon, and Mraz (`arXiv:2307.12593v1`), determining the optimal parameter `l`
maximizing `(q - l) l^{n-1}` in Construction 4 with `k = n - 1`.

## Main declarations

- `Papers.arxiv_2307_12593.nhalvesF`, `nhalvesF_antitone`, `nhalvesF_j2_counterexample`: Lemma 1.
- `Papers.arxiv_2307_12593.blackburnMaxFunc`, `card_blackburnCode_top_le`,
  `card_blackburnCode_top_eq_iff`, `existsUnique_blackburnMaxFunc_maximizer`,
  `blackburnMaxFunc_optimal_cases`, `blackburnMaxFunc_strict_optimal_cases`,
  `eq_optimal_param_of_max_blackburnCode_top`: Proposition 12.
- `Papers.arxiv_2307_12593.remark2_n11_q16_values`: Remark 2.

## Source correspondence

- `main.tex`:
  - Lemma 1 (`lines 853–871`) — `nhalvesF`, `nhalvesF_antitone`.
  - Proposition 12 (`lines 873–925`) & Remark 2
    (`lines 885–890`) — `card_blackburnCode_top_le`, `card_blackburnCode_top_eq_iff`,
    `existsUnique_blackburnMaxFunc_maximizer`, `blackburnMaxFunc_optimal_cases`,
    `blackburnMaxFunc_strict_optimal_cases`, `eq_optimal_param_of_max_blackburnCode_top`,
    `remark2_n11_q16_values`.

## Formalization Notes

- **Lemma 1 (`\label{lemma:nhalves}`, `line 855`)**: The statement writes `2 ≤ j ≤ n`, which fails
  at `j = 2` for `(q, n, m) = (2, 2, 1)` where `f(2) = -1/2 < 0 = f(3)`
  (`nhalvesF_j2_counterexample`). For `3 ≤ j ≤ n` (the exact range used in Proposition 12,
  `line 923`), `f(j) ≥ f(j + 1)` holds unconditionally (`nhalvesF_antitone`).
- **Remark 2 (`lines 888–889`)**: The prose transposes the sizes for `l = 14`
  (`2 * 14^10 = 578509309952`) and `l = 15` (`1 * 15^10 = 576650390625`); the conclusion that
  `l = 14` yields a larger code than `l = 15` is exact (`remark2_n11_q16_values`).
-/

public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def isNonOverlappingCode_empty
  IsMaximalNonOverlappingCode isMaximalNonOverlappingCode_def
  isMaximalNonOverlappingCode_iff_forall_insert IsMaximumNonOverlappingCode
  isMaximumNonOverlappingCode_def isMaximumNonOverlappingCode_iff_card_eq
  isMaximumNonOverlappingCode_iff_card_eq_of_fintype nonOverlappingCodes
  mem_nonOverlappingCodes_iff maxNonOverlappingSize maxNonOverlappingSize_def
  card_le_maxNonOverlappingSize card_le_maxNonOverlappingSize_of_fintype
  exists_isMaximumNonOverlappingCode numMaximumNonOverlappingCodes
  numMaximumNonOverlappingCodes_def mapCodeEquiv card_mapCodeEquiv
  isNonOverlappingCode_mapCodeEquiv_iff maxNonOverlappingSize_two
  exists_isMaximum_blackburnCode_two BlackburnNonOverlappingConjectureAt
  blackburnNonOverlappingConjectureAt_def blackburnNonOverlappingConjectureAt_iff
  BlackburnNonOverlappingConjecture blackburnNonOverlappingConjecture_def
  blackburnNonOverlappingConjecture_iff wordConcat wordConcat_def mem_wordConcat_iff
  wordConcat_empty_left wordConcat_empty_right card_wordConcat_of_length_eq
  wordSetPow wordSetPow_zero wordSetPow_succ card_wordSetPow_of_length_eq
  blackburnCode blackburnCode_def mem_blackburnCode_iff isNonOverlappingCode_blackburnCode
  card_blackburnCode_top)

section NhalvesAndBlackburnOptimal

/-- The auxiliary function `f(j)` (`j ≤ n + 1`) from Lemma 1 (`\label{lemma:nhalves}`, `line 858`),
writing the exponent `n - j + 1` as `n + 1 - j` on `ℕ` so `j = n + 1` has exponent `0`. -/
def nhalvesF (q n m j : ℕ) : ℚ :=
  let r : ℚ := (((n - 1 : ℕ) * q - m : ℤ) : ℚ) / (n : ℚ)
  (((n - m - 1 : ℤ) : ℚ)) * r ^ (n + 1 - j) *
      (∏ i ∈ Finset.Icc 2 (j - 2), (((n - i : ℤ) : ℚ) / (i : ℚ))) +
    (((n - q - m : ℤ) : ℚ) / (n : ℚ)) *
      ∑ i ∈ Finset.range (n + 1 - j), ((n - 1).choose i : ℚ) * r ^ i

lemma nhalvesF_def (q n m j : ℕ) :
    nhalvesF q n m j =
      let r : ℚ := (((n - 1 : ℕ) * q - m : ℤ) : ℚ) / (n : ℚ)
      (((n - m - 1 : ℤ) : ℚ)) * r ^ (n + 1 - j) *
          (∏ i ∈ Finset.Icc 2 (j - 2), (((n - i : ℤ) : ℚ) / (i : ℚ))) +
        (((n - q - m : ℤ) : ℚ) / (n : ℚ)) *
          ∑ i ∈ Finset.range (n + 1 - j), ((n - 1).choose i : ℚ) * r ^ i := by rfl

/-- Counterexample showing Lemma 1 (`\label{lemma:nhalves}`, `line 855`) fails at `j = 2` when
`(q, n, m) = (2, 2, 1)`: `f(2) = -1/2 < 0 = f(3)`. -/
theorem nhalvesF_j2_counterexample : nhalvesF 2 2 1 2 < nhalvesF 2 2 1 3 := by
  norm_num [nhalvesF]

private lemma choose_eq_mul_prod_Icc {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((n - 1).choose k : ℚ) =
      (n - 1 : ℚ) * ∏ i ∈ Finset.Icc 2 k, (((n - i : ℤ) : ℚ) / (i : ℚ)) := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp, Finset.prod_empty, mul_one, Nat.choose_one_right,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  | succ k hk1 ih =>
    have hmul : (k + 1) * (n - 1).choose (k + 1) = (n - 1 - k) * (n - 1).choose k := by
      have h1 := Nat.choose_succ_right_eq (n - 1) k
      linarith
    have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hstep : ((n - 1).choose (k + 1) : ℚ) =
        (((n - 1 - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) * ((n - 1).choose k : ℚ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hk_ne, mul_comm]
      exact_mod_cast hmul
    rw [hstep, ih (by omega), Finset.prod_Icc_succ_top (by omega : 2 ≤ k + 1)]
    have hsub_cast : (((n - 1 - k : ℕ) : ℚ)) = (((n : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast (by omega : ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - ((k + 1 : ℕ) : ℤ))
    rw [hsub_cast]
    ring

/-- Lemma 1 (`\label{lemma:nhalves}`, `lines 853–871`, on its valid range `3 ≤ j ≤ n`):
for positive integers `q`, `n`, `m ≤ n / 2`, and `3 ≤ j ≤ n`, `f(j) ≥ f(j + 1)`. -/
theorem nhalvesF_antitone {q n m j : ℕ} (hq : 1 ≤ q) (hm1 : 1 ≤ m) (hmn : 2 * m ≤ n)
    (hj3 : 3 ≤ j) (hjn : j ≤ n) :
    nhalvesF q n m (j + 1) ≤ nhalvesF q n m j := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  set r : ℚ := (((n - 1 : ℕ) * q - m : ℤ) : ℚ) / (n : ℚ)
  set P : ℚ := ∏ i ∈ Finset.Icc 2 (j - 2), (((n - i : ℤ) : ℚ) / (i : ℚ))
  have hr_nonneg : 0 ≤ r := by
    apply div_nonneg _ (le_of_lt hn_pos)
    have hm_le : m ≤ (n - 1) * q :=
      calc m ≤ n - 1 := by omega
        _ = (n - 1) * 1 := (mul_one _).symm
        _ ≤ (n - 1) * q := Nat.mul_le_mul_left _ hq
    have hnum : (0 : ℤ) ≤ (((n - 1 : ℕ) * q : ℕ) : ℤ) - (m : ℤ) := by omega
    exact_mod_cast hnum
  have hP_nonneg : 0 ≤ P := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hij⟩
    have hnum : (0 : ℚ) ≤ ((n - i : ℤ) : ℚ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ) - (i : ℤ))
    exact div_nonneg hnum (by positivity)
  have hpow_split : r ^ (n + 1 - j) = r * r ^ (n - j) := by
    rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ']
  have hprod_split :
      (∏ i ∈ Finset.Icc 2 (j + 1 - 2), (((n - i : ℤ) : ℚ) / (i : ℚ))) =
      P * ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ)) := by
    have heq1 : j + 1 - 2 = (j - 2) + 1 := by omega
    have heq2 : (j - 2) + 1 = j - 1 := by omega
    rw [heq1, Finset.prod_Icc_succ_top (by omega : 2 ≤ (j - 2) + 1), heq2]
  have hsum_split :
      (∑ i ∈ Finset.range (n + 1 - j), ((n - 1).choose i : ℚ) * r ^ i) =
      (∑ i ∈ Finset.range (n + 1 - (j + 1)), ((n - 1).choose i : ℚ) * r ^ i) +
        ((n - 1).choose (n - j) : ℚ) * r ^ (n - j) := by
    have heq : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
    have heq' : n + 1 - (j + 1) = n - j := by omega
    rw [heq, Finset.sum_range_succ, heq']
  have hchoose_eq : ((n - 1).choose (n - j) : ℚ) =
      (n - 1 : ℚ) * (P * ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ))) := by
    have hsymm : (n - 1).choose (n - j) = (n - 1).choose (j - 1) := by
      rw [← Nat.choose_symm (by omega : n - j ≤ n - 1)]
      congr 1; omega
    rw [hsymm, choose_eq_mul_prod_Icc (by omega : 1 ≤ j - 1) (by omega : j - 1 ≤ n - 1)]
    have hj_pred : j - 1 = (j - 2) + 1 := by omega
    rw [hj_pred, Finset.prod_Icc_succ_top (by omega : 2 ≤ (j - 2) + 1), ← hj_pred]
  have hsub_pow : n + 1 - (j + 1) = n - j := by omega
  have hsum_id' : (((n - q - m : ℤ) : ℚ) / (n : ℚ)) * (n - 1 : ℚ) =
      (((n - m - 1 : ℤ) : ℚ)) - r := by
    dsimp only [r]
    field_simp
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hdiff : nhalvesF q n m j - nhalvesF q n m (j + 1) =
      r ^ (n - j) * P * r *
        ((((n - m - 1 : ℤ) : ℚ)) -
          ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ))) := by
    have hj_def : nhalvesF q n m j =
        (((n - m - 1 : ℤ) : ℚ)) * r ^ (n + 1 - j) * P +
          (((n - q - m : ℤ) : ℚ) / (n : ℚ)) *
            ∑ i ∈ Finset.range (n + 1 - j), ((n - 1).choose i : ℚ) * r ^ i := rfl
    have hj1_def : nhalvesF q n m (j + 1) =
        (((n - m - 1 : ℤ) : ℚ)) * r ^ (n + 1 - (j + 1)) *
            (∏ i ∈ Finset.Icc 2 (j + 1 - 2), (((n - i : ℤ) : ℚ) / (i : ℚ))) +
          (((n - q - m : ℤ) : ℚ) / (n : ℚ)) *
            ∑ i ∈ Finset.range (n + 1 - (j + 1)), ((n - 1).choose i : ℚ) * r ^ i := rfl
    rw [hj_def, hj1_def, hpow_split, hprod_split, hsum_split, hchoose_eq, hsub_pow]
    calc (((n - m - 1 : ℤ) : ℚ)) * (r * r ^ (n - j)) * P +
          (((n - q - m : ℤ) : ℚ) / (n : ℚ)) *
            ((∑ i ∈ Finset.range (n - j), ((n - 1).choose i : ℚ) * r ^ i) +
              (n - 1 : ℚ) *
                (P * ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ))) *
                r ^ (n - j)) -
          ((((n - m - 1 : ℤ) : ℚ)) * r ^ (n - j) *
              (P * ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ))) +
            (((n - q - m : ℤ) : ℚ) / (n : ℚ)) *
              ∑ i ∈ Finset.range (n - j), ((n - 1).choose i : ℚ) * r ^ i)
        = (((n - m - 1 : ℤ) : ℚ)) * (r * r ^ (n - j)) * P +
            ((((n - q - m : ℤ) : ℚ) / (n : ℚ)) * (n - 1 : ℚ)) *
              (P * ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ)) *
                r ^ (n - j)) -
            (((n - m - 1 : ℤ) : ℚ)) * r ^ (n - j) *
              (P * ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ))) := by ring
      _ = r ^ (n - j) * P * r *
            ((((n - m - 1 : ℤ) : ℚ)) -
              ((((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((j - 1 : ℕ) : ℚ))) := by
          rw [hsum_id']; ring
  rw [← sub_nonneg, hdiff]
  refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr_nonneg _) hP_nonneg) hr_nonneg) ?_
  rw [sub_nonneg]
  have hj1_pos : (0 : ℚ) < ((j - 1 : ℕ) : ℚ) := by
    have : 1 ≤ j - 1 := by omega
    positivity
  rw [div_le_iff₀ hj1_pos]
  have h1 : (((n : ℤ) - ((j - 1 : ℕ) : ℤ) : ℤ) : ℚ) ≤ ((n - 2 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : (n : ℤ) - ((j - 1 : ℕ) : ℤ) ≤ ((n - 2 : ℕ) : ℤ))
  have h2 : ((n - 2 : ℕ) : ℚ) ≤ (((n - m - 1 : ℤ) : ℚ)) * 2 := by
    exact_mod_cast (by omega : ((n - 2 : ℕ) : ℤ) ≤ ((n : ℤ) - (m : ℤ) - 1) * 2)
  have h3 : (((n - m - 1 : ℤ) : ℚ)) * 2 ≤
      (((n - m - 1 : ℤ) : ℚ)) * ((j - 1 : ℕ) : ℚ) := by
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast (by omega : (2 : ℕ) ≤ j - 1)
    · exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ) - (m : ℤ) - 1)
  linarith

/-- Objective function `(q - l) * l^(n - 1)` for Blackburn's construction with `k = n - 1`
(`Proposition 12`, `line 894`). -/
def blackburnMaxFunc (q n l : ℕ) : ℕ :=
  (q - l) * l ^ (n - 1)

lemma blackburnMaxFunc_def (q n l : ℕ) :
    blackburnMaxFunc q n l = (q - l) * l ^ (n - 1) := by rfl

private lemma mem_wordSetPow_image_singleton_iff {α : Type*} [DecidableEq α]
    (I : Finset α) (k : ℕ) (u : List α) :
    u ∈ wordSetPow (I.image fun a ↦ [a]) k ↔ u.length = k ∧ ∀ a ∈ u, a ∈ I := by
  induction k generalizing u with
  | zero =>
    simp only [wordSetPow_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨hlen, _⟩ ↦ List.length_eq_zero_iff.mp hlen⟩
  | succ m ih =>
    simp only [wordSetPow_succ, mem_wordConcat_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, v, hv, rfl⟩
      rcases (ih v).mp hv with ⟨hvlen, hvI⟩
      refine ⟨by simp [hvlen], fun x hx ↦ ?_⟩
      simp only [List.singleton_append, List.mem_cons] at hx
      rcases hx with rfl | hxv
      · exact ha
      · exact hvI x hxv
    · rintro ⟨hlen, huI⟩
      cases u with
      | nil => simp at hlen
      | cons a v =>
        simp only [List.length_cons] at hlen
        refine ⟨[a], ⟨a, huI a List.mem_cons_self, rfl⟩, v,
          (ih v).mpr ⟨by omega, fun x hx ↦ huI x (List.mem_cons_of_mem a hx)⟩, rfl⟩

private lemma blackburnCode_top_eq_wordConcat {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) (J : Finset α) {S : Finset (List α)}
    (hS_len : ∀ s ∈ S, s.length = n - 1) :
    blackburnCode n (n - 1) J S = wordConcat S (J.image fun b ↦ [b]) := by
  ext c
  simp only [mem_blackburnCode_iff, mem_wordConcat_iff, Finset.mem_image]
  constructor
  · rintro ⟨hlen, htake, _, ⟨b, hbJ, hcb⟩, _⟩
    have hdecomp : c.take (n - 1) ++ [b] = c := by
      have h1 := List.take_append_drop (n - 1) c
      have hdrop : c.drop (n - 1) = [b] := by
        have hlen_drop : (c.drop (n - 1)).length = 1 := by simp [hlen]; omega
        cases hd : c.drop (n - 1) with
        | nil => rw [hd] at hlen_drop; simp at hlen_drop
        | cons x xs =>
          rw [hd, List.length_cons] at hlen_drop
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hxs
          have h0 : (c.drop (n - 1))[0]? = some x := by rw [hd]; rfl
          rw [List.getElem?_drop, Nat.add_zero, ← hcb] at h0
          cases Option.some.inj h0
          rfl
      rwa [hdrop] at h1
    exact ⟨c.take (n - 1), htake, [b], ⟨b, hbJ, rfl⟩, hdecomp⟩
  · rintro ⟨u, hu, _, ⟨b, hbJ, rfl⟩, rfl⟩
    have hulen := hS_len u hu
    have hlen : (u ++ [b]).length = n := by simp [hulen]; omega
    have htake : (u ++ [b]).take (n - 1) ∈ S := by
      rw [← hulen, List.take_left]; exact hu
    have hget : (u ++ [b])[n - 1]? = some b := by
      rw [← hulen, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    refine ⟨hlen, htake, ⟨b, hbJ, hget.symm⟩, ⟨b, hbJ, hget.symm⟩, fun v hv hinf ↦ ?_⟩
    have hvlen := hS_len v hv
    have hinf_len := hinf.length_le
    simp at hinf_len
    omega

/-- For any `S ⊆ I^{n-1}` and partition `(I, J)` of `Finset.univ` (`2 ≤ n`),
`blackburnCode n (n - 1) J S` is a subset of `blackburnCode n (n - 1) J (I^{n-1})` and its
cardinality is at most `blackburnMaxFunc |α| n |I| = (|α| - |I|) * |I|^{n-1}`. -/
theorem card_blackburnCode_top_le {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) {I J : Finset α}
    (hunion : I ∪ J = Finset.univ) (hdisj : Disjoint I J)
    {S : Finset (List α)} (hS : ∀ s ∈ S, s.length = n - 1 ∧ ∀ a ∈ s, a ∈ I) :
    (blackburnCode n (n - 1) J S).card ≤ blackburnMaxFunc (Fintype.card α) n I.card := by
  have hS_sub : S ⊆ wordSetPow (I.image fun a ↦ [a]) (n - 1) :=
    fun s hs ↦ (mem_wordSetPow_image_singleton_iff I (n - 1) s).mpr (hS s hs)
  have hcode_sub : blackburnCode n (n - 1) J S ⊆
      blackburnCode n (n - 1) J (wordSetPow (I.image fun a ↦ [a]) (n - 1)) := by
    rw [blackburnCode_top_eq_wordConcat hn J (fun s hs ↦ (hS s hs).1),
      blackburnCode_top_eq_wordConcat hn J
        (fun s hs ↦ ((mem_wordSetPow_image_singleton_iff I (n - 1) s).mp hs).1)]
    intro c hc
    rcases mem_wordConcat_iff.mp hc with ⟨u, hu, v, hv, rfl⟩
    exact mem_wordConcat_iff.mpr ⟨u, hS_sub hu, v, hv, rfl⟩
  have hJ_card : J.card = Fintype.card α - I.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at this
    omega
  calc (blackburnCode n (n - 1) J S).card
      ≤ (blackburnCode n (n - 1) J (wordSetPow (I.image fun a ↦ [a]) (n - 1))).card :=
        Finset.card_le_card hcode_sub
    _ = J.card * I.card ^ (n - 1) := card_blackburnCode_top hn I J
    _ = blackburnMaxFunc (Fintype.card α) n I.card := by rw [blackburnMaxFunc_def, hJ_card]

/-- When `J` is nonempty, `blackburnCode n (n - 1) J S` achieves size
`blackburnMaxFunc |α| n |I|` if and only if `S = I^{n-1}`. -/
theorem card_blackburnCode_top_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) {I J : Finset α}
    (hunion : I ∪ J = Finset.univ) (hdisj : Disjoint I J) (hJ : J.Nonempty)
    {S : Finset (List α)} (hS : ∀ s ∈ S, s.length = n - 1 ∧ ∀ a ∈ s, a ∈ I) :
    (blackburnCode n (n - 1) J S).card = blackburnMaxFunc (Fintype.card α) n I.card ↔
      S = wordSetPow (I.image fun a ↦ [a]) (n - 1) := by
  have hS_sub : S ⊆ wordSetPow (I.image fun a ↦ [a]) (n - 1) :=
    fun s hs ↦ (mem_wordSetPow_image_singleton_iff I (n - 1) s).mpr (hS s hs)
  have hJ_card : J.card = Fintype.card α - I.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at this
    omega
  have hJ_pos : 0 < J.card := Finset.card_pos.mpr hJ
  constructor
  · intro heq
    rw [blackburnCode_top_eq_wordConcat hn J (fun s hs ↦ (hS s hs).1),
      card_wordConcat_of_length_eq (fun s hs ↦ (hS s hs).1),
      Finset.card_image_of_injective _ (fun a b h ↦ (List.cons.inj h).1),
      blackburnMaxFunc_def, ← hJ_card, mul_comm J.card] at heq
    have hS_card : S.card = I.card ^ (n - 1) := Nat.eq_of_mul_eq_mul_right hJ_pos heq
    have hpow_card : (wordSetPow (I.image fun a ↦ [a]) (n - 1)).card = I.card ^ (n - 1) := by
      rw [card_wordSetPow_of_length_eq
            (fun u hu ↦ by rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩; rfl),
        Finset.card_image_of_injective _ (fun a b h ↦ (List.cons.inj h).1)]
    exact Finset.eq_of_subset_of_card_le hS_sub (by omega)
  · rintro rfl
    rw [card_blackburnCode_top hn I J, blackburnMaxFunc_def, hJ_card]

private lemma pow_add_mul_le_succ_pow {x m : ℕ} (hm : 1 ≤ m) :
    x ^ m + m * x ^ (m - 1) ≤ (x + 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk1 ih =>
    have hp1 : (x + 1) ^ (k + 1) = (x + 1) * (x + 1) ^ k := pow_succ' _ _
    have hp2 : x ^ (k + 1) = x * x ^ k := pow_succ' _ _
    have hp3 : k * (x * x ^ (k - 1)) = k * x ^ k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hmul := Nat.mul_le_mul_left (x + 1) ih
    have hexp : (x + 1) * (x ^ k + k * x ^ (k - 1)) =
        x * x ^ k + (k + 1) * x ^ k + k * x ^ (k - 1) := by
      calc (x + 1) * (x ^ k + k * x ^ (k - 1))
          = x * x ^ k + x ^ k + k * (x * x ^ (k - 1)) + k * x ^ (k - 1) := by ring
        _ = x * x ^ k + (k + 1) * x ^ k + k * x ^ (k - 1) := by rw [hp3]; ring
    simp only [Nat.add_sub_cancel]
    rw [hp1, hp2]
    linarith [Nat.zero_le (k * x ^ (k - 1))]

private lemma succ_pow_le_pow_add_mul {x m : ℕ} (hm : 1 ≤ m) :
    (x + 1) ^ m ≤ x ^ m + m * (x + 1) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk1 ih =>
    have hp1 : (x + 1) ^ (k + 1) = (x + 1) * (x + 1) ^ k := pow_succ' _ _
    have hp2 : x ^ (k + 1) = x * x ^ k := pow_succ' _ _
    have hp3 : (x + 1) ^ k = (x + 1) * (x + 1) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpow_le : x ^ k ≤ (x + 1) ^ k := Nat.pow_le_pow_left (by omega) _
    simp only [Nat.add_sub_cancel]
    rw [hp1, hp2]
    nlinarith

private lemma blackburnMaxFunc_lt_succ_of_le {q n k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hk_ub : n * (k + 1) ≤ (n - 1) * q) :
    blackburnMaxFunc q n k < blackburnMaxFunc q n (k + 1) := by
  rw [blackburnMaxFunc_def, blackburnMaxFunc_def]
  have hn1 : (n - 1) + 1 = n := by omega
  have hq_ge : k + 1 ≤ q := by
    have : n * (k + 1) ≤ n * q := hk_ub.trans (Nat.mul_le_mul_right q (by omega))
    exact Nat.le_of_mul_le_mul_left this (by omega : 0 < n)
  have hqk : (q - (k + 1)) + (k + 1) = q := by omega
  have hq_sub : q - k = (q - (k + 1)) + 1 := by omega
  have hlin_ub : k + 1 ≤ (n - 1) * (q - (k + 1)) := by
    have h := hk_ub
    rw [← hn1, ← hqk] at h
    nlinarith
  have hbinom := pow_add_mul_le_succ_pow (x := k) (m := n - 1) (by omega)
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub2] at hbinom
  have hpow_split : k ^ (n - 1) = k * k ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hk_pow_pos : 1 ≤ k ^ (n - 2) := Nat.one_le_pow _ _ hk1
  have hmul1 : (k + 1) * k ^ (n - 2) ≤ (q - (k + 1)) * ((n - 1) * k ^ (n - 2)) := by
    have h := Nat.mul_le_mul_right (k ^ (n - 2)) hlin_ub
    linarith [show (n - 1) * (q - (k + 1)) * k ^ (n - 2) =
      (q - (k + 1)) * ((n - 1) * k ^ (n - 2)) by ring]
  have hmul2 := Nat.mul_le_mul_left (q - (k + 1)) hbinom
  rw [hq_sub]
  linarith [show (q - (k + 1)) * (k ^ (n - 1) + (n - 1) * k ^ (n - 2)) =
      (q - (k + 1)) * k ^ (n - 1) + (q - (k + 1)) * ((n - 1) * k ^ (n - 2)) by ring,
    show (q - (k + 1) + 1) * k ^ (n - 1) =
      (q - (k + 1)) * k ^ (n - 1) + k * k ^ (n - 2) by rw [← hpow_split]; ring,
    show (k + 1) * k ^ (n - 2) = k * k ^ (n - 2) + k ^ (n - 2) by ring]

/-- Strict monotonicity of `l ↦ (q - l) l^{n-1}` on `[1, ⌊(n - 1) q / n⌋]` (`line 896`). -/
lemma blackburnMaxFunc_strictMono_left {q n a b : ℕ} (hn : 2 ≤ n)
    (ha1 : 1 ≤ a) (hab : a < b) (hb_ub : n * b ≤ (n - 1) * q) :
    blackburnMaxFunc q n a < blackburnMaxFunc q n b := by
  induction b, hab using Nat.le_induction with
  | base => exact blackburnMaxFunc_lt_succ_of_le hn ha1 hb_ub
  | succ k hak ih =>
    have hk_ub : n * k ≤ (n - 1) * q :=
      (Nat.mul_le_mul_left n (by omega : k ≤ k + 1)).trans hb_ub
    exact (ih hk_ub).trans (blackburnMaxFunc_lt_succ_of_le hn (by omega) hb_ub)

/-- Monotonicity of `l ↦ (q - l) l^{n-1}` on `[1, ⌊(n - 1) q / n⌋]`. -/
lemma blackburnMaxFunc_mono_left {q n a b : ℕ} (hn : 2 ≤ n)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb_ub : n * b ≤ (n - 1) * q) :
    blackburnMaxFunc q n a ≤ blackburnMaxFunc q n b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (blackburnMaxFunc_strictMono_left hn ha1 hlt hb_ub)

private lemma blackburnMaxFunc_succ_lt_of_ge {q n k : ℕ} (hn : 2 ≤ n)
    (hk_lb : (n - 1) * q ≤ n * k) (hkq : k + 1 ≤ q) :
    blackburnMaxFunc q n (k + 1) < blackburnMaxFunc q n k := by
  rw [blackburnMaxFunc_def, blackburnMaxFunc_def]
  have hn1 : (n - 1) + 1 = n := by omega
  have hqk : (q - (k + 1)) + (k + 1) = q := by omega
  have hq_sub : q - k = (q - (k + 1)) + 1 := by omega
  have hlin_lb : (n - 1) * (q - (k + 1) + 1) ≤ k := by
    have h := hk_lb
    rw [← hn1, ← hqk] at h
    nlinarith
  have hbinom := succ_pow_le_pow_add_mul (x := k) (m := n - 1) (by omega)
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub2] at hbinom
  have hpow_k1 : (k + 1) ^ (n - 1) = (k + 1) * (k + 1) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have h1_le : 1 ≤ (k + 1) ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
  have hmul1 : (q - (k + 1) + 1) * ((n - 1) * (k + 1) ^ (n - 2)) ≤ k * (k + 1) ^ (n - 2) := by
    have h := Nat.mul_le_mul_right ((k + 1) ^ (n - 2)) hlin_lb
    linarith [show (n - 1) * (q - (k + 1) + 1) * (k + 1) ^ (n - 2) =
      (q - (k + 1) + 1) * ((n - 1) * (k + 1) ^ (n - 2)) by ring]
  have hmul2 := Nat.mul_le_mul_left (q - (k + 1) + 1) hbinom
  rw [hq_sub]
  linarith [show (q - (k + 1) + 1) * (k ^ (n - 1) + (n - 1) * (k + 1) ^ (n - 2)) =
      (q - (k + 1) + 1) * k ^ (n - 1) +
        (q - (k + 1) + 1) * ((n - 1) * (k + 1) ^ (n - 2)) by ring,
    show (q - (k + 1) + 1) * (k + 1) ^ (n - 1) =
      (q - (k + 1)) * (k + 1) ^ (n - 1) + k * (k + 1) ^ (n - 2) + (k + 1) ^ (n - 2) by
        rw [add_mul, one_mul, hpow_k1]; ring]

/-- Strict antitonicity of `l ↦ (q - l) l^{n-1}` on `[⌈(n - 1) q / n⌉, q]` (`line 896`). -/
lemma blackburnMaxFunc_strictAnti_right {q n a b : ℕ} (hn : 2 ≤ n)
    (ha_lb : (n - 1) * q ≤ n * a) (hab : a < b) (hbq : b ≤ q) :
    blackburnMaxFunc q n b < blackburnMaxFunc q n a := by
  induction b, hab using Nat.le_induction with
  | base => exact blackburnMaxFunc_succ_lt_of_ge hn ha_lb hbq
  | succ k hak ih =>
    have hk_lb : (n - 1) * q ≤ n * k :=
      ha_lb.trans (Nat.mul_le_mul_left n (by omega : a ≤ k))
    exact (blackburnMaxFunc_succ_lt_of_ge hn hk_lb hbq).trans (ih (by omega))

/-- Antitonicity of `l ↦ (q - l) l^{n-1}` on `[⌈(n - 1) q / n⌉, q]`. -/
lemma blackburnMaxFunc_antitone_right {q n a b : ℕ} (hn : 2 ≤ n)
    (ha_lb : (n - 1) * q ≤ n * a) (hab : a ≤ b) (hbq : b ≤ q) :
    blackburnMaxFunc q n b ≤ blackburnMaxFunc q n a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (blackburnMaxFunc_strictAnti_right hn ha_lb hlt hbq)

/-- For `3 ≤ n`, no two consecutive parameters `l, l + 1 ∈ {1, ..., q - 1}` yield the same value
of `blackburnMaxFunc q n`. -/
lemma blackburnMaxFunc_ne_succ {q n l : ℕ} (hn : 3 ≤ n) (hl1 : 1 ≤ l) (hlq : l + 1 ≤ q - 1) :
    blackburnMaxFunc q n l ≠ blackburnMaxFunc q n (l + 1) := by
  intro heq
  rw [blackburnMaxFunc_def, blackburnMaxFunc_def] at heq
  have hcop : Nat.Coprime (l ^ (n - 1)) ((l + 1) ^ (n - 1)) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right l)).pow (n - 1) (n - 1)
  have hdvd : l ^ (n - 1) ∣ q - (l + 1) :=
    hcop.dvd_of_dvd_mul_right ⟨q - l, by linarith⟩
  obtain ⟨c, hc⟩ := hdvd
  rw [mul_comm] at hc
  have hc1 : 1 ≤ c := by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp at hc; omega
    · omega
  have hl_pow_pos : 0 < l ^ (n - 1) := Nat.pos_of_ne_zero (by positivity)
  have hql : q - l = c * (l + 1) ^ (n - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hl_pow_pos
    rw [heq, hc]
    ring
  have hq_step : q - l = c * l ^ (n - 1) + 1 := by omega
  have heq_c : c * (l + 1) ^ (n - 1) = c * l ^ (n - 1) + 1 := hql.symm.trans hq_step
  have hpow_lt : l ^ (n - 2) < (l + 1) ^ (n - 2) := Nat.pow_lt_pow_left (by omega) (by omega)
  have hp1 : (l + 1) ^ (n - 1) = (l + 1) * (l + 1) ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hp2 : l ^ (n - 1) = l * l ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have h1_le : 1 ≤ l ^ (n - 2) := Nat.one_le_pow _ _ hl1
  have hgap : l ^ (n - 1) + 3 ≤ (l + 1) ^ (n - 1) := by
    rw [hp1, hp2]
    nlinarith
  have hmul_gap := Nat.mul_le_mul_left c hgap
  have hexp : c * (l ^ (n - 1) + 3) = c * l ^ (n - 1) + 3 * c := by ring
  linarith

/-- For `3 ≤ n`, any maximizer `lStar ∈ {1, ..., q - 1}` of `blackburnMaxFunc q n` strictly
dominates every `l ∈ {1, ..., q - 1}` with `l ≠ lStar`. -/
theorem blackburnMaxFunc_lt_of_maximizer {q n lStar : ℕ} (hn : 3 ≤ n)
    (hlStar : lStar ∈ Finset.Icc 1 (q - 1))
    (hmax : ∀ l ∈ Finset.Icc 1 (q - 1), blackburnMaxFunc q n l ≤ blackburnMaxFunc q n lStar)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 (q - 1)) (hne : l ≠ lStar) :
    blackburnMaxFunc q n l < blackburnMaxFunc q n lStar := by
  have hle := hmax l hl
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlq⟩
    rcases Finset.mem_Icc.mp hlStar with ⟨hlS1, hlSq⟩
    have hq2 : 2 ≤ q := by omega
    have hn1 : (n - 1) + 1 = n := by omega
    set fl := (n - 1) * q / n
    have hmul_fl : n * fl ≤ (n - 1) * q := Nat.mul_div_le ((n - 1) * q) n
    have hdiv_mod : n * fl + (n - 1) * q % n = (n - 1) * q := Nat.div_add_mod ((n - 1) * q) n
    have hrem : (n - 1) * q % n < n := Nat.mod_lt _ (by omega)
    have hfl_le_q1 : fl ≤ q - 1 := by
      have hlt_q : fl < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr (by nlinarith)
      omega
    have hnot_lt_fl : ∀ x ∈ Finset.Icc 1 (q - 1),
        blackburnMaxFunc q n x = blackburnMaxFunc q n lStar → fl ≤ x := by
      intro x hx hxeq
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hxq⟩
      by_contra hlt_fl
      push Not at hlt_fl
      have hx1_mem : x + 1 ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hx1_ub : n * (x + 1) ≤ (n - 1) * q :=
        (Nat.mul_le_mul_left n (by omega : x + 1 ≤ fl)).trans hmul_fl
      have hstrict := blackburnMaxFunc_strictMono_left (by omega) hx1 (Nat.lt_succ_self x) hx1_ub
      have hbound := hmax (x + 1) hx1_mem
      linarith
    have hnot_gt_fl1 : ∀ x ∈ Finset.Icc 1 (q - 1),
        blackburnMaxFunc q n x = blackburnMaxFunc q n lStar → x ≤ fl + 1 := by
      intro x hx hxeq
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hxq⟩
      by_contra hgt_fl1
      push Not at hgt_fl1
      have hfl1_mem : fl + 1 ∈ Finset.Icc 1 (q - 1) :=
        Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 fl, le_trans (le_of_lt hgt_fl1) hxq⟩
      have hstrict := blackburnMaxFunc_strictAnti_right (by omega)
        (by linarith : (n - 1) * q ≤ n * (fl + 1)) hgt_fl1 (by omega)
      have hbound := hmax (fl + 1) hfl1_mem
      linarith
    have hl_ge := hnot_lt_fl l hl heq
    have hl_le := hnot_gt_fl1 l hl heq
    have hlS_ge := hnot_lt_fl lStar hlStar rfl
    have hlS_le := hnot_gt_fl1 lStar hlStar rfl
    rcases (by omega : (l = fl ∧ lStar = fl + 1) ∨ (l = fl + 1 ∧ lStar = fl)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact blackburnMaxFunc_ne_succ hn hl1 hlSq heq
    · exact blackburnMaxFunc_ne_succ hn hlS1 hlq heq.symm

/-- For `2 ≤ q` and `3 ≤ n`, `l ↦ (q - l) l^{n-1}` has a unique maximizer on `{1, ..., q - 1}`. -/
theorem existsUnique_blackburnMaxFunc_maximizer {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    ∃! lStar : ℕ, lStar ∈ Finset.Icc 1 (q - 1) ∧
      ∀ l ∈ Finset.Icc 1 (q - 1), blackburnMaxFunc q n l ≤ blackburnMaxFunc q n lStar := by
  have hne : (Finset.Icc 1 (q - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨lStar, hlStar, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (q - 1))
    (blackburnMaxFunc q n) hne
  refine ⟨lStar, ⟨hlStar, hmax⟩, fun l' ⟨hl', hmax'⟩ ↦ ?_⟩
  by_contra hne'
  have hlt := blackburnMaxFunc_lt_of_maximizer hn hlStar hmax hl' hne'
  have hge := hmax' lStar hlStar
  omega

/-- Proposition 12 (`\label{proposition:blackburn_optimalsize}`, `lines 873–925`):
for `2 ≤ n` and `2 ≤ q`, the function `l ↦ (q - l) l^(n - 1)` on `{1, ..., q - 1}` is maximized at:
1. `l = (n - 1) * q / n` when `n ∣ q`;
2. `l = ((n - 1) * q + n - 1) / n` (i.e. `⌈(n - 1) q / n⌉`) when `(n - 1) * q % n = n - 1`;
3. `l = (n - 1) * q / n` (i.e. `⌊(n - 1) q / n⌋`) when `(n - 1) * q % n ≤ n / 2`. -/
theorem blackburnMaxFunc_optimal_cases {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (n ∣ q → ∀ l ∈ Finset.Icc 1 (q - 1),
      blackburnMaxFunc q n l ≤ blackburnMaxFunc q n ((n - 1) * q / n)) ∧
    ((n - 1) * q % n = n - 1 → ∀ l ∈ Finset.Icc 1 (q - 1),
      blackburnMaxFunc q n l ≤ blackburnMaxFunc q n (((n - 1) * q + n - 1) / n)) ∧
    ((n - 1) * q % n ≤ n / 2 → ∀ l ∈ Finset.Icc 1 (q - 1),
      blackburnMaxFunc q n l ≤ blackburnMaxFunc q n ((n - 1) * q / n)) := by
  have hn_pos : 0 < n := by omega
  have hn1 : (n - 1) + 1 = n := by omega
  have hfloor_ge1 : 1 ≤ (n - 1) * q / n := by
    rw [Nat.le_div_iff_mul_le hn_pos]
    nlinarith
  have hfloor_lt_q : (n - 1) * q / n ≤ q - 1 := by
    have : (n - 1) * q / n < q := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by nlinarith)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hdvd l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlq⟩
    have hmul : n * ((n - 1) * q / n) = (n - 1) * q :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd (n - 1))
    rcases le_or_gt l ((n - 1) * q / n) with hle | hgt
    · exact blackburnMaxFunc_mono_left hn hl1 hle (by linarith)
    · exact blackburnMaxFunc_antitone_right hn (by linarith) (by omega) (by omega)
  · intro hmod l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlq⟩
    set fl := (n - 1) * q / n
    have hmul_fl : n * fl ≤ (n - 1) * q := Nat.mul_div_le ((n - 1) * q) n
    have hdiv_mod : n * fl + (n - 1) = (n - 1) * q := by
      have h := Nat.div_add_mod ((n - 1) * q) n
      rw [hmod] at h
      exact h
    have hn2 : (n - 2) + 2 = n := by omega
    have hceil : ((n - 1) * q + n - 1) / n = fl + 1 := by
      have hrew : (n - 1) * q + n - 1 = n * (fl + 1) + (n - 2) := by
        have hadd : (n - 1) * q + (n - 1) = (n - 1) * q + n - 1 := by omega
        linarith
      rw [hrew, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt (by omega : n - 2 < n), add_zero]
    rw [hceil]
    have hfl1_le_q1 : fl + 1 ≤ q - 1 := by
      have : n * (fl + 1) < n * q := by nlinarith
      have : fl + 1 < q := Nat.lt_of_mul_lt_mul_left this
      omega
    have hfl_lt_fl1 : blackburnMaxFunc q n fl ≤ blackburnMaxFunc q n (fl + 1) := by
      rw [blackburnMaxFunc_def, blackburnMaxFunc_def]
      have hbinom := pow_add_mul_le_succ_pow (x := fl) (m := n - 1) (by omega)
      have hsub2 : n - 1 - 1 = n - 2 := by omega
      rw [hsub2] at hbinom
      have hfl_pow : fl ^ (n - 1) = fl * fl ^ (n - 2) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have hqk : (q - (fl + 1)) + (fl + 1) = q := by omega
      have hq_sub : q - fl = (q - (fl + 1)) + 1 := by omega
      have hlin : fl ≤ (n - 1) * (q - (fl + 1)) := by
        have h := hdiv_mod
        rw [← hn1, ← hqk] at h
        nlinarith
      have hmul1 : fl * fl ^ (n - 2) ≤ (q - (fl + 1)) * ((n - 1) * fl ^ (n - 2)) := by
        have h := Nat.mul_le_mul_right (fl ^ (n - 2)) hlin
        linarith [show (n - 1) * (q - (fl + 1)) * fl ^ (n - 2) =
          (q - (fl + 1)) * ((n - 1) * fl ^ (n - 2)) by ring]
      have hmul2 := Nat.mul_le_mul_left (q - (fl + 1)) hbinom
      rw [hq_sub]
      linarith [show (q - (fl + 1)) * (fl ^ (n - 1) + (n - 1) * fl ^ (n - 2)) =
          (q - (fl + 1)) * fl ^ (n - 1) + (q - (fl + 1)) * ((n - 1) * fl ^ (n - 2)) by ring,
        show (q - (fl + 1) + 1) * fl ^ (n - 1) =
          (q - (fl + 1)) * fl ^ (n - 1) + fl * fl ^ (n - 2) by rw [← hfl_pow]; ring]
    rcases le_or_gt l fl with hle | hgt
    · exact (blackburnMaxFunc_mono_left hn hl1 hle hmul_fl).trans hfl_lt_fl1
    · exact blackburnMaxFunc_antitone_right hn (by linarith) (by omega) (by omega)
  · intro hmod l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlq⟩
    set m := (n - 1) * q % n
    set fl := (n - 1) * q / n
    have hmul_fl : n * fl ≤ (n - 1) * q := Nat.mul_div_le ((n - 1) * q) n
    have hm_lt_n : m < n := Nat.mod_lt _ hn_pos
    have hdiv_mod : n * fl + m = (n - 1) * q := Nat.div_add_mod ((n - 1) * q) n
    have hfl_le_q1 : fl ≤ q - 1 := hfloor_lt_q
    rcases le_or_gt l fl with hle | hgt
    · exact blackburnMaxFunc_mono_left hn hl1 hle hmul_fl
    · refine le_trans
        (blackburnMaxFunc_antitone_right hn (by linarith : (n - 1) * q ≤ n * (fl + 1))
          (by omega : fl + 1 ≤ l) (by omega : l ≤ q)) ?_
      rcases eq_or_ne m 0 with hm0 | hm_pos
      · have hmul : n * fl = (n - 1) * q := by linarith
        exact blackburnMaxFunc_antitone_right hn (by linarith) (Nat.le_succ fl)
          (le_trans (Nat.add_le_add_right hfl_le_q1 1) (by omega : q - 1 + 1 ≤ q))
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_pos
        by_cases hn2_eq : n = 2
        · subst hn2_eq
          have hm_eq1 : m = 1 := by omega
          have hq_eq : q = 2 * fl + 1 := by simp only [Nat.reduceSub] at hdiv_mod; omega
          rw [blackburnMaxFunc_def, blackburnMaxFunc_def, hq_eq]
          simp only [Nat.reduceSub, pow_one]
          have hsub1 : 2 * fl + 1 - (fl + 1) = fl := by omega
          have hsub2 : 2 * fl + 1 - fl = fl + 1 := by omega
          rw [hsub1, hsub2, mul_comm]
        have hn3 : 3 ≤ n := by omega
        have h2m : 2 * m ≤ n := by omega
        have hstep : ∀ d, 3 + d ≤ n → nhalvesF q n m (3 + d + 1) ≤ nhalvesF q n m 3 := by
          intro d
          induction d with
          | zero => intro _; exact nhalvesF_antitone (by omega) hm1 h2m le_rfl hn3
          | succ d ihd =>
            intro hd
            exact (nhalvesF_antitone (by omega) hm1 h2m (by omega) (by omega)).trans
              (ihd (by omega))
        have hnhalves : nhalvesF q n m (n + 1) ≤ nhalvesF q n m 3 := by
          have h := hstep (n - 3) (by omega)
          rwa [show 3 + (n - 3) + 1 = n + 1 by omega] at h
        have hr_eq : (((n - 1 : ℕ) * q - m : ℤ) : ℚ) / (n : ℚ) = (fl : ℚ) := by
          have hsub : ((n - 1 : ℕ) * q : ℤ) - (m : ℤ) = (fl : ℤ) * (n : ℤ) := by
            have hnat : (n - 1) * q = n * fl + m := hdiv_mod.symm
            have hint : (((n - 1) * q : ℕ) : ℤ) = (n : ℤ) * (fl : ℤ) + (m : ℤ) := by
              exact_mod_cast hnat
            linarith
          rw [hsub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          exact mul_div_cancel_right₀ _ (by positivity)
        have hFC : (blackburnMaxFunc q n fl : ℚ) - (blackburnMaxFunc q n (fl + 1) : ℚ) =
            nhalvesF q n m 3 := by
          dsimp only [blackburnMaxFunc, nhalvesF]
          have hemp : Finset.Icc 2 (3 - 2) = ∅ := by decide
          rw [hr_eq, hemp, Finset.prod_empty, mul_one]
          have hpow1 : ((fl : ℚ) + 1) ^ (n - 1) =
              (fl : ℚ) ^ (n - 1) +
                ∑ i ∈ Finset.range (n - 1), ((n - 1).choose i : ℚ) * (fl : ℚ) ^ i := by
            rw [add_pow]
            simp only [one_pow, mul_one]
            rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, add_comm]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          have hsum_split :
              (∑ i ∈ Finset.range (n - 1), ((n - 1).choose i : ℚ) * (fl : ℚ) ^ i) =
              (∑ i ∈ Finset.range (n - 2), ((n - 1).choose i : ℚ) * (fl : ℚ) ^ i) +
                ((n - 1).choose (n - 2) : ℚ) * (fl : ℚ) ^ (n - 2) := by
            rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ]
          have hchoose_n2 : ((n - 1).choose (n - 2) : ℚ) = (n : ℚ) - 1 := by
            rw [← Nat.choose_symm (by omega : n - 2 ≤ n - 1),
              show n - 1 - (n - 2) = 1 by omega, Nat.choose_one_right,
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hfl_pow : (fl : ℚ) ^ (n - 1) = (fl : ℚ) * (fl : ℚ) ^ (n - 2) := by
            rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
          have hq_fl1 : ((q - (fl + 1) : ℕ) : ℚ) = (q : ℚ) - (fl : ℚ) - 1 := by
            have hfl1_le : fl + 1 ≤ q :=
              le_trans (Nat.add_le_add_right hfl_le_q1 1) (by omega : q - 1 + 1 ≤ q)
            have : ((q - (fl + 1) : ℕ) : ℤ) = (q : ℤ) - (fl : ℤ) - 1 := by omega
            exact_mod_cast this
          have hq_fl : ((q - fl : ℕ) : ℚ) = (q : ℚ) - (fl : ℚ) := by
            have hfl_le : fl ≤ q := le_trans hfl_le_q1 (Nat.sub_le q 1)
            have : ((q - fl : ℕ) : ℤ) = (q : ℤ) - (fl : ℤ) := by omega
            exact_mod_cast this
          push_cast
          rw [hq_fl, hq_fl1, hpow1, hsum_split, hchoose_n2, hfl_pow]
          have hm_eq : (m : ℚ) = ((n : ℚ) - 1) * (q : ℚ) - (n : ℚ) * (fl : ℚ) := by
            have := congrArg (Nat.cast (R := ℚ)) hdiv_mod
            push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
            linarith
          have hn_ne : (n : ℚ) ≠ 0 := by positivity
          field_simp
          rw [hm_eq]
          ring
        have hnhalves_nonneg : 0 ≤ nhalvesF q n m (n + 1) := by
          dsimp only [nhalvesF]
          have hrng : n + 1 - (n + 1) = 0 := Nat.sub_self _
          rw [hrng, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero, mul_one]
          have hm_lt : m + 1 ≤ n := by linarith
          refine mul_nonneg ?_ (Finset.prod_nonneg fun i hi ↦ ?_)
          · have hint : ((m : ℤ) + 1) ≤ (n : ℤ) := by exact_mod_cast hm_lt
            have : (0 : ℤ) ≤ (n : ℤ) - (m : ℤ) - 1 := by linarith
            exact_mod_cast this
          · rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
            have hnum : (0 : ℚ) ≤ ((n - i : ℤ) : ℚ) := by
              exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ) - (i : ℤ))
            exact div_nonneg hnum (by positivity)
        have hsub_nonneg :
            (0 : ℚ) ≤ (blackburnMaxFunc q n fl : ℚ) - (blackburnMaxFunc q n (fl + 1) : ℚ) := by
          linarith
        exact_mod_cast (sub_nonneg.mp hsub_nonneg)

/-- Strict optimality and uniqueness in Proposition 12 (`\label{proposition:blackburn_optimalsize}`,
`lines 873–925`): for `3 ≤ n` and `2 ≤ q`, the maximizing parameter `l* ∈ {1, ..., q - 1}` in each
of the three cases of Proposition 12 strictly beats every `l ∈ {1, ..., q - 1}` with `l ≠ l*`. -/
theorem blackburnMaxFunc_strict_optimal_cases {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    (n ∣ q → (n - 1) * q / n ∈ Finset.Icc 1 (q - 1) ∧
      ∀ l ∈ Finset.Icc 1 (q - 1), l ≠ (n - 1) * q / n →
        blackburnMaxFunc q n l < blackburnMaxFunc q n ((n - 1) * q / n)) ∧
    ((n - 1) * q % n = n - 1 → ((n - 1) * q + n - 1) / n ∈ Finset.Icc 1 (q - 1) ∧
      ∀ l ∈ Finset.Icc 1 (q - 1), l ≠ ((n - 1) * q + n - 1) / n →
        blackburnMaxFunc q n l < blackburnMaxFunc q n (((n - 1) * q + n - 1) / n)) ∧
    ((n - 1) * q % n ≤ n / 2 → (n - 1) * q / n ∈ Finset.Icc 1 (q - 1) ∧
      ∀ l ∈ Finset.Icc 1 (q - 1), l ≠ (n - 1) * q / n →
        blackburnMaxFunc q n l < blackburnMaxFunc q n ((n - 1) * q / n)) := by
  have hn_pos : 0 < n := by omega
  have hn1 : (n - 1) + 1 = n := by omega
  have hfl_mem : (n - 1) * q / n ∈ Finset.Icc 1 (q - 1) := by
    refine Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hn_pos).mpr (by nlinarith), ?_⟩
    have : (n - 1) * q / n < q := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by nlinarith)
    omega
  have hopt := blackburnMaxFunc_optimal_cases (q := q) (n := n) hq (by omega)
  refine ⟨fun hdvd ↦ ⟨hfl_mem, fun l hl hne ↦
      blackburnMaxFunc_lt_of_maximizer hn hfl_mem (hopt.1 hdvd) hl hne⟩,
    fun hmod ↦ ?_,
    fun hmod ↦ ⟨hfl_mem, fun l hl hne ↦
      blackburnMaxFunc_lt_of_maximizer hn hfl_mem (hopt.2.2 hmod) hl hne⟩⟩
  set fl := (n - 1) * q / n
  have hdiv_mod : n * fl + (n - 1) = (n - 1) * q := by
    have h := Nat.div_add_mod ((n - 1) * q) n
    rw [hmod] at h
    exact h
  have hn2 : (n - 2) + 2 = n := by omega
  have hceil : ((n - 1) * q + n - 1) / n = fl + 1 := by
    have hrew : (n - 1) * q + n - 1 = n * (fl + 1) + (n - 2) := by
      have hadd : (n - 1) * q + (n - 1) = (n - 1) * q + n - 1 := by omega
      linarith
    rw [hrew, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt (by omega : n - 2 < n), add_zero]
  have hceil_mem : ((n - 1) * q + n - 1) / n ∈ Finset.Icc 1 (q - 1) := by
    rw [hceil]
    have hmul_lt : n * (fl + 1) < n * q := by nlinarith
    have hlt_q : fl + 1 < q := Nat.lt_of_mul_lt_mul_left hmul_lt
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 fl, Nat.le_sub_one_of_lt hlt_q⟩
  exact ⟨hceil_mem, fun l hl hne ↦
    blackburnMaxFunc_lt_of_maximizer hn hceil_mem (hopt.2.1 hmod) hl hne⟩

/-- Proposition 12 (`\label{proposition:blackburn_optimalsize}`, `lines 873–925`, code-level
uniqueness statement): if `C = blackburnCode n (n - 1) J S` (`3 ≤ n`, `2 ≤ |α|`) has maximum
cardinality among all non-empty alphabet partitions `(I', J')` and subsets `S' ⊆ (I')^{n-1}`, then
`S = I^{n-1}` and the parameter `|I|` is uniquely given by the formula of Proposition 12. -/
theorem eq_optimal_param_of_max_blackburnCode_top {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 3 ≤ n) (hq : 2 ≤ Fintype.card α)
    {I J : Finset α} (hunion : I ∪ J = Finset.univ) (hdisj : Disjoint I J)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    {S : Finset (List α)} (hS : ∀ s ∈ S, s.length = n - 1 ∧ ∀ a ∈ s, a ∈ I)
    (hmax : ∀ (I' J' : Finset α) (S' : Finset (List α)),
      I' ∪ J' = Finset.univ → Disjoint I' J' → I'.Nonempty → J'.Nonempty →
      (∀ s ∈ S', s.length = n - 1 ∧ ∀ a ∈ s, a ∈ I') →
      (blackburnCode n (n - 1) J' S').card ≤ (blackburnCode n (n - 1) J S).card) :
    let q := Fintype.card α
    S = wordSetPow (I.image fun a ↦ [a]) (n - 1) ∧
    (n ∣ q → I.card = (n - 1) * q / n) ∧
    ((n - 1) * q % n = n - 1 → I.card = ((n - 1) * q + n - 1) / n) ∧
    ((n - 1) * q % n ≤ n / 2 → I.card = (n - 1) * q / n) := by
  set q := Fintype.card α
  have hI_mem : I.card ∈ Finset.Icc 1 (q - 1) := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hsum
    have := Finset.card_pos.mpr hI
    have := Finset.card_pos.mpr hJ
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfunc_le : ∀ l ∈ Finset.Icc 1 (q - 1),
      blackburnMaxFunc q n l ≤ (blackburnCode n (n - 1) J S).card := by
    intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlq⟩
    have hl_univ : l ≤ (Finset.univ : Finset α).card := by
      rw [Finset.card_univ]; change l ≤ q; omega
    obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hl_univ
    set J' := Finset.univ \ I'
    have hunion' : I' ∪ J' = Finset.univ := Finset.union_sdiff_of_subset hI'sub
    have hdisj' : Disjoint I' J' := disjoint_sdiff_self_right
    have hJ'card : J'.card = q - l := by
      rw [Finset.card_sdiff_of_subset hI'sub, Finset.card_univ, hI'card]
    have hI'ne : I'.Nonempty := Finset.card_pos.mp (by omega)
    have hJ'ne : J'.Nonempty := Finset.card_pos.mp (by omega)
    set S' := wordSetPow (I'.image fun a ↦ [a]) (n - 1)
    have hS' : ∀ s ∈ S', s.length = n - 1 ∧ ∀ a ∈ s, a ∈ I' :=
      fun s hs ↦ (mem_wordSetPow_image_singleton_iff I' (n - 1) s).mp hs
    have hle := hmax I' J' S' hunion' hdisj' hI'ne hJ'ne hS'
    rwa [card_blackburnCode_top (by omega) I' J', hI'card, hJ'card, ← blackburnMaxFunc_def] at hle
  have hcard_eq : (blackburnCode n (n - 1) J S).card = blackburnMaxFunc q n I.card :=
    le_antisymm (card_blackburnCode_top_le (by omega) hunion hdisj hS) (hfunc_le I.card hI_mem)
  have hS_eq : S = wordSetPow (I.image fun a ↦ [a]) (n - 1) :=
    (card_blackburnCode_top_eq_iff (by omega) hunion hdisj hJ hS).mp hcard_eq
  have hstrict := blackburnMaxFunc_strict_optimal_cases hq hn
  refine ⟨hS_eq, fun hdvd ↦ ?_, fun hmod ↦ ?_, fun hmod ↦ ?_⟩
  · by_contra hne
    have hlt := (hstrict.1 hdvd).2 I.card hI_mem hne
    have hge := hfunc_le ((n - 1) * q / n) (hstrict.1 hdvd).1
    omega
  · by_contra hne
    have hlt := (hstrict.2.1 hmod).2 I.card hI_mem hne
    have hge := hfunc_le (((n - 1) * q + n - 1) / n) (hstrict.2.1 hmod).1
    omega
  · by_contra hne
    have hlt := (hstrict.2.2 hmod).2 I.card hI_mem hne
    have hge := hfunc_le ((n - 1) * q / n) (hstrict.2.2 hmod).1
    omega

/-- Remark 2 (`lines 885–890`): for `n = 11` and `q = 16` (`(n - 1)q mod n = 6`, strictly between
`n / 2 = 5` and `n - 1 = 10`), `l = ⌊160 / 11⌋ = 14` yields `578,509,309,952` codewords whereas
`l = ⌈160 / 11⌉ = 15` yields `576,650,390,625` codewords. -/
theorem remark2_n11_q16_values :
    blackburnMaxFunc 16 11 14 = 578509309952 ∧
    blackburnMaxFunc 16 11 15 = 576650390625 ∧
    blackburnMaxFunc 16 11 15 < blackburnMaxFunc 16 11 14 := by
  decide

end NhalvesAndBlackburnOptimal

end Papers.arxiv_2307_12593
