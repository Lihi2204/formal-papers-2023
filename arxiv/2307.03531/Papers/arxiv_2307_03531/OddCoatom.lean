module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03531.UpSetPartition
public import Papers.arxiv_2307_03531.OddCoatomArith

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Odd-$n$ Non-Singleton Common Upward Closure Elimination

This module rules out Cross-Sperner pairs $(\mathcal{F}, \mathcal{G})$ on $[2d + 1]$ ($d \ge 1$)
that attain $|\mathcal{I}(\mathcal{F}, \mathcal{G})| \ge (2^d - 1)(2^{d+1} - 1)$ while having
at least two sets in the common upward closure `upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢`.

## Main declarations

* `Papers.arxiv_2307_03531.odd_c_ge_two_absurd`: eliminates the case
  `2 ≤ #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)` whenever
  `(2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ #(interFamily ℱ 𝒢)` for all `1 ≤ d`, without assuming
  any coatom-avoidance hypothesis.

## Source correspondence

* Section 2, Lemma 2.1 and Lemma 2.4 (`main.tex`, lines 177–207): elimination of `2 ≤ #(upSet (2
  * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)` for
  extremal Cross-Sperner pairs in the odd case $n = 2d + 1$.
-/

public section

open Finset

namespace Papers.arxiv_2307_03531

section OddCGeSeven

private lemma odd_upSet_card_gt_pow {d a b c : ℕ} (hd : 1 ≤ d) (hc2 : 2 ≤ c)
    (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hsum : a + b + c ≤ 3 * 2 ^ d - 1) : 2 ^ d < a + c := by
  by_contra hle
  have hX2 : 2 ≤ 2 ^ d := (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by omega) hd
  have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  rw [hpowd1] at hprod
  have ha_nat : a ≤ 2 ^ d - 2 := by omega
  have hab_nat : a + b ≤ 3 * 2 ^ d - 3 := by omega
  have h1X : 1 ≤ 2 ^ d := by omega
  have h1_2X : 1 ≤ 2 * 2 ^ d := by omega
  have h3X : 3 ≤ 3 * 2 ^ d := by omega
  zify [h1X, h1_2X, hX2, h3X] at hprod ha_nat hab_nat
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hXz : (2 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast hX2
  have hsq : 0 ≤ ((2 : ℤ) ^ d - 2 - a) * (2 * (2 : ℤ) ^ d - 1 - a) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma odd_upSet_card_lt_pow {d a b c : ℕ} (hd : 1 ≤ d)
    (hbc : 2 ^ d < b + c) (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hsum : a + b + c ≤ 3 * 2 ^ d - 1) : a + c < 2 ^ (d + 1) := by
  by_contra hge
  have hX2 : 2 ≤ 2 ^ d := (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by omega) hd
  have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  rw [hpowd1] at hprod hge
  have hb_le : b ≤ 2 ^ d - 1 := by omega
  have ha_le : a ≤ 2 * 2 ^ d - 2 := by omega
  have hlt : a * b < (2 ^ d - 1) * (2 * 2 ^ d - 1) := by
    calc a * b ≤ (2 * 2 ^ d - 2) * (2 ^ d - 1) := Nat.mul_le_mul ha_le hb_le
      _ = (2 ^ d - 1) * (2 * 2 ^ d - 2) := Nat.mul_comm _ _
      _ < (2 ^ d - 1) * (2 * 2 ^ d - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma odd_c_le_sub_upSet_card {d a b c : ℕ} (hd : 1 ≤ d)
    (hauc : a + c < 2 ^ (d + 1)) (hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b)
    (hsum : a + b + c ≤ 3 * 2 ^ d - 1) : c ≤ 2 ^ (d + 1) - (a + c) := by
  set s := 2 ^ (d + 1) - (a + c)
  by_contra hlt
  have hs1 : 1 ≤ s := by omega
  have hsc : s + 1 ≤ c := by omega
  have hX2 : 2 ≤ 2 ^ d := (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by omega) hd
  have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  rw [hpowd1] at hprod hauc
  have h1X : 1 ≤ 2 ^ d := by omega
  have h1_2X : 1 ≤ 2 * 2 ^ d := by omega
  have hs_nat : a + c + s = 2 * 2 ^ d := by dsimp only [s]; rw [hpowd1]; omega
  have hb_nat : b ≤ 2 ^ d - 1 + s := by omega
  zify [h1X, h1_2X] at hprod hs_nat hb_nat hsc hs1
  have hXz : (2 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast hX2
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have ht1 : (0 : ℤ) ≤ ((c : ℤ) - s - 1) * (2 : ℤ) ^ d :=
    mul_nonneg (by linarith) (by linarith)
  have ht2 : (0 : ℤ) ≤ ((s : ℤ) + c) * (s - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma odd_partition_bounds_of_c_ge_two {d : ℕ} (hd : 1 ≤ d) {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair (2 * d + 1) ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hge : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ #(interFamily ℱ 𝒢))
    (hc2 : 2 ≤ #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)) :
    let a := #(upSet (2 * d + 1) ℱ \ upSet (2 * d + 1) 𝒢)
    let b := #(upSet (2 * d + 1) 𝒢 \ upSet (2 * d + 1) ℱ)
    let c := #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)
    (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b ∧
    a + b + c ≤ 3 * 2 ^ d - 1 ∧
    2 ^ d < a + c ∧ a + c < 2 ^ (d + 1) ∧
    2 ^ d < b + c ∧ b + c < 2 ^ (d + 1) ∧
    c ≤ 2 ^ (d + 1) - (a + c) ∧ c ≤ 2 ^ (d + 1) - (b + c) := by
  intro a b c
  obtain ⟨_, hmul, hsum⟩ := partition_upSet_bounds h hℱne h𝒢ne
  have hprod : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ a * b := hge.trans hmul
  have hpow_split : (2 ^ d - 1) * (2 ^ (d + 1) - 1) + (3 * 2 ^ d - 1) = 2 ^ (2 * d + 1) := by
    have h3 : 1 ≤ 3 * 2 ^ d := by have := Nat.one_le_two_pow (n := d); omega
    zify [Nat.one_le_two_pow (n := d), Nat.one_le_two_pow (n := d + 1), h3]
    rw [pow_succ (2 : ℤ) d, pow_succ (2 : ℤ) (2 * d), two_mul, pow_add]; ring
  have hsum_le : a + b + c ≤ 3 * 2 ^ d - 1 := by
    change #(interFamily ℱ 𝒢) + a + b + c ≤ 2 ^ (2 * d + 1) at hsum
    omega
  have hprod_ba : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ b * a := mul_comm a b ▸ hprod
  have hsum_ba : b + a + c ≤ 3 * 2 ^ d - 1 := by omega
  have ha_lb := odd_upSet_card_gt_pow hd hc2 hprod hsum_le
  have hb_lb := odd_upSet_card_gt_pow hd hc2 hprod_ba hsum_ba
  have ha_ub := odd_upSet_card_lt_pow hd hb_lb hprod hsum_le
  have hb_ub := odd_upSet_card_lt_pow hd ha_lb hprod_ba hsum_ba
  have hca := odd_c_le_sub_upSet_card hd ha_ub hprod hsum_le
  have hcb := odd_c_le_sub_upSet_card hd hb_ub hprod_ba hsum_ba
  exact ⟨hprod, hsum_le, ha_lb, ha_ub, hb_lb, hb_ub, hca, hcb⟩

private lemma exists_pow_two_le_lt {s : ℕ} (hs : 1 ≤ s) :
    ∃ m : ℕ, 2 ^ m ≤ s ∧ s < 2 ^ (m + 1) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs1 : s = 1
    · subst hs1; exact ⟨0, by decide, by decide⟩
    · obtain ⟨m, hm1, hm2⟩ := ih (s / 2) (Nat.div_lt_self hs (by decide)) (by omega)
      refine ⟨m + 1, ?_, ?_⟩ <;> rw [pow_succ'] <;> omega

private lemma odd_d8_tail_absurd {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair 17 ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hge : (2 ^ 8 - 1) * (2 ^ (8 + 1) - 1) ≤ #(interFamily ℱ 𝒢))
    (hc7 : 7 ≤ #(upSet 17 ℱ ∩ upSet 17 𝒢))
    (ha_tail : 504 ≤ #(upSet 17 ℱ)) : False := by
  have hc7' : 7 ≤ #(upSet (2 * 8 + 1) ℱ ∩ upSet (2 * 8 + 1) 𝒢) := hc7
  obtain ⟨hprod, hsum_le, _, ha_ub, hb_lb, hb_ub, _, _⟩ :=
    odd_partition_bounds_of_c_ge_two (d := 8) (by decide) h hℱne h𝒢ne hge (by omega)
  set a := #(upSet 17 ℱ \ upSet 17 𝒢)
  set b := #(upSet 17 𝒢 \ upSet 17 ℱ)
  set c := #(upSet 17 ℱ ∩ upSet 17 𝒢)
  set gaps := 3 * 2 ^ 8 - 1 - (a + b + c)
  have ha_eq : #(upSet 17 ℱ) = a + c := (card_sdiff_add_card_inter _ _).symm
  have hb_eq : #(upSet 17 𝒢) = b + c := by
    rw [← card_sdiff_add_card_inter (upSet 17 𝒢) (upSet 17 ℱ), inter_comm]
  have ha_lb' : 504 ≤ a + c := ha_eq ▸ ha_tail
  have hc17 : c ≤ 17 := by
    by_contra hlt
    have hmul : a * b ≤ 493 * 263 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hwt := weight_contradiction_of_lt_pow (d := 8) (by decide) h hℱne h𝒢ne hge ha_ub hb_ub
    (c_lb := 0) le_rfl (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hrat := oddLarge_d8_tail_rat (gaps := gaps) (F := colexSum (7 / 3 : ℚ))
    (colexSum_mono (by norm_num))
    (fun q m ↦ by rw [colexSum_seven_thirds_mul_pow_two, weight73_apply])
    hc7 hc17 ha_lb' (by simpa using ha_ub) (by simpa using hb_lb)
    (by norm_num at hprod; exact hprod) (by omega)
  have h17 : 2 * 8 + 1 = 17 := rfl
  have hgaps : 3 * 2 ^ 8 - 1 - (#(upSet 17 ℱ \ upSet 17 𝒢) +
      #(upSet 17 𝒢 \ upSet 17 ℱ) + #(upSet 17 ℱ ∩ upSet 17 𝒢)) = gaps := rfl
  rw [h17, ha_eq, hb_eq, hgaps, sub_zero, sub_zero] at hwt
  norm_num at hwt hrat
  linarith

private lemma odd_subpart1_ge9_absurd {d : ℕ} (hd9 : 9 ≤ d) {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair (2 * d + 1) ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hge : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ #(interFamily ℱ 𝒢))
    (hc7 : 7 ≤ #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢))
    (ha_tail : 2 ^ (d + 1) - 2 ^ (d - 5) ≤ #(upSet (2 * d + 1) ℱ)) : False := by
  obtain ⟨hprod, hsum_le, _, ha_ub, _, hb_ub, hca, _⟩ :=
    odd_partition_bounds_of_c_ge_two (by omega) h hℱne h𝒢ne hge (by omega)
  set a := #(upSet (2 * d + 1) ℱ \ upSet (2 * d + 1) 𝒢)
  set b := #(upSet (2 * d + 1) 𝒢 \ upSet (2 * d + 1) ℱ)
  set c := #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)
  set gaps := 3 * 2 ^ d - 1 - (a + b + c)
  have ha_eq : #(upSet (2 * d + 1) ℱ) = a + c := (card_sdiff_add_card_inter _ _).symm
  have hb_eq : #(upSet (2 * d + 1) 𝒢) = b + c := by
    rw [← card_sdiff_add_card_inter (upSet _ 𝒢) (upSet _ ℱ), inter_comm]
  have ha_tail' : 2 ^ (d + 1) - 2 ^ (d - 5) ≤ a + c := ha_eq ▸ ha_tail
  set s := 2 ^ (d + 1) - (a + c)
  have hs_ge7 : 7 ≤ s := by dsimp only [s]; omega
  have hpow5_le : 2 ^ (d - 5) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hs_le : s ≤ 2 ^ (d - 5) := by dsimp only [s]; omega
  obtain ⟨m, hm1, hm2⟩ := exists_pow_two_le_lt (by omega : 1 ≤ s)
  have hm2_ge : 2 ≤ m := by
    by_contra hm_lt
    have hm1_le : m + 1 ≤ 2 := by omega
    have h4 : 2 ^ (m + 1) ≤ 4 :=
      (Nat.pow_le_pow_right (by omega) hm1_le).trans (by decide)
    omega
  have hm_le_d5 : m ≤ d - 5 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (hm1.trans hs_le)
  have hmd5 : m + 5 ≤ d := by omega
  have hgap_lt : gaps < s := by
    by_contra hgap_ge
    have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    have hX2 : 2 ≤ 2 ^ d := (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by omega) (by omega)
    have hb_le : b ≤ 2 ^ d - 1 := by dsimp only [s, gaps] at *; omega
    have ha_le : a ≤ 2 ^ (d + 1) - 2 := by dsimp only [s] at *; omega
    have hlt : a * b < (2 ^ d - 1) * (2 ^ (d + 1) - 1) := by
      calc a * b ≤ (2 ^ (d + 1) - 2) * (2 ^ d - 1) := Nat.mul_le_mul ha_le hb_le
        _ = (2 ^ d - 1) * (2 ^ (d + 1) - 2) := Nat.mul_comm _ _
        _ < (2 ^ d - 1) * (2 ^ (d + 1) - 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hFA_le : colexSum (7 / 3 : ℚ) (a + c) ≤
      (10 / 3 : ℚ) ^ (d + 1) - (7 / 3 : ℚ) ^ (d + 1 - m) * (10 / 3 : ℚ) ^ m := by
    have hac_le : a + c ≤ 2 ^ (d + 1) - 2 ^ m := by dsimp only [s] at *; omega
    exact (colexSum_mono (by norm_num) hac_le).trans_eq
      (colexSum_seven_thirds_sub_pow_two (d := d) (m := m) (by omega))
  have hFB_le : colexSum (7 / 3 : ℚ) (b + c) ≤
      (10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2) := by
    have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    have hbc_le : b + c ≤ 2 ^ d - 1 + 2 * s := by dsimp only [s] at *; omega
    exact (colexSum_mono (by norm_num) hbc_le).trans
      (colexSum_seven_thirds_add_pow_lt_bound (by omega) hm2)
  have hprod_le :
      colexSum (7 / 3 : ℚ) (a + c) * colexSum (7 / 3 : ℚ) (b + c) ≤
        ((10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2)) *
          ((10 / 3 : ℚ) ^ (d + 1) - (7 / 3 : ℚ) ^ (d + 1 - m) * (10 / 3 : ℚ) ^ m) := by
    rw [mul_comm (colexSum (7 / 3 : ℚ) (a + c))]
    exact mul_le_mul hFB_le hFA_le (colexSum_nonneg (by norm_num) _) (by positivity)
  have hg_le : (gaps : ℚ) ≤ (s : ℚ) - 1 := by
    have h1 : gaps + 1 ≤ s := by omega
    have h2 : ((gaps + 1 : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hwt := weight_contradiction_of_lt_pow (by omega) h hℱne h𝒢ne hge ha_ub hb_ub
    (c_lb := 0) le_rfl (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hgaps : 3 * 2 ^ d - 1 - (#(upSet (2 * d + 1) ℱ \ upSet (2 * d + 1) 𝒢) +
      #(upSet (2 * d + 1) 𝒢 \ upSet (2 * d + 1) ℱ) +
      #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)) = gaps := rfl
  rw [ha_eq, hb_eq, hgaps, sub_zero, sub_zero] at hwt
  have hg_term : (gaps : ℚ) * (7 / 3 : ℚ) ^ (2 * d + 1) ≤
      ((s : ℚ) - 1) * (7 / 3 : ℚ) ^ (2 * d + 1) :=
    mul_le_mul_of_nonneg_right hg_le (by positivity)
  by_cases hm3 : m ≤ 3
  · have hrat := oddLarge_subpart1_m2_3_rat hd9 hm2_ge hm3 hm1 hm2
    linarith
  · have hrat := oddLarge_subpart1_rat hd9 (by omega) hmd5 hm1 hm2
    linarith

private lemma odd_c_ge_seven_absurd {d : ℕ} (hd4 : 4 ≤ d) {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair (2 * d + 1) ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hge : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ #(interFamily ℱ 𝒢))
    (hc7 : 7 ≤ #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)) : False := by
  obtain ⟨hℱn, h𝒢n, _⟩ := isCrossSpernerPair_iff.1 h
  obtain ⟨hprod, hsum_le, ha_lb, ha_ub, hb_lb, hb_ub, hca, hcb⟩ :=
    odd_partition_bounds_of_c_ge_two (by omega) h hℱne h𝒢ne hge (by omega)
  set a := #(upSet (2 * d + 1) ℱ \ upSet (2 * d + 1) 𝒢)
  set b := #(upSet (2 * d + 1) 𝒢 \ upSet (2 * d + 1) ℱ)
  set c := #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)
  set gaps := 3 * 2 ^ d - 1 - (a + b + c)
  have ha_eq : #(upSet (2 * d + 1) ℱ) = a + c := (card_sdiff_add_card_inter _ _).symm
  have hb_eq : #(upSet (2 * d + 1) 𝒢) = b + c := by
    rw [← card_sdiff_add_card_inter (upSet _ 𝒢) (upSet _ ℱ), inter_comm]
  by_cases hd4_eq : d = 4
  · subst hd4_eq
    have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
    norm_num at hprod hsum_le
    nlinarith
  by_cases hd5_eq : d = 5
  · subst hd5_eq
    have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
    norm_num at hprod hsum_le
    nlinarith
  by_cases hd6_eq : d = 6
  · subst hd6_eq
    have hclb := sum_pow_inter_upSet_ge_of_card_ge hℱn h𝒢n hℱne h𝒢ne (k := 6) (by omega)
    have hclb' : (15 : ℚ) ≤ ∑ S ∈ upSet 13 ℱ ∩ upSet 13 𝒢,
        (7 / 3 : ℚ) ^ #(groundSet 13 \ S) := by norm_num at hclb; exact hclb
    have hwt := weight_contradiction_of_lt_pow (d := 6) (by decide) h hℱne h𝒢ne hge ha_ub hb_ub
      (c_lb := 15) (by norm_num) hclb'
    have hrat := oddLarge_d6_rat (gaps := gaps) (F := colexSum (7 / 3 : ℚ))
      (colexSum_mono (by norm_num))
      (fun q m ↦ by rw [colexSum_seven_thirds_mul_pow_two, weight73_apply])
      hc7 (by simpa using ha_lb) (by simpa using ha_ub)
      (by simpa using hb_lb) (by simpa using hb_ub)
      (by norm_num at hprod; exact hprod) (by omega)
    have hgaps : 3 * 2 ^ 6 - 1 - (#(upSet 13 ℱ \ upSet 13 𝒢) +
        #(upSet 13 𝒢 \ upSet 13 ℱ) + #(upSet 13 ℱ ∩ upSet 13 𝒢)) = gaps := rfl
    rw [ha_eq, hb_eq, hgaps] at hwt
    norm_num at hwt hrat
    linarith
  by_cases hd7_eq : d = 7
  · subst hd7_eq
    have ha252 : a + c < 252 := by norm_num at hca; omega
    have hb252 : b + c < 252 := by norm_num at hcb; omega
    have hgaps : 3 * 2 ^ 7 - 1 - (#(upSet 15 ℱ \ upSet 15 𝒢) +
        #(upSet 15 𝒢 \ upSet 15 ℱ) + #(upSet 15 ℱ ∩ upSet 15 𝒢)) = gaps := rfl
    by_cases hc15 : c ≤ 15
    · have hclb := sum_pow_inter_upSet_ge_of_card_ge hℱn h𝒢n hℱne h𝒢ne (k := 6) (by omega)
      have hclb' : (15 : ℚ) ≤ ∑ S ∈ upSet 15 ℱ ∩ upSet 15 𝒢,
          (7 / 3 : ℚ) ^ #(groundSet 15 \ S) := by norm_num at hclb; exact hclb
      have hwt := weight_contradiction_of_lt_pow (d := 7) (by decide) h hℱne h𝒢ne hge
        ha_ub hb_ub (c_lb := 15) (by norm_num) hclb'
      have hrat := oddLarge_d7_c7_15_rat (gaps := gaps) (F := colexSum (7 / 3 : ℚ))
        (colexSum_mono (by norm_num))
        (fun q m ↦ by rw [colexSum_seven_thirds_mul_pow_two, weight73_apply])
        hc7 hc15 (by simpa using ha_lb) ha252 (by simpa using hb_lb) hb252
        (by norm_num at hprod; exact hprod) (by omega)
      rw [ha_eq, hb_eq, hgaps] at hwt
      norm_num at hwt hrat
      linarith
    · have hc16 : 16 ≤ c := by omega
      have hclb := sum_pow_inter_upSet_ge_of_card_ge hℱn h𝒢n hℱne h𝒢ne (k := 15) (by omega)
      have hclb' : (36 : ℚ) ≤ ∑ S ∈ upSet 15 ℱ ∩ upSet 15 𝒢,
          (7 / 3 : ℚ) ^ #(groundSet 15 \ S) := by norm_num at hclb; exact hclb
      have hwt := weight_contradiction_of_lt_pow (d := 7) (by decide) h hℱne h𝒢ne hge
        ha_ub hb_ub (c_lb := 36) (by norm_num) hclb'
      have hrat := oddLarge_d7_rat (gaps := gaps) (F := colexSum (7 / 3 : ℚ))
        (colexSum_mono (by norm_num)) (fun q m ↦ colexSum_seven_thirds_mul_pow_two q m)
        (by simpa using ha_lb) ha252 (by simpa using hb_lb) hb252
        (by norm_num at hprod; exact hprod) (by omega) hc16
      rw [ha_eq, hb_eq, hgaps] at hwt
      norm_num at hwt hrat
      linarith
  by_cases hd8_eq : d = 8
  · subst hd8_eq
    by_cases hboth : a + c < 504 ∧ b + c < 504
    · have hwt := weight_contradiction_of_lt_pow (d := 8) (by decide) h hℱne h𝒢ne hge
        ha_ub hb_ub (c_lb := 0) le_rfl (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hrat := oddLarge_d_ge8_rat (d := 8) (gaps := gaps) (by decide)
        (colexSum_mono (by norm_num)) (fun q m ↦ colexSum_seven_thirds_mul_pow_two q m)
        (by simpa using ha_lb) (by change a + c < 2 ^ 9 - 2 ^ 3; omega)
        (by simpa using hb_lb) (by change b + c < 2 ^ 9 - 2 ^ 3; omega)
        hprod (by omega)
      have hgaps : 3 * 2 ^ 8 - 1 - (#(upSet 17 ℱ \ upSet 17 𝒢) +
          #(upSet 17 𝒢 \ upSet 17 ℱ) + #(upSet 17 ℱ ∩ upSet 17 𝒢)) = gaps := rfl
      rw [ha_eq, hb_eq, hgaps, sub_zero, sub_zero] at hwt
      linarith
    · rcases not_and_or.mp hboth with ha504 | hb504
      · exact odd_d8_tail_absurd h hℱne h𝒢ne hge hc7 (ha_eq ▸ by omega)
      · exact odd_d8_tail_absurd h.symm h𝒢ne hℱne (interFamily_comm ℱ 𝒢 ▸ hge)
          (inter_comm (upSet 17 ℱ) (upSet 17 𝒢) ▸ hc7) (hb_eq ▸ by omega)
  · have hd9 : 9 ≤ d := by omega
    by_cases hboth : a + c < 2 ^ (d + 1) - 2 ^ (d - 5) ∧ b + c < 2 ^ (d + 1) - 2 ^ (d - 5)
    · have hwt := weight_contradiction_of_lt_pow (by omega) h hℱne h𝒢ne hge ha_ub hb_ub
        (c_lb := 0) le_rfl (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hrat := oddLarge_d_ge8_rat (gaps := gaps) (by omega) (colexSum_mono (by norm_num))
        (fun q m ↦ colexSum_seven_thirds_mul_pow_two q m)
        ha_lb hboth.1 hb_lb hboth.2 hprod (by omega)
      have hgaps : 3 * 2 ^ d - 1 - (#(upSet (2 * d + 1) ℱ \ upSet (2 * d + 1) 𝒢) +
          #(upSet (2 * d + 1) 𝒢 \ upSet (2 * d + 1) ℱ) +
          #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)) = gaps := rfl
      rw [ha_eq, hb_eq, hgaps, sub_zero, sub_zero] at hwt
      linarith
    · rcases not_and_or.mp hboth with ha_tail | hb_tail
      · exact odd_subpart1_ge9_absurd hd9 h hℱne h𝒢ne hge hc7 (ha_eq ▸ by omega)
      · exact odd_subpart1_ge9_absurd hd9 h.symm h𝒢ne hℱne
          (interFamily_comm ℱ 𝒢 ▸ hge)
          (inter_comm (upSet (2 * d + 1) ℱ) (upSet (2 * d + 1) 𝒢) ▸ hc7) (hb_eq ▸ by omega)

end OddCGeSeven

section OddCoatom

private lemma card_powerset_ge_sub_one (M : Finset ℕ) :
    #(M.powerset.filter fun T ↦ #M - 1 ≤ #T) = #M + 1 := by
  by_cases hM0 : M = ∅
  · subst hM0; decide
  have hMpos : 1 ≤ #M := (nonempty_iff_ne_empty.2 hM0).card_pos
  have hbij : (M.powerset.filter fun T ↦ #M - 1 ≤ #T) =
      insert M (M.image fun u ↦ M.erase u) := by
    ext T
    constructor
    · intro hT
      obtain ⟨hTM_p, hcard⟩ := Finset.mem_filter.1 hT
      have hTM : T ⊆ M := Finset.mem_powerset.1 hTM_p
      by_cases hEq : T = M
      · exact Finset.mem_insert.2 (Or.inl hEq)
      · apply Finset.mem_insert_of_mem
        have hlt : #T < #M := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hTM, hEq⟩)
        have hdiff : #(M \ T) = 1 := by rw [card_sdiff_of_subset hTM]; omega
        obtain ⟨u, hu⟩ := card_eq_one.1 hdiff
        have huM : u ∈ M := (Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self u)).1
        refine Finset.mem_image.2 ⟨u, huM, Eq.symm ?_⟩
        ext z
        constructor
        · intro hzT
          refine Finset.mem_erase.2 ⟨fun hzu ↦ ?_, hTM hzT⟩
          have hz_sdiff : z ∈ M \ T := hu ▸ Finset.mem_singleton.2 hzu
          exact (Finset.mem_sdiff.1 hz_sdiff).2 hzT
        · intro hzE
          obtain ⟨hzu, hzM⟩ := Finset.mem_erase.1 hzE
          by_contra hzT
          have hz_sdiff : z ∈ M \ T := Finset.mem_sdiff.2 ⟨hzM, hzT⟩
          rw [hu, Finset.mem_singleton] at hz_sdiff
          exact hzu hz_sdiff
    · intro hT
      rcases Finset.mem_insert.1 hT with hEq | hT'
      · rw [hEq]; exact Finset.mem_filter.2 ⟨Finset.mem_powerset_self M, by omega⟩
      · rcases Finset.mem_image.1 hT' with ⟨u, huM, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (erase_subset _ _), ?_⟩
        rw [card_erase_of_mem huM]
  have hnotmem : M ∉ M.image (fun u ↦ M.erase u) := by
    intro hm
    rcases Finset.mem_image.1 hm with ⟨u, huM, hEq⟩
    have hcard := congr_arg Finset.card hEq
    rw [card_erase_of_mem huM] at hcard
    omega
  have hinj : Set.InjOn (fun u ↦ M.erase u) ↑M := by
    intro u₁ hu₁ u₂ hu₂ hEq
    dsimp only at hEq
    by_contra hne
    have hu₁_mem : u₁ ∈ M.erase u₂ := Finset.mem_erase.2 ⟨hne, Finset.mem_coe.1 hu₁⟩
    rw [← hEq] at hu₁_mem
    exact (Finset.mem_erase.1 hu₁_mem).1 rfl
  rw [hbij, card_insert_of_notMem hnotmem, card_image_of_injOn hinj]

private lemma odd_coatom_m1_4_arith {d m p q : ℕ} (hd3 : 3 ≤ d)
    (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (hpqm : p + q + m = 2 * d + 1) :
    2 ^ (2 * d + 1) - (m + 1) * (2 ^ p + 2 ^ q - 1) < (2 ^ d - 1) * (2 ^ (d + 1) - 1) := by
  have hX8 : 8 ≤ 2 ^ d := calc
    8 = 2 ^ 3 := by ring
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd3
  have h1_2X : 1 ≤ 2 * 2 ^ d := by omega
  have hpow2d1 : 2 ^ (2 * d + 1) = 2 * (2 ^ d * 2 ^ d) := by
    rw [pow_succ, two_mul, pow_add]; ring
  have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  have hpow_d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ, mul_comm]
  have hpow_dm1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    rw [show d - 1 = d - 2 + 1 by omega, pow_succ, mul_comm]
  have hsum_pq : 3 * 2 ^ d ≤ (m + 1) * (2 ^ p + 2 ^ q - 1) := by
    have h1p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have h_case : (m = 1 ∧ 2 * 2 ^ d ≤ 2 ^ p + 2 ^ q) ∨
        (m = 2 ∧ 2 ^ d + 2 ^ (d - 1) ≤ 2 ^ p + 2 ^ q) ∨
        (m = 3 ∧ 2 * 2 ^ (d - 1) ≤ 2 ^ p + 2 ^ q) ∨
        (m = 4 ∧ 2 ^ (d - 1) + 2 ^ (d - 2) ≤ 2 ^ p + 2 ^ q) := by
      have hprod : 2 ^ p * 2 ^ q = 2 ^ (p + q) := (pow_add 2 p q).symm
      by_cases hm_eq1 : m = 1
      · left; refine ⟨hm_eq1, ?_⟩
        have h2d : 2 ^ p * 2 ^ q = 2 ^ d * 2 ^ d := by
          rw [hprod, ← pow_add]; congr 1; omega
        zify [h1p, h1q] at h2d ⊢
        nlinarith [sq_nonneg ((2 : ℤ) ^ p - (2 : ℤ) ^ q)]
      by_cases hm_eq2 : m = 2
      · right; left; refine ⟨hm_eq2, ?_⟩
        rcases le_total p q with hle | hle
        · have hq2 : 2 ^ d ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
          by_cases hp_ge : d - 1 ≤ p
          · have hp2 : 2 ^ (d - 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp_ge
            omega
          · have hq2' : 2 * 2 ^ d ≤ 2 ^ q := by
              have : 2 ^ (d + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
              rw [pow_succ, mul_comm] at this; exact this
            omega
        · have hp2 : 2 ^ d ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
          by_cases hq_ge : d - 1 ≤ q
          · have hq2 : 2 ^ (d - 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq_ge
            omega
          · have hp2' : 2 * 2 ^ d ≤ 2 ^ p := by
              have : 2 ^ (d + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
              rw [pow_succ, mul_comm] at this; exact this
            omega
      by_cases hm_eq3 : m = 3
      · right; right; left; refine ⟨hm_eq3, ?_⟩
        have h2dm1 : 2 ^ p * 2 ^ q = 2 ^ (d - 1) * 2 ^ (d - 1) := by
          rw [hprod, ← pow_add]; congr 1; omega
        zify [h1p, h1q] at h2dm1 ⊢
        nlinarith [sq_nonneg ((2 : ℤ) ^ p - (2 : ℤ) ^ q)]
      · right; right; right; refine ⟨by omega, ?_⟩
        rcases le_total p q with hle | hle
        · have hq2 : 2 ^ (d - 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
          by_cases hp_ge : d - 2 ≤ p
          · have hp2 : 2 ^ (d - 2) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp_ge
            omega
          · have hq2' : 2 * 2 ^ (d - 1) ≤ 2 ^ q := by
              rw [← hpow_d]; exact Nat.pow_le_pow_right (by omega) (by omega)
            omega
        · have hp2 : 2 ^ (d - 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
          by_cases hq_ge : d - 2 ≤ q
          · have hq2 : 2 ^ (d - 2) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq_ge
            omega
          · have hp2' : 2 * 2 ^ (d - 1) ≤ 2 ^ p := by
              rw [← hpow_d]; exact Nat.pow_le_pow_right (by omega) (by omega)
            omega
    rcases h_case with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  rw [hpow2d1, hpowd1]
  by_cases hle_sub : (m + 1) * (2 ^ p + 2 ^ q - 1) ≤ 2 * (2 ^ d * 2 ^ d)
  · zify [Nat.one_le_two_pow, hX8, h1_2X, hle_sub] at hsum_pq ⊢
    have hXz : (8 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast hX8
    generalize (2 : ℤ) ^ d = X at *
    have hid : (X - 1) * (2 * X - 1) = 2 * (X * X) - 3 * X + 1 := by ring
    rw [hid]
    nlinarith
  · have hzero : 2 * (2 ^ d * 2 ^ d) - (m + 1) * (2 ^ p + 2 ^ q - 1) = 0 := by omega
    rw [hzero]
    exact Nat.mul_pos (by omega) (by omega)

private lemma odd_coatom_m5_caseA_arith {d m p q : ℕ} (hd4 : 4 ≤ d)
    (hm5 : 5 ≤ m) (hpqm : p + q + m = 2 * d + 1) :
    2 ^ (2 * d + 1) - 2 ^ (p + m) - (m + 1) * (2 ^ q - 1) <
      (2 ^ d - 1) * (2 ^ (d + 1) - 1) := by
  have hX16 : 16 ≤ 2 ^ d := calc
    16 = 2 ^ 4 := by ring
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd4
  have h1_2X : 1 ≤ 2 * 2 ^ d := by omega
  have hpow2d1 : 2 ^ (2 * d + 1) = 2 * (2 ^ d * 2 ^ d) := by
    rw [pow_succ, two_mul, pow_add]; ring
  have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  have hsub : 3 * 2 ^ d ≤ 2 ^ (p + m) + (m + 1) * (2 ^ q - 1) := by
    by_cases hq : q ≤ d - 1
    · have hpm : d + 2 ≤ p + m := by omega
      have h2pm : 4 * 2 ^ d ≤ 2 ^ (p + m) := by
        have h1 : 2 ^ (d + 2) ≤ 2 ^ (p + m) := Nat.pow_le_pow_right (by omega) hpm
        have h2 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add, pow_two]; ring
        linarith
      have h0 : 0 ≤ (m + 1) * (2 ^ q - 1) := Nat.zero_le _
      omega
    · have h2q : 2 ^ d ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : 6 * (2 ^ d - 1) ≤ (m + 1) * (2 ^ q - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h0 : 0 ≤ 2 ^ (p + m) := Nat.zero_le _
      zify [Nat.one_le_two_pow, hX16] at hmul h0 ⊢
      linarith
  rw [Nat.sub_sub, hpow2d1, hpowd1]
  by_cases hle_sub : 2 ^ (p + m) + (m + 1) * (2 ^ q - 1) ≤ 2 * (2 ^ d * 2 ^ d)
  · zify [Nat.one_le_two_pow, hX16, h1_2X, hle_sub] at hsub ⊢
    have hXz : (16 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast hX16
    generalize (2 : ℤ) ^ d = X at *
    have hid : (X - 1) * (2 * X - 1) = 2 * (X * X) - 3 * X + 1 := by ring
    rw [hid]
    nlinarith
  · have hzero : 2 * (2 ^ d * 2 ^ d) - (2 ^ (p + m) + (m + 1) * (2 ^ q - 1)) = 0 := by omega
    rw [hzero]
    exact Nat.mul_pos (by omega) (by omega)

private lemma odd_coatom_m5_eq5_arith {d p q : ℕ} (hd5 : 5 ≤ d) (hpq : p + q + 5 = 2 * d + 1) :
    2 ^ (2 * d + 1) - (5 + 1) * (2 ^ p + 2 ^ q - 1) - 2 ^ q <
      (2 ^ d - 1) * (2 ^ (d + 1) - 1) := by
  have hX32 : 32 ≤ 2 ^ d := (show 32 = 2 ^ 5 by rfl) ▸ Nat.pow_le_pow_right (by omega) hd5
  have h1_2X : 1 ≤ 2 * 2 ^ d := by omega
  have hpow2d1 : 2 ^ (2 * d + 1) = 2 * (2 ^ d * 2 ^ d) := by
    rw [pow_succ, two_mul, pow_add]; ring
  have hpowd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  have hprod : 2 ^ p * 2 ^ q = 2 ^ (d - 2) * 2 ^ (d - 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow_d : 2 ^ d = 4 * 2 ^ (d - 2) := by
    have : 2 ^ (d - 2 + 2) = 4 * 2 ^ (d - 2) := by rw [pow_add, pow_two]; ring
    rwa [show d - 2 + 2 = d by omega] at this
  have hY8 : 8 ≤ 2 ^ (d - 2) :=
    (show 8 = 2 ^ 3 by rfl) ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h1p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have h1pq : 1 ≤ 2 ^ p + 2 ^ q := by omega
  rw [Nat.sub_sub, hpow2d1, hpowd1]
  by_cases hle_sub : (5 + 1) * (2 ^ p + 2 ^ q - 1) + 2 ^ q ≤ 2 * (2 ^ d * 2 ^ d)
  · zify [Nat.one_le_two_pow, hX32, h1_2X, h1p, h1q, h1pq, hle_sub] at hprod hpow_d ⊢
    have hYz : (8 : ℤ) ≤ (2 : ℤ) ^ (d - 2) := by exact_mod_cast hY8
    have hsq := sq_nonneg (6 * (2 : ℤ) ^ p - 7 * (2 : ℤ) ^ q)
    have hsum_gt : 3 * (2 : ℤ) ^ d ≤ 6 * ((2 : ℤ) ^ p + (2 : ℤ) ^ q - 1) + (2 : ℤ) ^ q := by
      by_contra hlt
      have h1 : 6 * (2 : ℤ) ^ p + 7 * (2 : ℤ) ^ q ≤ 12 * (2 : ℤ) ^ (d - 2) + 5 := by linarith
      have h2 : (6 * (2 : ℤ) ^ p + 7 * (2 : ℤ) ^ q) ^ 2 ≤ (12 * (2 : ℤ) ^ (d - 2) + 5) ^ 2 := by
        nlinarith [Nat.one_le_two_pow (n := p), Nat.one_le_two_pow (n := q)]
      have h3 : 168 * ((2 : ℤ) ^ (d - 2)) ^ 2 ≤ (6 * (2 : ℤ) ^ p + 7 * (2 : ℤ) ^ q) ^ 2 := by
        nlinarith
      have hYsq : 8 * (2 : ℤ) ^ (d - 2) ≤ ((2 : ℤ) ^ (d - 2)) ^ 2 := by nlinarith
      linarith
    generalize (2 : ℤ) ^ d = X at hsum_gt ⊢
    have hid : (X - 1) * (2 * X - 1) = 2 * (X * X) - 3 * X + 1 := by ring
    rw [hid]
    linarith
  · have hzero : 2 * (2 ^ d * 2 ^ d) - ((5 + 1) * (2 ^ p + 2 ^ q - 1) + 2 ^ q) = 0 := by omega
    rw [hzero]
    exact Nat.mul_pos (by omega) (by omega)

private lemma good_card_arith {p q m n : ℕ} (hpqm : p + q + m = n) (hm : m + 1 ≤ 2 ^ m) :
    (2 ^ p - 1) * ((2 ^ q - 1) * (m + 1)) + 2 ^ p * (2 ^ q * (2 ^ m - (m + 1))) =
      2 ^ n - (m + 1) * (2 ^ p + 2 ^ q - 1) := by
  have h1p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have h1pq : 1 ≤ 2 ^ p + 2 ^ q := by omega
  have htot : 2 ^ p * 2 ^ q * 2 ^ m = 2 ^ n := by rw [← pow_add, ← pow_add, hpqm]
  have hsub : (m + 1) * (2 ^ p + 2 ^ q - 1) ≤ 2 ^ n := by
    rw [← htot]
    zify [hm, h1p, h1q, h1pq, Nat.one_le_two_pow]
    have hxy : (2 : ℤ) ^ p + (2 : ℤ) ^ q - 1 ≤ (2 : ℤ) ^ p * (2 : ℤ) ^ q := by nlinarith
    nlinarith
  rw [← htot] at hsub ⊢
  zify [hm, h1p, h1q, h1pq, Nat.one_le_two_pow, hsub]
  ring

private lemma goodB_card_arith {p q m n : ℕ} (hpqm : p + q + m = n) (hm2 : m + 2 ≤ 2 ^ m) :
    (2 ^ p - 1) * ((2 ^ q - 1) * (m + 1)) + (2 ^ p - 1) * (2 ^ q * 1) +
        2 ^ p * (2 ^ q * (2 ^ m - (m + 2))) =
      2 ^ n - (m + 1) * (2 ^ p + 2 ^ q - 1) - 2 ^ q := by
  have h1p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have h1pq : 1 ≤ 2 ^ p + 2 ^ q := by omega
  have htot : 2 ^ p * 2 ^ q * 2 ^ m = 2 ^ n := by rw [← pow_add, ← pow_add, hpqm]
  have hsub : (m + 1) * (2 ^ p + 2 ^ q - 1) + 2 ^ q ≤ 2 ^ n := by
    rw [← htot]
    zify [hm2, h1p, h1q, h1pq, Nat.one_le_two_pow]
    have hxy : (2 : ℤ) ^ p + (2 : ℤ) ^ q - 1 ≤ (2 : ℤ) ^ p * (2 : ℤ) ^ q := by nlinarith
    have hqy : (2 : ℤ) ^ q ≤ (2 : ℤ) ^ p * (2 : ℤ) ^ q := by nlinarith
    nlinarith
  rw [Nat.sub_sub]
  rw [← htot] at hsub ⊢
  zify [hm2, h1p, h1q, h1pq, Nat.one_le_two_pow, hsub]
  ring

private lemma boxA_card_arith {p q m n : ℕ} (hpqm : p + q + m = n) (hm : m + 1 ≤ 2 ^ m) :
    (2 ^ p - 1) * ((2 ^ q - 1) * (m + 1)) + 2 ^ p * ((2 ^ q - 1) * (2 ^ m - (m + 1))) =
      2 ^ n - 2 ^ (p + m) - (m + 1) * (2 ^ q - 1) := by
  have h1p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have htot : 2 ^ p * 2 ^ q * 2 ^ m = 2 ^ n := by rw [← pow_add, ← pow_add, hpqm]
  have hpm : 2 ^ p * 2 ^ m = 2 ^ (p + m) := (pow_add 2 p m).symm
  have hsub : 2 ^ (p + m) + (m + 1) * (2 ^ q - 1) ≤ 2 ^ n := by
    rw [← htot, ← hpm]
    zify [hm, h1p, h1q, Nat.one_le_two_pow]
    have hwm : (↑m + 1 : ℤ) ≤ (2 : ℤ) ^ p * (2 : ℤ) ^ m := by nlinarith
    nlinarith
  rw [Nat.sub_sub]
  rw [← htot, ← hpm] at hsub ⊢
  zify [hm, h1p, h1q, Nat.one_le_two_pow, hsub]
  ring

/-- A Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ on $[2d + 1]$ ($d \ge 1$) satisfying
$|\mathcal{I}(\mathcal{F}, \mathcal{G})| \ge (2^d - 1)(2^{d+1} - 1)$ cannot have two or more
common upward-closure sets in `upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢`. -/
theorem odd_c_ge_two_absurd {d : ℕ} (hd : 1 ≤ d) {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair (2 * d + 1) ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hge : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ #(interFamily ℱ 𝒢))
    (hc2 : 2 ≤ #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)) : False := by
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨_, hmul, hsum⟩ := partition_upSet_bounds h hℱne h𝒢ne
    set a := #(upSet 3 ℱ \ upSet 3 𝒢)
    set b := #(upSet 3 𝒢 \ upSet 3 ℱ)
    have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
    norm_num at hge hmul hsum
    nlinarith
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨_, hmul, hsum⟩ := partition_upSet_bounds h hℱne h𝒢ne
    set a := #(upSet 5 ℱ \ upSet 5 𝒢)
    set b := #(upSet 5 𝒢 \ upSet 5 ℱ)
    have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
    norm_num at hge hmul hsum
    nlinarith
  have hd3 : 3 ≤ d := by omega
  obtain ⟨hℱn, h𝒢n, hcs⟩ := isCrossSpernerPair_iff.1 h
  obtain ⟨G, hG⟩ : ∃ G, G = groundSet (2 * d + 1) := ⟨_, rfl⟩
  have hgnℱ : G ∉ ℱ := by
    intro hg
    obtain ⟨B, hB⟩ := h𝒢ne
    exact (isCrossSperner_iff.1 hcs _ hg B hB).2 (hG ▸ mem_powerset.1 (h𝒢n hB))
  have hgn𝒢 : G ∉ 𝒢 := by
    intro hg
    obtain ⟨A, hA⟩ := hℱne
    exact (isCrossSperner_iff.1 hcs A hA _ hg).1 (hG ▸ mem_powerset.1 (hℱn hA))
  obtain ⟨𝒵, h𝒵_def⟩ : ∃ 𝒵, 𝒵 = upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢 := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = G.filter fun u ↦ G.erase u ∈ 𝒵 := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀_def⟩ : ∃ U₀, U₀ = G \ M := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W, W = U₀.filter fun z ↦ ∃ A ∈ ℱ, z ∉ A := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀_def⟩ : ∃ V₀, V₀ = U₀ \ W := ⟨_, rfl⟩
  have hM_sub : M ⊆ G := hM_def ▸ filter_subset _ _
  have hU₀_sub : U₀ ⊆ G := hU₀_def ▸ sdiff_subset
  have hW_sub : W ⊆ U₀ := hW_def ▸ filter_subset _ _
  have hV₀_sub : V₀ ⊆ U₀ := hV₀_def ▸ sdiff_subset
  have hdisj_WV₀ : Disjoint W V₀ := hV₀_def ▸ disjoint_sdiff
  have hdisj_U₀M : Disjoint U₀ M := hU₀_def ▸ disjoint_sdiff_self_left
  have hdisj_WM : Disjoint W M := hdisj_U₀M.mono_left hW_sub
  have hdisj_V₀M : Disjoint V₀ M := hdisj_U₀M.mono_left hV₀_sub
  have hunion_U₀ : W ∪ V₀ = U₀ := by rw [hV₀_def]; exact union_sdiff_of_subset hW_sub
  have hunion_G : W ∪ V₀ ∪ M = G := by
    rw [hunion_U₀, hU₀_def]; exact sdiff_union_of_subset hM_sub
  have hpqm : #W + #V₀ + #M = 2 * d + 1 := by
    rw [← card_union_of_disjoint hdisj_WV₀,
      ← card_union_of_disjoint (disjoint_union_left.2 ⟨hdisj_WM, hdisj_V₀M⟩),
      hunion_G, hG, card_groundSet]
  have hgnZ : G ∈ 𝒵 := by
    obtain ⟨A, hA⟩ := hℱne
    obtain ⟨B, hB⟩ := h𝒢ne
    rw [h𝒵_def]
    exact mem_inter.2 ⟨
      mem_upSet.2 ⟨hG ▸ Subset.rfl, A, hA, hG ▸ mem_powerset.1 (hℱn hA)⟩,
      mem_upSet.2 ⟨hG ▸ Subset.rfl, B, hB, hG ▸ mem_powerset.1 (h𝒢n hB)⟩⟩
  have hm1 : 1 ≤ #M := by
    have hc2' : 2 ≤ #𝒵 := h𝒵_def ▸ hc2
    obtain ⟨S, hSZ, hSne⟩ := Finset.exists_mem_ne hc2' G
    rw [h𝒵_def] at hSZ
    obtain ⟨hSU, hSV⟩ := mem_inter.1 hSZ
    obtain ⟨hSG, A, hA, hAS⟩ := mem_upSet.1 hSU
    obtain ⟨_, B, hB, hBS⟩ := mem_upSet.1 hSV
    rw [← hG] at hSG
    have hdiff_ne : (G \ S).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      exact hSne (Subset.antisymm hSG (sdiff_eq_empty_iff_subset.1 hemp))
    obtain ⟨u, hu⟩ := hdiff_ne
    obtain ⟨huG, huS⟩ := mem_sdiff.1 hu
    have hSe : S ⊆ G.erase u := subset_erase.2 ⟨hSG, huS⟩
    have herZ : G.erase u ∈ 𝒵 := by
      rw [h𝒵_def]
      exact mem_inter.2 ⟨
        mem_upSet.2 ⟨hG ▸ erase_subset _ _, A, hA, hAS.trans hSe⟩,
        mem_upSet.2 ⟨hG ▸ erase_subset _ _, B, hB, hBS.trans hSe⟩⟩
    exact card_pos.2 ⟨u, hM_def ▸ mem_filter.2 ⟨huG, herZ⟩⟩
  have hm_add_one_le_c : #M + 1 ≤ #𝒵 := by
    have hsub : insert G (M.image fun u ↦ G.erase u) ⊆ 𝒵 := by
      intro S hS
      rcases mem_insert.1 hS with rfl | hS'
      · exact hgnZ
      · rcases mem_image.1 hS' with ⟨u, huM, rfl⟩
        have huM' : u ∈ G.filter fun u ↦ G.erase u ∈ 𝒵 := hM_def ▸ huM
        exact (mem_filter.1 huM').2
    have hnotmem : G ∉ M.image fun u ↦ G.erase u := by
      intro hmem
      rcases mem_image.1 hmem with ⟨u, huM, hEq⟩
      have hcard := congr_arg Finset.card hEq
      rw [card_erase_of_mem (hM_sub huM), hG, card_groundSet] at hcard
      omega
    have hinj : Set.InjOn (fun u ↦ G.erase u) (M : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      dsimp only at hEq
      by_contra hne
      have hu₁_mem : u₁ ∈ G.erase u₂ := mem_erase.2 ⟨hne, hM_sub (mem_coe.1 hu₁)⟩
      rw [← hEq] at hu₁_mem
      exact (mem_erase.1 hu₁_mem).1 rfl
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hnotmem, card_image_of_injOn hinj] at hcard
    omega
  have hU₀_sub_Z : ∀ S ∈ 𝒵, U₀ ⊆ S := by
    intro S hSZ z hzU₀
    obtain ⟨hzG, hzM⟩ := mem_sdiff.1 (hU₀_def ▸ hzU₀)
    by_contra hzS
    rw [h𝒵_def] at hSZ
    obtain ⟨hSU, hSV⟩ := mem_inter.1 hSZ
    obtain ⟨hSG, A, hA, hAS⟩ := mem_upSet.1 hSU
    obtain ⟨_, B, hB, hBS⟩ := mem_upSet.1 hSV
    rw [← hG] at hSG
    have hSe : S ⊆ G.erase z := subset_erase.2 ⟨hSG, hzS⟩
    have herZ : G.erase z ∈ 𝒵 := by
      rw [h𝒵_def]
      exact mem_inter.2 ⟨
        mem_upSet.2 ⟨hG ▸ erase_subset _ _, A, hA, hAS.trans hSe⟩,
        mem_upSet.2 ⟨hG ▸ erase_subset _ _, B, hB, hBS.trans hSe⟩⟩
    exact hzM (hM_def ▸ mem_filter.2 ⟨hzG, herZ⟩)
  have hV₀_sub_A : ∀ A ∈ ℱ, V₀ ⊆ A := by
    intro A hA z hzV₀
    obtain ⟨hzU₀, hzW⟩ := mem_sdiff.1 (hV₀_def ▸ hzV₀)
    by_contra hzA
    exact hzW (hW_def ▸ mem_filter.2 ⟨hzU₀, A, hA, hzA⟩)
  have hW_sub_B : ∀ B ∈ 𝒢, W ⊆ B := by
    intro B hB z hzW
    obtain ⟨hzU₀, A, hA, hzA⟩ := mem_filter.1 (hW_def ▸ hzW)
    have hAB_Z : A ∪ B ∈ 𝒵 := by
      rw [h𝒵_def]
      exact mem_inter.2 ⟨
        mem_upSet.2 ⟨union_subset (mem_powerset.1 (hℱn hA)) (mem_powerset.1 (h𝒢n hB)),
          A, hA, subset_union_left⟩,
        mem_upSet.2 ⟨union_subset (mem_powerset.1 (hℱn hA)) (mem_powerset.1 (h𝒢n hB)),
          B, hB, subset_union_right⟩⟩
    rcases Finset.mem_union.1 (hU₀_sub_Z _ hAB_Z hzU₀) with hzA' | hzB
    · exact False.elim (hzA hzA')
    · exact hzB
  have h_exists_A_miss : ∀ u ∈ M, ∃ A ∈ ℱ, u ∉ A := by
    intro u huM
    obtain ⟨_, herZ⟩ := mem_filter.1 (hM_def ▸ huM)
    rw [h𝒵_def] at herZ
    obtain ⟨_, A, hA, hAS⟩ := mem_upSet.1 (mem_inter.1 herZ).1
    exact ⟨A, hA, fun huA ↦ (mem_erase.1 (hAS huA)).1 rfl⟩
  have h_exists_B_miss : ∀ u ∈ M, ∃ B ∈ 𝒢, u ∉ B := by
    intro u huM
    obtain ⟨_, herZ⟩ := mem_filter.1 (hM_def ▸ huM)
    rw [h𝒵_def] at herZ
    obtain ⟨_, B, hB, hBS⟩ := mem_upSet.1 (mem_inter.1 herZ).2
    exact ⟨B, hB, fun huB ↦ (mem_erase.1 (hBS huB)).1 rfl⟩
  have hA_top_avoid : ∀ A ∈ ℱ, #M - 1 ≤ #(A ∩ M) → A ∩ W ≠ W := by
    intro A hA hcard hAW
    have hWA : W ⊆ A := hAW ▸ inter_subset_left
    have hU₀A : U₀ ⊆ A := hunion_U₀ ▸ union_subset hWA (hV₀_sub_A A hA)
    have hAn : A ⊆ G := hG ▸ mem_powerset.1 (hℱn hA)
    have hA_le : #A ≤ 2 * d + 1 := (card_le_card hAn).trans (by rw [hG, card_groundSet])
    have hA_eq : A = U₀ ∪ (A ∩ M) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hzA
        have hGM : U₀ ∪ M = G := hU₀_def ▸ sdiff_union_of_subset hM_sub
        rcases Finset.mem_union.1 (hGM ▸ hAn hzA) with hzU₀ | hzM
        · exact Or.inl hzU₀
        · exact Or.inr ⟨hzA, hzM⟩
      · rintro (hzU₀ | ⟨hzA, _⟩)
        · exact hU₀A hzU₀
        · exact hzA
    have hcardA : #A = #U₀ + #(A ∩ M) := by
      conv_lhs => rw [hA_eq]
      exact card_union_of_disjoint (hdisj_U₀M.mono_right inter_subset_right)
    have hcardU₀ : #U₀ = 2 * d + 1 - #M := by
      rw [hU₀_def, card_sdiff_of_subset hM_sub, hG, card_groundSet]
    by_cases hA_full : #A = 2 * d + 1
    · exact hgnℱ ((eq_of_subset_of_card_le hAn (by rw [hG, card_groundSet]; omega)) ▸ hA)
    · have hA_coatom : #A = 2 * d := by omega
      have hdiff : #(G \ A) = 1 := by
        rw [card_sdiff_of_subset hAn, hG, card_groundSet]; omega
      obtain ⟨u, hu⟩ := card_eq_one.1 hdiff
      have huG : u ∈ G := (mem_sdiff.1 (hu ▸ mem_singleton_self u)).1
      have huA : u ∉ A := (mem_sdiff.1 (hu ▸ mem_singleton_self u)).2
      have huM : u ∈ M := by
        by_contra huM
        exact huA (hU₀A (hU₀_def ▸ mem_sdiff.2 ⟨huG, huM⟩))
      obtain ⟨B, hB, huB⟩ := h_exists_B_miss u huM
      have hBA : B ⊆ A := by
        intro z hzB
        have hzG : z ∈ G := hG ▸ mem_powerset.1 (h𝒢n hB) hzB
        by_contra hzA
        have hz_sdiff : z ∈ G \ A := mem_sdiff.2 ⟨hzG, hzA⟩
        rw [hu, mem_singleton] at hz_sdiff
        exact huB (hz_sdiff ▸ hzB)
      exact (isCrossSperner_iff.1 hcs A hA B hB).2 hBA
  have hB_top_avoid : ∀ B ∈ 𝒢, #M - 1 ≤ #(B ∩ M) → B ∩ V₀ ≠ V₀ := by
    intro B hB hcard hBV₀
    have hV₀B : V₀ ⊆ B := hBV₀ ▸ inter_subset_left
    have hU₀B : U₀ ⊆ B := hunion_U₀ ▸ union_subset (hW_sub_B B hB) hV₀B
    have hBn : B ⊆ G := hG ▸ mem_powerset.1 (h𝒢n hB)
    have hB_le : #B ≤ 2 * d + 1 := (card_le_card hBn).trans (by rw [hG, card_groundSet])
    have hB_eq : B = U₀ ∪ (B ∩ M) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hzB
        have hGM : U₀ ∪ M = G := hU₀_def ▸ sdiff_union_of_subset hM_sub
        rcases Finset.mem_union.1 (hGM ▸ hBn hzB) with hzU₀ | hzM
        · exact Or.inl hzU₀
        · exact Or.inr ⟨hzB, hzM⟩
      · rintro (hzU₀ | ⟨hzB, _⟩)
        · exact hU₀B hzU₀
        · exact hzB
    have hcardB : #B = #U₀ + #(B ∩ M) := by
      conv_lhs => rw [hB_eq]
      exact card_union_of_disjoint (hdisj_U₀M.mono_right inter_subset_right)
    have hcardU₀ : #U₀ = 2 * d + 1 - #M := by
      rw [hU₀_def, card_sdiff_of_subset hM_sub, hG, card_groundSet]
    by_cases hB_full : #B = 2 * d + 1
    · exact hgn𝒢 ((eq_of_subset_of_card_le hBn (by rw [hG, card_groundSet]; omega)) ▸ hB)
    · have hB_coatom : #B = 2 * d := by omega
      have hdiff : #(G \ B) = 1 := by
        rw [card_sdiff_of_subset hBn, hG, card_groundSet]; omega
      obtain ⟨u, hu⟩ := card_eq_one.1 hdiff
      have huG : u ∈ G := (mem_sdiff.1 (hu ▸ mem_singleton_self u)).1
      have huB : u ∉ B := (mem_sdiff.1 (hu ▸ mem_singleton_self u)).2
      have huM : u ∈ M := by
        by_contra huM
        exact huB (hU₀B (hU₀_def ▸ mem_sdiff.2 ⟨huG, huM⟩))
      obtain ⟨A, hA, huA⟩ := h_exists_A_miss u huM
      have hAB : A ⊆ B := by
        intro z hzA
        have hzG : z ∈ G := hG ▸ mem_powerset.1 (hℱn hA) hzA
        by_contra hzB
        have hz_sdiff : z ∈ G \ B := mem_sdiff.2 ⟨hzG, hzB⟩
        rw [hu, mem_singleton] at hz_sdiff
        exact huA (hz_sdiff ▸ hzA)
      exact (isCrossSperner_iff.1 hcs A hA B hB).1 hAB
  have h_decomp_inj : ∀ C ∈ interFamily ℱ 𝒢,
      ∃ X₁ ∈ W.powerset, ∃ X₂ ∈ V₀.powerset, ∃ T ∈ M.powerset,
        C = X₁ ∪ X₂ ∪ T ∧ (#M - 1 ≤ #T → X₁ ≠ W ∧ X₂ ≠ V₀) := by
    intro C hC
    rcases mem_interFamily.1 hC with ⟨A, hA, B, hB, rfl⟩
    refine ⟨(A ∩ B) ∩ W, mem_powerset.2 inter_subset_right,
      (A ∩ B) ∩ V₀, mem_powerset.2 inter_subset_right,
      (A ∩ B) ∩ M, mem_powerset.2 inter_subset_right, ?_, ?_⟩
    · have hCg : A ∩ B ⊆ G := hG ▸ inter_subset_left.trans (mem_powerset.1 (hℱn hA))
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        rcases Finset.mem_union.1 (hunion_G ▸ hCg (mem_inter.2 hz)) with hzWV₀ | hzM
        · rcases Finset.mem_union.1 hzWV₀ with hzW | hzV₀
          · exact Or.inl (Or.inl ⟨hz, hzW⟩)
          · exact Or.inl (Or.inr ⟨hz, hzV₀⟩)
        · exact Or.inr ⟨hz, hzM⟩
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    · intro hT
      have hAM_card : #M - 1 ≤ #(A ∩ M) := hT.trans (card_le_card fun z hz ↦
        mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hz).1).1, (mem_inter.1 hz).2⟩)
      have hBM_card : #M - 1 ≤ #(B ∩ M) := hT.trans (card_le_card fun z hz ↦
        mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hz).1).2, (mem_inter.1 hz).2⟩)
      refine ⟨fun hX₁ ↦ hA_top_avoid A hA hAM_card ?_, fun hX₂ ↦ hB_top_avoid B hB hBM_card ?_⟩
      · apply Subset.antisymm inter_subset_right
        intro z hzW
        exact mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 (hX₁.symm ▸ hzW)).1).1, hzW⟩
      · apply Subset.antisymm inter_subset_right
        intro z hzV₀
        exact mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 (hX₂.symm ▸ hzV₀)).1).2, hzV₀⟩
  by_cases hm4 : #M ≤ 4
  · let good := (W.powerset ×ˢ V₀.powerset ×ˢ M.powerset).filter
      fun P : Finset ℕ × Finset ℕ × Finset ℕ ↦ #M - 1 ≤ #P.2.2 → P.1 ≠ W ∧ P.2.1 ≠ V₀
    have hcard_le_good : #(interFamily ℱ 𝒢) ≤ #good := by
      have himg : good.image (fun P ↦ P.1 ∪ P.2.1 ∪ P.2.2) ⊇ interFamily ℱ 𝒢 := by
        intro C hC
        obtain ⟨X₁, hX₁, X₂, hX₂, T, hT, rfl, hcond⟩ := h_decomp_inj C hC
        exact mem_image.2 ⟨(X₁, X₂, T),
          mem_filter.2 ⟨mem_product.2 ⟨hX₁, mem_product.2 ⟨hX₂, hT⟩⟩, hcond⟩, rfl⟩
      exact (card_le_card himg).trans card_image_le
    let topM := M.powerset.filter fun T ↦ #M - 1 ≤ #T
    let lowM := M.powerset.filter fun T ↦ ¬ (#M - 1 ≤ #T)
    have hgood_eq : good =
        ((W.powerset.erase W) ×ˢ (V₀.powerset.erase V₀) ×ˢ topM) ∪
        (W.powerset ×ˢ V₀.powerset ×ˢ lowM) := by
      ext ⟨X₁, X₂, T⟩
      simp only [good, topM, lowM, mem_filter, mem_product, mem_union, mem_erase, mem_powerset]
      constructor
      · rintro ⟨⟨hX₁, hX₂, hT⟩, hcond⟩
        by_cases hTm : #M - 1 ≤ #T
        · left; obtain ⟨h1, h2⟩ := hcond hTm; exact ⟨⟨h1, hX₁⟩, ⟨h2, hX₂⟩, hT, hTm⟩
        · right; exact ⟨hX₁, hX₂, hT, hTm⟩
      · rintro (⟨⟨h1, hX₁⟩, ⟨h2, hX₂⟩, hT, hTm⟩ | ⟨hX₁, hX₂, hT, hTm⟩)
        · exact ⟨⟨hX₁, hX₂, hT⟩, fun _ ↦ ⟨h1, h2⟩⟩
        · exact ⟨⟨hX₁, hX₂, hT⟩, fun hTm' ↦ False.elim (hTm hTm')⟩
    have hdisj_good : Disjoint
        ((W.powerset.erase W) ×ˢ (V₀.powerset.erase V₀) ×ˢ topM)
        (W.powerset ×ˢ V₀.powerset ×ˢ lowM) := by
      rw [disjoint_left]
      rintro ⟨X₁, X₂, T⟩ h1 h2
      simp only [topM, lowM, mem_product, mem_filter] at h1 h2
      exact h2.2.2.2 h1.2.2.2
    have htopM_card : #topM = #M + 1 := card_powerset_ge_sub_one M
    have hlowM_card : #lowM = 2 ^ #M - (#M + 1) := by
      have hsum := Finset.card_filter_add_card_filter_not (s := M.powerset)
        (p := fun T ↦ #M - 1 ≤ #T)
      rw [card_powerset] at hsum
      change #topM + #lowM = 2 ^ #M at hsum
      omega
    have hgood_card : #good = 2 ^ (2 * d + 1) - (#M + 1) * (2 ^ #W + 2 ^ #V₀ - 1) := by
      rw [hgood_eq, card_union_of_disjoint hdisj_good, card_product, card_product,
        card_product, card_product, card_erase_of_mem (mem_powerset_self W),
        card_erase_of_mem (mem_powerset_self V₀), card_powerset, card_powerset,
        htopM_card, hlowM_card]
      exact good_card_arith hpqm Nat.lt_two_pow_self
    have hlt := odd_coatom_m1_4_arith hd3 hm1 hm4 hpqm
    omega
  · have hm5 : 5 ≤ #M := by omega
    by_cases hd3_eq : d = 3
    · subst hd3_eq
      obtain ⟨_, hmul, hsum⟩ := partition_upSet_bounds h hℱne h𝒢ne
      set a := #(upSet 7 ℱ \ upSet 7 𝒢)
      set b := #(upSet 7 𝒢 \ upSet 7 ℱ)
      have hc6 : 6 ≤ #(upSet 7 ℱ ∩ upSet 7 𝒢) := by rw [← h𝒵_def]; omega
      have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
        zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
      norm_num at hge hmul hsum
      nlinarith
    by_cases hd4_eq : d = 4
    · subst hd4_eq
      obtain ⟨_, hmul, hsum⟩ := partition_upSet_bounds h hℱne h𝒢ne
      set a := #(upSet 9 ℱ \ upSet 9 𝒢)
      set b := #(upSet 9 𝒢 \ upSet 9 ℱ)
      have hc6 : 6 ≤ #(upSet 9 ℱ ∩ upSet 9 𝒢) := by rw [← h𝒵_def]; omega
      have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by
        zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
      norm_num at hge hmul hsum
      nlinarith
    have hd5 : 5 ≤ d := by omega
    by_cases hm6 : 6 ≤ #M
    · exact odd_c_ge_seven_absurd (by omega) h hℱne h𝒢ne hge (by rw [← h𝒵_def]; omega)
    have hm_eq5 : #M = 5 := by omega
    by_cases hV₀_in : ∃ B₀ ∈ 𝒢, V₀ ⊆ B₀
    · obtain ⟨B₀, hB₀, hV₀B₀⟩ := hV₀_in
      have hU₀B₀ : U₀ ⊆ B₀ := hunion_U₀ ▸ union_subset (hW_sub_B B₀ hB₀) hV₀B₀
      have hB₀n : B₀ ⊆ G := hG ▸ mem_powerset.1 (h𝒢n hB₀)
      have hdiff_ge2 : 2 ≤ #(M \ B₀) := by
        by_contra hlt2
        by_cases h0 : #(M \ B₀) = 0
        · have hMB₀ : M ⊆ B₀ := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
          have hGM : U₀ ∪ M = G := hU₀_def ▸ sdiff_union_of_subset hM_sub
          have hGB₀ : G ⊆ B₀ := hGM ▸ union_subset hU₀B₀ hMB₀
          exact hgn𝒢 ((eq_of_subset_of_card_le hB₀n (card_le_card hGB₀)) ▸ hB₀)
        · have h1 : #(M \ B₀) = 1 := by omega
          obtain ⟨u, hu⟩ := card_eq_one.1 h1
          have huM : u ∈ M := (mem_sdiff.1 (hu ▸ mem_singleton_self u)).1
          have huB₀ : u ∉ B₀ := (mem_sdiff.1 (hu ▸ mem_singleton_self u)).2
          obtain ⟨A, hA, huA⟩ := h_exists_A_miss u huM
          have hAB₀ : A ⊆ B₀ := by
            intro z hzA
            have hzG : z ∈ G := hG ▸ mem_powerset.1 (hℱn hA) hzA
            by_contra hzB₀
            have hzu : z = u := by
              have hzM : z ∈ M := by
                by_contra hzM
                exact hzB₀ (hU₀B₀ (hU₀_def ▸ mem_sdiff.2 ⟨hzG, hzM⟩))
              have hz_sd : z ∈ M \ B₀ := mem_sdiff.2 ⟨hzM, hzB₀⟩
              rw [hu, mem_singleton] at hz_sd
              exact hz_sd
            exact huA (hzu ▸ hzA)
          exact (isCrossSperner_iff.1 hcs A hA B₀ hB₀).1 hAB₀
      let E := B₀ ∩ M
      have hE_sub : E ⊆ M := inter_subset_right
      have hE_card : #E ≤ #M - 2 := by
        have hunion_M : E ∪ (M \ B₀) = M := by
          ext z; simp only [E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj_EM : Disjoint E (M \ B₀) :=
          disjoint_left.2 fun _ hz1 hz2 ↦ (mem_sdiff.1 hz2).2 (mem_inter.1 hz1).1
        have hsum := congr_arg Finset.card hunion_M
        rw [card_union_of_disjoint hdisj_EM] at hsum
        omega
      have hB₀_eq : B₀ = U₀ ∪ E := by
        ext z
        simp only [E, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hzB₀
          have hGM : U₀ ∪ M = G := hU₀_def ▸ sdiff_union_of_subset hM_sub
          rcases Finset.mem_union.1 (hGM ▸ hB₀n hzB₀) with hzU₀ | hzM
          · exact Or.inl hzU₀
          · exact Or.inr ⟨hzB₀, hzM⟩
        · rintro (hzU₀ | ⟨hzB₀, _⟩)
          · exact hU₀B₀ hzU₀
          · exact hzB₀
      let goodB := (W.powerset ×ˢ V₀.powerset ×ˢ M.powerset).filter
        fun P : Finset ℕ × Finset ℕ × Finset ℕ ↦
          (#M - 1 ≤ #P.2.2 → P.1 ≠ W ∧ P.2.1 ≠ V₀) ∧ (P.2.2 = E → P.1 ≠ W)
      have hcard_le_goodB : #(interFamily ℱ 𝒢) ≤ #goodB := by
        have himg : goodB.image (fun P ↦ P.1 ∪ P.2.1 ∪ P.2.2) ⊇ interFamily ℱ 𝒢 := by
          intro C hC
          obtain ⟨X₁, hX₁, X₂, hX₂, T, hT, rfl, hcond⟩ := h_decomp_inj C hC
          refine mem_image.2 ⟨(X₁, X₂, T),
            mem_filter.2 ⟨mem_product.2 ⟨hX₁, mem_product.2 ⟨hX₂, hT⟩⟩, ⟨hcond, ?_⟩⟩, rfl⟩
          rintro rfl hX₁W
          dsimp only at hX₁W
          rcases mem_interFamily.1 hC with ⟨A, hA, B, hB, hEq⟩
          have hWA : W ⊆ A := by
            intro z hzW
            have hzC : z ∈ X₁ ∪ X₂ ∪ E := hX₁W ▸ mem_union_left E (mem_union_left X₂ hzW)
            rw [← hEq] at hzC
            exact (mem_inter.1 hzC).1
          have hEA : E ⊆ A := by
            intro z hzE
            have hzC : z ∈ X₁ ∪ X₂ ∪ E := mem_union_right _ hzE
            rw [← hEq] at hzC
            exact (mem_inter.1 hzC).1
          have hB₀A : B₀ ⊆ A := by
            rw [hB₀_eq, ← hunion_U₀]
            exact union_subset (union_subset hWA (hV₀_sub_A A hA)) hEA
          exact (isCrossSperner_iff.1 hcs A hA B₀ hB₀).2 hB₀A
        exact (card_le_card himg).trans card_image_le
      let topM := M.powerset.filter fun T ↦ #M - 1 ≤ #T
      let midE : Finset (Finset ℕ) := {E}
      let remM := (M.powerset.filter fun T ↦ ¬ (#M - 1 ≤ #T)).erase E
      have hE_not_top : E ∉ topM := by simp only [topM, mem_filter]; omega
      have hE_in_low : E ∈ M.powerset.filter fun T ↦ ¬ (#M - 1 ≤ #T) :=
        mem_filter.2 ⟨mem_powerset.2 hE_sub, by omega⟩
      have hgoodB_eq : goodB =
          (((W.powerset.erase W) ×ˢ (V₀.powerset.erase V₀) ×ˢ topM) ∪
           ((W.powerset.erase W) ×ˢ V₀.powerset ×ˢ midE)) ∪
          (W.powerset ×ˢ V₀.powerset ×ˢ remM) := by
        ext ⟨X₁, X₂, T⟩
        simp only [goodB, topM, midE, remM, mem_filter, mem_product, mem_union, mem_erase,
          mem_singleton, mem_powerset]
        constructor
        · rintro ⟨⟨hX₁, hX₂, hT⟩, ⟨hcond1, hcond2⟩⟩
          by_cases hTm : #M - 1 ≤ #T
          · left; left; obtain ⟨h1, h2⟩ := hcond1 hTm; exact ⟨⟨h1, hX₁⟩, ⟨h2, hX₂⟩, hT, hTm⟩
          · by_cases hTE : T = E
            · left; right; exact ⟨⟨hcond2 hTE, hX₁⟩, hX₂, hTE⟩
            · right; exact ⟨hX₁, hX₂, ⟨hTE, hT, hTm⟩⟩
        · rintro ((⟨⟨h1, hX₁⟩, ⟨h2, hX₂⟩, hT, hTm⟩ | ⟨⟨h1, hX₁⟩, hX₂, rfl⟩) |
            ⟨hX₁, hX₂, ⟨hTE, hT, hTm⟩⟩)
          · exact ⟨⟨hX₁, hX₂, hT⟩, ⟨fun _ ↦ ⟨h1, h2⟩, fun hTE ↦ by subst hTE; omega⟩⟩
          · exact ⟨⟨hX₁, hX₂, hE_sub⟩, ⟨fun hTm ↦ by omega, fun _ ↦ h1⟩⟩
          · exact ⟨⟨hX₁, hX₂, hT⟩, ⟨fun hTm' ↦ False.elim (hTm hTm'),
              fun hTE' ↦ False.elim (hTE hTE')⟩⟩
      have hdisj1 : Disjoint
          ((W.powerset.erase W) ×ˢ (V₀.powerset.erase V₀) ×ˢ topM)
          ((W.powerset.erase W) ×ˢ V₀.powerset ×ˢ midE) := by
        rw [disjoint_left]
        rintro ⟨X₁, X₂, T⟩ h1 h2
        simp only [midE, mem_product, mem_singleton] at h1 h2
        rw [h2.2.2] at h1
        exact hE_not_top h1.2.2
      have hdisj2 : Disjoint
          (((W.powerset.erase W) ×ˢ (V₀.powerset.erase V₀) ×ˢ topM) ∪
           ((W.powerset.erase W) ×ˢ V₀.powerset ×ˢ midE))
          (W.powerset ×ˢ V₀.powerset ×ˢ remM) := by
        rw [disjoint_left]
        rintro ⟨X₁, X₂, T⟩ h1 h2
        simp only [topM, midE, remM, mem_union, mem_product, mem_filter, mem_erase,
          mem_singleton] at h1 h2
        rcases h1 with h1 | h1
        · exact h2.2.2.2.2 h1.2.2.2
        · exact h2.2.2.1 h1.2.2
      have htopM_card : #topM = #M + 1 := card_powerset_ge_sub_one M
      have hremM_card : #remM = 2 ^ #M - (#M + 2) := by
        rw [card_erase_of_mem hE_in_low]
        have hsum := Finset.card_filter_add_card_filter_not (s := M.powerset)
          (p := fun T ↦ #M - 1 ≤ #T)
        rw [card_powerset] at hsum
        change #topM + #(M.powerset.filter fun T ↦ ¬ (#M - 1 ≤ #T)) = 2 ^ #M at hsum
        have h1M : 1 ≤ 2 ^ #M := Nat.one_le_two_pow
        omega
      have hgoodB_card :
          #goodB = 2 ^ (2 * d + 1) - (#M + 1) * (2 ^ #W + 2 ^ #V₀ - 1) - 2 ^ #V₀ := by
        rw [hgoodB_eq, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
          card_product, card_product, card_product, card_product, card_product, card_product,
          card_erase_of_mem (mem_powerset_self W), card_erase_of_mem (mem_powerset_self V₀),
          card_powerset, card_powerset, card_singleton, htopM_card, hremM_card]
        exact goodB_card_arith hpqm (by rw [hm_eq5]; decide)
      rw [hm_eq5] at hgoodB_card hpqm
      have hlt := odd_coatom_m5_eq5_arith hd5 hpqm
      omega
    · push Not at hV₀_in
      let topM := M.powerset.filter fun T ↦ #M - 1 ≤ #T
      let lowM := M.powerset.filter fun T ↦ ¬ (#M - 1 ≤ #T)
      let boxA := ((W.powerset.erase W) ×ˢ (V₀.powerset.erase V₀) ×ˢ topM) ∪
        (W.powerset ×ˢ (V₀.powerset.erase V₀) ×ˢ lowM)
      have hcard_le_boxA : #(interFamily ℱ 𝒢) ≤ #boxA := by
        have himg : boxA.image (fun P ↦ P.1 ∪ P.2.1 ∪ P.2.2) ⊇ interFamily ℱ 𝒢 := by
          intro C hC
          obtain ⟨X₁, hX₁, X₂, hX₂, T, hT, rfl, hcond⟩ := h_decomp_inj C hC
          have hX₂_ne : X₂ ≠ V₀ := by
            intro hX₂V₀
            rcases mem_interFamily.1 hC with ⟨A, hA, B, hB, hEq⟩
            have hV₀B : V₀ ⊆ B := by
              intro z hzV₀
              have hzC : z ∈ X₁ ∪ X₂ ∪ T :=
                hX₂V₀ ▸ mem_union_left T (mem_union_right X₁ hzV₀)
              rw [← hEq] at hzC
              exact (mem_inter.1 hzC).2
            exact hV₀_in B hB hV₀B
          refine mem_image.2 ⟨(X₁, X₂, T), ?_, rfl⟩
          simp only [boxA, topM, lowM, mem_union, mem_product, mem_filter, mem_erase]
          by_cases hTm : #M - 1 ≤ #T
          · left; exact ⟨⟨(hcond hTm).1, hX₁⟩, ⟨hX₂_ne, hX₂⟩, hT, hTm⟩
          · right; exact ⟨hX₁, ⟨hX₂_ne, hX₂⟩, hT, hTm⟩
        exact (card_le_card himg).trans card_image_le
      have hdisj_boxA : Disjoint
          ((W.powerset.erase W) ×ˢ (V₀.powerset.erase V₀) ×ˢ topM)
          (W.powerset ×ˢ (V₀.powerset.erase V₀) ×ˢ lowM) := by
        rw [disjoint_left]
        rintro ⟨X₁, X₂, T⟩ h1 h2
        simp only [topM, lowM, mem_product, mem_filter] at h1 h2
        exact h2.2.2.2 h1.2.2.2
      have htopM_card : #topM = #M + 1 := card_powerset_ge_sub_one M
      have hlowM_card : #lowM = 2 ^ #M - (#M + 1) := by
        have hsum := Finset.card_filter_add_card_filter_not (s := M.powerset)
          (p := fun T ↦ #M - 1 ≤ #T)
        rw [card_powerset] at hsum
        change #topM + #lowM = 2 ^ #M at hsum
        omega
      have hboxA_card :
          #boxA = 2 ^ (2 * d + 1) - 2 ^ (#W + #M) - (#M + 1) * (2 ^ #V₀ - 1) := by
        rw [card_union_of_disjoint hdisj_boxA, card_product, card_product,
          card_product, card_product, card_erase_of_mem (mem_powerset_self W),
          card_erase_of_mem (mem_powerset_self V₀), card_powerset, card_powerset,
          htopM_card, hlowM_card]
        exact boxA_card_arith hpqm Nat.lt_two_pow_self
      have hlt := odd_coatom_m5_caseA_arith (by omega) hm5 hpqm
      omega

end OddCoatom

end Papers.arxiv_2307_03531
