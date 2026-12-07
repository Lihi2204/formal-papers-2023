module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Durrett, "Triple birthday matches in
   the Senate: Lies, damned lies and chatGPT", arXiv:2302.09643 (v1),
   https://arxiv.org/abs/2302.09643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09643.Defs
import Papers.arxiv_2302_09643.DoubleBirthdays
import Papers.arxiv_2302_09643.Independence
import Papers.arxiv_2302_09643.SenateNumerical
import Papers.arxiv_2302_09643.TripleBonferroni
import Papers.arxiv_2302_09643.TripleDistribution

/-!
# Numerical Verifications for Section 2.3 (McKinney and Triple-Birthday Tables)

This module provides rigorous decimal-interval verifications for McKinney's `(r, n)` threshold
table at `M = 365` and the Senate (`n = 100, d = 365`) exact triple-birthday distribution table
`τ_0..τ_5` in Section 2.3 of Rick Durrett, *Triple birthday matches in the Senate: Lies, damned
lies and chatGPT* (`arXiv:2302.09643v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09643.senate_mckinney_table_numerical`: exact decimal enclosures for
  McKinney's `(r, n)` threshold table at `M = 365` (`SenateBD.tex`, lines 326–331).
- `Papers.arxiv_2302_09643.senate_triple_distribution_table_numerical`: Section 2.3 exact
  triple-birthday distribution table `τ_0..τ_5` for `(n = 100, d = 365)`
  (`SenateBD.tex`, lines 337, 360–370).

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`, Section 2.3):
  - Lines 326–331 (McKinney's table): `senate_mckinney_table_numerical`.
  - Lines 337, 360–370 (Senate triple-birthday distribution table):
    `senate_triple_distribution_table_numerical`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09643

/-! ### Section 2.3 Integer Evaluators and Algebraic Bridges -/

section McKinneyHelpers

private lemma nat_choose_two_eq (m : ℕ) : m.choose 2 = m * (m - 1) / 2 :=
  Nat.choose_two_right m

private lemma nat_choose_three_eq (m : ℕ) : m.choose 3 = m * (m - 1) * (m - 2) / 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  have h3 : (3 : ℕ).factorial = 6 := by decide
  have hdesc : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  rw [h3, hdesc]

private lemma nat_div_le_real_div (num den S : ℕ) (hden : 0 < den) (hS : 0 < S) :
    ((num * S / den : ℕ) : ℝ) / S ≤ (num : ℝ) / den := by
  rw [div_le_div_iff₀ (by exact_mod_cast hS) (by exact_mod_cast hden)]
  exact_mod_cast Nat.div_mul_le_self (num * S) den

private lemma real_div_le_nat_succ_div (num den S : ℕ) (hden : 0 < den) (hS : 0 < S) :
    (num : ℝ) / den ≤ ((num * S / den + 1 : ℕ) : ℝ) / S := by
  rw [div_le_div_iff₀ (by exact_mod_cast hden) (by exact_mod_cast hS)]
  have hlt := Nat.lt_div_mul_add (a := num * S) hden
  exact_mod_cast (by nlinarith : num * S ≤ (num * S / den + 1) * den)

private lemma real_div_le_nat_ceil_div (num den S : ℕ) (hden : 0 < den) (hS : 0 < S) :
    (num : ℝ) / den ≤ (((num * S + den - 1) / den : ℕ) : ℝ) / S := by
  rw [div_le_div_iff₀ (by exact_mod_cast hden) (by exact_mod_cast hS)]
  have hlt := Nat.lt_div_mul_add (a := num * S + den - 1) hden
  exact_mod_cast (by omega : num * S ≤ ((num * S + den - 1) / den) * den)

private lemma one_sub_nat_div (a b : ℕ) (hab : a ≤ b) (hb : 0 < b) :
    1 - (a : ℝ) / b = ((b - a : ℕ) : ℝ) / b := by
  have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [hsub]
  field_simp

private def descFactSmall (lo : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => lo * descFactSmall (lo + 1) n

private lemma descFactSmall_eq_prod (lo len : ℕ) :
    descFactSmall lo len = ∏ j ∈ Finset.range len, (lo + j) := by
  induction len generalizing lo with
  | zero => simp [descFactSmall]
  | succ len ih =>
    rw [descFactSmall, Finset.prod_range_succ', mul_comm, ih (lo + 1)]
    simp only [Nat.add_zero]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    omega

private def descFactRangeAux (fuel lo len : ℕ) : ℕ :=
  match fuel with
  | 0 => descFactSmall lo len
  | fuel + 1 =>
    if len ≤ 16 then descFactSmall lo len
    else
      descFactRangeAux fuel lo (len / 2) * descFactRangeAux fuel (lo + len / 2) (len - len / 2)

private lemma descFactRangeAux_eq_prod (fuel lo len : ℕ) :
    descFactRangeAux fuel lo len = ∏ j ∈ Finset.range len, (lo + j) := by
  induction fuel generalizing lo len with
  | zero => exact descFactSmall_eq_prod lo len
  | succ fuel ih =>
    rw [descFactRangeAux]
    split_ifs with hle
    · exact descFactSmall_eq_prod lo len
    · have hhalf : len / 2 + (len - len / 2) = len := by omega
      rw [ih lo (len / 2), ih (lo + len / 2) (len - len / 2)]
      have hshift :
          (∏ j ∈ Finset.range (len - len / 2), (lo + len / 2 + j)) =
            ∏ j ∈ Finset.range (len - len / 2), (lo + (len / 2 + j)) := by
        refine Finset.prod_congr rfl fun j _ ↦ by omega
      rw [hshift, ← Finset.prod_range_add (fun j ↦ lo + j) (len / 2) (len - len / 2), hhalf]

private def descFactFast (d k : ℕ) : ℕ :=
  if k ≤ d then descFactRangeAux 8 (d - k + 1) k else 0

private lemma descFactFast_eq (d k : ℕ) : descFactFast d k = d.descFactorial k := by
  rw [descFactFast]
  split_ifs with hkd
  · rw [descFactRangeAux_eq_prod]
    revert hkd
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkd
      have hprod :
          (∏ j ∈ Finset.range (k + 1), (d - (k + 1) + 1 + j)) =
            (d - k) * ∏ j ∈ Finset.range k, (d - k + 1 + j) := by
        rw [Finset.prod_range_succ', mul_comm]
        have h0 : d - (k + 1) + 1 + 0 = d - k := by omega
        rw [h0]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ by omega
      rw [hprod, ih (by omega), Nat.descFactorial_succ]
  · exact (Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)).symm

private lemma nat_descFactorial_add (d a b : ℕ) :
    d.descFactorial (a + b) = d.descFactorial a * (d - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : d - (a + b) = d - a - b := by omega
    rw [hsub]
    ring

private def tripleIncExcProdNat (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let m := n - 3 * k
    tripleIncExcProdNat n k * (m * (m - 1) * (m - 2) / 6)

private lemma tripleIncExcProdNat_eq (n k : ℕ) :
    (tripleIncExcProdNat n k : ℝ) = ∏ j ∈ Finset.range k, ((n - 3 * j).choose 3 : ℝ) := by
  induction k with
  | zero => simp [tripleIncExcProdNat]
  | succ k ih =>
    rw [tripleIncExcProdNat, Finset.prod_range_succ, Nat.cast_mul, ih, nat_choose_three_eq]

private def tripleIncExcNumNat (n d k : ℕ) : ℕ :=
  tripleIncExcProdNat n k * descFactFast d k * (d - k) ^ (n - 3 * k)

private def tripleIncExcDenNat (n d k : ℕ) : ℕ :=
  k.factorial * d ^ n

private lemma tripleIncExcTerm_eq_nat_div (n d k : ℕ) :
    tripleIncExcTerm n d k =
      (tripleIncExcNumNat n d k : ℝ) / (tripleIncExcDenNat n d k : ℝ) := by
  rw [tripleIncExcTerm_def, tripleIncExcNumNat, tripleIncExcDenNat, descFactFast_eq]
  push_cast
  rw [tripleIncExcProdNat_eq]
  ring

private def qScaledLo (S n d j : ℕ) : ℕ :=
  (tripleIncExcNumNat n d j * S) / tripleIncExcDenNat n d j

private lemma qScaledLo_div_le {S n d j : ℕ} (hS : 0 < S) (hd : 0 < d) :
    (qScaledLo S n d j : ℝ) / S ≤ tripleIncExcTerm n d j := by
  rw [tripleIncExcTerm_eq_nat_div, qScaledLo]
  exact nat_div_le_real_div _ _ S (mul_pos (Nat.factorial_pos j) (pow_pos hd n)) hS

private lemma tripleIncExcTerm_le_qScaledHi_div {S n d j : ℕ} (hS : 0 < S) (hd : 0 < d) :
    tripleIncExcTerm n d j ≤ ((qScaledLo S n d j + 1 : ℕ) : ℝ) / S := by
  rw [tripleIncExcTerm_eq_nat_div, qScaledLo]
  exact real_div_le_nat_succ_div _ _ S (mul_pos (Nat.factorial_pos j) (pow_pos hd n)) hS

private lemma bonferroniUpper_four_eq (n d : ℕ) :
    bonferroniUpper n d 4 =
      (tripleIncExcTerm n d 1 + tripleIncExcTerm n d 3 +
        tripleIncExcTerm n d 5 + tripleIncExcTerm n d 7) -
      (tripleIncExcTerm n d 2 + tripleIncExcTerm n d 4 + tripleIncExcTerm n d 6) := by
  rw [bonferroniUpper_def]
  have hIcc : Finset.Icc 1 (2 * 4 - 1) = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num
  ring

private lemma bonferroniLower_four_eq (n d : ℕ) :
    bonferroniLower n d 4 =
      (tripleIncExcTerm n d 1 + tripleIncExcTerm n d 3 +
        tripleIncExcTerm n d 5 + tripleIncExcTerm n d 7) -
      (tripleIncExcTerm n d 2 + tripleIncExcTerm n d 4 +
        tripleIncExcTerm n d 6 + tripleIncExcTerm n d 8) := by
  rw [bonferroniLower_def]
  have hIcc : Finset.Icc 1 (2 * 4) = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num
  ring

private def u4PosLo (S n d : ℕ) : ℕ :=
  qScaledLo S n d 1 + qScaledLo S n d 3 + qScaledLo S n d 5 + qScaledLo S n d 7

private def u4NegLo (S n d : ℕ) : ℕ :=
  qScaledLo S n d 2 + qScaledLo S n d 4 + qScaledLo S n d 6

private def v4NegLo (S n d : ℕ) : ℕ :=
  u4NegLo S n d + qScaledLo S n d 8

private lemma bonferroniUpper_four_bounds {S n d : ℕ} (hS : 0 < S) (hd : 0 < d) :
    ((u4PosLo S n d : ℝ) - (u4NegLo S n d + 3 : ℕ)) / S ≤ bonferroniUpper n d 4 ∧
    bonferroniUpper n d 4 ≤ ((u4PosLo S n d + 4 : ℕ) - (u4NegLo S n d : ℝ)) / S := by
  have hq : ∀ j, (qScaledLo S n d j : ℝ) ≤ tripleIncExcTerm n d j * S := fun j ↦
    (div_le_iff₀ (by positivity)).mp (qScaledLo_div_le hS hd)
  have hq' : ∀ j, tripleIncExcTerm n d j * S ≤ (qScaledLo S n d j : ℝ) + 1 := fun j ↦ by
    have h := (le_div_iff₀ (by positivity)).mp
      (tripleIncExcTerm_le_qScaledHi_div (n := n) (j := j) hS hd)
    push_cast at h
    exact h
  rw [bonferroniUpper_four_eq]
  have hp1 := hq 1; have hp3 := hq 3; have hp5 := hq 5; have hp7 := hq 7
  have hP1 := hq' 1; have hP3 := hq' 3; have hP5 := hq' 5; have hP7 := hq' 7
  have hn2 := hq 2; have hn4 := hq 4; have hn6 := hq 6
  have hN2 := hq' 2; have hN4 := hq' 4; have hN6 := hq' 6
  simp only [u4PosLo, u4NegLo, Nat.cast_add, Nat.cast_ofNat]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

private lemma bonferroniLower_four_bounds {S n d : ℕ} (hS : 0 < S) (hd : 0 < d) :
    ((u4PosLo S n d : ℝ) - (v4NegLo S n d + 4 : ℕ)) / S ≤ bonferroniLower n d 4 ∧
    bonferroniLower n d 4 ≤ ((u4PosLo S n d + 4 : ℕ) - (v4NegLo S n d : ℝ)) / S := by
  have hq : ∀ j, (qScaledLo S n d j : ℝ) ≤ tripleIncExcTerm n d j * S := fun j ↦
    (div_le_iff₀ (by positivity)).mp (qScaledLo_div_le hS hd)
  have hq' : ∀ j, tripleIncExcTerm n d j * S ≤ (qScaledLo S n d j : ℝ) + 1 := fun j ↦ by
    have h := (le_div_iff₀ (by positivity)).mp
      (tripleIncExcTerm_le_qScaledHi_div (n := n) (j := j) hS hd)
    push_cast at h
    exact h
  rw [bonferroniLower_four_eq]
  have hp1 := hq 1; have hp3 := hq 3; have hp5 := hq 5; have hp7 := hq 7
  have hP1 := hq' 1; have hP3 := hq' 3; have hP5 := hq' 5; have hP7 := hq' 7
  have hn2 := hq 2; have hn4 := hq 4; have hn6 := hq 6; have hn8 := hq 8
  have hN2 := hq' 2; have hN4 := hq' 4; have hN6 := hq' 6; have hN8 := hq' 8
  simp only [u4PosLo, v4NegLo, u4NegLo, Nat.cast_add, Nat.cast_ofNat]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

private def hsStepNum (n j : ℕ) : ℕ :=
  let m := n - 2 * j
  m * (m - 1) / 2

private lemma hsStepNum_eq_choose (n j : ℕ) : hsStepNum n j = (n - 2 * j).choose 2 := by
  rw [hsStepNum, nat_choose_two_eq]

private def hsStepDen (n d j : ℕ) : ℕ :=
  (j + 1) * (d + j + 1 - n)

private def hsHornerDen (n d j : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => hsStepDen n d j * hsHornerDen n d (j + 1) m

private def hsHornerNum (n d j : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    hsStepDen n d j * hsHornerDen n d (j + 1) m +
      hsStepNum n j * hsHornerNum n d (j + 1) m

private lemma hsHornerDen_pos {n d : ℕ} (hnd : n ≤ d) (j m : ℕ) :
    0 < hsHornerDen n d j m := by
  induction m generalizing j with
  | zero => simp [hsHornerDen]
  | succ m ih =>
    rw [hsHornerDen]
    refine mul_pos ?_ (ih (j + 1))
    rw [hsStepDen]
    refine mul_pos (Nat.succ_pos j) (by omega)

private def hsProdRatio (n d j k : ℕ) : ℝ :=
  ∏ u ∈ Finset.range k, ((hsStepNum n (j + u) : ℝ) / (hsStepDen n d (j + u) : ℝ))

private lemma hsHorner_div_eq {n d : ℕ} (hnd : n ≤ d) (j m : ℕ) :
    (hsHornerNum n d j m : ℝ) / (hsHornerDen n d j m : ℝ) =
      ∑ k ∈ Finset.range (m + 1), hsProdRatio n d j k := by
  induction m generalizing j with
  | zero => simp [hsHornerNum, hsHornerDen, hsProdRatio]
  | succ m ih =>
    have hden1 : (0 : ℝ) < (hsHornerDen n d (j + 1) m : ℝ) := by
      exact_mod_cast hsHornerDen_pos hnd (j + 1) m
    have hb : (0 : ℝ) < (hsStepDen n d j : ℝ) := by
      rw [hsStepDen]
      exact_mod_cast mul_pos (Nat.succ_pos j) (by omega : 0 < d + j + 1 - n)
    rw [hsHornerNum, hsHornerDen]
    push_cast
    have hsplit :
        ((hsStepDen n d j : ℝ) * (hsHornerDen n d (j + 1) m : ℝ) +
          (hsStepNum n j : ℝ) * (hsHornerNum n d (j + 1) m : ℝ)) /
            ((hsStepDen n d j : ℝ) * (hsHornerDen n d (j + 1) m : ℝ)) =
          1 + ((hsStepNum n j : ℝ) / (hsStepDen n d j : ℝ)) *
            ((hsHornerNum n d (j + 1) m : ℝ) / (hsHornerDen n d (j + 1) m : ℝ)) := by
      field_simp
    rw [hsplit, ih (j + 1), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [hsProdRatio, Finset.range_zero, Finset.prod_empty]
    rw [add_comm (1 : ℝ)]
    refine congrArg (· + (1 : ℝ)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Finset.prod_range_succ']
    have h0 : j + 0 = j := Nat.add_zero j
    have hcongr :
        (∏ u ∈ Finset.range k,
          ((hsStepNum n (j + (u + 1)) : ℝ) / (hsStepDen n d (j + (u + 1)) : ℝ))) =
          ∏ u ∈ Finset.range k,
            ((hsStepNum n (j + 1 + u) : ℝ) / (hsStepDen n d (j + 1 + u) : ℝ)) := by
      refine Finset.prod_congr rfl fun u _ ↦ by
        congr 2 <;> congr 1 <;> omega
    rw [h0, hcongr, mul_comm]

private lemma hockingSchwetmanProb_eq_p0_mul_prodRatio {n d k : ℕ} (hnd : n ≤ d)
    (hk : 2 * k ≤ n) :
    hockingSchwetmanProb n d k =
      ((d.descFactorial n : ℝ) / (d : ℝ) ^ n) * hsProdRatio n d 0 k := by
  induction k with
  | zero =>
    rw [hockingSchwetmanProb_zero]
    simp [hsProdRatio]
  | succ k ih =>
    rw [hockingSchwetmanProb_succ (by omega) hk hnd]
    simp only [Nat.add_sub_cancel]
    rw [ih (by omega)]
    have hprod_succ :
        hsProdRatio n d 0 (k + 1) =
          hsProdRatio n d 0 k * ((hsStepNum n k : ℝ) / (hsStepDen n d k : ℝ)) := by
      rw [hsProdRatio, Finset.prod_range_succ, zero_add]
      rfl
    have hcast :
        (1 / ((k + 1 : ℕ) : ℝ)) * ((n - 2 * k).choose 2 : ℝ) *
            (1 / ((d - n + (k + 1) : ℕ) : ℝ)) =
          (hsStepNum n k : ℝ) / (hsStepDen n d k : ℝ) := by
      rw [hsStepNum_eq_choose, hsStepDen]
      have hsub : d + k + 1 - n = d - n + (k + 1) := by omega
      rw [hsub]
      push_cast
      field_simp
    rw [hprod_succ, ← hcast]
    ring

private lemma hockingSchwetmanProb_sum_eq_horner {n d K : ℕ} (hnd : n ≤ d) (hK : 2 * K ≤ n) :
    ∑ k ∈ Finset.range (K + 1), hockingSchwetmanProb n d k =
      ((descFactFast d n : ℝ) / (d : ℝ) ^ n) *
        ((hsHornerNum n d 0 K : ℝ) / (hsHornerDen n d 0 K : ℝ)) := by
  rw [descFactFast_eq, hsHorner_div_eq hnd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact hockingSchwetmanProb_eq_p0_mul_prodRatio hnd (by omega)

private lemma choose_three_prod_mul_factorial {n c3 : ℕ} (hc3 : 3 * c3 ≤ n) :
    (∏ j ∈ Finset.range c3, (n - 3 * j).choose 3) * 6 ^ c3 * (n - 3 * c3).factorial =
      n.factorial := by
  induction c3 with
  | zero => simp
  | succ c3 ih =>
    have hc : 3 ≤ n - 3 * c3 := by omega
    have hch := Nat.choose_mul_factorial_mul_factorial hc
    have hsub : n - 3 * c3 - 3 = n - 3 * (c3 + 1) := by omega
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [hsub, h3] at hch
    rw [Finset.prod_range_succ, pow_succ]
    calc
      ((∏ j ∈ Finset.range c3, (n - 3 * j).choose 3) * (n - 3 * c3).choose 3) *
          (6 ^ c3 * 6) * (n - 3 * (c3 + 1)).factorial
        = (∏ j ∈ Finset.range c3, (n - 3 * j).choose 3) * 6 ^ c3 *
            ((n - 3 * c3).choose 3 * 6 * (n - 3 * (c3 + 1)).factorial) := by ring
      _ = (∏ j ∈ Finset.range c3, (n - 3 * j).choose 3) * 6 ^ c3 *
            (n - 3 * c3).factorial := by rw [hch]
      _ = n.factorial := ih (by omega)

private lemma choose_two_prod_mul_factorial {m c2 : ℕ} (hc2 : 2 * c2 ≤ m) :
    (∏ j ∈ Finset.range c2, (m - 2 * j).choose 2) * 2 ^ c2 * (m - 2 * c2).factorial =
      m.factorial := by
  induction c2 with
  | zero => simp
  | succ c2 ih =>
    have hc : 2 ≤ m - 2 * c2 := by omega
    have hch := Nat.choose_mul_factorial_mul_factorial hc
    have hsub : m - 2 * c2 - 2 = m - 2 * (c2 + 1) := by omega
    have h2 : (2 : ℕ).factorial = 2 := by decide
    rw [hsub, h2] at hch
    rw [Finset.prod_range_succ, pow_succ]
    calc
      ((∏ j ∈ Finset.range c2, (m - 2 * j).choose 2) * (m - 2 * c2).choose 2) *
          (2 ^ c2 * 2) * (m - 2 * (c2 + 1)).factorial
        = (∏ j ∈ Finset.range c2, (m - 2 * j).choose 2) * 2 ^ c2 *
            ((m - 2 * c2).choose 2 * 2 * (m - 2 * (c2 + 1)).factorial) := by ring
      _ = (∏ j ∈ Finset.range c2, (m - 2 * j).choose 2) * 2 ^ c2 *
            (m - 2 * c2).factorial := by rw [hch]
      _ = m.factorial := ih (by omega)

private lemma mckinney4_factor_eq {n d c3 c2 : ℕ} (hd : 0 < d) (hnd : n ≤ d)
    (hc : 3 * c3 + 2 * c2 ≤ n) :
    mckinneyProfileProb n d 4
        (fun i ↦ if i = 1 then n - 3 * c3 - 2 * c2
          else if i = 2 then c2 else if i = 3 then c3 else 0) =
      tripleIncExcTerm n d c3 * hockingSchwetmanProb (n - 3 * c3) (d - c3) c2 := by
  let c : ℕ → ℕ :=
    fun i ↦ if i = 1 then n - 3 * c3 - 2 * c2
      else if i = 2 then c2 else if i = 3 then c3 else 0
  have hc1 : c 1 = n - 3 * c3 - 2 * c2 := rfl
  have hc2 : c 2 = c2 := rfl
  have hc3 : c 3 = c3 := rfl
  have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
  have hsum : ∑ i ∈ Finset.Ico 1 4, c i = c3 + (n - 3 * c3 - c2) := by
    rw [hIco]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hc1, hc2, hc3]
    omega
  have hprod :
      (∏ i ∈ Finset.Ico 1 4, ((c i).factorial : ℝ) * ((i.factorial : ℝ) ^ (c i))) =
        ((n - 3 * c3 - 2 * c2).factorial : ℝ) * ((c2.factorial : ℝ) * 2 ^ c2) *
          ((c3.factorial : ℝ) * 6 ^ c3) := by
    rw [hIco]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_singleton]
    rw [hc1, hc2, hc3]
    norm_num [Nat.factorial]
    ring
  have hdesc :
      (d.descFactorial (∑ i ∈ Finset.Ico 1 4, c i) : ℝ) =
        (d.descFactorial c3 : ℝ) * ((d - c3).descFactorial (n - 3 * c3 - c2) : ℝ) := by
    rw [hsum]
    exact_mod_cast nat_descFactorial_add d c3 (n - 3 * c3 - c2)
  have hnfact :
      (n.factorial : ℝ) =
        (∏ j ∈ Finset.range c3, ((n - 3 * j).choose 3 : ℝ)) * (6 : ℝ) ^ c3 *
          ((n - 3 * c3).factorial : ℝ) := by
    exact_mod_cast (choose_three_prod_mul_factorial (by omega : 3 * c3 ≤ n)).symm
  have hmfact :
      ((n - 3 * c3).factorial : ℝ) =
        (∏ j ∈ Finset.range c2, ((n - 3 * c3 - 2 * j).choose 2 : ℝ)) * (2 : ℝ) ^ c2 *
          ((n - 3 * c3 - 2 * c2).factorial : ℝ) := by
    exact_mod_cast (choose_two_prod_mul_factorial (by omega : 2 * c2 ≤ n - 3 * c3)).symm
  have hdc_pos : 0 < d - c3 := by omega
  have h1 : (0 : ℝ) < ((n - 3 * c3 - 2 * c2).factorial : ℝ) := by positivity
  have h2 : (0 : ℝ) < (c2.factorial : ℝ) := by positivity
  have h3 : (0 : ℝ) < (c3.factorial : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsub_pos : (0 : ℝ) < ((d - c3 : ℕ) : ℝ) := by exact_mod_cast hdc_pos
  rw [mckinneyProfileProb_def, tripleIncExcTerm_def, hockingSchwetmanProb_def]
  change ((n.factorial : ℝ) /
      (∏ i ∈ Finset.Ico 1 4, ((c i).factorial : ℝ) * ((i.factorial : ℝ) ^ (c i)))) *
      ((d.descFactorial (∑ i ∈ Finset.Ico 1 4, c i) : ℝ) / (d : ℝ) ^ n) = _
  rw [hprod, hdesc, hnfact, hmfact]
  field_simp

private lemma prob_no_four_match_eq_sum {n d : ℕ} (hd : 0 < d) (hnd : n ≤ d) :
    (uniformOn (Set.univ : Set (Fin n → Fin d))).real
        {f | ∀ b : Fin d, {i : Fin n | f i = b}.ncard < 4} =
      ∑ c3 ∈ Finset.range (n / 3 + 1),
        tripleIncExcTerm n d c3 *
          ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
            hockingSchwetmanProb (n - 3 * c3) (d - c3) c2 := by
  rw [← prob_no_r_match_eq_sum_mckinney (n := n) (M := d) (r := 4) (by decide) hd]
  let S4 : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (n / 3 + 1)).sigma fun c3 ↦ Finset.range ((n - 3 * c3) / 2 + 1)
  let mk4 : (Σ _ : ℕ, ℕ) → Finset.Ico 1 4 → ℕ := fun p i ↦
    if i.1 = 1 then n - 3 * p.1 - 2 * p.2 else if i.1 = 2 then p.2 else p.1
  let toPair : (Finset.Ico 1 4 → ℕ) → Σ _ : ℕ, ℕ :=
    fun c ↦ ⟨c ⟨3, by decide⟩, c ⟨2, by decide⟩⟩
  have hleft : ∀ c ∈ boundedMultiplicityProfiles n 4, mk4 (toPair c) = c := by
    intro c hc
    rw [mem_boundedMultiplicityProfiles_iff] at hc
    have hsum := hc.2
    have hIco : (Finset.univ : Finset (Finset.Ico 1 4)) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [hIco] at hsum
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      at hsum
    funext i
    simp only [toPair, mk4]
    have hi_cases : i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
      rcases i with ⟨v, hv⟩
      rcases Finset.mem_Ico.mp hv with ⟨h1, h4⟩
      interval_cases v <;> simp
    rcases hi_cases with rfl | rfl | rfl
    · simp; omega
    · simp
    · simp
  have hbij :
      ∑ c ∈ boundedMultiplicityProfiles n 4,
          mckinneyProfileProb n d 4 (extendMultiplicityProfile 4 c) =
        ∑ p ∈ S4, mckinneyProfileProb n d 4 (extendMultiplicityProfile 4 (mk4 p)) := by
    refine Finset.sum_nbij' toPair mk4 ?_ ?_ hleft ?_ ?_
    · intro c hc
      rw [mem_boundedMultiplicityProfiles_iff] at hc
      have hsum := hc.2
      have hIco : (Finset.univ : Finset (Finset.Ico 1 4)) =
          {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
      rw [hIco] at hsum
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
        at hsum
      simp only [S4, toPair, Finset.mem_sigma, Finset.mem_range]
      omega
    · intro p hp
      simp only [S4, Finset.mem_sigma, Finset.mem_range] at hp
      rw [mem_boundedMultiplicityProfiles_iff]
      have hle : 3 * p.1 + 2 * p.2 ≤ n := by omega
      constructor
      · intro i
        have hi := Finset.mem_Ico.mp i.2
        dsimp only [mk4]
        split_ifs <;> omega
      · have hIco : (Finset.univ : Finset (Finset.Ico 1 4)) =
            {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
        rw [hIco]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
          mk4, ite_true, ite_false]
        omega
    · intro p _
      simp only [toPair, mk4]
      rfl
    · intro c hc
      rw [hleft c hc]
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun c3 hc3 ↦ ?_
  rw [Finset.mem_range] at hc3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c2 hc2 ↦ ?_
  rw [Finset.mem_range] at hc2
  have hext :
      extendMultiplicityProfile 4 (mk4 ⟨c3, c2⟩) =
        fun i ↦ if i = 1 then n - 3 * c3 - 2 * c2
          else if i = 2 then c2 else if i = 3 then c3 else 0 := by
    funext i
    by_cases hi : i ∈ Finset.Ico 1 4
    · rw [extendMultiplicityProfile_apply_of_mem (mk4 ⟨c3, c2⟩) hi]
      have hi' := Finset.mem_Ico.mp hi
      dsimp only [mk4]
      rcases hi' with ⟨h1, h4⟩
      interval_cases i <;> rfl
    · rw [extendMultiplicityProfile_apply_of_notMem (mk4 ⟨c3, c2⟩) hi]
      have hi' : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 := by
        rw [Finset.mem_Ico] at hi
        omega
      simp [hi'.1, hi'.2.1, hi'.2.2]
  rw [hext]
  have h1 : 3 * c3 ≤ n := by omega
  have h2 : 2 * c2 ≤ n - 3 * c3 := by omega
  exact mckinney4_factor_eq (c3 := c3) (c2 := c2) hd hnd (by omega)

private lemma hs_tail_le_of_50 {n c3 : ℕ} (hn1 : 186 ≤ n) (hn2 : n ≤ 187) (hc3 : c3 < 20) :
    ∑ c2 ∈ Finset.Ico 51 ((n - 3 * c3) / 2 + 1),
        hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ≤
      44 * hockingSchwetmanProb (n - 3 * c3) (365 - c3) 50 := by
  let n' := n - 3 * c3
  let d' := 365 - c3
  have hstep : ∀ k : ℕ, 50 ≤ k → k < n' / 2 →
      hockingSchwetmanProb n' d' (k + 1) ≤ hockingSchwetmanProb n' d' k := by
    intro k hk50 hkn
    rw [hockingSchwetmanProb_succ (by omega) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    have hnonneg : 0 ≤ hockingSchwetmanProb n' d' k := by
      rw [hockingSchwetmanProb_def]
      positivity
    have hden_pos : (0 : ℝ) < (k + 1 : ℕ) * (d' - n' + (k + 1) : ℕ) := by
      exact_mod_cast mul_pos (Nat.succ_pos k) (by omega : 0 < d' - n' + (k + 1))
    have hch_le : (n' - 2 * k).choose 2 ≤ (k + 1) * (d' - n' + (k + 1)) := by
      have h1 : (n' - 2 * k).choose 2 ≤ (87 : ℕ).choose 2 :=
        Nat.choose_le_choose 2 (by omega)
      have h2 : (87 : ℕ).choose 2 ≤ 51 * 229 := by
        rw [nat_choose_two_eq]; decide
      have h3 : 51 * 229 ≤ (k + 1) * (d' - n' + (k + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact h1.trans (h2.trans h3)
    have hfac_le :
        (1 / ((k + 1 : ℕ) : ℝ)) * ((n' - 2 * k).choose 2 : ℝ) *
            (1 / ((d' - n' + (k + 1) : ℕ) : ℝ)) ≤ 1 := by
      have hle_real : ((n' - 2 * k).choose 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) *
          ((d' - n' + (k + 1) : ℕ) : ℝ) := by exact_mod_cast hch_le
      have hdiv : ((n' - 2 * k).choose 2 : ℝ) /
          (((k + 1 : ℕ) : ℝ) * ((d' - n' + (k + 1) : ℕ) : ℝ)) ≤ 1 :=
        (div_le_one (by exact_mod_cast hden_pos)).mpr hle_real
      have hkp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdk : (0 : ℝ) < (d' - n' + (k + 1) : ℕ) :=
        by exact_mod_cast (by omega : 0 < d' - n' + (k + 1))
      calc
        (1 / ((k + 1 : ℕ) : ℝ)) * ((n' - 2 * k).choose 2 : ℝ) *
            (1 / ((d' - n' + (k + 1) : ℕ) : ℝ))
          = ((n' - 2 * k).choose 2 : ℝ) /
              (((k + 1 : ℕ) : ℝ) * ((d' - n' + (k + 1) : ℕ) : ℝ)) := by field_simp
        _ ≤ 1 := hdiv
    calc
      hockingSchwetmanProb n' d' k * (1 / ((k + 1 : ℕ) : ℝ)) *
          ((n' - 2 * k).choose 2 : ℝ) * (1 / ((d' - n' + (k + 1) : ℕ) : ℝ))
        = hockingSchwetmanProb n' d' k *
            ((1 / ((k + 1 : ℕ) : ℝ)) * ((n' - 2 * k).choose 2 : ℝ) *
              (1 / ((d' - n' + (k + 1) : ℕ) : ℝ))) := by ring
      _ ≤ hockingSchwetmanProb n' d' k * 1 := mul_le_mul_of_nonneg_left hfac_le hnonneg
      _ = hockingSchwetmanProb n' d' k := mul_one _
  have hle50 : ∀ k : ℕ, 50 ≤ k → k ≤ n' / 2 →
      hockingSchwetmanProb n' d' k ≤ hockingSchwetmanProb n' d' 50 := by
    intro k hk50 hkn
    induction k, hk50 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hstep k hk (by omega)).trans (ih (by omega))
  have hsum_le :
      ∑ c2 ∈ Finset.Ico 51 (n' / 2 + 1), hockingSchwetmanProb n' d' c2 ≤
        ∑ _ ∈ Finset.Ico 51 (n' / 2 + 1), hockingSchwetmanProb n' d' 50 := by
    refine Finset.sum_le_sum fun c2 hc2 ↦ ?_
    rw [Finset.mem_Ico] at hc2
    exact hle50 c2 (by omega) (by omega)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
  have hcard : ((n' / 2 + 1 - 51 : ℕ) : ℝ) ≤ 44 := by
    exact_mod_cast (by omega : n' / 2 + 1 - 51 ≤ 44)
  have h50_nonneg : 0 ≤ hockingSchwetmanProb n' d' 50 := by
    rw [hockingSchwetmanProb_def]
    positivity
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard h50_nonneg)

private def mck4Num (n c3 : ℕ) : ℕ :=
  tripleIncExcNumNat n 365 c3 * descFactFast (365 - c3) (n - 3 * c3) *
    hsHornerNum (n - 3 * c3) (365 - c3) 0 50

private def mck4Den (n c3 : ℕ) : ℕ :=
  tripleIncExcDenNat n 365 c3 * (365 - c3) ^ (n - 3 * c3) *
    hsHornerDen (n - 3 * c3) (365 - c3) 0 50

private def mck4TermLo (S n c3 : ℕ) : ℕ :=
  (mck4Num n c3 * S) / mck4Den n c3

private def mck4SumLo (S n a len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | len + 1 => mck4TermLo S n a + mck4SumLo S n (a + 1) len

private lemma mck4TermLo_bounds {S n c3 : ℕ} (hS : 0 < S) (hn1 : 186 ≤ n) (hn2 : n ≤ 187)
    (hc3 : c3 < 20) :
    (mck4TermLo S n c3 : ℝ) / S ≤
        tripleIncExcTerm n 365 c3 *
          ∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ∧
    tripleIncExcTerm n 365 c3 *
        ∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ≤
      ((mck4TermLo S n c3 + 1 : ℕ) : ℝ) / S := by
  have hd2 : 0 < 365 - c3 := by omega
  have hnd2 : n - 3 * c3 ≤ 365 - c3 := by omega
  have hK : 2 * 50 ≤ n - 3 * c3 := by omega
  have hprod :
      tripleIncExcTerm n 365 c3 *
          ∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 =
        (mck4Num n c3 : ℝ) / (mck4Den n c3 : ℝ) := by
    rw [tripleIncExcTerm_eq_nat_div, hockingSchwetmanProb_sum_eq_horner hnd2 hK,
      mck4Num, mck4Den]
    push_cast
    ring
  have hden_pos : 0 < mck4Den n c3 := by
    rw [mck4Den]
    exact mul_pos (mul_pos (mul_pos (Nat.factorial_pos c3) (by positivity))
      (pow_pos hd2 (n - 3 * c3))) (hsHornerDen_pos hnd2 0 50)
  rw [hprod]
  exact ⟨nat_div_le_real_div (mck4Num n c3) (mck4Den n c3) S hden_pos hS,
    real_div_le_nat_succ_div (mck4Num n c3) (mck4Den n c3) S hden_pos hS⟩

private lemma mck4SumLo_eq (S n a len : ℕ) :
    mck4SumLo S n a len = ∑ j ∈ Finset.range len, mck4TermLo S n (a + j) := by
  induction len generalizing a with
  | zero => simp [mck4SumLo]
  | succ len ih =>
    rw [mck4SumLo, Finset.sum_range_succ', ih (a + 1)]
    simp only [Nat.add_zero]
    rw [add_comm]
    refine congrArg (· + mck4TermLo S n a) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [add_assoc, add_comm 1 j]

private def hsProd50Nat (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let m := n - 2 * k
    hsProd50Nat n k * (m * (m - 1) / 2)

private lemma hsProd50Nat_eq (n k : ℕ) :
    (hsProd50Nat n k : ℝ) = ∏ j ∈ Finset.range k, ((n - 2 * j).choose 2 : ℝ) := by
  induction k with
  | zero => simp [hsProd50Nat]
  | succ k ih =>
    rw [hsProd50Nat, Finset.prod_range_succ, Nat.cast_mul, ih, nat_choose_two_eq]

private def qP50Num (n c3 : ℕ) : ℕ :=
  tripleIncExcNumNat n 365 c3 * hsProd50Nat (n - 3 * c3) 50 *
    descFactFast (365 - c3) (n - 3 * c3 - 50)

private def qP50Den (n c3 : ℕ) : ℕ :=
  tripleIncExcDenNat n 365 c3 * (50 : ℕ).factorial * (365 - c3) ^ (n - 3 * c3)

private def qP50Hi (S n c3 : ℕ) : ℕ :=
  (qP50Num n c3 * S + qP50Den n c3 - 1) / qP50Den n c3

private def qP50SumHi (S n a len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | len + 1 => qP50Hi S n a + qP50SumHi S n (a + 1) len

private lemma qP50SumHi_eq (S n a len : ℕ) :
    qP50SumHi S n a len = ∑ j ∈ Finset.range len, qP50Hi S n (a + j) := by
  induction len generalizing a with
  | zero => simp [qP50SumHi]
  | succ len ih =>
    rw [qP50SumHi, Finset.sum_range_succ', ih (a + 1)]
    simp only [Nat.add_zero]
    rw [add_comm]
    refine congrArg (· + qP50Hi S n a) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [add_assoc, add_comm 1 j]

private lemma le_qP50Hi_div {S n c3 : ℕ} (hS : 0 < S) (hc3 : c3 < 20) :
    tripleIncExcTerm n 365 c3 * hockingSchwetmanProb (n - 3 * c3) (365 - c3) 50 ≤
      (qP50Hi S n c3 : ℝ) / S := by
  have hd2 : 0 < 365 - c3 := by omega
  have hprod :
      tripleIncExcTerm n 365 c3 * hockingSchwetmanProb (n - 3 * c3) (365 - c3) 50 =
        (qP50Num n c3 : ℝ) / (qP50Den n c3 : ℝ) := by
    rw [tripleIncExcTerm_eq_nat_div, hockingSchwetmanProb_def, qP50Num, qP50Den, descFactFast_eq]
    push_cast
    rw [hsProd50Nat_eq]
    ring
  have hden_pos : 0 < qP50Den n c3 := by
    rw [qP50Den]
    exact mul_pos (mul_pos (mul_pos (Nat.factorial_pos c3) (by positivity)) (Nat.factorial_pos 50))
      (pow_pos hd2 (n - 3 * c3))
  rw [hprod]
  exact real_div_le_nat_ceil_div (qP50Num n c3) (qP50Den n c3) S hden_pos hS

private lemma sum_five_four_chunks (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range 5, f (0 + j)) + (∑ j ∈ Finset.range 5, f (5 + j)) +
      (∑ j ∈ Finset.range 5, f (10 + j)) + (∑ j ∈ Finset.range 5, f (15 + j)) =
      ∑ c3 ∈ Finset.range 20, f c3 := by
  have h05 : ∑ j ∈ Finset.range 5, f (0 + j) = ∑ c3 ∈ Finset.range 5, f c3 := by
    simp only [Nat.zero_add]
  have h10 : ∑ c3 ∈ Finset.range 10, f c3 =
      (∑ c3 ∈ Finset.range 5, f c3) + ∑ j ∈ Finset.range 5, f (5 + j) := by
    rw [show (10 : ℕ) = 5 + 5 by decide, Finset.sum_range_add]
  have h15 : ∑ c3 ∈ Finset.range 15, f c3 =
      (∑ c3 ∈ Finset.range 10, f c3) + ∑ j ∈ Finset.range 5, f (10 + j) := by
    rw [show (15 : ℕ) = 10 + 5 by decide, Finset.sum_range_add]
  have h20 : ∑ c3 ∈ Finset.range 20, f c3 =
      (∑ c3 ∈ Finset.range 15, f c3) + ∑ j ∈ Finset.range 5, f (15 + j) := by
    rw [show (20 : ℕ) = 15 + 5 by decide, Finset.sum_range_add]
  rw [h20, h15, h10, h05]

private def mck4Total (S4 n : ℕ) : ℕ :=
  mck4SumLo S4 n 0 5 + mck4SumLo S4 n 5 5 + mck4SumLo S4 n 10 5 + mck4SumLo S4 n 15 5

private def qp50Total (S4 n : ℕ) : ℕ :=
  qP50SumHi S4 n 0 5 + qP50SumHi S4 n 5 5 + qP50SumHi S4 n 10 5 + qP50SumHi S4 n 15 5

private lemma mck4Total_eq (S4 n : ℕ) :
    mck4Total S4 n = ∑ c3 ∈ Finset.range 20, mck4TermLo S4 n c3 := by
  rw [mck4Total, mck4SumLo_eq, mck4SumLo_eq, mck4SumLo_eq, mck4SumLo_eq]
  exact sum_five_four_chunks (mck4TermLo S4 n)

private lemma qp50Total_eq (S4 n : ℕ) :
    qp50Total S4 n = ∑ c3 ∈ Finset.range 20, qP50Hi S4 n c3 := by
  rw [qp50Total, qP50SumHi_eq, qP50SumHi_eq, qP50SumHi_eq, qP50SumHi_eq]
  exact sum_five_four_chunks (qP50Hi S4 n)

private lemma mck4_no_four_bounds {S4 n : ℕ} (hS4 : 0 < S4) (hn1 : 186 ≤ n) (hn2 : n ≤ 187) :
    (mck4Total S4 n : ℝ) / S4 ≤
      (uniformOn (Set.univ : Set (Fin n → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < 4} ∧
    (uniformOn (Set.univ : Set (Fin n → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < 4} ≤
      ((mck4Total S4 n + 20 : ℕ) : ℝ) / S4 +
        44 * ((qp50Total S4 n : ℝ) / S4) +
        44 * (((qScaledLo S4 n 365 20 + 1 : ℕ) : ℝ) / S4) := by
  rw [prob_no_four_match_eq_sum (by decide) (by omega)]
  have hsplit20 :
      ∑ c3 ∈ Finset.range (n / 3 + 1),
          tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 =
        (∑ c3 ∈ Finset.range 20,
          tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2) +
        (∑ c3 ∈ Finset.Ico 20 (n / 3 + 1),
          tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2) := by
    have h20 : 20 ≤ n / 3 + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ h20]
  have htail_c3_nonneg :
      0 ≤ ∑ c3 ∈ Finset.Ico 20 (n / 3 + 1),
        tripleIncExcTerm n 365 c3 *
          ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
            hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 := by
    refine Finset.sum_nonneg fun c3 _ ↦ mul_nonneg ?_ (Finset.sum_nonneg fun c2 _ ↦ ?_)
    · rw [tripleIncExcTerm_def]; positivity
    · rw [hockingSchwetmanProb_def]; positivity
  have htail_c3_le :
      ∑ c3 ∈ Finset.Ico 20 (n / 3 + 1),
          tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ≤
        44 * (((qScaledLo S4 n 365 20 + 1 : ℕ) : ℝ) / S4) := by
    have hq_mono : ∀ c3 : ℕ, 20 ≤ c3 → c3 ≤ n / 3 →
        tripleIncExcTerm n 365 (c3 + 1) ≤ tripleIncExcTerm n 365 c3 := by
      intro c3 hc3 hcn
      refine tripleIncExcTerm_succ_le ?_
      have h1 : (n - 3 * c3).choose 3 ≤ (127 : ℕ).choose 3 :=
        Nat.choose_le_choose 3 (by omega)
      have h2 : (127 : ℕ).choose 3 ≤ 21 * 303 ^ 2 := by
        rw [nat_choose_three_eq]; decide
      have h3 : 21 * 303 ^ 2 ≤ (c3 + 1) * (365 - c3) ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      exact h1.trans (h2.trans h3)
    have hq_le20 : ∀ c3 : ℕ, 20 ≤ c3 → c3 ≤ n / 3 →
        tripleIncExcTerm n 365 c3 ≤ tripleIncExcTerm n 365 20 := by
      intro c3 hc3 hcn
      induction c3, hc3 using Nat.le_induction with
      | base => exact le_rfl
      | succ c3 hc3 ih => exact (hq_mono c3 hc3 (by omega)).trans (ih (by omega))
    have hterm_le : ∀ c3 ∈ Finset.Ico 20 (n / 3 + 1),
        tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ≤
          tripleIncExcTerm n 365 20 := by
      intro c3 hc3
      rw [Finset.mem_Ico] at hc3
      have hs_le1 :
          ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ≤ 1 := by
        rw [sum_hockingSchwetmanProb_eq_prob_max_mult_le_two (by omega)]
        exact measureReal_le_one
      have hq_nonneg : 0 ≤ tripleIncExcTerm n 365 c3 := by
        rw [tripleIncExcTerm_def]; positivity
      calc
        tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2
          ≤ tripleIncExcTerm n 365 c3 * 1 := mul_le_mul_of_nonneg_left hs_le1 hq_nonneg
        _ = tripleIncExcTerm n 365 c3 := mul_one _
        _ ≤ tripleIncExcTerm n 365 20 := hq_le20 c3 hc3.1 (by omega)
    have hsum_le :
        ∑ c3 ∈ Finset.Ico 20 (n / 3 + 1),
            tripleIncExcTerm n 365 c3 *
              ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
                hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ≤
          ∑ _ ∈ Finset.Ico 20 (n / 3 + 1), tripleIncExcTerm n 365 20 :=
      Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
    have hcard : ((n / 3 + 1 - 20 : ℕ) : ℝ) ≤ 44 := by
      exact_mod_cast (by omega : n / 3 + 1 - 20 ≤ 44)
    have hq20_nonneg : 0 ≤ tripleIncExcTerm n 365 20 := by
      rw [tripleIncExcTerm_def]; positivity
    have hq20_hi := tripleIncExcTerm_le_qScaledHi_div (S := S4) (n := n) (d := 365) (j := 20)
      hS4 (by decide)
    calc
      _ ≤ ((n / 3 + 1 - 20 : ℕ) : ℝ) * tripleIncExcTerm n 365 20 := hsum_le
      _ ≤ 44 * tripleIncExcTerm n 365 20 := mul_le_mul_of_nonneg_right hcard hq20_nonneg
      _ ≤ 44 * (((qScaledLo S4 n 365 20 + 1 : ℕ) : ℝ) / S4) :=
          mul_le_mul_of_nonneg_left hq20_hi (by norm_num)
  have hmck_eq := mck4Total_eq S4 n
  have hp50_eq := qp50Total_eq S4 n
  have hmain_lo :
      (mck4Total S4 n : ℝ) / S4 ≤
        ∑ c3 ∈ Finset.range 20,
          tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 := by
    rw [hmck_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun c3 hc3 ↦ ?_
    rw [Finset.mem_range] at hc3
    have hsplit51 :
        ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
            hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 =
          (∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2) +
            (∑ c2 ∈ Finset.Ico 51 ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2) := by
      have h51 : 51 ≤ (n - 3 * c3) / 2 + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ h51]
    have hq_nonneg : 0 ≤ tripleIncExcTerm n 365 c3 := by rw [tripleIncExcTerm_def]; positivity
    have htail_nonneg : 0 ≤ ∑ c2 ∈ Finset.Ico 51 ((n - 3 * c3) / 2 + 1),
        hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 :=
      Finset.sum_nonneg fun c2 _ ↦ by rw [hockingSchwetmanProb_def]; positivity
    calc
      (mck4TermLo S4 n c3 : ℝ) / S4
        ≤ tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 :=
          (mck4TermLo_bounds hS4 hn1 hn2 hc3).1
      _ ≤ tripleIncExcTerm n 365 c3 *
            ((∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2) +
              (∑ c2 ∈ Finset.Ico 51 ((n - 3 * c3) / 2 + 1),
                hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nonneg) hq_nonneg
      _ = _ := by rw [← hsplit51]
  have hmain_hi :
      ∑ c3 ∈ Finset.range 20,
          tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 ≤
        ((mck4Total S4 n + 20 : ℕ) : ℝ) / S4 +
          44 * ((qp50Total S4 n : ℝ) / S4) := by
    have hmck_succ_eq :
        mck4Total S4 n + 20 = ∑ c3 ∈ Finset.range 20, (mck4TermLo S4 n c3 + 1) := by
      rw [hmck_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    rw [hmck_succ_eq, hp50_eq, Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c3 hc3 ↦ ?_
    rw [Finset.mem_range] at hc3
    have hsplit51 :
        ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
            hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 =
          (∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2) +
            (∑ c2 ∈ Finset.Ico 51 ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2) := by
      have h51 : 51 ≤ (n - 3 * c3) / 2 + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ h51]
    have hq_nonneg : 0 ≤ tripleIncExcTerm n 365 c3 := by rw [tripleIncExcTerm_def]; positivity
    calc
      tripleIncExcTerm n 365 c3 *
          ∑ c2 ∈ Finset.range ((n - 3 * c3) / 2 + 1),
            hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2
        = tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.range 51, hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 +
          tripleIncExcTerm n 365 c3 *
            ∑ c2 ∈ Finset.Ico 51 ((n - 3 * c3) / 2 + 1),
              hockingSchwetmanProb (n - 3 * c3) (365 - c3) c2 := by
          rw [hsplit51, mul_add]
      _ ≤ ((mck4TermLo S4 n c3 + 1 : ℕ) : ℝ) / S4 +
          tripleIncExcTerm n 365 c3 *
            (44 * hockingSchwetmanProb (n - 3 * c3) (365 - c3) 50) :=
          add_le_add (mck4TermLo_bounds hS4 hn1 hn2 hc3).2
            (mul_le_mul_of_nonneg_left (hs_tail_le_of_50 hn1 hn2 hc3) hq_nonneg)
      _ ≤ ((mck4TermLo S4 n c3 + 1 : ℕ) : ℝ) / S4 + 44 * ((qP50Hi S4 n c3 : ℝ) / S4) := by
          refine add_le_add_right ?_ _
          rw [show tripleIncExcTerm n 365 c3 *
                (44 * hockingSchwetmanProb (n - 3 * c3) (365 - c3) 50) =
              44 * (tripleIncExcTerm n 365 c3 *
                hockingSchwetmanProb (n - 3 * c3) (365 - c3) 50) by ring]
          exact mul_le_mul_of_nonneg_left (le_qP50Hi_div hS4 hc3) (by norm_num)
  rw [hsplit20]
  exact ⟨hmain_lo.trans (le_add_of_nonneg_right htail_c3_nonneg), add_le_add hmain_hi htail_c3_le⟩

end McKinneyHelpers

/-! ### Section 2.3 Numerical Verification Theorems -/

section McKinneyVerifications

/-- Exact decimal verification of McKinney's `(r, n)` threshold table at `M = 365`
(`SenateBD.tex`, lines 326–331), including the true `r = 4, n = 186` probability `0.495826 < 1/2`
(correcting the printed `0.4758` duplication on line 329). -/
theorem senate_mckinney_table_numerical :
    0.47569 < (uniformOn (Set.univ : Set (Fin 22 → Fin 365))).real
        {f | ∃ b : Fin 365, 2 ≤ {i : Fin 22 | f i = b}.ncard} ∧
    (uniformOn (Set.univ : Set (Fin 22 → Fin 365))).real
        {f | ∃ b : Fin 365, 2 ≤ {i : Fin 22 | f i = b}.ncard} < 0.47570 ∧
    0.50729 < (uniformOn (Set.univ : Set (Fin 23 → Fin 365))).real
        {f | ∃ b : Fin 365, 2 ≤ {i : Fin 23 | f i = b}.ncard} ∧
    (uniformOn (Set.univ : Set (Fin 23 → Fin 365))).real
        {f | ∃ b : Fin 365, 2 ≤ {i : Fin 23 | f i = b}.ncard} < 0.50730 ∧
    0.49945 < (uniformOn (Set.univ : Set (Fin 87 → Fin 365))).real
        {f | ∃ b : Fin 365, 3 ≤ {i : Fin 87 | f i = b}.ncard} ∧
    (uniformOn (Set.univ : Set (Fin 87 → Fin 365))).real
        {f | ∃ b : Fin 365, 3 ≤ {i : Fin 87 | f i = b}.ncard} < 0.49946 ∧
    0.51106 < (uniformOn (Set.univ : Set (Fin 88 → Fin 365))).real
        {f | ∃ b : Fin 365, 3 ≤ {i : Fin 88 | f i = b}.ncard} ∧
    (uniformOn (Set.univ : Set (Fin 88 → Fin 365))).real
        {f | ∃ b : Fin 365, 3 ≤ {i : Fin 88 | f i = b}.ncard} < 0.51107 ∧
    0.49581 < (uniformOn (Set.univ : Set (Fin 186 → Fin 365))).real
        {f | ∃ b : Fin 365, 4 ≤ {i : Fin 186 | f i = b}.ncard} ∧
    (uniformOn (Set.univ : Set (Fin 186 → Fin 365))).real
        {f | ∃ b : Fin 365, 4 ≤ {i : Fin 186 | f i = b}.ncard} < 0.49584 ∧
    0.50267 < (uniformOn (Set.univ : Set (Fin 187 → Fin 365))).real
        {f | ∃ b : Fin 365, 4 ≤ {i : Fin 187 | f i = b}.ncard} ∧
    (uniformOn (Set.univ : Set (Fin 187 → Fin 365))).real
        {f | ∃ b : Fin 365, 4 ≤ {i : Fin 187 | f i = b}.ncard} < 0.50270 := by
  let _ : Nonempty (Fin 365) := ⟨0⟩
  have hcomp_eq : ∀ n r : ℕ,
      (uniformOn (Set.univ : Set (Fin n → Fin 365))).real
          {f | ∃ b : Fin 365, r ≤ {i : Fin n | f i = b}.ncard} =
        1 - (uniformOn (Set.univ : Set (Fin n → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < r} := by
    intro n r
    have hc :
        {f : Fin n → Fin 365 | ∃ b : Fin 365, r ≤ {i : Fin n | f i = b}.ncard} =
          {f : Fin n → Fin 365 | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < r}ᶜ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_lt]
    rw [hc, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hr2_eq : ∀ n : ℕ,
      (uniformOn (Set.univ : Set (Fin n → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < 2} =
        ((descFactFast 365 n : ℕ) : ℝ) / ((365 ^ n : ℕ) : ℝ) := by
    intro n
    have hs :
        {f : Fin n → Fin 365 | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < 2} =
          {f : Fin n → Fin 365 | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard ≤ 1} := by
      ext f; simp only [Set.mem_ofPred_eq]; exact forall_congr' fun b ↦ by omega
    rw [hs, prob_all_fibers_le_one_fin, descFactFast_eq, Nat.cast_pow]
  have h22_chk :
      (365 ^ 22 - descFactFast 365 22) * 10 ^ 5 > 47569 * 365 ^ 22 ∧
      (365 ^ 22 - descFactFast 365 22) * 10 ^ 5 < 47570 * 365 ^ 22 ∧
      (365 ^ 23 - descFactFast 365 23) * 10 ^ 5 > 50729 * 365 ^ 23 ∧
      (365 ^ 23 - descFactFast 365 23) * 10 ^ 5 < 50730 * 365 ^ 23 := by
    decide
  have h22_le : descFactFast 365 22 ≤ 365 ^ 22 := by decide
  have h23_le : descFactFast 365 23 ≤ 365 ^ 23 := by decide
  have h22_lo : 0.47569 < (uniformOn (Set.univ : Set (Fin 22 → Fin 365))).real
      {f | ∃ b : Fin 365, 2 ≤ {i : Fin 22 | f i = b}.ncard} := by
    rw [hcomp_eq, hr2_eq, one_sub_nat_div _ _ h22_le (by positivity),
      show (0.47569 : ℝ) = 47569 / 10 ^ 5 by norm_num,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h22_chk.1
  have h22_hi : (uniformOn (Set.univ : Set (Fin 22 → Fin 365))).real
      {f | ∃ b : Fin 365, 2 ≤ {i : Fin 22 | f i = b}.ncard} < 0.47570 := by
    rw [hcomp_eq, hr2_eq, one_sub_nat_div _ _ h22_le (by positivity),
      show (0.47570 : ℝ) = 47570 / 10 ^ 5 by norm_num,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h22_chk.2.1
  have h23_lo : 0.50729 < (uniformOn (Set.univ : Set (Fin 23 → Fin 365))).real
      {f | ∃ b : Fin 365, 2 ≤ {i : Fin 23 | f i = b}.ncard} := by
    rw [hcomp_eq, hr2_eq, one_sub_nat_div _ _ h23_le (by positivity),
      show (0.50729 : ℝ) = 50729 / 10 ^ 5 by norm_num,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h22_chk.2.2.1
  have h23_hi : (uniformOn (Set.univ : Set (Fin 23 → Fin 365))).real
      {f | ∃ b : Fin 365, 2 ≤ {i : Fin 23 | f i = b}.ncard} < 0.50730 := by
    rw [hcomp_eq, hr2_eq, one_sub_nat_div _ _ h23_le (by positivity),
      show (0.50730 : ℝ) = 50730 / 10 ^ 5 by norm_num,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h22_chk.2.2.2
  have hr3_eq : ∀ n : ℕ,
      (uniformOn (Set.univ : Set (Fin n → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < 3} =
        ∑ k ∈ Finset.range (n / 2 + 1), hockingSchwetmanProb n 365 k := by
    intro n
    have hs :
        {f : Fin n → Fin 365 | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard < 3} =
          {f : Fin n → Fin 365 | ∀ b : Fin 365, {i : Fin n | f i = b}.ncard ≤ 2} := by
      ext f; simp only [Set.mem_ofPred_eq]; exact forall_congr' fun b ↦ by omega
    rw [hs, sum_hockingSchwetmanProb_eq_prob_max_mult_le_two (by decide)]
  have h87_rew :
      ∑ k ∈ Finset.range (87 / 2 + 1), hockingSchwetmanProb 87 365 k =
        ((descFactFast 365 87 * hsHornerNum 87 365 0 43 : ℕ) : ℝ) /
          ((365 ^ 87 * hsHornerDen 87 365 0 43 : ℕ) : ℝ) := by
    rw [show 87 / 2 + 1 = 43 + 1 by decide,
      hockingSchwetmanProb_sum_eq_horner (n := 87) (d := 365) (K := 43) (by decide) (by decide)]
    push_cast
    ring
  have h88_rew :
      ∑ k ∈ Finset.range (88 / 2 + 1), hockingSchwetmanProb 88 365 k =
        ((descFactFast 365 88 * hsHornerNum 88 365 0 44 : ℕ) : ℝ) /
          ((365 ^ 88 * hsHornerDen 88 365 0 44 : ℕ) : ℝ) := by
    rw [show 88 / 2 + 1 = 44 + 1 by decide,
      hockingSchwetmanProb_sum_eq_horner (n := 88) (d := 365) (K := 44) (by decide) (by decide)]
    push_cast
    ring
  have h87_den : 0 < 365 ^ 87 * hsHornerDen 87 365 0 43 :=
    mul_pos (by positivity) (hsHornerDen_pos (n := 87) (d := 365) (by decide) 0 43)
  have h88_den : 0 < 365 ^ 88 * hsHornerDen 88 365 0 44 :=
    mul_pos (by positivity) (hsHornerDen_pos (n := 88) (d := 365) (by decide) 0 44)
  have hr3_chk :
      50054 * (365 ^ 87 * hsHornerDen 87 365 0 43) <
        descFactFast 365 87 * hsHornerNum 87 365 0 43 * 10 ^ 5 ∧
      descFactFast 365 87 * hsHornerNum 87 365 0 43 * 10 ^ 5 <
        50055 * (365 ^ 87 * hsHornerDen 87 365 0 43) ∧
      48893 * (365 ^ 88 * hsHornerDen 88 365 0 44) <
        descFactFast 365 88 * hsHornerNum 88 365 0 44 * 10 ^ 5 ∧
      descFactFast 365 88 * hsHornerNum 88 365 0 44 * 10 ^ 5 <
        48894 * (365 ^ 88 * hsHornerDen 88 365 0 44) := by
    decide
  have h87_lo : 0.49945 < (uniformOn (Set.univ : Set (Fin 87 → Fin 365))).real
      {f | ∃ b : Fin 365, 3 ≤ {i : Fin 87 | f i = b}.ncard} := by
    rw [hcomp_eq, hr3_eq]
    have hcomp_hi : ∑ k ∈ Finset.range (87 / 2 + 1), hockingSchwetmanProb 87 365 k < 0.50055 := by
      rw [h87_rew, show (0.50055 : ℝ) = 50055 / 10 ^ 5 by norm_num,
        div_lt_div_iff₀ (by exact_mod_cast h87_den) (by positivity)]
      exact_mod_cast hr3_chk.2.1
    linarith
  have h87_hi : (uniformOn (Set.univ : Set (Fin 87 → Fin 365))).real
      {f | ∃ b : Fin 365, 3 ≤ {i : Fin 87 | f i = b}.ncard} < 0.49946 := by
    rw [hcomp_eq, hr3_eq]
    have hcomp_lo : 0.50054 < ∑ k ∈ Finset.range (87 / 2 + 1), hockingSchwetmanProb 87 365 k := by
      rw [h87_rew, show (0.50054 : ℝ) = 50054 / 10 ^ 5 by norm_num,
        div_lt_div_iff₀ (by positivity) (by exact_mod_cast h87_den)]
      exact_mod_cast hr3_chk.1
    linarith
  have h88_lo : 0.51106 < (uniformOn (Set.univ : Set (Fin 88 → Fin 365))).real
      {f | ∃ b : Fin 365, 3 ≤ {i : Fin 88 | f i = b}.ncard} := by
    rw [hcomp_eq, hr3_eq]
    have hcomp_hi : ∑ k ∈ Finset.range (88 / 2 + 1), hockingSchwetmanProb 88 365 k < 0.48894 := by
      rw [h88_rew, show (0.48894 : ℝ) = 48894 / 10 ^ 5 by norm_num,
        div_lt_div_iff₀ (by exact_mod_cast h88_den) (by positivity)]
      exact_mod_cast hr3_chk.2.2.2
    linarith
  have h88_hi : (uniformOn (Set.univ : Set (Fin 88 → Fin 365))).real
      {f | ∃ b : Fin 365, 3 ≤ {i : Fin 88 | f i = b}.ncard} < 0.51107 := by
    rw [hcomp_eq, hr3_eq]
    have hcomp_lo : 0.48893 < ∑ k ∈ Finset.range (88 / 2 + 1), hockingSchwetmanProb 88 365 k := by
      rw [h88_rew, show (0.48893 : ℝ) = 48893 / 10 ^ 5 by norm_num,
        div_lt_div_iff₀ (by positivity) (by exact_mod_cast h88_den)]
      exact_mod_cast hr3_chk.2.2.1
    linarith
  let S4 : ℕ := 10 ^ 9
  have hS4 : 0 < S4 := by positivity
  have h186_chk1 :
      mck4Total S4 186 + 20 + 44 * qp50Total S4 186 +
        44 * (qScaledLo S4 186 365 20 + 1) < 50419 * 10 ^ 4 := by
    decide
  have h186_chk2 : 50416 * 10 ^ 4 < mck4Total S4 186 := by decide
  have h187_chk1 :
      mck4Total S4 187 + 20 + 44 * qp50Total S4 187 +
        44 * (qScaledLo S4 187 365 20 + 1) < 49733 * 10 ^ 4 := by
    decide
  have h187_chk2 : 49730 * 10 ^ 4 < mck4Total S4 187 := by decide
  have h186_bds := mck4_no_four_bounds hS4 (by decide : 186 ≤ 186) (by decide)
  have h187_bds := mck4_no_four_bounds hS4 (by decide : 186 ≤ 187) (by decide)
  have h186_comp_hi :
      (uniformOn (Set.univ : Set (Fin 186 → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin 186 | f i = b}.ncard < 4} < 0.50419 := by
    have hlt :
        ((mck4Total S4 186 + 20 : ℕ) : ℝ) / S4 +
            44 * ((qp50Total S4 186 : ℝ) / S4) +
            44 * (((qScaledLo S4 186 365 20 + 1 : ℕ) : ℝ) / S4) < 0.50419 := by
      have hrew :
          ((mck4Total S4 186 + 20 : ℕ) : ℝ) / S4 +
              44 * ((qp50Total S4 186 : ℝ) / S4) +
              44 * (((qScaledLo S4 186 365 20 + 1 : ℕ) : ℝ) / S4) =
            ((mck4Total S4 186 + 20 + 44 * qp50Total S4 186 +
                44 * (qScaledLo S4 186 365 20 + 1) : ℕ) : ℝ) / S4 := by
        push_cast; ring
      rw [hrew, show (0.50419 : ℝ) = (50419 * 10 ^ 4 : ℕ) / S4 by norm_num [S4]]
      exact div_lt_div_of_pos_right (by exact_mod_cast h186_chk1) (by positivity)
    exact h186_bds.2.trans_lt hlt
  have h186_comp_lo :
      0.50416 < (uniformOn (Set.univ : Set (Fin 186 → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin 186 | f i = b}.ncard < 4} := by
    have hlt : (0.50416 : ℝ) < (mck4Total S4 186 : ℝ) / S4 := by
      rw [show (0.50416 : ℝ) = (50416 * 10 ^ 4 : ℕ) / S4 by norm_num [S4]]
      exact div_lt_div_of_pos_right (by exact_mod_cast h186_chk2) (by positivity)
    exact hlt.trans_le h186_bds.1
  have h187_comp_hi :
      (uniformOn (Set.univ : Set (Fin 187 → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin 187 | f i = b}.ncard < 4} < 0.49733 := by
    have hlt :
        ((mck4Total S4 187 + 20 : ℕ) : ℝ) / S4 +
            44 * ((qp50Total S4 187 : ℝ) / S4) +
            44 * (((qScaledLo S4 187 365 20 + 1 : ℕ) : ℝ) / S4) < 0.49733 := by
      have hrew :
          ((mck4Total S4 187 + 20 : ℕ) : ℝ) / S4 +
              44 * ((qp50Total S4 187 : ℝ) / S4) +
              44 * (((qScaledLo S4 187 365 20 + 1 : ℕ) : ℝ) / S4) =
            ((mck4Total S4 187 + 20 + 44 * qp50Total S4 187 +
                44 * (qScaledLo S4 187 365 20 + 1) : ℕ) : ℝ) / S4 := by
        push_cast; ring
      rw [hrew, show (0.49733 : ℝ) = (49733 * 10 ^ 4 : ℕ) / S4 by norm_num [S4]]
      exact div_lt_div_of_pos_right (by exact_mod_cast h187_chk1) (by positivity)
    exact h187_bds.2.trans_lt hlt
  have h187_comp_lo :
      0.49730 < (uniformOn (Set.univ : Set (Fin 187 → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin 187 | f i = b}.ncard < 4} := by
    have hlt : (0.49730 : ℝ) < (mck4Total S4 187 : ℝ) / S4 := by
      rw [show (0.49730 : ℝ) = (49730 * 10 ^ 4 : ℕ) / S4 by norm_num [S4]]
      exact div_lt_div_of_pos_right (by exact_mod_cast h187_chk2) (by positivity)
    exact hlt.trans_le h187_bds.1
  have h186_lo : 0.49581 < (uniformOn (Set.univ : Set (Fin 186 → Fin 365))).real
      {f | ∃ b : Fin 365, 4 ≤ {i : Fin 186 | f i = b}.ncard} := by
    rw [hcomp_eq]; linarith
  have h186_hi : (uniformOn (Set.univ : Set (Fin 186 → Fin 365))).real
      {f | ∃ b : Fin 365, 4 ≤ {i : Fin 186 | f i = b}.ncard} < 0.49584 := by
    rw [hcomp_eq]; linarith
  have h187_lo : 0.50267 < (uniformOn (Set.univ : Set (Fin 187 → Fin 365))).real
      {f | ∃ b : Fin 365, 4 ≤ {i : Fin 187 | f i = b}.ncard} := by
    rw [hcomp_eq]; linarith
  have h187_hi : (uniformOn (Set.univ : Set (Fin 187 → Fin 365))).real
      {f | ∃ b : Fin 365, 4 ≤ {i : Fin 187 | f i = b}.ncard} < 0.50270 := by
    rw [hcomp_eq]; linarith
  exact ⟨h22_lo, h22_hi, h23_lo, h23_hi, h87_lo, h87_hi, h88_lo, h88_hi,
    h186_lo, h186_hi, h187_lo, h187_hi⟩

private lemma senate_one_sub_tau0_bounds {k lo hi : ℕ} (hk : k ≤ 5)
    (hlo : lo * 10 ^ 4 + (v4NegLo (10 ^ 10) (100 - 3 * k) (365 - k) + 4) <
      u4PosLo (10 ^ 10) (100 - 3 * k) (365 - k))
    (hhi : u4PosLo (10 ^ 10) (100 - 3 * k) (365 - k) + 4 <
      hi * 10 ^ 4 + u4NegLo (10 ^ 10) (100 - 3 * k) (365 - k)) :
    ((lo : ℝ) / 10 ^ 6) < 1 - exactTripleProb (100 - 3 * k) (365 - k) 0 ∧
    1 - exactTripleProb (100 - 3 * k) (365 - k) 0 < ((hi : ℝ) / 10 ^ 6) := by
  have hS : 0 < (10 ^ 10 : ℕ) := by positivity
  have hdk : 0 < 365 - k := by omega
  have henc1 : bonferroniLower (100 - 3 * k) (365 - k) 4 ≤
      1 - exactTripleProb (100 - 3 * k) (365 - k) 0 := by
    rw [exactTripleProb_zero_eq_one_sub_prob_pos hdk, sub_sub_cancel]
    exact bonferroniLower_le_prob_pos_exactMatchCount_three hdk 4
  have henc2 : 1 - exactTripleProb (100 - 3 * k) (365 - k) 0 ≤
      bonferroniUpper (100 - 3 * k) (365 - k) 4 := by
    rw [exactTripleProb_zero_eq_one_sub_prob_pos hdk, sub_sub_cancel]
    exact prob_pos_exactMatchCount_three_le_bonferroniUpper hdk (by decide : 1 ≤ 4)
  have hv := bonferroniLower_four_bounds (S := 10 ^ 10) (n := 100 - 3 * k) (d := 365 - k) hS hdk
  have hu := bonferroniUpper_four_bounds (S := 10 ^ 10) (n := 100 - 3 * k) (d := 365 - k) hS hdk
  have hlo' : ((lo * 10 ^ 4 : ℕ) : ℝ) <
      (u4PosLo (10 ^ 10) (100 - 3 * k) (365 - k) : ℝ) -
        (v4NegLo (10 ^ 10) (100 - 3 * k) (365 - k) + 4 : ℕ) := by
    have : ((lo * 10 ^ 4 : ℕ) : ℝ) +
        ((v4NegLo (10 ^ 10) (100 - 3 * k) (365 - k) + 4 : ℕ) : ℝ) <
        (u4PosLo (10 ^ 10) (100 - 3 * k) (365 - k) : ℝ) := by exact_mod_cast hlo
    linarith
  have hhi' : (u4PosLo (10 ^ 10) (100 - 3 * k) (365 - k) + 4 : ℕ) -
      (u4NegLo (10 ^ 10) (100 - 3 * k) (365 - k) : ℝ) < ((hi * 10 ^ 4 : ℕ) : ℝ) := by
    have : ((u4PosLo (10 ^ 10) (100 - 3 * k) (365 - k) + 4 : ℕ) : ℝ) <
        ((hi * 10 ^ 4 : ℕ) : ℝ) + (u4NegLo (10 ^ 10) (100 - 3 * k) (365 - k) : ℝ) := by
      exact_mod_cast hhi
    linarith
  have e1 : (lo : ℝ) / 10 ^ 6 = ((lo * 10 ^ 4 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ) := by
    push_cast; ring
  have e2 : (hi : ℝ) / 10 ^ 6 = ((hi * 10 ^ 4 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1, e2]
  exact ⟨(div_lt_div_of_pos_right hlo' (by positivity)).trans_le (hv.1.trans henc1),
    (henc2.trans hu.2).trans_lt (div_lt_div_of_pos_right hhi' (by positivity))⟩

/-- Section 2.3 exact Senate triple-birthday distribution table (`k = 0..5`) via fourth-order
Bonferroni bracketing (`SenateBD.tex`, lines 337, 360–370). -/
theorem senate_triple_distribution_table_numerical :
    0.380879 < exactTripleProb 100 365 0 ∧ exactTripleProb 100 365 0 < 0.380881 ∧
    0.589404 < 1 - exactTripleProb 97 364 0 ∧ 1 - exactTripleProb 97 364 0 < 0.589406 ∧
    0.381911 < exactTripleProb 100 365 1 ∧ exactTripleProb 100 365 1 < 0.381915 ∧
    0.558918 < 1 - exactTripleProb 94 363 0 ∧ 1 - exactTripleProb 94 363 0 < 0.558920 ∧
    0.176255 < exactTripleProb 100 365 2 ∧ exactTripleProb 100 365 2 < 0.176257 ∧
    0.527810 < 1 - exactTripleProb 91 362 0 ∧ 1 - exactTripleProb 91 362 0 < 0.527812 ∧
    0.049777 < exactTripleProb 100 365 3 ∧ exactTripleProb 100 365 3 < 0.049778 ∧
    0.496240 < 1 - exactTripleProb 88 361 0 ∧ 1 - exactTripleProb 88 361 0 < 0.496242 ∧
    0.009648 < exactTripleProb 100 365 4 ∧ exactTripleProb 100 365 4 < 0.009650 ∧
    0.464382 < 1 - exactTripleProb 85 360 0 ∧ 1 - exactTripleProb 85 360 0 < 0.464384 ∧
    0.001364 < exactTripleProb 100 365 5 ∧ exactTripleProb 100 365 5 < 0.001365 := by
  have h0 := senate_one_sub_tau0_bounds (k := 0) (lo := 619119) (hi := 619121) (by decide)
    (by decide) (by decide)
  have h1 := senate_one_sub_tau0_bounds (k := 1) (lo := 589404) (hi := 589406) (by decide)
    (by decide) (by decide)
  have h2 := senate_one_sub_tau0_bounds (k := 2) (lo := 558918) (hi := 558920) (by decide)
    (by decide) (by decide)
  have h3 := senate_one_sub_tau0_bounds (k := 3) (lo := 527810) (hi := 527812) (by decide)
    (by decide) (by decide)
  have h4 := senate_one_sub_tau0_bounds (k := 4) (lo := 496240) (hi := 496242) (by decide)
    (by decide) (by decide)
  have h5 := senate_one_sub_tau0_bounds (k := 5) (lo := 464382) (hi := 464384) (by decide)
    (by decide) (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  have t0a : 0.380879 < exactTripleProb 100 365 0 := by linarith [h0.2]
  have t0b : exactTripleProb 100 365 0 < 0.380881 := by linarith [h0.1]
  have t1a : 0.589404 < 1 - exactTripleProb 97 364 0 := by linarith [h1.1]
  have t1b : 1 - exactTripleProb 97 364 0 < 0.589406 := by linarith [h1.2]
  have t2a : 0.558918 < 1 - exactTripleProb 94 363 0 := by linarith [h2.1]
  have t2b : 1 - exactTripleProb 94 363 0 < 0.558920 := by linarith [h2.2]
  have t3a : 0.527810 < 1 - exactTripleProb 91 362 0 := by linarith [h3.1]
  have t3b : 1 - exactTripleProb 91 362 0 < 0.527812 := by linarith [h3.2]
  have t4a : 0.496240 < 1 - exactTripleProb 88 361 0 := by linarith [h4.1]
  have t4b : 1 - exactTripleProb 88 361 0 < 0.496242 := by linarith [h4.2]
  have t5a : 0.464382 < 1 - exactTripleProb 85 360 0 := by linarith [h5.1]
  have t5b : 1 - exactTripleProb 85 360 0 < 0.464384 := by linarith [h5.2]
  have u1a : 0.410594 < exactTripleProb 97 364 0 := by linarith [h1.2]
  have u1b : exactTripleProb 97 364 0 < 0.410596 := by linarith [h1.1]
  have u2a : 0.441080 < exactTripleProb 94 363 0 := by linarith [h2.2]
  have u2b : exactTripleProb 94 363 0 < 0.441082 := by linarith [h2.1]
  have u3a : 0.472188 < exactTripleProb 91 362 0 := by linarith [h3.2]
  have u3b : exactTripleProb 91 362 0 < 0.472190 := by linarith [h3.1]
  have u4a : 0.503758 < exactTripleProb 88 361 0 := by linarith [h4.2]
  have u4b : exactTripleProb 88 361 0 < 0.503760 := by linarith [h4.1]
  have u5a : 0.535616 < exactTripleProb 85 360 0 := by linarith [h5.2]
  have u5b : exactTripleProb 85 360 0 < 0.535618 := by linarith [h5.1]
  have hq := senate_tripleIncExcTerm_numerical
  have hq1 := hq.1; have hq1' := hq.2.1
  have hq2 := hq.2.2.1; have hq2' := hq.2.2.2.1
  have hq3 := hq.2.2.2.2.1; have hq3' := hq.2.2.2.2.2.1
  have hq4 := hq.2.2.2.2.2.2.1; have hq4' := hq.2.2.2.2.2.2.2.1
  have hq5 := hq.2.2.2.2.2.2.2.2.1; have hq5' := hq.2.2.2.2.2.2.2.2.2.1
  have hrec := exactTripleProb_senate_recurrence_table_formulas
  refine ⟨t0a, t0b, t1a, t1b, ?_, ?_, t2a, t2b, ?_, ?_,
    t3a, t3b, ?_, ?_, t4a, t4b, ?_, ?_, t5a, t5b, ?_, ?_⟩
  · rw [hrec.1]
    exact (by norm_num : (0.381911 : ℝ) ≤ 0.930144 * 0.410594).trans_lt
      (mul_lt_mul'' hq1 u1a (by norm_num) (by norm_num))
  · rw [hrec.1]
    exact (mul_lt_mul'' hq1' u1b (le_trans (by norm_num) hq1.le)
      (le_trans (by norm_num) u1a.le)).trans_le (by norm_num)
  · rw [hrec.2.1]
    exact (by norm_num : (0.176255 : ℝ) ≤ 0.399600 * 0.441080).trans_lt
      (mul_lt_mul'' hq2 u2a (by norm_num) (by norm_num))
  · rw [hrec.2.1]
    exact (mul_lt_mul'' hq2' u2b (le_trans (by norm_num) hq2.le)
      (le_trans (by norm_num) u2a.le)).trans_le (by norm_num)
  · rw [hrec.2.2.1]
    exact (by norm_num : (0.049777 : ℝ) ≤ 0.105418 * 0.472188).trans_lt
      (mul_lt_mul'' hq3 u3a (by norm_num) (by norm_num))
  · rw [hrec.2.2.1]
    exact (mul_lt_mul'' hq3' u3b (le_trans (by norm_num) hq3.le)
      (le_trans (by norm_num) u3a.le)).trans_le (by norm_num)
  · rw [hrec.2.2.2.1]
    exact (by norm_num : (0.009648 : ℝ) ≤ 0.019153 * 0.503758).trans_lt
      (mul_lt_mul'' hq4 u4a (by norm_num) (by norm_num))
  · rw [hrec.2.2.2.1]
    exact (mul_lt_mul'' hq4' u4b (le_trans (by norm_num) hq4.le)
      (le_trans (by norm_num) u4a.le)).trans_le (by norm_num)
  · rw [hrec.2.2.2.2]
    exact (by norm_num : (0.001364 : ℝ) ≤ 0.0025480 * 0.535616).trans_lt
      (mul_lt_mul'' hq5 u5a (by norm_num) (by norm_num))
  · rw [hrec.2.2.2.2]
    exact (mul_lt_mul'' hq5' u5b (le_trans (by norm_num) hq5.le)
      (le_trans (by norm_num) u5a.le)).trans_le (by norm_num)

end McKinneyVerifications

end Papers.arxiv_2302_09643
