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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2302_09643.Defs
import Mathlib.Analysis.Complex.Exponential
import Papers.arxiv_2302_09643.DoubleBirthdays
import Papers.arxiv_2302_09643.Independence
import Papers.arxiv_2302_09643.TripleBonferroni

/-!
# Numerical Verifications for Senate (`n = 100, d = 365`) Sections 1, 2.1, and 2.2

This module provides rigorous decimal-interval verifications for the numerical approximations,
tables, moments, and Hocking–Schwetman sums in Sections 1, 2.1, and 2.2 of Rick Durrett,
*Triple birthday matches in the Senate: Lies, damned lies and chatGPT* (`arXiv:2302.09643v1`),
proved under standard Lean axioms. (Section 2.3 McKinney and triple-distribution tables are
verified in `Papers.arxiv_2302_09643.McKinneyNumerical`.)

## Main declarations

- `Papers.arxiv_2302_09643.senate_poisson_approx_numerical`: Section 1 Poisson approximations for
  `(n = 100, d = 365)` (`SenateBD.tex`, lines 77–86).
- `Papers.arxiv_2302_09643.senate_no_collision_numerical`: exact Senate no-collision probability
  `3.072 × 10^{-7}`, independent-pairs approximation `(364/365)^{4950} ≈ 1.265 × 10^{-6}`, and the
  printed `(354/365)^{4950} < 10^{-60}` typo check (`SenateBD.tex`, lines 124, 127, 157).
- `Papers.arxiv_2302_09643.senate_regmi_numerical`: Regmi's blog approximation
  `(1 - 1/365^2)^{C(100, 3)} ≈ 0.29708` and `0.70292` (`SenateBD.tex`, lines 133, 143–144).
- `Papers.arxiv_2302_09643.senate_day_multiplicity_numerical`: exact and truncated Section 1
  single-day and conditional multiplicity probabilities (`SenateBD.tex`, lines 150–151, 248).
- `Papers.arxiv_2302_09643.senate_tripleIncExcTerm_numerical`: decimal enclosures for
  `q_1, ..., q_8` on `(100, 365)` (`SenateBD.tex`, lines 178, 189, 201, 212–213).
- `Papers.arxiv_2302_09643.senate_bonferroni_table_numerical`: Section 2.1 Bonferroni table
  enclosures and fourth-order bound `0.619119 < ℙ(T ≥ 1) < 0.619121` (`SenateBD.tex`,
  lines 218–226).
- `Papers.arxiv_2302_09643.senate_double_moments_numerical`: Section 2.2 double-birthday moments
  `𝔼[D] ≈ 10.3645`, `𝔼[D(D - 1)] / 𝔼[D] ≈ 10.0270`, `𝔼[D(D - 1)] ≈ 103.9242`, `(𝔼[D])^2 ≈ 107.4223`
  (`SenateBD.tex`, lines 242, 248, 257).
- `Papers.arxiv_2302_09643.senate_hockingSchwetman_numerical`: Hocking–Schwetman numerical sums
  `p_0 ≈ 3.072e-7`, `∑ k p_k ≈ 3.87454`, `∑ p_k ≈ 0.354135`, `𝔼[D | ∀ b, |f⁻¹(b)| ≤ 2] ≈ 10.9408`,
  and strict separation `∑ p_k < τ_0(100, 365)` (`SenateBD.tex`, lines 263, 291–295).
- `Papers.arxiv_2302_09643.senate_at_least_three_numerical`: exact verification of Wolfram's
  `ℙ(∃ b, |f⁻¹(b)| ≥ 3) ∈ (0.64586, 0.64587)` (`SenateBD.tex`, line 158).

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`):
  - Section 1 (lines 77–86, 124–158): `senate_poisson_approx_numerical`,
    `senate_no_collision_numerical`, `senate_regmi_numerical`,
    `senate_day_multiplicity_numerical`, `senate_at_least_three_numerical`.
  - Section 2.1 (lines 178–226): `senate_tripleIncExcTerm_numerical`,
    `senate_bonferroni_table_numerical`.
  - Section 2.2 (lines 242–295): `senate_double_moments_numerical`,
    `senate_hockingSchwetman_numerical`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09643

/-! ### Fast Kernel-Evaluable Integer Helpers -/

section NumericalHelpers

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

private def stepLo (S num den e : ℕ) : ℕ :=
  (num ^ e * S) / den ^ e

private def stepHi (S num den e : ℕ) : ℕ :=
  (num ^ e * S + den ^ e - 1) / den ^ e

private lemma stepLo_div_le {S num den e : ℕ} (hS : 0 < S) (hd : 0 < den) :
    (stepLo S num den e : ℝ) / S ≤ ((num : ℝ) / den) ^ e := by
  rw [div_pow]
  exact_mod_cast nat_div_le_real_div (num ^ e) (den ^ e) S (pow_pos hd e) hS

private lemma le_stepHi_div {S num den e : ℕ} (hS : 0 < S) (hd : 0 < den) :
    ((num : ℝ) / den) ^ e ≤ (stepHi S num den e : ℝ) / S := by
  rw [div_pow]
  exact_mod_cast real_div_le_nat_ceil_div (num ^ e) (den ^ e) S (pow_pos hd e) hS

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

private def hsWeightedHornerNum (n d j : ℕ) : ℕ → ℕ
  | 0 => j
  | m + 1 =>
    j * hsStepDen n d j * hsHornerDen n d (j + 1) m +
      hsStepNum n j * hsWeightedHornerNum n d (j + 1) m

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

private lemma hsWeightedHorner_div_eq {n d : ℕ} (hnd : n ≤ d) (j m : ℕ) :
    (hsWeightedHornerNum n d j m : ℝ) / (hsHornerDen n d j m : ℝ) =
      ∑ k ∈ Finset.range (m + 1), ((j + k : ℕ) : ℝ) * hsProdRatio n d j k := by
  induction m generalizing j with
  | zero => simp [hsWeightedHornerNum, hsHornerDen, hsProdRatio]
  | succ m ih =>
    have hden1 : (0 : ℝ) < (hsHornerDen n d (j + 1) m : ℝ) := by
      exact_mod_cast hsHornerDen_pos hnd (j + 1) m
    have hb : (0 : ℝ) < (hsStepDen n d j : ℝ) := by
      rw [hsStepDen]
      exact_mod_cast mul_pos (Nat.succ_pos j) (by omega : 0 < d + j + 1 - n)
    rw [hsWeightedHornerNum, hsHornerDen]
    push_cast
    have hsplit :
        ((j : ℝ) * (hsStepDen n d j : ℝ) * (hsHornerDen n d (j + 1) m : ℝ) +
          (hsStepNum n j : ℝ) * (hsWeightedHornerNum n d (j + 1) m : ℝ)) /
            ((hsStepDen n d j : ℝ) * (hsHornerDen n d (j + 1) m : ℝ)) =
          (j : ℝ) + ((hsStepNum n j : ℝ) / (hsStepDen n d j : ℝ)) *
            ((hsWeightedHornerNum n d (j + 1) m : ℝ) / (hsHornerDen n d (j + 1) m : ℝ)) := by
      field_simp
    rw [hsplit, ih (j + 1), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [hsProdRatio, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
      add_zero]
    rw [add_comm (j : ℝ)]
    refine congrArg (· + (j : ℝ)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Finset.prod_range_succ']
    have h0 : j + 0 = j := Nat.add_zero j
    have hcongr :
        (∏ u ∈ Finset.range k,
          ((hsStepNum n (j + (u + 1)) : ℝ) / (hsStepDen n d (j + (u + 1)) : ℝ))) =
          ∏ u ∈ Finset.range k,
            ((hsStepNum n (j + 1 + u) : ℝ) / (hsStepDen n d (j + 1 + u) : ℝ)) := by
      refine Finset.prod_congr rfl fun u _ ↦ by
        congr 2 <;> congr 1 <;> omega
    have hj1 : ((j + 1 + k : ℕ) : ℝ) = (j : ℝ) + ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h0, hcongr, hj1]
    ring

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

private lemma hockingSchwetmanProb_weighted_sum_eq_horner {n d K : ℕ} (hnd : n ≤ d)
    (hK : 2 * K ≤ n) :
    ∑ k ∈ Finset.range (K + 1), (k : ℝ) * hockingSchwetmanProb n d k =
      ((descFactFast d n : ℝ) / (d : ℝ) ^ n) *
        ((hsWeightedHornerNum n d 0 K : ℝ) / (hsHornerDen n d 0 K : ℝ)) := by
  rw [descFactFast_eq, hsWeightedHorner_div_eq hnd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [hockingSchwetmanProb_eq_p0_mul_prodRatio hnd (by omega), zero_add]
  ring

end NumericalHelpers

/-! ### Sections 1, 2.1, and 2.2 Numerical Verifications -/

section NumericalVerifications

/-- Section 1 Poisson approximations for the Senate (`n = 100, d = 365`)
(`SenateBD.tex`, lines 77–86). -/
theorem senate_poisson_approx_numerical :
    0.0026060 < Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 3 / 6 ∧
    Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 3 / 6 < 0.0026061 ∧
    0.95121 < (365 : ℝ) * (Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 3 / 6) ∧
    (365 : ℝ) * (Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 3 / 6) < 0.95122 ∧
    0.61372 < 1 - Real.exp (-0.9512 : ℝ) ∧
    1 - Real.exp (-0.9512 : ℝ) < 0.61373 ∧
    0.028536 < Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 2 / 2 ∧
    Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 2 / 2 < 0.028537 ∧
    10.4157 < (365 : ℝ) * (Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 2 / 2) ∧
    (365 : ℝ) * (Real.exp (-(100 / 365 : ℝ)) * (100 / 365 : ℝ) ^ 2 / 2) < 10.4159 := by
  have hexp1 : 0.760352 < Real.exp (-(100 / 365 : ℝ)) ∧
      Real.exp (-(100 / 365 : ℝ)) < 0.760353 := by
    have hbd := Real.exp_bound (x := -(100 / 365 : ℝ)) (by norm_num) (n := 8) (by decide)
    rw [abs_sub_le_iff] at hbd
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
    exact ⟨by linarith, by linarith⟩
  have hexp2 : 0.386276 < Real.exp (-0.9512 : ℝ) ∧ Real.exp (-0.9512 : ℝ) < 0.386278 := by
    have hbd := Real.exp_bound (x := (-0.9512 : ℝ)) (by norm_num) (n := 10) (by decide)
    rw [abs_sub_le_iff] at hbd
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
    exact ⟨by linarith, by linarith⟩
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, by linarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Exact Senate no-collision probability (`3.072 × 10^{-7}`), independent-pairs value
`(364/365)^{4950} ≈ 1.2652 × 10^{-6}`, and confirmation that the printed `(354/365)^{4950}` typo
on line 127 is `< 10^{-60}` (`SenateBD.tex`, lines 124, 127, 157). -/
theorem senate_no_collision_numerical :
    3.072e-7 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} ∧
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} < 3.073e-7 ∧
    1 - 3.073e-7 < 1 - (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} ∧
    1 - (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} < 1 - 3.072e-7 ∧
    1.2652e-6 < ((364 : ℝ) / 365) ^ ((100 : ℕ).choose 2) ∧
    ((364 : ℝ) / 365) ^ ((100 : ℕ).choose 2) < 1.2653e-6 ∧
    ((354 : ℝ) / 365) ^ ((100 : ℕ).choose 2) < 1e-60 := by
  have hprob :
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} =
        ((descFactFast 365 100 : ℕ) : ℝ) / ((365 ^ 100 : ℕ) : ℝ) := by
    rw [prob_all_fibers_le_one_fin, descFactFast_eq, Nat.cast_pow]
  have hlo : (3072 : ℝ) * ((365 ^ 100 : ℕ) : ℝ) < ((descFactFast 365 100 : ℕ) : ℝ) * 10 ^ 10 := by
    exact_mod_cast (by decide : 3072 * 365 ^ 100 < descFactFast 365 100 * 10 ^ 10)
  have hhi : ((descFactFast 365 100 : ℕ) : ℝ) * 10 ^ 10 < (3073 : ℝ) * ((365 ^ 100 : ℕ) : ℝ) := by
    exact_mod_cast (by decide : descFactFast 365 100 * 10 ^ 10 < 3073 * 365 ^ 100)
  have hp_lo : 3.072e-7 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
      {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} := by
    rw [hprob]
    linarith [show (3.072e-7 : ℝ) = 3072 / 10 ^ 10 by norm_num,
      (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 10)
        (by positivity : (0 : ℝ) < ((365 ^ 100 : ℕ) : ℝ))).mpr hlo]
  have hp_hi : (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
      {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} < 3.073e-7 := by
    rw [hprob]
    linarith [show (3.073e-7 : ℝ) = 3073 / 10 ^ 10 by norm_num,
      (div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((365 ^ 100 : ℕ) : ℝ))
        (by positivity : (0 : ℝ) < 10 ^ 10)).mpr hhi]
  let S : ℕ := 10 ^ 15
  have hS : 0 < S := by positivity
  let a1 := stepLo S 364 365 22
  let a2 := stepLo S a1 S 25
  let a3 := stepLo S a2 S 9
  let b1 := stepHi S 364 365 22
  let b2 := stepHi S b1 S 25
  let b3 := stepHi S b2 S 9
  have ha1 : (a1 : ℝ) / S ≤ ((364 : ℝ) / 365) ^ 22 := stepLo_div_le hS (by decide)
  have ha2 : (a2 : ℝ) / S ≤ ((a1 : ℝ) / S) ^ 25 := stepLo_div_le hS hS
  have ha3 : (a3 : ℝ) / S ≤ ((a2 : ℝ) / S) ^ 9 := stepLo_div_le hS hS
  have hb1 : ((364 : ℝ) / 365) ^ 22 ≤ (b1 : ℝ) / S := le_stepHi_div hS (by decide)
  have hb2 : ((b1 : ℝ) / S) ^ 25 ≤ (b2 : ℝ) / S := le_stepHi_div hS hS
  have hb3 : ((b2 : ℝ) / S) ^ 9 ≤ (b3 : ℝ) / S := le_stepHi_div hS hS
  have ha_pow : (a3 : ℝ) / S ≤ ((364 : ℝ) / 365) ^ 4950 := by
    have hpow : (4950 : ℕ) = (22 * 25) * 9 := by decide
    rw [hpow, pow_mul, pow_mul]
    calc
      (a3 : ℝ) / S ≤ ((a2 : ℝ) / S) ^ 9 := ha3
      _ ≤ (((a1 : ℝ) / S) ^ 25) ^ 9 := pow_le_pow_left₀ (by positivity) ha2 9
      _ ≤ ((((364 : ℝ) / 365) ^ 22) ^ 25) ^ 9 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha1 25) 9
  have hb_pow : ((364 : ℝ) / 365) ^ 4950 ≤ (b3 : ℝ) / S := by
    have hpow : (4950 : ℕ) = (22 * 25) * 9 := by decide
    rw [hpow, pow_mul, pow_mul]
    calc
      ((((364 : ℝ) / 365) ^ 22) ^ 25) ^ 9
        ≤ (((b1 : ℝ) / S) ^ 25) ^ 9 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb1 25) 9
      _ ≤ ((b2 : ℝ) / S) ^ 9 := pow_le_pow_left₀ (by positivity) hb2 9
      _ ≤ (b3 : ℝ) / S := hb3
  have ha3_gt : 12652 * S < a3 * 10 ^ 10 := by decide
  have hb3_lt : b3 * 10 ^ 10 < 12653 * S := by decide
  have hc100_2 : (100 : ℕ).choose 2 = 4950 := by decide
  have h364_lo : 1.2652e-6 < ((364 : ℝ) / 365) ^ ((100 : ℕ).choose 2) := by
    rw [hc100_2]
    have hrat : (1.2652e-6 : ℝ) < (a3 : ℝ) / S := by
      rw [show (1.2652e-6 : ℝ) = 12652 / 10 ^ 10 by norm_num,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast ha3_gt
    exact hrat.trans_le ha_pow
  have h364_hi : ((364 : ℝ) / 365) ^ ((100 : ℕ).choose 2) < 1.2653e-6 := by
    rw [hc100_2]
    have hrat : (b3 : ℝ) / S < 1.2653e-6 := by
      rw [show (1.2653e-6 : ℝ) = 12653 / 10 ^ 10 by norm_num,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hb3_lt
    exact hb_pow.trans_lt hrat
  have h354 : ((354 : ℝ) / 365) ^ ((100 : ℕ).choose 2) < 1e-60 := by
    rw [hc100_2, show (4950 : ℕ) = 99 * 50 by decide, pow_mul]
    have h99 : ((354 : ℝ) / 365) ^ 99 < 1 / 20 := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by decide : 354 ^ 99 * 20 < 1 * 365 ^ 99)
    have h50 : (((354 : ℝ) / 365) ^ 99) ^ 50 < (1 / 20 : ℝ) ^ 50 :=
      pow_lt_pow_left₀ h99 (by positivity) (by decide : 50 ≠ 0)
    have h20 : (1 / 20 : ℝ) ^ 50 < 1e-60 := by norm_num
    exact h50.trans h20
  exact ⟨hp_lo, hp_hi, by linarith, by linarith, h364_lo, h364_hi, h354⟩

/-- Numerical check of Regmi's blog formula `(1 - 1 / 365^2)^{C(100, 3)} ≈ 0.29708` and
`1 - (1 - 1 / 365^2)^{C(100, 3)} ≈ 0.70292` (`SenateBD.tex`, lines 133, 143–144). -/
theorem senate_regmi_numerical :
    0.29708 < (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) ∧
    (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) < 0.29709 ∧
    0.70291 < 1 - (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) ∧
    1 - (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) < 0.70292 := by
  let S : ℕ := 10 ^ 15
  have hS : 0 < S := by positivity
  let a1 := stepLo S 133224 133225 77
  let a2 := stepLo S a1 S 21
  let a3 := stepLo S a2 S 10
  let a4 := stepLo S a3 S 10
  let b1 := stepHi S 133224 133225 77
  let b2 := stepHi S b1 S 21
  let b3 := stepHi S b2 S 10
  let b4 := stepHi S b3 S 10
  have ha1 : (a1 : ℝ) / S ≤ ((133224 : ℝ) / 133225) ^ 77 := stepLo_div_le hS (by decide)
  have ha2 : (a2 : ℝ) / S ≤ ((a1 : ℝ) / S) ^ 21 := stepLo_div_le hS hS
  have ha3 : (a3 : ℝ) / S ≤ ((a2 : ℝ) / S) ^ 10 := stepLo_div_le hS hS
  have ha4 : (a4 : ℝ) / S ≤ ((a3 : ℝ) / S) ^ 10 := stepLo_div_le hS hS
  have hb1 : ((133224 : ℝ) / 133225) ^ 77 ≤ (b1 : ℝ) / S := le_stepHi_div hS (by decide)
  have hb2 : ((b1 : ℝ) / S) ^ 21 ≤ (b2 : ℝ) / S := le_stepHi_div hS hS
  have hb3 : ((b2 : ℝ) / S) ^ 10 ≤ (b3 : ℝ) / S := le_stepHi_div hS hS
  have hb4 : ((b3 : ℝ) / S) ^ 10 ≤ (b4 : ℝ) / S := le_stepHi_div hS hS
  have hc100_3 : (100 : ℕ).choose 3 = 161700 := by decide
  have hbase : 1 - 1 / (365 : ℝ) ^ 2 = (133224 : ℝ) / 133225 := by norm_num
  have hpow : (161700 : ℕ) = ((77 * 21) * 10) * 10 := by decide
  have ha_pow : (a4 : ℝ) / S ≤ (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) := by
    rw [hc100_3, hbase, hpow, pow_mul, pow_mul, pow_mul]
    calc
      (a4 : ℝ) / S ≤ ((a3 : ℝ) / S) ^ 10 := ha4
      _ ≤ (((a2 : ℝ) / S) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) ha3 10
      _ ≤ ((((a1 : ℝ) / S) ^ 21) ^ 10) ^ 10 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha2 10) 10
      _ ≤ (((((133224 : ℝ) / 133225) ^ 77) ^ 21) ^ 10) ^ 10 :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha1 21) 10) 10
  have hb_pow : (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) ≤ (b4 : ℝ) / S := by
    rw [hc100_3, hbase, hpow, pow_mul, pow_mul, pow_mul]
    calc
      (((((133224 : ℝ) / 133225) ^ 77) ^ 21) ^ 10) ^ 10
        ≤ ((((b1 : ℝ) / S) ^ 21) ^ 10) ^ 10 :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb1 21) 10) 10
      _ ≤ (((b2 : ℝ) / S) ^ 10) ^ 10 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb2 10) 10
      _ ≤ ((b3 : ℝ) / S) ^ 10 := pow_le_pow_left₀ (by positivity) hb3 10
      _ ≤ (b4 : ℝ) / S := hb4
  have ha4_gt : 29708 * S < a4 * 10 ^ 5 := by decide
  have hb4_lt : b4 * 10 ^ 5 < 29709 * S := by decide
  have hlo : 0.29708 < (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) := by
    have hrat : (0.29708 : ℝ) < (a4 : ℝ) / S := by
      rw [show (0.29708 : ℝ) = 29708 / 10 ^ 5 by norm_num,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast ha4_gt
    exact hrat.trans_le ha_pow
  have hhi : (1 - 1 / (365 : ℝ) ^ 2) ^ ((100 : ℕ).choose 3) < 0.29709 := by
    have hrat : (b4 : ℝ) / S < 0.29709 := by
      rw [show (0.29709 : ℝ) = 29709 / 10 ^ 5 by norm_num,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hb4_lt
    exact hb_pow.trans_lt hrat
  exact ⟨hlo, hhi, by linarith, by linarith⟩

/-- Section 1 and Section 2.2 single-day multiplicity probabilities for `(n = 100, d = 365)`,
both exact (`P(B^2) ≈ 0.028396`, `P(B^2|B^2) ≈ 0.027547`, `P(B^3) ≈ 0.002548`,
`P(B^3|B^3) ≈ 0.002360`) and the factor-omitted expressions `C(100,2)/365^2 ≈ 0.037155`,
`C(98,2)/365^2 ≈ 0.035676`, `C(100,3)/365^3 ≈ 0.003325`, `C(97,3)/365^3 ≈ 0.003032` printed on
lines 150–151 of `SenateBD.tex`. -/
theorem senate_day_multiplicity_numerical {b₁ b₂ : Fin 365} (hb : b₁ ≠ b₂) :
    0.028395 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 2 b₁) ∧
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 2 b₁) < 0.028396 ∧
    0.027546 < ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 2 b₂ | exactDayMatchEvent 2 b₁]).toReal ∧
    ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 2 b₂ | exactDayMatchEvent 2 b₁]).toReal < 0.027547 ∧
    0.002548 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 3 b₁) ∧
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 3 b₁) < 0.002549 ∧
    0.002360 < ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 3 b₂ | exactDayMatchEvent 3 b₁]).toReal ∧
    ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 3 b₂ | exactDayMatchEvent 3 b₁]).toReal < 0.002361 ∧
    0.037155 < ((100 : ℕ).choose 2 : ℝ) / (365 : ℝ) ^ 2 ∧
    ((100 : ℕ).choose 2 : ℝ) / (365 : ℝ) ^ 2 < 0.037156 ∧
    0.035676 < ((98 : ℕ).choose 2 : ℝ) / (365 : ℝ) ^ 2 ∧
    ((98 : ℕ).choose 2 : ℝ) / (365 : ℝ) ^ 2 < 0.035677 ∧
    0.003325 < ((100 : ℕ).choose 3 : ℝ) / (365 : ℝ) ^ 3 ∧
    ((100 : ℕ).choose 3 : ℝ) / (365 : ℝ) ^ 3 < 0.003326 ∧
    0.003032 < ((97 : ℕ).choose 3 : ℝ) / (365 : ℝ) ^ 3 ∧
    ((97 : ℕ).choose 3 : ℝ) / (365 : ℝ) ^ 3 < 0.003033 := by
  have h100_2 : ((100 : ℕ).choose 2 : ℝ) = 4950 := by
    exact_mod_cast (by decide : (100 : ℕ).choose 2 = 4950)
  have h98_2 : ((98 : ℕ).choose 2 : ℝ) = 4753 := by
    exact_mod_cast (by decide : (98 : ℕ).choose 2 = 4753)
  have h100_3 : ((100 : ℕ).choose 3 : ℝ) = 161700 := by
    exact_mod_cast (by decide : (100 : ℕ).choose 3 = 161700)
  have h97_3 : ((97 : ℕ).choose 3 : ℝ) = 147440 := by
    exact_mod_cast (by decide : (97 : ℕ).choose 3 = 147440)
  have hp2 :
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 2 b₁) =
        4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 100 := by
    rw [prob_exactDayMatchEvent_fin b₁]
    simp only [Nat.reduceSub, Nat.cast_ofNat, h100_2]
  have hc2 :
      ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
          exactDayMatchEvent 2 b₂ | exactDayMatchEvent 2 b₁]).toReal =
        4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 98 := by
    rw [cond_prob_exactDayMatchEvent_fin (by decide) (by decide) hb]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, h98_2]
  have hp3 :
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 3 b₁) =
        161700 * (364 : ℝ) ^ 97 / (365 : ℝ) ^ 100 := by
    rw [prob_exactDayMatchEvent_fin b₁]
    simp only [Nat.reduceSub, Nat.cast_ofNat, h100_3]
  have hc3 :
      ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
          exactDayMatchEvent 3 b₂ | exactDayMatchEvent 3 b₁]).toReal =
        147440 * (363 : ℝ) ^ 94 / (364 : ℝ) ^ 97 := by
    rw [cond_prob_exactDayMatchEvent_fin (by decide) (by decide) hb]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, h97_3]
  rw [hp2, hc2, hp3, hc3, h100_2, h98_2, h100_3, h97_3]
  norm_num

/-- Section 2.1 numerical evaluation of `tripleIncExcTerm 100 365 k` for `k = 1..8`
(`SenateBD.tex`, lines 178, 189, 201, 212–213). -/
theorem senate_tripleIncExcTerm_numerical :
    0.930144 < tripleIncExcTerm 100 365 1 ∧ tripleIncExcTerm 100 365 1 < 0.930146 ∧
    0.399600 < tripleIncExcTerm 100 365 2 ∧ tripleIncExcTerm 100 365 2 < 0.399601 ∧
    0.105418 < tripleIncExcTerm 100 365 3 ∧ tripleIncExcTerm 100 365 3 < 0.105419 ∧
    0.019153 < tripleIncExcTerm 100 365 4 ∧ tripleIncExcTerm 100 365 4 < 0.019154 ∧
    0.0025480 < tripleIncExcTerm 100 365 5 ∧ tripleIncExcTerm 100 365 5 < 0.0025481 ∧
    0.0002576 < tripleIncExcTerm 100 365 6 ∧ tripleIncExcTerm 100 365 6 < 0.0002577 ∧
    0.0000202 < tripleIncExcTerm 100 365 7 ∧ tripleIncExcTerm 100 365 7 < 0.0000204 ∧
    0.0000012 < tripleIncExcTerm 100 365 8 ∧ tripleIncExcTerm 100 365 8 < 0.0000013 := by
  let S : ℕ := 10 ^ 10
  have hS : 0 < S := by positivity
  have hlo := fun j ↦ qScaledLo_div_le (S := S) (n := 100) (d := 365) (j := j) hS (by decide)
  have hhi := fun j ↦
    tripleIncExcTerm_le_qScaledHi_div (S := S) (n := 100) (d := 365) (j := j) hS (by decide)
  have hcheck :
      930144 * 10 ^ 4 < qScaledLo S 100 365 1 ∧ qScaledLo S 100 365 1 + 1 < 930146 * 10 ^ 4 ∧
      399600 * 10 ^ 4 < qScaledLo S 100 365 2 ∧ qScaledLo S 100 365 2 + 1 < 399601 * 10 ^ 4 ∧
      105418 * 10 ^ 4 < qScaledLo S 100 365 3 ∧ qScaledLo S 100 365 3 + 1 < 105419 * 10 ^ 4 ∧
      19153 * 10 ^ 4 < qScaledLo S 100 365 4 ∧ qScaledLo S 100 365 4 + 1 < 19154 * 10 ^ 4 ∧
      25480 * 10 ^ 3 < qScaledLo S 100 365 5 ∧ qScaledLo S 100 365 5 + 1 < 25481 * 10 ^ 3 ∧
      2576 * 10 ^ 3 < qScaledLo S 100 365 6 ∧ qScaledLo S 100 365 6 + 1 < 2577 * 10 ^ 3 ∧
      202 * 10 ^ 3 < qScaledLo S 100 365 7 ∧ qScaledLo S 100 365 7 + 1 < 204 * 10 ^ 3 ∧
      12 * 10 ^ 3 < qScaledLo S 100 365 8 ∧ qScaledLo S 100 365 8 + 1 < 13 * 10 ^ 3 := by
    decide
  rcases hcheck with
    ⟨c1a, c1b, c2a, c2b, c3a, c3b, c4a, c4b, c5a, c5b, c6a, c6b, c7a, c7b, c8a, c8b⟩
  have r1a : (0.930144 : ℝ) < (qScaledLo S 100 365 1 : ℝ) / S := by
    have : (0.930144 : ℝ) = (930144 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c1a) (by positivity)
  have r1b : ((qScaledLo S 100 365 1 + 1 : ℕ) : ℝ) / S < 0.930146 := by
    have : (0.930146 : ℝ) = (930146 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c1b) (by positivity)
  have r2a : (0.399600 : ℝ) < (qScaledLo S 100 365 2 : ℝ) / S := by
    have : (0.399600 : ℝ) = (399600 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c2a) (by positivity)
  have r2b : ((qScaledLo S 100 365 2 + 1 : ℕ) : ℝ) / S < 0.399601 := by
    have : (0.399601 : ℝ) = (399601 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c2b) (by positivity)
  have r3a : (0.105418 : ℝ) < (qScaledLo S 100 365 3 : ℝ) / S := by
    have : (0.105418 : ℝ) = (105418 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c3a) (by positivity)
  have r3b : ((qScaledLo S 100 365 3 + 1 : ℕ) : ℝ) / S < 0.105419 := by
    have : (0.105419 : ℝ) = (105419 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c3b) (by positivity)
  have r4a : (0.019153 : ℝ) < (qScaledLo S 100 365 4 : ℝ) / S := by
    have : (0.019153 : ℝ) = (19153 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c4a) (by positivity)
  have r4b : ((qScaledLo S 100 365 4 + 1 : ℕ) : ℝ) / S < 0.019154 := by
    have : (0.019154 : ℝ) = (19154 * 10 ^ 4 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c4b) (by positivity)
  have r5a : (0.0025480 : ℝ) < (qScaledLo S 100 365 5 : ℝ) / S := by
    have : (0.0025480 : ℝ) = (25480 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c5a) (by positivity)
  have r5b : ((qScaledLo S 100 365 5 + 1 : ℕ) : ℝ) / S < 0.0025481 := by
    have : (0.0025481 : ℝ) = (25481 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c5b) (by positivity)
  have r6a : (0.0002576 : ℝ) < (qScaledLo S 100 365 6 : ℝ) / S := by
    have : (0.0002576 : ℝ) = (2576 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c6a) (by positivity)
  have r6b : ((qScaledLo S 100 365 6 + 1 : ℕ) : ℝ) / S < 0.0002577 := by
    have : (0.0002577 : ℝ) = (2577 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c6b) (by positivity)
  have r7a : (0.0000202 : ℝ) < (qScaledLo S 100 365 7 : ℝ) / S := by
    have : (0.0000202 : ℝ) = (202 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c7a) (by positivity)
  have r7b : ((qScaledLo S 100 365 7 + 1 : ℕ) : ℝ) / S < 0.0000204 := by
    have : (0.0000204 : ℝ) = (204 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c7b) (by positivity)
  have r8a : (0.0000012 : ℝ) < (qScaledLo S 100 365 8 : ℝ) / S := by
    have : (0.0000012 : ℝ) = (12 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c8a) (by positivity)
  have r8b : ((qScaledLo S 100 365 8 + 1 : ℕ) : ℝ) / S < 0.0000013 := by
    have : (0.0000013 : ℝ) = (13 * 10 ^ 3 : ℕ) / S := by norm_num [S]
    rw [this]; exact div_lt_div_of_pos_right (by exact_mod_cast c8b) (by positivity)
  exact ⟨r1a.trans_le (hlo 1), (hhi 1).trans_lt r1b,
    r2a.trans_le (hlo 2), (hhi 2).trans_lt r2b,
    r3a.trans_le (hlo 3), (hhi 3).trans_lt r3b,
    r4a.trans_le (hlo 4), (hhi 4).trans_lt r4b,
    r5a.trans_le (hlo 5), (hhi 5).trans_lt r5b,
    r6a.trans_le (hlo 6), (hhi 6).trans_lt r6b,
    r7a.trans_le (hlo 7), (hhi 7).trans_lt r7b,
    r8a.trans_le (hlo 8), (hhi 8).trans_lt r8b⟩

/-- Section 2.1 Senate Bonferroni table enclosures (`u_1, v_1, u_2, v_2, u_3, v_3`) together with
the fourth-order enclosure `0.619119 < ℙ(T ≥ 1) < 0.619121` (`SenateBD.tex`, lines 218–226). -/
theorem senate_bonferroni_table_numerical :
    0.930144 < bonferroniUpper 100 365 1 ∧ bonferroniUpper 100 365 1 < 0.930146 ∧
    0.530543 < bonferroniLower 100 365 1 ∧ bonferroniLower 100 365 1 < 0.530547 ∧
    0.635961 < bonferroniUpper 100 365 2 ∧ bonferroniUpper 100 365 2 < 0.635966 ∧
    0.616807 < bonferroniLower 100 365 2 ∧ bonferroniLower 100 365 2 < 0.616813 ∧
    0.619355 < bonferroniUpper 100 365 3 ∧ bonferroniUpper 100 365 3 < 0.619362 ∧
    0.619097 < bonferroniLower 100 365 3 ∧ bonferroniLower 100 365 3 < 0.619105 ∧
    0.619119 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | 1 ≤ exactMatchCount 3 f} ∧
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | 1 ≤ exactMatchCount 3 f} < 0.619121 := by
  have hq := senate_tripleIncExcTerm_numerical
  have hu1 : bonferroniUpper 100 365 1 = tripleIncExcTerm 100 365 1 :=
    bonferroniUpper_one 100 365
  have hv1 : bonferroniLower 100 365 1 =
      tripleIncExcTerm 100 365 1 - tripleIncExcTerm 100 365 2 := by
    rw [bonferroniLower_def]
    have hIcc : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num
    ring
  have hu2 : bonferroniUpper 100 365 2 =
      bonferroniLower 100 365 1 + tripleIncExcTerm 100 365 3 := by
    rw [bonferroniUpper_succ (by decide : 1 ≤ 1), hu1, hv1]
  have hv2 : bonferroniLower 100 365 2 =
      bonferroniUpper 100 365 2 - tripleIncExcTerm 100 365 4 := by
    rw [bonferroniLower_succ, hu2]
  have hu3 : bonferroniUpper 100 365 3 =
      bonferroniLower 100 365 2 + tripleIncExcTerm 100 365 5 := by
    rw [bonferroniUpper_succ (by decide : 1 ≤ 2), hv2]
  have hv3 : bonferroniLower 100 365 3 =
      bonferroniUpper 100 365 3 - tripleIncExcTerm 100 365 6 := by
    rw [bonferroniLower_succ, hu3]
  let S : ℕ := 10 ^ 10
  have hS : 0 < S := by positivity
  have hu4b := bonferroniUpper_four_bounds (S := S) (n := 100) (d := 365) hS (by decide)
  have hv4b := bonferroniLower_four_bounds (S := S) (n := 100) (d := 365) hS (by decide)
  have h4chk :
      619119 * 10 ^ 4 + (v4NegLo S 100 365 + 4) < u4PosLo S 100 365 ∧
      u4PosLo S 100 365 + 4 < 619121 * 10 ^ 4 + u4NegLo S 100 365 := by
    decide
  have hprob_lo : 0.619119 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
      {f | 1 ≤ exactMatchCount 3 f} := by
    have hv4_lo : (0.619119 : ℝ) < bonferroniLower 100 365 4 := by
      have h1 : (0.619119 : ℝ) < ((u4PosLo S 100 365 : ℝ) - (v4NegLo S 100 365 + 4 : ℕ)) / S := by
        have hSpos : (0 : ℝ) < S := by positivity
        rw [show (0.619119 : ℝ) = (619119 * 10 ^ 4 : ℕ) / S by norm_num [S],
          div_lt_div_iff₀ hSpos hSpos]
        have hnat : ((619119 * 10 ^ 4 : ℕ) : ℝ) + ((v4NegLo S 100 365 + 4 : ℕ) : ℝ) <
            (u4PosLo S 100 365 : ℝ) := by
          exact_mod_cast h4chk.1
        nlinarith
      exact h1.trans_le hv4b.1
    exact hv4_lo.trans_le
      (bonferroniLower_le_prob_pos_exactMatchCount_three (by decide : 0 < 365) 4)
  have hprob_hi : (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
      {f | 1 ≤ exactMatchCount 3 f} < 0.619121 := by
    have hu4_hi : bonferroniUpper 100 365 4 < (0.619121 : ℝ) := by
      have h1 : ((u4PosLo S 100 365 + 4 : ℕ) - (u4NegLo S 100 365 : ℝ)) / S < 0.619121 := by
        have hSpos : (0 : ℝ) < S := by positivity
        rw [show (0.619121 : ℝ) = (619121 * 10 ^ 4 : ℕ) / S by norm_num [S],
          div_lt_div_iff₀ hSpos hSpos]
        have hnat : ((u4PosLo S 100 365 + 4 : ℕ) : ℝ) <
            ((619121 * 10 ^ 4 : ℕ) : ℝ) + (u4NegLo S 100 365 : ℝ) := by
          exact_mod_cast h4chk.2
        nlinarith
      exact hu4b.2.trans_lt h1
    exact (prob_pos_exactMatchCount_three_le_bonferroniUpper (by decide : 0 < 365)
      (by decide : 1 ≤ 4)).trans_lt hu4_hi
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hprob_lo, hprob_hi⟩

/-- Section 2.2 double-birthday factorial-moment numerical checks for `(n = 100, d = 365)`
(`SenateBD.tex`, lines 242, 248, 257). -/
theorem senate_double_moments_numerical :
    10.3644 < (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) ∧
    (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) < 10.3645 ∧
    10.0269 <
      (∫ f : Fin 100 → Fin 365,
          (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ)) /
        (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) ∧
    (∫ f : Fin 100 → Fin 365,
          (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ)) /
        (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) < 10.0270 ∧
    103.924 < (∫ f : Fin 100 → Fin 365,
        (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ)) ∧
    (∫ f : Fin 100 → Fin 365,
        (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ)) <
      103.925 ∧
    107.422 < (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) ^ 2 ∧
    (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) ^ 2 < 107.423 := by
  have hc100_2 : ((100 : ℕ).choose 2 : ℝ) = 4950 := by
    exact_mod_cast (by decide : (100 : ℕ).choose 2 = 4950)
  have hc98_2 : ((98 : ℕ).choose 2 : ℝ) = 4753 := by
    exact_mod_cast (by decide : (98 : ℕ).choose 2 = 4753)
  have hED :
      ∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) =
        4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99 := by
    rw [integral_exactMatchCount_two (by decide : 0 < 365)]
    simp only [Nat.reduceSub, Nat.cast_ofNat, hc100_2]
    ring
  have hratio :
      (∫ f : Fin 100 → Fin 365,
          (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ)) /
        (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) =
        4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 97 := by
    rw [integral_exactMatchCount_two_mul_sub_one_eq_mul (by decide : 2 ≤ 365) (by decide : 4 ≤ 100)]
    have hED_pos :
        0 < ∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) := by
      rw [hED]; positivity
    rw [mul_assoc, mul_assoc, mul_div_cancel_left₀ _ hED_pos.ne']
    simp only [Nat.reduceSub, Nat.cast_ofNat, hc98_2]
    ring
  have hEDD1 :
      ∫ f : Fin 100 → Fin 365,
          (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ) =
        (4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99) *
          (4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 97) := by
    rw [integral_exactMatchCount_two_mul_sub_one_eq_mul (by decide : 2 ≤ 365) (by decide : 4 ≤ 100),
      hED]
    simp only [Nat.reduceSub, Nat.cast_ofNat, hc98_2]
    ring_nf
  have hed_bds : 10.3644 < 4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99 ∧
      4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99 < 10.3645 := by
    norm_num
  have hrat_bds : 10.0269 < 4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 97 ∧
      4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 97 < 10.0270 := by
    norm_num
  have hedd1_bds :
      103.924 < (4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99) *
          (4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 97) ∧
      (4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99) *
          (4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 97) < 103.925 := by
    norm_num
  have hsq_bds : 107.422 < (4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99) ^ 2 ∧
      (4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 99) ^ 2 < 107.423 := by
    norm_num
  rw [hratio, hEDD1, hED]
  exact ⟨hed_bds.1, hed_bds.2, hrat_bds.1, hrat_bds.2, hedd1_bds.1, hedd1_bds.2,
    hsq_bds.1, hsq_bds.2⟩

/-- Section 2.2 Hocking–Schwetman numerical sums for `(n = 100, d = 365)`
(`p_0 ≈ 3.072e-7`, `∑ k p_k ≈ 3.87454`, `∑ p_k ≈ 0.354135`,
`𝔼[D | ∀ b, |f⁻¹(b)| ≤ 2] ≈ 10.9408`) and numerical separation `∑ p_k < τ_0(100, 365)`
(`SenateBD.tex`, lines 263, 291–295). -/
theorem senate_hockingSchwetman_numerical :
    3.072e-7 < hockingSchwetmanProb 100 365 0 ∧
    hockingSchwetmanProb 100 365 0 < 3.073e-7 ∧
    3.87454 < ∑ k ∈ Finset.range 51, (k : ℝ) * hockingSchwetmanProb 100 365 k ∧
    ∑ k ∈ Finset.range 51, (k : ℝ) * hockingSchwetmanProb 100 365 k < 3.87455 ∧
    0.354135 < ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k ∧
    ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k < 0.354136 ∧
    10.9408 < (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ)
        ∂((uniformOn Set.univ)[| {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 2}])) ∧
    (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ)
        ∂((uniformOn Set.univ)[| {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 2}])) <
      10.9409 ∧
    ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k < exactTripleProb 100 365 0 := by
  have hp0 :
      3.072e-7 < hockingSchwetmanProb 100 365 0 ∧
      hockingSchwetmanProb 100 365 0 < 3.073e-7 := by
    have hno := senate_no_collision_numerical
    rw [prob_all_fibers_le_one_fin, ← hockingSchwetmanProb_zero] at hno
    exact ⟨hno.1, hno.2.1⟩
  have hsum_eq := hockingSchwetmanProb_sum_eq_horner (n := 100) (d := 365) (K := 50)
    (by decide) (by decide)
  have hwsum_eq := hockingSchwetmanProb_weighted_sum_eq_horner (n := 100) (d := 365) (K := 50)
    (by decide) (by decide)
  have hden_pos : 0 < 365 ^ 100 * hsHornerDen 100 365 0 50 :=
    mul_pos (by positivity) (hsHornerDen_pos (n := 100) (d := 365) (by decide) 0 50)
  have hsum_chk :
      354135 * (365 ^ 100 * hsHornerDen 100 365 0 50) <
        descFactFast 365 100 * hsHornerNum 100 365 0 50 * 10 ^ 6 ∧
      descFactFast 365 100 * hsHornerNum 100 365 0 50 * 10 ^ 6 <
        354136 * (365 ^ 100 * hsHornerDen 100 365 0 50) := by
    decide
  have hwsum_chk :
      387454 * (365 ^ 100 * hsHornerDen 100 365 0 50) <
        descFactFast 365 100 * hsWeightedHornerNum 100 365 0 50 * 10 ^ 5 ∧
      descFactFast 365 100 * hsWeightedHornerNum 100 365 0 50 * 10 ^ 5 <
        387455 * (365 ^ 100 * hsHornerDen 100 365 0 50) := by
    decide
  have hsum_rew :
      ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k =
        ((descFactFast 365 100 * hsHornerNum 100 365 0 50 : ℕ) : ℝ) /
          ((365 ^ 100 * hsHornerDen 100 365 0 50 : ℕ) : ℝ) := by
    rw [show (51 : ℕ) = 50 + 1 by decide, hsum_eq]
    push_cast
    ring
  have hwsum_rew :
      ∑ k ∈ Finset.range 51, (k : ℝ) * hockingSchwetmanProb 100 365 k =
        ((descFactFast 365 100 * hsWeightedHornerNum 100 365 0 50 : ℕ) : ℝ) /
          ((365 ^ 100 * hsHornerDen 100 365 0 50 : ℕ) : ℝ) := by
    rw [show (51 : ℕ) = 50 + 1 by decide, hwsum_eq]
    push_cast
    ring
  have hs_lo : 0.354135 < ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k := by
    rw [hsum_rew, show (0.354135 : ℝ) = 354135 / 10 ^ 6 by norm_num,
      div_lt_div_iff₀ (by positivity) (by exact_mod_cast hden_pos)]
    exact_mod_cast hsum_chk.1
  have hs_hi : ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k < 0.354136 := by
    rw [hsum_rew, show (0.354136 : ℝ) = 354136 / 10 ^ 6 by norm_num,
      div_lt_div_iff₀ (by exact_mod_cast hden_pos) (by positivity)]
    exact_mod_cast hsum_chk.2
  have hw_lo : 3.87454 < ∑ k ∈ Finset.range 51, (k : ℝ) * hockingSchwetmanProb 100 365 k := by
    rw [hwsum_rew, show (3.87454 : ℝ) = 387454 / 10 ^ 5 by norm_num,
      div_lt_div_iff₀ (by positivity) (by exact_mod_cast hden_pos)]
    exact_mod_cast hwsum_chk.1
  have hw_hi : ∑ k ∈ Finset.range 51, (k : ℝ) * hockingSchwetmanProb 100 365 k < 3.87455 := by
    rw [hwsum_rew, show (3.87455 : ℝ) = 387455 / 10 ^ 5 by norm_num,
      div_lt_div_iff₀ (by exact_mod_cast hden_pos) (by positivity)]
    exact_mod_cast hwsum_chk.2
  have hcond_eq :
      (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ)
          ∂((uniformOn Set.univ)[| {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 2}])) =
        (∑ k ∈ Finset.range 51, (k : ℝ) * hockingSchwetmanProb 100 365 k) /
          (∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k) :=
    cond_integral_exactMatchCount_two_given_max_mult_le_two (by decide : 0 < 365)
      (by decide : 100 ≤ 2 * 365)
  have hcond_lo : 10.9408 < (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ)
      ∂((uniformOn Set.univ)[| {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 2}])) := by
    rw [hcond_eq, lt_div_iff₀ (by linarith)]
    nlinarith
  have hcond_hi : (∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ)
      ∂((uniformOn Set.univ)[| {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 2}])) <
      10.9409 := by
    rw [hcond_eq, div_lt_iff₀ (by linarith)]
    nlinarith
  have hlt_tau :
      ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k < exactTripleProb 100 365 0 := by
    have hbonf := senate_bonferroni_table_numerical.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [exactTripleProb_zero_eq_one_sub_prob_pos (by decide : 0 < 365)]
    linarith
  exact ⟨hp0.1, hp0.2, hw_lo, hw_hi, hs_lo, hs_hi, hcond_lo, hcond_hi, hlt_tau⟩

/-- Section 1 Wolfram birthday-calculator verification: on `Fin 100 → Fin 365`,
`0.64586 < ℙ(∃ b, 3 ≤ |f⁻¹(b)|) < 0.64587` (`SenateBD.tex`, line 158, matching `0.6459`). -/
theorem senate_at_least_three_numerical :
    0.64586 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∃ b : Fin 365, 3 ≤ {i : Fin 100 | f i = b}.ncard} ∧
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∃ b : Fin 365, 3 ≤ {i : Fin 100 | f i = b}.ncard} < 0.64587 := by
  let _ : Nonempty (Fin 365) := ⟨0⟩
  have hcompl :
      {f : Fin 100 → Fin 365 | ∃ b : Fin 365, 3 ≤ {i : Fin 100 | f i = b}.ncard} =
        {f : Fin 100 → Fin 365 | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 2}ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_le]
    rfl
  have hprob_eq :
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
          {f | ∃ b : Fin 365, 3 ≤ {i : Fin 100 | f i = b}.ncard} =
        1 - ∑ k ∈ Finset.range 51, hockingSchwetmanProb 100 365 k := by
    rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      ← sum_hockingSchwetmanProb_eq_prob_max_mult_le_two (n := 100) (d := 365) (by decide)]
  have hhs := senate_hockingSchwetman_numerical
  rw [hprob_eq]
  exact ⟨by linarith, by linarith⟩

end NumericalVerifications

end Papers.arxiv_2302_09643
