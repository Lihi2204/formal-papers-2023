module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02516.Comparability

import Mathlib.Tactic

/-!
# Pair Bounds and Tightness Witnesses for Cross-Sperner Systems

This module proves Seymour's inequality $|\mathcal{F}|^{1/2} + |\mathcal{G}|^{1/2} \le
2^{|\alpha|/2}$, the pair product bound $|\mathcal{F}| \cdot |\mathcal{G}| \le 2^{2|\alpha| - 4}$,
and the exact pair sum bound
$|\mathcal{F}| + |\mathcal{G}| \le 2^{|\alpha|} - 2^{\lfloor |\alpha|/2 \rfloor} -
2^{\lceil |\alpha|/2 \rceil} + 2$ for all $|\alpha| \in \mathbb{N}$, together with explicit
tightness constructions and counterexamples to the intermediate inequalities in Cases 1 and 2 of
Theorem `thm:sumpair`.

## Main declarations

- `Papers.arxiv_2302_02516.IsCrossSpernerPair.sqrt_card_add_sqrt_card_le`: Seymour's
  inequality $|\mathcal{F}|^{1/2} + |\mathcal{G}|^{1/2} \le 2^{|\alpha|/2}$.
- `Papers.arxiv_2302_02516.IsCrossSpernerPair.two_le_card`: any cross-Sperner pair in
  $\mathcal{P}(\alpha)$ forces $2 \le |\alpha|$.
- `Papers.arxiv_2302_02516.IsCrossSpernerPair.card_mul_card_le`:
  $|\mathcal{F}| \cdot |\mathcal{G}| \le 2^{2|\alpha| - 4}$.
- `Papers.arxiv_2302_02516.IsCrossSpernerPair.card_add_card_le`:
  $|\mathcal{F}| + |\mathcal{G}| \le 2^{|\alpha|} - 2^{\lfloor |\alpha|/2 \rfloor} -
  2^{\lceil |\alpha|/2 \rceil} + 2$.
- `Papers.arxiv_2302_02516.prodPairWitnessLeft`,
  `Papers.arxiv_2302_02516.prodPairWitnessRight`,
  `Papers.arxiv_2302_02516.isCrossSpernerPair_prodPairWitness`,
  `Papers.arxiv_2302_02516.card_mul_card_prodPairWitness`: tightness witness for
  `card_mul_card_le` ($n \ge 2$).
- `Papers.arxiv_2302_02516.sumPairWitnessLeft`,
  `Papers.arxiv_2302_02516.sumPairWitnessRight`,
  `Papers.arxiv_2302_02516.isCrossSpernerPair_sumPairWitness`,
  `Papers.arxiv_2302_02516.card_add_card_sumPairWitness`: tightness witness for
  `card_add_card_le` ($n \ge 2$).
- `Papers.arxiv_2302_02516.two_pow_half_le_two_pow_sub_add`,
  `Papers.arxiv_2302_02516.erratum_sumpair_case1_odd_counterexample`: repaired integer lower
  bound for Case 1 of Theorem  and odd-$n$ counterexample to the claimed
  intermediate AM-GM inequality.
- `Papers.arxiv_2302_02516.rpow_add_three_div_two_sub_four_ge`,
  `Papers.arxiv_2302_02516.erratum_sumpair_aux_n_two_counterexample`: repaired auxiliary
  inequality for $n \ge 3$ and counterexample at $n = 2$.

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 1: `IsCrossSpernerPair.sqrt_card_add_sqrt_card_le`.
- Section 1: `IsCrossSpernerPair.card_mul_card_le`,
  `isCrossSpernerPair_prodPairWitness`, `card_mul_card_prodPairWitness`.
- Section 1: `isCrossSpernerPair_sumPairWitness`,
  `card_add_card_sumPairWitness`.
- Section 2: `IsCrossSpernerPair.card_add_card_le`.

## Formalization Notes

- Section 2, proof of Theorem , Case 1 (`sperner20230201.tex`, line 266):
  the intermediate inequality $2^{n/2 + 1} \ge 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil}$
  fails for every odd $n$ (`erratum_sumpair_case1_odd_counterexample`). The direct integer lower
  bound $2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil} \le 2^{n - r} + 2^r$ holds for all
  $r \le n$ (`two_pow_half_le_two_pow_sub_add`) and supplies the repaired Case 1 step.
- Section 2, proof of Theorem , Case 2 (`sperner20230201.tex`, lines
  281–284): the auxiliary inequality
  $2^{(n + 3) / 2} - 4 \ge 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil} - 2$ is stated for all
  $n \ge 2$, which fails at $n = 2$ (`erratum_sumpair_aux_n_two_counterexample`:
  $4\sqrt{2} - 4 < 2$). In Case 2 ($2 \le m \le 2^{n - 2}$), $n \ge 3$ holds automatically, and the
  inequality holds for all $n \ge 3$ (`rpow_add_three_div_two_sub_four_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section PairBounds

variable {α : Type*} [Fintype α]

/-- Seymour's inequality: for a cross-Sperner pair
$(\mathcal{F}, \mathcal{G})$ in $\mathcal{P}(\alpha)$,
$|\mathcal{F}|^{1/2} + |\mathcal{G}|^{1/2} \le 2^{|\alpha|/2}$. -/
theorem IsCrossSpernerPair.sqrt_card_add_sqrt_card_le {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) :
    Real.sqrt (#ℱ : ℝ) + Real.sqrt (#𝒢 : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℝ) / 2) := by
  classical
  have h1 : (#𝒢 : ℝ) + (compNum ℱ : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
    exact_mod_cast h.card_add_compNum_le
  have h2 := compNum_ge ℱ
  have hPow : (2 : ℝ) ^ ((Fintype.card α : ℝ) / 2 + 1) =
      2 * (2 : ℝ) ^ ((Fintype.card α : ℝ) / 2) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
  have hPowSq : ((2 : ℝ) ^ ((Fintype.card α : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ Fintype.card α := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
    norm_num
  have hsub : (#𝒢 : ℝ) ≤ ((2 : ℝ) ^ ((Fintype.card α : ℝ) / 2) - Real.sqrt (#ℱ : ℝ)) ^ 2 := by
    rw [sub_sq, hPowSq, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hPow] at h2
    linarith
  have hF_le : Real.sqrt (#ℱ : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℝ) / 2) := by
    have hFc : (#ℱ : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
      have : #ℱ ≤ 2 ^ Fintype.card α := by
        simpa [Fintype.card_finset] using card_le_univ ℱ
      exact_mod_cast this
    rw [← hPowSq] at hFc
    exact (Real.sqrt_le_sqrt hFc).trans_eq (Real.sqrt_sq (by positivity))
  have hG_le : Real.sqrt (#𝒢 : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℝ) / 2) - Real.sqrt (#ℱ : ℝ) :=
    (Real.sqrt_le_sqrt hsub).trans_eq (Real.sqrt_sq (sub_nonneg.mpr hF_le))
  linarith

/-- Any cross-Sperner pair in $\mathcal{P}(\alpha)$ forces $2 \le |\alpha|$. -/
theorem IsCrossSpernerPair.two_le_card {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) : 2 ≤ Fintype.card α := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA⟩ := h.left_nonempty
  obtain ⟨B, hB⟩ := h.right_nonempty
  have hnc : Fintype.card α = 0 ∨ Fintype.card α = 1 := by omega
  rcases hnc with hn0 | hn1
  · have : Subsingleton (Finset α) := by
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn0
      infer_instance
    exact h.not_subset_left hA hB (Subsingleton.elim A B ▸ Subset.rfl)
  · have hAcard : #A = 0 ∨ #A = 1 := by
      have := card_le_univ A; omega
    have hBcard : #B = 0 ∨ #B = 1 := by
      have := card_le_univ B; omega
    rcases hAcard with hA0 | hA1
    · exact h.not_subset_left hA hB (card_eq_zero.mp hA0 ▸ empty_subset B)
    · rcases hBcard with hB0 | hB1
      · exact h.not_subset_right hA hB (card_eq_zero.mp hB0 ▸ empty_subset A)
      · have hAu : A = univ := eq_univ_of_card A (by omega)
        exact h.not_subset_right hA hB (hAu ▸ subset_univ B)

/-- Product bound for cross-Sperner pairs:
$|\mathcal{F}| \cdot |\mathcal{G}| \le 2^{2|\alpha| - 4}$. -/
theorem IsCrossSpernerPair.card_mul_card_le {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) :
    #ℱ * #𝒢 ≤ 2 ^ (2 * Fintype.card α - 4) := by
  have hn : 2 ≤ Fintype.card α := h.two_le_card
  have hSey := h.sqrt_card_add_sqrt_card_le
  have hF : (0 : ℝ) ≤ Real.sqrt (#ℱ : ℝ) := Real.sqrt_nonneg _
  have hG : (0 : ℝ) ≤ Real.sqrt (#𝒢 : ℝ) := Real.sqrt_nonneg _
  have hAMGM : 4 * Real.sqrt (#ℱ : ℝ) * Real.sqrt (#𝒢 : ℝ) ≤
      (Real.sqrt (#ℱ : ℝ) + Real.sqrt (#𝒢 : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (#ℱ : ℝ) - Real.sqrt (#𝒢 : ℝ))]
  have hSq1 : (Real.sqrt (#ℱ : ℝ) + Real.sqrt (#𝒢 : ℝ)) ^ 2 ≤
      ((2 : ℝ) ^ ((Fintype.card α : ℝ) / 2)) ^ 2 := by
    gcongr
  have hPowSq : ((2 : ℝ) ^ ((Fintype.card α : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ Fintype.card α := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hPowSq] at hSq1
  have h4 : 4 * Real.sqrt (#ℱ * #𝒢 : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    linarith
  have hSq2 : (4 * Real.sqrt (#ℱ * #𝒢 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ Fintype.card α) ^ 2 := by
    gcongr
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hSq2
  have h16 : (16 : ℝ) * ((#ℱ * #𝒢 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * Fintype.card α) := by
    have : ((2 : ℝ) ^ Fintype.card α) ^ 2 = (2 : ℝ) ^ (2 * Fintype.card α) := by
      rw [← pow_mul, mul_comm]
    push_cast
    linarith
  have hNat : 2 ^ 4 * (#ℱ * #𝒢) ≤ 2 ^ (2 * Fintype.card α) := by
    have h24 : (2 : ℝ) ^ 4 * ((#ℱ * #𝒢 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * Fintype.card α) := by
      have hpow4 : (2 : ℝ) ^ 4 = 16 := by norm_num
      linarith
    exact_mod_cast h24
  have hSplit : 2 ^ (2 * Fintype.card α) = 2 ^ 4 * 2 ^ (2 * Fintype.card α - 4) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hSplit] at hNat
  exact Nat.le_of_mul_le_mul_left hNat (by positivity)

/-- Repaired integer lower bound for Case 1 of Theorem :
$2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil} \le 2^{n - r} + 2^r$ for every $r \le n$. -/
lemma two_pow_half_le_two_pow_sub_add (n r : ℕ) (hr : r ≤ n) :
    2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ (n - r) + 2 ^ r := by
  have hStep : ∀ a b : ℕ, a + b = n →
      2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ a + 2 ^ b := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · rw [add_comm (2 ^ a)]
      exact this b a (by omega) (by omega)
    have ha : a ≤ n / 2 := by omega
    have hb : (n + 1) / 2 ≤ b := by omega
    set d := n / 2 - a
    have ha_eq : n / 2 = a + d := by omega
    have hb_eq : b = (n + 1) / 2 + d := by omega
    rw [ha_eq, hb_eq, pow_add, pow_add]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hbase : 2 ^ a ≤ 2 ^ ((n + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hStep (n - r) r (by omega)

/-- Repaired auxiliary inequality used in Case 2 of Theorem `thm:sumpair`:
for every $n \ge 3$, $2^{(n+3)/2} - 4 \ge 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil} - 2$. -/
theorem rpow_add_three_div_two_sub_four_ge {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 2 ≤ (2 : ℝ) ^ (((n : ℝ) + 3) / 2) - 4 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 2 ≤ k := by omega
    have hdiv1 : (k + k) / 2 = k := by omega
    have hdiv2 : (k + k + 1) / 2 = k := by omega
    rw [hdiv1, hdiv2]
    have hPow : (2 : ℝ) ^ (((((k + k : ℕ) : ℝ) + 3) / 2)) =
        (2 : ℝ) ^ k * (2 * Real.sqrt 2) := by
      have harg : (((k + k : ℕ) : ℝ) + 3) / 2 = (k : ℝ) + (1 : ℝ) + 1 / 2 := by
        push_cast; ring
      rw [harg, Real.rpow_add (by positivity), Real.rpow_add (by positivity),
        Real.rpow_natCast, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    rw [hPow]
    have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast this
    have hsqrt2 : (1.25 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  · have hk : 1 ≤ k := by omega
    have hdiv1 : (2 * k + 1) / 2 = k := by omega
    have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv1, hdiv2, pow_succ]
    have hPow : (2 : ℝ) ^ ((((2 * k + 1 : ℕ) : ℝ) + 3) / 2) = (2 : ℝ) ^ k * 4 := by
      have harg : (((2 * k + 1 : ℕ) : ℝ) + 3) / 2 = (k : ℝ) + 2 := by push_cast; ring
      rw [harg, Real.rpow_add (by positivity), Real.rpow_natCast]
      norm_num
    rw [hPow]
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast this
    linarith

/-- Real-algebraic maximization in Case 2 of Theorem `thm:sumpair`: for $n \ge 3$ and
$2 \le m \le 2^{n - 2}$, $2 m - 2^{n/2 + 1} \sqrt{m} \le 2 - 2^{\lfloor n/2 \rfloor} -
2^{\lceil n/2 \rceil}$. -/
private lemma sumpair_case2_real_bound {n m : ℕ} (hn3 : 3 ≤ n) (hm2 : 2 ≤ m)
    (hm_le : m ≤ 2 ^ (n - 2)) :
    2 * (m : ℝ) - (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * Real.sqrt (m : ℝ) ≤
      2 - (2 : ℝ) ^ (n / 2) - (2 : ℝ) ^ ((n + 1) / 2) := by
  have hn2 : 2 ≤ n := by omega
  set s := Real.sqrt (m : ℝ)
  set T := (2 : ℝ) ^ ((n : ℝ) / 2)
  have hT_eq : (2 : ℝ) ^ ((n : ℝ) / 2 + 1) = 2 * T := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
  have hs_lo : Real.sqrt 2 ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast hm2)
  have hs_hi : s ≤ T / 2 := by
    have hm_leR : (m : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by exact_mod_cast hm_le
    have hT2 : (T / 2) ^ 2 = (2 : ℝ) ^ (n - 2) := by
      rw [div_pow, ← Real.rpow_natCast T 2, ← Real.rpow_mul (by positivity)]
      have h1 : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) := by norm_num
      rw [h1, Real.rpow_natCast]
      have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 2 ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hn2]
      rw [hsplit]; ring
    rw [← hT2] at hm_leR
    exact (Real.sqrt_le_sqrt hm_leR).trans_eq (Real.sqrt_sq (by positivity))
  have hQuad : 2 * (m : ℝ) - 2 * T * s ≤ 4 - 2 * T * Real.sqrt 2 := by
    have hsm : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hsqrt2_le : Real.sqrt 2 ≤ T / 2 := hs_lo.trans hs_hi
    have hfac1 : 0 ≤ s - Real.sqrt 2 := sub_nonneg.mpr hs_lo
    have hfac2 : s + Real.sqrt 2 - T ≤ 0 := by linarith
    have hprod : (s - Real.sqrt 2) * (s + Real.sqrt 2 - T) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hTsqrt2 : 2 * T * Real.sqrt 2 = (2 : ℝ) ^ (((n : ℝ) + 3) / 2) := by
    have harg : ((n : ℝ) + 3) / 2 = (n : ℝ) / 2 + 1 + 1 / 2 := by ring
    rw [harg, Real.rpow_add (by positivity), Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  have hHalfR := rpow_add_three_div_two_sub_four_ge hn3
  rw [hT_eq]
  linarith

/-- Sum bound for cross-Sperner pairs (, valid for all
$n = |\alpha| \in \mathbb{N}$):
$|\mathcal{F}| + |\mathcal{G}| \le 2^{|\alpha|} - 2^{\lfloor |\alpha|/2 \rfloor} -
2^{\lceil |\alpha|/2 \rceil} + 2$. -/
theorem IsCrossSpernerPair.card_add_card_le {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossSpernerPair ℱ 𝒢) :
    #ℱ + #𝒢 ≤ 2 ^ Fintype.card α + 2 - 2 ^ (Fintype.card α / 2) -
      2 ^ ((Fintype.card α + 1) / 2) := by
  classical
  set n := Fintype.card α
  wlog hle : #ℱ ≤ #𝒢 generalizing ℱ 𝒢
  · rw [add_comm]
    exact this h.symm (by omega)
  have hn2 : 2 ≤ n := h.two_le_card
  have hBoundNat : 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ n + 2 := by
    have h0 := two_pow_half_le_two_pow_sub_add n 0 (Nat.zero_le n)
    have : 2 ^ (n - 0) + 2 ^ 0 = 2 ^ n + 1 := by simp
    omega
  have hGoal : #ℱ + #𝒢 + 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ n + 2 := by
    have hm1 : 1 ≤ #ℱ := card_pos.mpr h.left_nonempty
    rcases eq_or_lt_of_le hm1 with hm_eq | hm2
    · obtain ⟨A, rfl⟩ := card_eq_one.mp hm_eq.symm
      have hcomp : compNum {A} = 2 ^ (n - #A) + 2 ^ #A - 1 := compNum_singleton A
      have hG : #𝒢 + compNum {A} ≤ 2 ^ n := h.card_add_compNum_le
      have hHalf := two_pow_half_le_two_pow_sub_add n #A (by simpa [n] using card_le_univ A)
      have hA1 : 1 ≤ 2 ^ (n - #A) := Nat.one_le_two_pow
      have hA2 : 1 ≤ 2 ^ #A := Nat.one_le_two_pow
      rw [hcomp] at hG
      rw [card_singleton]
      omega
    · set m := #ℱ
      have hProd : m * #𝒢 ≤ 2 ^ (2 * n - 4) := h.card_mul_card_le
      have hm_sq : m * m ≤ 2 ^ (2 * n - 4) := (Nat.mul_le_mul_left m hle).trans hProd
      have hm_le : m ≤ 2 ^ (n - 2) := by
        have hPowEq : 2 ^ (n - 2) * 2 ^ (n - 2) = 2 ^ (2 * n - 4) := by
          rw [← pow_add]; congr 1; omega
        by_contra hgt
        push Not at hgt
        have : 2 ^ (n - 2) * 2 ^ (n - 2) < m * m := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        omega
      have hn3 : 3 ≤ n := by
        by_contra hlt
        have hn_eq : n = 2 := by omega
        rw [hn_eq] at hm_le
        omega
      have hG : (#𝒢 : ℝ) + (compNum ℱ : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast h.card_add_compNum_le
      have hC := compNum_ge ℱ
      have hSum1 : (#ℱ : ℝ) + (#𝒢 : ℝ) ≤
          (2 : ℝ) ^ n + 2 * (m : ℝ) - (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * Real.sqrt (m : ℝ) := by
        change (m : ℝ) + (#𝒢 : ℝ) ≤ _
        have hC' : (2 : ℝ) ^ ((n : ℝ) / 2 + 1) * Real.sqrt (m : ℝ) - (m : ℝ) ≤
            (compNum ℱ : ℝ) := hC
        linarith
      have hCase2 := sumpair_case2_real_bound hn3 hm2 hm_le
      have hFinalR : (#ℱ : ℝ) + (#𝒢 : ℝ) + (2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) ≤
          (2 : ℝ) ^ n + 2 := by
        linarith
      exact_mod_cast hFinalR
  omega

end PairBounds

section WitnessesAndErrata

/-- Counting lemma: for distinct elements `a ≠ b` in `Fin n`, there are `2 ^ (n - 2)` subsets of
`Fin n` containing `a` and not `b`. -/
private lemma card_filter_mem_not_mem {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    #(univ.filter fun F : Finset (Fin n) ↦ a ∈ F ∧ b ∉ F) = 2 ^ (n - 2) := by
  set S : Finset (Fin n) := (univ.erase a).erase b
  have hb_in : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  have hS_card : #S = n - 2 := by
    rw [card_erase_of_mem hb_in, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  have haS : a ∉ S := fun h ↦ (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hEq :
      (univ.filter fun F : Finset (Fin n) ↦ a ∈ F ∧ b ∉ F) = S.powerset.image (insert a) := by
    ext F
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨haF, hbF⟩
      refine ⟨F.erase a, ?_, insert_erase haF⟩
      intro x hx
      rcases mem_erase.mp hx with ⟨hxa, hxF⟩
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨hxa, mem_univ x⟩⟩
      rintro rfl
      exact hbF hxF
    · rintro ⟨T, hTS, rfl⟩
      refine ⟨mem_insert_self a T, fun hb ↦ ?_⟩
      rcases mem_insert.mp hb with hba | hbT
      · exact hab.symm hba
      · exact (mem_erase.mp (hTS hbT)).1 rfl
  have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset (Fin n))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h₁ : a ∉ T₁ := fun h ↦ haS (mem_powerset.mp (mem_coe.mp hT₁) h)
    have h₂ : a ∉ T₂ := fun h ↦ haS (mem_powerset.mp (mem_coe.mp hT₂) h)
    have hEr := congrArg (fun X : Finset (Fin n) ↦ X.erase a) heq
    simpa [erase_insert h₁, erase_insert h₂] using hEr
  rw [hEq, card_image_of_injOn hinj, card_powerset, hS_card]

/-- Left family $\{F \subseteq [n] : 0 \in F, n - 1 \notin F\}$ in the tightness witness for
the cross-Sperner pair product bound. -/
def prodPairWitnessLeft {n : ℕ} (hn : 2 ≤ n) : Finset (Finset (Fin n)) :=
  univ.filter fun F : Finset (Fin n) ↦ ⟨0, by omega⟩ ∈ F ∧ ⟨n - 1, by omega⟩ ∉ F

/-- Right family $\{G \subseteq [n] : 0 \notin G, n - 1 \in G\}$ in the tightness witness for
the cross-Sperner pair product bound. -/
def prodPairWitnessRight {n : ℕ} (hn : 2 ≤ n) : Finset (Finset (Fin n)) :=
  univ.filter fun G : Finset (Fin n) ↦ ⟨0, by omega⟩ ∉ G ∧ ⟨n - 1, by omega⟩ ∈ G

/-- Definitional unfolding of `prodPairWitnessLeft`. -/
lemma prodPairWitnessLeft_def {n : ℕ} (hn : 2 ≤ n) :
    prodPairWitnessLeft hn =
      univ.filter fun F : Finset (Fin n) ↦ ⟨0, by omega⟩ ∈ F ∧ ⟨n - 1, by omega⟩ ∉ F :=
  rfl

/-- Definitional unfolding of `prodPairWitnessRight`. -/
lemma prodPairWitnessRight_def {n : ℕ} (hn : 2 ≤ n) :
    prodPairWitnessRight hn =
      univ.filter fun G : Finset (Fin n) ↦ ⟨0, by omega⟩ ∉ G ∧ ⟨n - 1, by omega⟩ ∈ G :=
  rfl

/-- `(prodPairWitnessLeft hn, prodPairWitnessRight hn)` is cross-Sperner for $n \ge 2$. -/
theorem isCrossSpernerPair_prodPairWitness {n : ℕ} (hn : 2 ≤ n) :
    IsCrossSpernerPair (prodPairWitnessLeft hn) (prodPairWitnessRight hn) := by
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hval := congrArg (Fin.val : Fin n → ℕ) h
    simp only at hval
    omega
  refine isCrossSpernerPair_def.mpr ⟨⟨{⟨0, by omega⟩}, ?_⟩, ⟨{⟨n - 1, by omega⟩}, ?_⟩, ?_⟩
  · simp [prodPairWitnessLeft, hne01.symm]
  · simp [prodPairWitnessRight, hne01]
  · intro F hF G hG
    simp only [prodPairWitnessLeft, prodPairWitnessRight, mem_filter, mem_univ, true_and] at hF hG
    exact ⟨fun hFG ↦ hG.1 (hFG hF.1), fun hGF ↦ hF.2 (hGF hG.2)⟩

/-- Tightness of : for $n \ge 2$,
`#(prodPairWitnessLeft hn) * #(prodPairWitnessRight hn) = 2 ^ (2 * n - 4)`. -/
theorem card_mul_card_prodPairWitness {n : ℕ} (hn : 2 ≤ n) :
    #(prodPairWitnessLeft hn) * #(prodPairWitnessRight hn) = 2 ^ (2 * n - 4) := by
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hval := congrArg (Fin.val : Fin n → ℕ) h
    simp only at hval
    omega
  have hL : #(prodPairWitnessLeft hn) = 2 ^ (n - 2) :=
    card_filter_mem_not_mem hne01
  have hR : #(prodPairWitnessRight hn) = 2 ^ (n - 2) := by
    have hEq : prodPairWitnessRight hn =
        univ.filter fun G : Finset (Fin n) ↦ ⟨n - 1, by omega⟩ ∈ G ∧ ⟨0, by omega⟩ ∉ G := by
      ext G
      simp only [prodPairWitnessRight, mem_filter, mem_univ, true_and, and_comm]
    rw [hEq]
    exact card_filter_mem_not_mem hne01.symm
  rw [hL, hR, ← pow_add]
  congr 1
  omega

/-- The canonical set $\{0, \dots, \lfloor n/2 \rfloor - 1\} \subseteq \mathrm{Fin}\ n$ used in
the tightness construction for . -/
def sumPairWitnessSet (n : ℕ) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ x.val < n / 2

/-- Left singleton family $\{\{0, \dots, \lfloor n/2 \rfloor - 1\}\}$ for . -/
def sumPairWitnessLeft (n : ℕ) : Finset (Finset (Fin n)) :=
  {sumPairWitnessSet n}

/-- Right family consisting of all subsets of $\mathrm{Fin}\ n$ incomparable to
`sumPairWitnessSet n`. -/
def sumPairWitnessRight (n : ℕ) : Finset (Finset (Fin n)) :=
  (compSet (sumPairWitnessLeft n))ᶜ

/-- Definitional unfolding of `sumPairWitnessSet`. -/
lemma sumPairWitnessSet_def (n : ℕ) :
    sumPairWitnessSet n = univ.filter fun x : Fin n ↦ x.val < n / 2 :=
  rfl

/-- Definitional unfolding of `sumPairWitnessLeft`. -/
lemma sumPairWitnessLeft_def (n : ℕ) :
    sumPairWitnessLeft n = {sumPairWitnessSet n} :=
  rfl

/-- Definitional unfolding of `sumPairWitnessRight`. -/
lemma sumPairWitnessRight_def (n : ℕ) :
    sumPairWitnessRight n = (compSet (sumPairWitnessLeft n))ᶜ :=
  rfl

private lemma card_sumPairWitnessSet (n : ℕ) : #(sumPairWitnessSet n) = n / 2 := by
  have hle : n / 2 ≤ n := Nat.div_le_self n 2
  have hEq : sumPairWitnessSet n = (univ : Finset (Fin (n / 2))).image (Fin.castLE hle) := by
    ext x
    simp only [sumPairWitnessSet, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, by ext; rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hEq, card_image_of_injective _ (Fin.castLE_injective hle), card_univ, Fintype.card_fin]

/-- `(sumPairWitnessLeft n, sumPairWitnessRight n)` is cross-Sperner for every $n \ge 2$. -/
theorem isCrossSpernerPair_sumPairWitness {n : ℕ} (hn : 2 ≤ n) :
    IsCrossSpernerPair (sumPairWitnessLeft n) (sumPairWitnessRight n) := by
  refine isCrossSpernerPair_def.mpr ⟨singleton_nonempty _, ⟨{⟨n - 1, by omega⟩}, ?_⟩, ?_⟩
  · rw [sumPairWitnessRight, mem_compl, mem_compSet]
    rintro ⟨A, hA, hcmp⟩
    rw [sumPairWitnessLeft, mem_singleton] at hA
    subst hA
    rcases hcmp with hsub | hsup
    · have h0 : (⟨0, by omega⟩ : Fin n) ∈ sumPairWitnessSet n := by
        simp [sumPairWitnessSet]; omega
      have heq := mem_singleton.mp (hsub h0)
      have hval := congrArg (Fin.val : Fin n → ℕ) heq
      simp only at hval
      omega
    · have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ sumPairWitnessSet n :=
        hsup (mem_singleton_self _)
      simp only [sumPairWitnessSet, mem_filter, mem_univ, true_and] at hmem
      omega
  · intro A hA B hB
    rw [sumPairWitnessLeft, mem_singleton] at hA
    subst hA
    rw [sumPairWitnessRight, mem_compl, mem_compSet] at hB
    exact ⟨fun hAB ↦ hB ⟨sumPairWitnessSet n, mem_singleton_self _, Or.inl hAB⟩,
      fun hBA ↦ hB ⟨sumPairWitnessSet n, mem_singleton_self _, Or.inr hBA⟩⟩

/-- Tightness of : for $n \ge 2$,
`#(sumPairWitnessLeft n) + #(sumPairWitnessRight n) = 2 ^ n + 2 - 2 ^ (n / 2) - 2 ^ ((n + 1) / 2)`.
-/
theorem card_add_card_sumPairWitness {n : ℕ} (hn : 2 ≤ n) :
    #(sumPairWitnessLeft n) + #(sumPairWitnessRight n) =
      2 ^ n + 2 - 2 ^ (n / 2) - 2 ^ ((n + 1) / 2) := by
  have hcomp : compNum (sumPairWitnessLeft n) = 2 ^ (n - n / 2) + 2 ^ (n / 2) - 1 := by
    simpa [sumPairWitnessLeft, Fintype.card_fin, card_sumPairWitnessSet] using
      compNum_singleton (sumPairWitnessSet n)
  have hcompl : #(sumPairWitnessRight n) + compNum (sumPairWitnessLeft n) = 2 ^ n := by
    have hcard := card_compl (compSet (sumPairWitnessLeft n))
    have hle : #(compSet (sumPairWitnessLeft n)) ≤ 2 ^ n := by
      simpa [Fintype.card_finset, Fintype.card_fin] using
        card_le_univ (compSet (sumPairWitnessLeft n))
    rw [Fintype.card_finset, Fintype.card_fin] at hcard
    rw [sumPairWitnessRight, compNum_def]
    omega
  have hleft : #(sumPairWitnessLeft n) = 1 := card_singleton _
  have hsub : n - n / 2 = (n + 1) / 2 := by omega
  rw [hcomp, hsub] at hcompl
  have hge1 : 1 ≤ 2 ^ ((n + 1) / 2) := Nat.one_le_two_pow
  have hge2 : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
  have hsum_le : 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ n + 2 := by
    have h0 := two_pow_half_le_two_pow_sub_add n 0 (Nat.zero_le n)
    have : 2 ^ (n - 0) + 2 ^ 0 = 2 ^ n + 1 := by simp
    omega
  omega

/-- Erratum counterexample for the intermediate inequality in Case 1 of
(`sperner20230201.tex`, line 266): for every odd $n$,
$2^{n/2 + 1} < 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil}$. -/
theorem erratum_sumpair_case1_odd_counterexample {n : ℕ} (hn : Odd n) :
    (2 : ℝ) ^ ((n : ℝ) / 2 + 1) <
      (2 : ℝ) ^ (n / 2 : ℕ) + (2 : ℝ) ^ ((n + 1) / 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := hn
  have hdiv1 : (2 * k + 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv1, hdiv2, pow_succ]
  have hPow : (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) =
      (2 : ℝ) ^ k * (2 * Real.sqrt 2) := by
    have harg : ((2 * k + 1 : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + (1 : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [harg, Real.rpow_add (by positivity), Real.rpow_add (by positivity),
      Real.rpow_natCast, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [hPow]
  nlinarith

/-- Erratum counterexample for the auxiliary inequality in Case 2 of
(`sperner20230201.tex`, lines 281–284): at $n = 2$, $2^{(2+3)/2} - 4 = 4\sqrt{2} - 4 < 2 =
2^{\lfloor 2/2 \rfloor} + 2^{\lceil 2/2 \rceil} - 2$. -/
theorem erratum_sumpair_aux_n_two_counterexample :
    (2 : ℝ) ^ (((2 : ℝ) + 3) / 2) - 4 <
      (2 : ℝ) ^ (2 / 2 : ℕ) + (2 : ℝ) ^ ((2 + 1) / 2 : ℕ) - 2 := by
  have hpow : (2 : ℝ) ^ (((2 : ℝ) + 3) / 2) = 4 * Real.sqrt 2 := by
    have harg : ((2 : ℝ) + 3) / 2 = (2 : ℝ) + 1 / 2 := by ring
    rw [harg, Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow]
    norm_num
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [hpow]
  norm_num
  linarith

end WitnessesAndErrata

end Papers.arxiv_2302_02516
