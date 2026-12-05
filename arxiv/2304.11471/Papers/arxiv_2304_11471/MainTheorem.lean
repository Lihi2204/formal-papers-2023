module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2304_11471.ModOneFour
public import Papers.arxiv_2304_11471.ModThreeFour
public import Papers.arxiv_2304_11471.TwoPowers

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Papers.arxiv_2304_11471.Hypergeometric

/-!
# Main Theorems, Introductory Congruences, Section 13 Conjectures, and Source Refutations

This module concludes the formalization of Krattenthaler and Müller (`arXiv:2304.11471`) under
standard Lean axioms:

* Section 1: Jacobi theta evaluation $\theta_3(i) = \pi^{1/4} / \Gamma(3/4)$,
  Theorem `\ref{thm:main}` (all three prime-power parts), Wakhare's prime congruence
  `\eqref{eq:Wakh}` and Footnote 1 (`-2^{(p-1)/2} \equiv (-1)^{(p-5)/4} \pmod{p}`), prime-modulus
  periodicity $(p-1)^2 / 4$, Scherer's congruence $d(n) \equiv (-1)^{n+1} \pmod{5}$, and
  Section 1--2 sanity values at $n = 3$.
* Section 13: formal `Prop` definitions of Conjectures `\ref{conj:1}`
  (with proof of part `(2a)` from `romikU_modEq_zero_prime_sq`), `\ref{conj:2}` (with piecewise
  sporadic-exception bound), `\ref{conj:3}`, `\ref{conj:4}` (with Remark (1) pure periodicity and
  the implication `(2) -> (1)`), `\ref{conj:5}`, and `\ref{thm:5}` (with the denominator
  equivalence, conditional $2$-adic logarithmic bound for $n \ge 2$ and shifted
  $\lceil \log_2(n + 1) \rceil$ bound for all $n$, and base-case hypergeometric equivalence).
* Formal refutations of the literal compiled statement discrepancies in Lemmas `\ref{lem:16}` and
  `\ref{lem:13}` (omitted $c_1 = 0$), Conjecture `\ref{conj:5}`(3) (period $2^{e-3}$ false at
  $(n, e) = (1, 3)$), and the `v_2(u(n)) >= 2n - \lceil \log_2(n) \rceil` deduction in Conjecture
  `\ref{thm:5}` at $n = 1$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`):
  * Section 1: `jacobiTheta_I_re`, `neg_two_pow_half_prime_sub_one_modEq`,
    `romikD_add_half_totient_prime_modEq`, `romikD_periodic_prime_mod_four_eq_one`,
    `romikD_mod_five`, `romikD_main_mod_four_eq_three`, `romikD_main_mod_four_eq_one`,
    `romikD_main_two_pow`, `romikD_main_theorem`.
  * Sections 1--2 sanity checks: `romikU_three`, `romikV_three`, `romikr_three_one`,
    `romikr_three_two`, `romikD_three`, `romikRInv_two_add`.
  * Section 13: `Conj1Part1`, `Conj1Part2`, `Conj1Part2a`, `conj1Part2a_true`,
    `Conj1RemarkPart1`, `Conj1RemarkPart2`, `Conj2Part1`, `conj2Bound`, `Conj2Part2`, `Conj3`,
    `Conj4Part1`, `Conj4Part1Pure`, `Conj4Part2`, `conj4Part2_implies_conj4Part1Pure`, `Conj5Part1`,
    `Conj5Part2`, `Conj5Part3`, `conj5Part3_counterexample`, `not_conj5Part3`, `Thm5Part1`,
    `odd_rat_den_div_factorial_iff`, `Thm5Part2Ceiling`, `not_thm5Part2Ceiling_at_one`,
    `thm5_log_bound_of_part1`, `ordinaryHypergeometricPowerSeries`, `Thm5Part3`,
    `thm5Part3_at_zero_iff_thm5Part1`.
  * Section 11: `lem16_without_c1_eq_zero_counterexample`,
    `lem13_without_c1_eq_zero_counterexample`.

## Formalization Notes

* In Lemma `\ref{lem:16}` (`main.tex`, lines 3475--3493) and Lemma `\ref{lem:13}` (lines
  3739--3756), omitting $c_1 = 0$ yields explicit counterexamples at $(p, n, k) = (5, 3, 1)$,
  $y = u$ with $(m, c_1, c_3) = (17, 15, 2)$ and $(27, 25, 2)$ respectively.
* In Conjecture `\ref{conj:5}`(3) (`main.tex`, lines 4575--4577), `"For fixed a"` is a typo for
  `"For fixed n"`, and the claimed period $2^{e-3}$ fails already at $(n, e) = (1, 3)$ (even
  eventually), where $R^{-1}(2 + k, k) = -2k(k+1)(k+2)$.
* In Conjecture `\ref{thm:5}` (`main.tex`, lines 4600--4601), the deduced lower bound
  $v_2(u(n)) \ge 2n - \lceil \log_2(n) \rceil$ fails at $n = 1$ since $v_2(6) = 1 < 2$, whereas
  it follows for $n \ge 2$ (and with $\lceil \log_2(n + 1) \rceil$ for all $n \ge 0$).
-/

public section

open scoped Finset Nat PowerSeries

namespace Papers.arxiv_2304_11471

section MainTheoremAndIntro

/-- Classical special value $\theta_3(i) = \pi^{1/4} / \Gamma(3/4)$ from Section 1. -/
theorem jacobiTheta_I_re :
    (jacobiTheta Complex.I).re = Real.pi ^ ((1 : ℝ) / 4) / Real.Gamma (3 / 4) := by
  rw [← Real.jacobiTheta₃_one_eq_Gamma_three_fourths,
    Real.jacobiTheta₃_eq_re_jacobiTheta zero_lt_one, Complex.ofReal_one, mul_one]

/-- Footnote 1 simplification: for every prime $p \equiv 1 \pmod{4}$,
$-2^{(p-1)/2} \equiv (-1)^{(p-5)/4} \pmod{p}$. -/
theorem neg_two_pow_half_prime_sub_one_modEq {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    -(2 : ℤ) ^ ((p - 1) / 2) ≡ (-1 : ℤ) ^ ((p - 5) / 4) [ZMOD (p : ℤ)] := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have h2 := two_pow_prime_pow_mul_sub_one_div_two_modEq hp hp1 (e := 1) le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at h2
  have hpow : (-1 : ℤ) ^ ((p - 1) / 4) = -(-1 : ℤ) ^ ((p - 5) / 4) := by
    rw [show (p - 1) / 4 = (p - 5) / 4 + 1 by omega, pow_succ, mul_neg_one]
  simpa only [hpow, neg_neg] using h2.neg

/-- Wakhare's prime-modulus twisted congruence `\eqref{eq:Wakh}`: for every prime $p \equiv 1
\pmod{4}$ and $n \ge (p + 1) / 2$, $d(n + (p-1)/2) \equiv (-1)^{(p-5)/4}
(3 \cdot 7 \cdots (2p-3))^2 d(n) \pmod{p}$. -/
theorem romikD_add_half_totient_prime_modEq {p n : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hn : (p + 1) / 2 ≤ n) :
    romikD (n + (p - 1) / 2) ≡
      (-1 : ℤ) ^ ((p - 5) / 4) *
        (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (4 * (j : ℤ) - 1)) ^ 2 * romikD n
      [ZMOD (p : ℤ)] := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have h := romikD_add_half_totient_modEq (n := n) hp hp1 (e := 1) le_rfl (by omega)
  simpa only [Nat.sub_self, pow_zero, one_mul, pow_one, mul_one] using h

/-- Pure periodicity modulo $p$ of period $(p - 1)^2 / 4$ for $p \equiv 1 \pmod{4}$ and
$n \ge 2$ (`Section 1`, consequence of `\eqref{eq:Wakh}`). -/
theorem romikD_periodic_prime_mod_four_eq_one {p n : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hn : 2 ≤ n) :
    romikD (n + (p - 1) ^ 2 / 4) ≡ romikD n [ZMOD (p : ℤ)] := by
  simpa only [Nat.sub_self, pow_zero, one_mul, pow_one] using
    romikD_periodic_prime_pow_of_mod_four_eq_one hp hp1 (e := 1) le_rfl hn

/-- Part (1) of Theorem `\ref{thm:main}`: for a prime $p \equiv 3 \pmod{4}$, $e \ge 2$, and
$n \ge \lceil (e - 1) p^2 / 2 \rceil$, $d(n) \equiv 0 \pmod{p^e}$. -/
theorem romikD_main_mod_four_eq_three {p e n : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (he : 2 ≤ e) (hn : ((e - 1) * p ^ 2 + 1) / 2 ≤ n) :
    romikD n ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)] :=
  romikD_modEq_zero_prime_pow_of_mod_four_eq_three hp hp3 he hn

/-- Part (2) of Theorem `\ref{thm:main}`: for a prime $p \equiv 1 \pmod{4}$ and $e \ge 1$,
$(d(n))_{n \ge e + 1}$ is purely periodic modulo $p^e$ with period $\frac{1}{4} p^{e-1} (p - 1)^2$.
-/
theorem romikD_main_mod_four_eq_one {p e n : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (he : 1 ≤ e) (hn : e + 1 ≤ n) :
    romikD (n + p ^ (e - 1) * (p - 1) ^ 2 / 4) ≡ romikD n [ZMOD ((p ^ e : ℕ) : ℤ)] :=
  romikD_periodic_prime_pow_of_mod_four_eq_one hp hp1 he hn

/-- Part (3) of Theorem `\ref{thm:main}`: $(d(n))_{n \ge 0}$ is purely periodic modulo $2^e$ with
period $2^{e-1}$ for $e \ge 3$, and has repeating residue pattern $1, 1, 3, 3$ modulo $4$. -/
theorem romikD_main_two_pow :
    (∀ e n : ℕ, 3 ≤ e → romikD (n + 2 ^ (e - 1)) ≡ romikD n [ZMOD ((2 ^ e : ℕ) : ℤ)]) ∧
      (∀ n : ℕ, romikD (n + 4) ≡ romikD n [ZMOD 4]) ∧
      (∀ n : ℕ, romikD n ≡ (if n % 4 = 0 ∨ n % 4 = 1 then 1 else 3) [ZMOD 4]) :=
  ⟨fun _ n he ↦ romikD_periodic_two_pow he n, romikD_periodic_four, romikD_mod_four⟩

/-- Complete bundled statement of Theorem `\ref{thm:main}` combining all three prime-power parts. -/
theorem romikD_main_theorem :
    (∀ p e n : ℕ, p.Prime → p % 4 = 3 → 2 ≤ e → ((e - 1) * p ^ 2 + 1) / 2 ≤ n →
      romikD n ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)]) ∧
    (∀ p e n : ℕ, p.Prime → p % 4 = 1 → 1 ≤ e → e + 1 ≤ n →
      romikD (n + p ^ (e - 1) * (p - 1) ^ 2 / 4) ≡ romikD n [ZMOD ((p ^ e : ℕ) : ℤ)]) ∧
    ((∀ e n : ℕ, 3 ≤ e → romikD (n + 2 ^ (e - 1)) ≡ romikD n [ZMOD ((2 ^ e : ℕ) : ℤ)]) ∧
      (∀ n : ℕ, romikD (n + 4) ≡ romikD n [ZMOD 4]) ∧
      (∀ n : ℕ, romikD n ≡ (if n % 4 = 0 ∨ n % 4 = 1 then 1 else 3) [ZMOD 4])) :=
  ⟨fun _ _ _ hp hp3 he hn ↦ romikD_main_mod_four_eq_three hp hp3 he hn,
    fun _ _ _ hp hp1 he hn ↦ romikD_main_mod_four_eq_one hp hp1 he hn, romikD_main_two_pow⟩

end MainTheoremAndIntro

section SanityValues

private lemma pi1_three_val : pi1 3 = 53361 := by
  rw [pi1_succ, pi1_succ, pi1_succ, pi1_zero]; norm_num

private lemma pi3_one_val : pi3 1 = 1 := by
  rw [pi3_succ, pi3_zero]; norm_num

private lemma pi3_two_val : pi3 2 = 25 := by
  rw [pi3_succ, pi3_one_val]; norm_num

private lemma pi3_three_val : pi3 3 = 2025 := by
  rw [pi3_succ, pi3_two_val]; norm_num

/-- Concrete initial value $u(3) = 28560$. -/
theorem romikU_three : romikU 3 = 28560 := by
  rw [romikU_eq (by omega), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    romikU_zero, romikU_one, romikU_two, pi1_three_val, pi3_one_val, pi3_two_val, pi3_three_val]
  have hch1 : Nat.choose 7 1 = 7 := by decide
  have hch3 : Nat.choose 7 3 = 35 := by decide
  have hch5 : Nat.choose 7 5 = 21 := by decide
  norm_num [hch1, hch3, hch5]

/-- Concrete initial value $v(3) = 7395$. -/
theorem romikV_three : romikV 3 = 7395 := by
  have h := two_mul_romikV (n := 3) (by omega)
  have hico : Finset.Ico 1 3 = {1, 2} := rfl
  have hch1 : Nat.choose 6 2 = 15 := by decide
  have hch2 : Nat.choose 6 4 = 15 := by decide
  rw [hico, Finset.sum_pair (by decide), romikV_one, romikV_two, pi3_three_val] at h
  norm_num [hch1, hch2] at h
  omega

/-- Concrete entry $r(3, 1) = 7584$ of Romik's lower-triangular matrix. -/
theorem romikr_three_one : romikr 3 1 = 7584 := by
  apply Int.cast_injective (α := ℚ)
  rw [romikr_eq_coeff_seriesU_pow ℚ 3 1,
    show seriesU ℚ ^ (2 * 1) = seriesU ℚ * seriesU ℚ by ring, coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, seriesU_def, coeff_seriesUOf]
  rw [romikU_zero, romikU_one, romikU_two]
  norm_num [Nat.odd_iff, Nat.factorial]

/-- Concrete entry $r(3, 2) = 240$ of Romik's lower-triangular matrix. -/
theorem romikr_three_two : romikr 3 2 = 240 := by
  apply Int.cast_injective (α := ℚ)
  rw [romikr_eq_coeff_seriesU_pow ℚ 3 2, show seriesU ℚ ^ (2 * 2) = (seriesU ℚ ^ 2) ^ 2 by ring,
    sq, coeff_mul_eq_sum_range]
  simp_rw [sq, coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, seriesU_def, coeff_seriesUOf]
  rw [romikU_zero, romikU_one]
  norm_num [Nat.odd_iff, Nat.factorial]

/-- Concrete initial value $d(3) = 51$ of Romik's sequence. -/
theorem romikD_three : romikD 3 = 51 := by
  rw [romikD_eq (by omega : 0 < 3), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, romikV_three, romikr_zero_right, romikD_zero, romikr_three_one,
    romikD_one, romikr_three_two, romikD_two]
  norm_num

/-- Scherer's congruence $d(n) \equiv (-1)^{n + 1} \pmod{5}$ for all $n \ge 1$. -/
theorem romikD_mod_five {n : ℕ} (hn : 1 ≤ n) : romikD n ≡ (-1 : ℤ) ^ (n + 1) [ZMOD 5] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
    · rw [romikD_one]; decide
    · rw [romikD_two]; decide
    · rw [romikD_three]; decide
    · have hih := ih (n - 2) (by omega) (by omega)
      have hw := romikD_add_half_totient_modEq (p := 5) (n := n - 2) (e := 1)
        (by decide) (by decide) le_rfl (by omega)
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one, mul_one] at hw
      rw [show n - 2 + (5 - 1) / 2 = n by omega, show (5 - 5) / 4 = 0 by rfl,
        show (5 - 1) / 2 = 2 by rfl] at hw
      have hprod : (-1 : ℤ) ^ 0 * (∏ j ∈ Finset.Icc 1 2, (4 * (j : ℤ) - 1)) ^ 2 ≡
          1 [ZMOD 5] := by decide
      have hrhs : (1 : ℤ) * (-1 : ℤ) ^ (n - 2 + 1) = (-1 : ℤ) ^ (n + 1) := by
        rw [one_mul, show n + 1 = (n - 2 + 1) + 2 by omega, pow_add (-1 : ℤ) (n - 2 + 1) 2,
          show (-1 : ℤ) ^ 2 = 1 by decide, mul_one]
      exact hw.trans ((hprod.mul hih).trans (by rw [hrhs]))

/-- Closed-form evaluation $R^{-1}(2 + k, k) = -2 k (k + 1) (k + 2)$ for all $k \ge 0$. -/
theorem romikRInv_two_add (k : ℕ) :
    romikRInv (2 + k) k = -2 * (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
  rw [romikRInv_def, add_comm 2 k, romikRInvOf_add_two_mul romikU 1 k, romikRInvShiftPoly_def,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (oddPartitionTuples (2 * 1 + 0) 0).filter (fun c ↦ c 1 = 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [Finset.mem_filter, mem_oddPartitionTuples, mem_partitionTuples] at hc
    have hc0 : ∀ i ∈ Finset.Icc 1 2, c i = 0 := Finset.sum_eq_zero_iff.mp hc.1.1.2.1
    have hN0 : ∑ i ∈ Finset.Icc 1 2, i * c i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hc0 i hi]
    have hsum2 := hc.1.1.2.2
    rw [show 2 * 1 + 0 = 2 by rfl, hN0] at hsum2
    exact absurd hsum2 (by decide)
  have h1 : (oddPartitionTuples (2 * 1 + 1) 1).filter (fun c ↦ c 1 = 0) =
      {Finsupp.single 3 1} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_oddPartitionTuples,
      mem_partitionTuples, Finsupp.ext_iff]
    constructor
    · rintro ⟨⟨⟨hsupp, hsumK, hsumN⟩, heven⟩, hc1⟩ i
      have h2 := heven 2 (by decide) even_two
      have hsum_eq : ∑ j ∈ Finset.Icc 1 (2 * 1 + 1), c j = c 1 + c 2 + c 3 := by
        rw [show Finset.Icc 1 (2 * 1 + 1) = {1, 2, 3} by decide]
        simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
          Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
        ring
      have hsumN_eq : ∑ j ∈ Finset.Icc 1 (2 * 1 + 1), j * c j =
          1 * c 1 + 2 * c 2 + 3 * c 3 := by
        rw [show Finset.Icc 1 (2 * 1 + 1) = {1, 2, 3} by decide]
        simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
          Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
        ring
      rw [hsum_eq] at hsumK
      rw [hsumN_eq] at hsumN
      have hc3 : c 3 = 1 := by omega
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ (i = 0 ∨ 3 < i)) with
          rfl | rfl | rfl | hi_out
      · simp [hc1]
      · simp [h2]
      · simp [hc3]
      · rw [Finsupp.single_eq_of_ne (by omega)]
        exact Finsupp.notMem_support_iff.mp fun hs ↦ by
          have := Finset.mem_Icc.mp (hsupp hs); omega
    · rintro hc_eq
      have hcf : c = Finsupp.single 3 1 := Finsupp.ext hc_eq
      subst hcf
      refine ⟨⟨⟨Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (by decide)),
        ?_, ?_⟩, fun i _ he ↦ ?_⟩, by simp⟩
      · rw [Finset.sum_eq_single 3 (fun j _ hj ↦ Finsupp.single_eq_of_ne hj) (by simp)]
        simp
      · rw [Finset.sum_eq_single 3 (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (by simp)]
        simp
      · rcases eq_or_ne i 3 with rfl | hi3
        · exact absurd he (by decide)
        · exact Finsupp.single_eq_of_ne hi3
  rw [h0, Finset.sum_empty, zero_add, h1, Finset.sum_singleton]
  have hprod_den : ∏ i ∈ Finset.Icc 1 (2 * 1 + 1),
      (i ! ^ (Finsupp.single 3 1) i * ((Finsupp.single 3 1) i)!) = 6 := by
    rw [show Finset.Icc 1 (2 * 1 + 1) = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
      Finsupp.single_apply]
    norm_num [Nat.factorial]
  have hprod_u : ∏ i ∈ Finset.Icc 1 (2 * 1 + 1),
      romikU ((i - 1) / 2) ^ (Finsupp.single 3 1) i = 6 := by
    rw [show Finset.Icc 1 (2 * 1 + 1) = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finsupp.single_eq_of_ne, ne_eq, pow_zero,
      one_mul, Finset.prod_singleton, Finsupp.single_eq_same, pow_one, Nat.add_one_sub_one]
    exact romikU_one
  have hch : Ring.choose ((2 * (1 : ℕ) + (1 : ℕ) : ℤ) + (k : ℤ) - 1) (2 * 1 + 1) =
      ((k + 2).choose 3 : ℤ) := by
    rw [show (2 * (1 : ℕ) + (1 : ℕ) : ℤ) + (k : ℤ) - 1 = ((k + 2 : ℕ) : ℤ) by
      push_cast; ring, Ring.choose_natCast]
  have hchoose6 : 6 * (((k + 2).choose 3 : ℕ) : ℤ) =
      (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · decide
    · have hnat : ((k + 2).choose 3) * 3 ! * (k + 2 - 3)! = (k + 2)! :=
        Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ k + 2)
      have hmul : (k + 2)! = (k + 2) * (k + 1) * k * (k - 1)! := by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ,
          show k + 1 = k + 1 by rfl, Nat.factorial_succ,
          show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (k - 1 + 1 - 1) = k - 1 by omega]
        ring
      rw [hmul, show k + 2 - 3 = k - 1 by omega, show 3 ! = 6 by decide] at hnat
      have h6 : 6 * (k + 2).choose 3 = k * (k + 1) * (k + 2) :=
        Nat.mul_right_cancel (Nat.factorial_pos (k - 1)) (by linarith)
      exact_mod_cast h6
  have hdiv1 : ((2 * 1 + 1)! : ℤ) / ((6 : ℕ) : ℤ) = 1 := by decide
  rw [hprod_den, hprod_u, hch, hdiv1]
  linear_combination -2 * hchoose6

end SanityValues

section Section13Conjectures

/-- Conjecture `\ref{conj:1}`, part (1): for $p \equiv 3 \pmod{4}$ and $e \ge 1$,
$u(n) \equiv 0 \pmod{p^{2e - 1}}$ for $n \ge \lceil (e p^2 - 1) / 2 \rceil$. -/
def Conj1Part1 : Prop :=
  ∀ p e n : ℕ, p.Prime → p % 4 = 3 → 1 ≤ e → (e * p ^ 2 - 1 + 1) / 2 ≤ n →
    romikU n ≡ 0 [ZMOD ((p ^ (2 * e - 1) : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:1}`, part (2): for $p \equiv 3 \pmod{4}$ and $e \ge 2$,
$u(n) \equiv 0 \pmod{p^{2e}}$ for $n \ge (e p^2 + (e - 2) p) / 2$. -/
def Conj1Part2 : Prop :=
  ∀ p e n : ℕ, p.Prime → p % 4 = 3 → 2 ≤ e → (e * p ^ 2 + (e - 2) * p) / 2 ≤ n →
    romikU n ≡ 0 [ZMOD ((p ^ (2 * e) : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:1}`, part (2a): for $p \equiv 3 \pmod{4}$,
$u(n) \equiv 0 \pmod{p^2}$ for $n \ge (p^2 - 1) / 2$. -/
def Conj1Part2a : Prop :=
  ∀ p n : ℕ, p.Prime → p % 4 = 3 → (p ^ 2 - 1) / 2 ≤ n →
    romikU n ≡ 0 [ZMOD ((p ^ 2 : ℕ) : ℤ)]

/-- Part (2a) of Conjecture `\ref{conj:1}` is a theorem (`Proposition \ref{prop:u-p^2}`). -/
theorem conj1Part2a_true : Conj1Part2a := by
  intro p n hp hp3 hn
  have hpow : (p ^ 2 - 1) / 2 = p ^ 2 / 2 := by
    have hsq : p ^ 2 % 2 = 1 := by
      have hp_mod2 : p % 2 = 1 := by omega
      rw [sq, Nat.mul_mod, hp_mod2]
    omega
  rw [hpow] at hn
  simpa only [Nat.cast_pow] using romikU_modEq_zero_prime_sq hp hp3 hn

/-- Remark after Conjecture `\ref{conj:1}`, part (1): for $p \equiv 3 \pmod{4}$,
$u(n) \equiv 0 \pmod{p}$ for $n \ge (p^2 - p) / 2$. -/
def Conj1RemarkPart1 : Prop :=
  ∀ p n : ℕ, p.Prime → p % 4 = 3 → (p ^ 2 - p) / 2 ≤ n → romikU n ≡ 0 [ZMOD (p : ℤ)]

/-- Remark after Conjecture `\ref{conj:1}`, part (2): for $p \equiv 3 \pmod{4}$,
$u(n) \equiv 0 \pmod{p^6}$ for $n \ge (3 p^2 - 1) / 2$. -/
def Conj1RemarkPart2 : Prop :=
  ∀ p n : ℕ, p.Prime → p % 4 = 3 → (3 * p ^ 2 - 1) / 2 ≤ n →
    romikU n ≡ 0 [ZMOD ((p ^ 6 : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:2}`, part (1): for $p \equiv 3 \pmod{4}$ and odd $e$,
$v(n) \equiv 0 \pmod{p^e}$ for $n \ge (e p + 2)(p + 1) / 4$. -/
def Conj2Part1 : Prop :=
  ∀ p e n : ℕ, p.Prime → p % 4 = 3 → Odd e → ((e * p + 2) * (p + 1)) / 4 ≤ n →
    romikV n ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Lower bound $\lceil e p^2 / 4 \rceil$ modified by the four sporadic exceptions observed for
$n \le 1500$ in Conjecture `\ref{conj:2}`, part (2): $(p, e) \in \{(7, 8), (7, 24), (7, 40),
(11, 36)\}$ with adjusted bounds $102, 298, 494, 1095$. -/
def conj2Bound (p e : ℕ) : ℕ :=
  if p = 7 ∧ e = 8 then 102
  else if p = 7 ∧ e = 24 then 298
  else if p = 7 ∧ e = 40 then 494
  else if p = 11 ∧ e = 36 then 1095
  else (e * p ^ 2 + 3) / 4

/-- Conjecture `\ref{conj:2}`, part (2): for $p \equiv 3 \pmod{4}$ and even $e$,
$v(n) \equiv 0 \pmod{p^e}$ for $n \ge \mathrm{conj2Bound}(p, e)$ (capturing the four sporadic
exceptions found for $n \le 1500$, while the source allows `"very few exceptions"` in general). -/
def Conj2Part2 : Prop :=
  ∀ p e n : ℕ, p.Prime → p % 4 = 3 → Even e → conj2Bound p e ≤ n →
    romikV n ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:3}`: for $p \equiv 3 \pmod{4}$,
$d(n) \equiv 0 \pmod{p^e}$ for $n \ge \lceil e p^2 / 4 \rceil$. -/
def Conj3 : Prop :=
  ∀ p e n : ℕ, p.Prime → p % 4 = 3 → (e * p ^ 2 + 3) / 4 ≤ n →
    romikD n ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:4}`, part (1): for $p \equiv 1 \pmod{4}$ and $e \ge 1$, $(d(n))_{n \ge 1}$
is eventually periodic modulo $p^e$ with period $\frac{1}{8} p^{e-1} (p - 1)^2$. -/
def Conj4Part1 : Prop :=
  ∀ p e : ℕ, p.Prime → p % 4 = 1 → 1 ≤ e →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      romikD (n + p ^ (e - 1) * (p - 1) ^ 2 / 8) ≡ romikD n [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Remark (1) after Conjecture `\ref{conj:4}`: for $p \equiv 1 \pmod{4}$ and $e \ge 1$,
$(d(n))_{n \ge 1}$ is purely periodic modulo $p^e$ with period $\frac{1}{8} p^{e-1} (p - 1)^2$. -/
def Conj4Part1Pure : Prop :=
  ∀ p e n : ℕ, p.Prime → p % 4 = 1 → 1 ≤ e → 1 ≤ n →
    romikD (n + p ^ (e - 1) * (p - 1) ^ 2 / 8) ≡ romikD n [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:4}`, part (2): for $p \equiv 1 \pmod{4}$ and $e \ge 1$, there exists a
constant $C_{p, e}$ such that $d(n + \frac{1}{4} p^{e-1}(p-1)) \equiv C_{p, e} d(n) \pmod{p^e}$
for all $n \ge 1$ and $C_{p, e}^{(p-1)/2} \equiv 1 \pmod{p^e}$. -/
def Conj4Part2 : Prop :=
  ∀ p e : ℕ, p.Prime → p % 4 = 1 → 1 ≤ e →
    ∃ C : ℤ, (∀ n : ℕ, 1 ≤ n →
        romikD (n + p ^ (e - 1) * (p - 1) / 4) ≡ C * romikD n [ZMOD ((p ^ e : ℕ) : ℤ)]) ∧
      C ^ ((p - 1) / 2) ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:4}`, part (2), implies the pure periodicity statement `Conj4Part1Pure`
(and hence `Conj4Part1`). -/
theorem conj4Part2_implies_conj4Part1Pure : Conj4Part2 → Conj4Part1Pure := by
  intro h p e n hp hp1 he hn
  obtain ⟨C, hstep, hC⟩ := h p e hp hp1 he
  let s : ℕ := p ^ (e - 1) * (p - 1) / 4
  have hiter : ∀ m : ℕ, romikD (n + m * s) ≡ C ^ m * romikD n [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← add_assoc, pow_succ', mul_assoc]
      exact (hstep (n + m * s) (by omega)).trans ((Int.ModEq.refl C).mul ih)
  have hdiv8 : ((p - 1) / 2) * s = p ^ (e - 1) * (p - 1) ^ 2 / 8 := by
    set q := (p - 1) / 4
    have hq : p - 1 = 4 * q := by omega
    have hs_eq : s = p ^ (e - 1) * q := by
      dsimp only [s]
      rw [hq, show p ^ (e - 1) * (4 * q) = 4 * (p ^ (e - 1) * q) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    rw [hs_eq, show (p - 1) / 2 = 2 * q by omega, hq,
      show p ^ (e - 1) * (4 * q) ^ 2 = 8 * (2 * q * (p ^ (e - 1) * q)) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have hper := hiter ((p - 1) / 2)
  rw [hdiv8] at hper
  exact hper.trans (by simpa only [one_mul] using hC.mul_right (romikD n))

/-- Conjecture `\ref{conj:5}`, part (1): for $p \equiv 1 \pmod{4}$, $e \ge 1$, and fixed $k$,
$(\mathbf{R}(2n + k, k))_{n \ge 0}$ is purely periodic modulo $p^e$. -/
def Conj5Part1 : Prop :=
  ∀ p e k : ℕ, p.Prime → p % 4 = 1 → 1 ≤ e →
    ∃ T : ℕ, 1 ≤ T ∧ ∀ n : ℕ,
      romikR (2 * (n + T) + k) k ≡ romikR (2 * n + k) k [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:5}`, part (2): for $p \equiv 3 \pmod{4}$, $e \ge 1$, and fixed $k$,
$(\mathbf{R}(2n + k, k))_{n \ge 0}$ is eventually $0$ modulo $p^e$. -/
def Conj5Part2 : Prop :=
  ∀ p e k : ℕ, p.Prime → p % 4 = 3 → 1 ≤ e →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      romikR (2 * n + k) k ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)]

/-- Conjecture `\ref{conj:5}`, part (3) (correcting the typo `"fixed a"` to $n$): for fixed
$n \ge 0$ and $e \ge 3$, $(R^{-1}(2n + k, k))_{k \ge 0}$ is periodic modulo $2^e$ with period
$2^{e - 3}$. -/
def Conj5Part3 : Prop :=
  ∀ n e : ℕ, 3 ≤ e → ∀ k : ℕ,
    romikRInv (2 * n + (k + 2 ^ (e - 3))) (k + 2 ^ (e - 3)) ≡
      romikRInv (2 * n + k) k [ZMOD ((2 ^ e : ℕ) : ℤ)]

/-- Counterexample refuting even eventual periodicity in Conjecture `\ref{conj:5}`, part (3), at
$(n, e) = (1, 3)$: for every $K_0$, setting $k = 4 K_0 \ge K_0$ gives $R^{-1}(2 + k, k) \equiv 0
\pmod{8}$ while $R^{-1}(2 + (k + 1), k + 1) \equiv 4 \pmod{8}$. -/
theorem conj5Part3_counterexample :
    ∀ K₀ : ℕ, ∃ k : ℕ, K₀ ≤ k ∧
      ¬ (romikRInv (2 * 1 + (k + 2 ^ (3 - 3))) (k + 2 ^ (3 - 3)) ≡
        romikRInv (2 * 1 + k) k [ZMOD ((2 ^ 3 : ℕ) : ℤ)]) := by
  intro K₀
  refine ⟨4 * K₀, by omega, fun hmod ↦ ?_⟩
  rw [show 2 * 1 + (4 * K₀ + 2 ^ (3 - 3)) = 2 + (4 * K₀ + 1) by omega,
    show 4 * K₀ + 2 ^ (3 - 3) = 4 * K₀ + 1 by omega, show 2 * 1 + 4 * K₀ = 2 + 4 * K₀ by omega,
    romikRInv_two_add, romikRInv_two_add] at hmod
  have h0 : -2 * ((4 * K₀ : ℕ) : ℤ) * (((4 * K₀ : ℕ) : ℤ) + 1) *
      (((4 * K₀ : ℕ) : ℤ) + 2) ≡ 0 [ZMOD 8] := by
    refine Int.modEq_zero_iff_dvd.mpr ⟨-(K₀ : ℤ) * (4 * (K₀ : ℤ) + 1) * (4 * (K₀ : ℤ) + 2), ?_⟩
    push_cast; ring
  have h1 : -2 * ((4 * K₀ + 1 : ℕ) : ℤ) * (((4 * K₀ + 1 : ℕ) : ℤ) + 1) *
      (((4 * K₀ + 1 : ℕ) : ℤ) + 2) ≡ 4 [ZMOD 8] := by
    push_cast
    rw [Int.modEq_iff_dvd]
    refine ⟨16 * (K₀ : ℤ) ^ 3 + 24 * (K₀ : ℤ) ^ 2 + 11 * (K₀ : ℤ) + 2, ?_⟩
    ring
  have h40 : (4 : ℤ) ≡ 0 [ZMOD 8] := (h1.symm.trans hmod).trans h0
  revert h40; decide

/-- Conjecture `\ref{conj:5}`, part (3), is false as stated. -/
theorem not_conj5Part3 : ¬ Conj5Part3 := by
  intro h
  obtain ⟨k, _, hk⟩ := conj5Part3_counterexample 0
  exact hk (h 1 3 le_rfl k)

/-- Conjecture `\ref{thm:5}`, part (1): $u(n) / (2n + 1)!$ lies in $\mathbb{Z}_2$, i.e. has an
odd denominator in lowest terms for every $n \ge 0$. -/
def Thm5Part1 : Prop :=
  ∀ n : ℕ, Odd (((romikU n : ℚ) / ((2 * n + 1)! : ℚ)).den)

/-- A rational quotient $(u : \mathbb{Q}) / m!$ has odd reduced denominator if and only if
$2^{v_2(m!)} \mid u$. -/
theorem odd_rat_den_div_factorial_iff (u : ℤ) (m : ℕ) :
    Odd (((u : ℚ) / (m ! : ℚ)).den) ↔ ((2 ^ padicValNat 2 (m !) : ℕ) : ℤ) ∣ u := by
  let v := padicValNat 2 (m !)
  have hm_ne : m ! ≠ 0 := Nat.factorial_ne_zero m
  have hv_dvd : 2 ^ v ∣ m ! := by
    dsimp only [v]
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
    exact Nat.ordProj_dvd (m !) 2
  obtain ⟨s, hs_eq⟩ := hv_dvd
  have hs_pos : 0 < s := by
    by_contra! hs0
    have := Nat.le_zero.mp hs0
    rw [this, mul_zero] at hs_eq
    exact hm_ne hs_eq
  have hs_odd : Odd s := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨t, rfl⟩
    have hpow_dvd : 2 ^ (v + 1) ∣ m ! := ⟨t, by rw [hs_eq, pow_succ']; ring⟩
    have hfac_eq : v = (m !).factorization 2 := by
      dsimp only [v]
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
    have hv_le : v + 1 ≤ (m !).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm_ne).mp hpow_dvd
    omega
  let q : ℚ := (u : ℚ) / (m ! : ℚ)
  constructor
  · intro hden
    have hmul_q : q * (m ! : ℚ) = (u : ℚ) := by
      dsimp only [q]
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm_ne)]
    have hmul_int : q.num * ((m ! : ℕ) : ℤ) = u * (q.den : ℤ) := by
      have hrat : (q.num : ℚ) * ((m ! : ℕ) : ℚ) = (u : ℚ) * (q.den : ℚ) := by
        calc (q.num : ℚ) * ((m ! : ℕ) : ℚ)
            = (q * (q.den : ℚ)) * ((m ! : ℕ) : ℚ) := by rw [← q.mul_den_eq_num]
          _ = (q * ((m ! : ℕ) : ℚ)) * (q.den : ℚ) := by ring
          _ = (u : ℚ) * (q.den : ℚ) := by rw [hmul_q]
      exact_mod_cast hrat
    have h2_dvd : ((2 ^ v : ℕ) : ℤ) ∣ u * (q.den : ℤ) := by
      rw [← hmul_int, hs_eq]
      exact ⟨q.num * (s : ℤ), by push_cast; ring⟩
    have hcop : IsCoprime ((2 ^ v : ℕ) : ℤ) (q.den : ℤ) := by
      have hcop_nat : Nat.Coprime (2 ^ v) q.den :=
        Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
          (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hden)))
      exact hcop_nat.isCoprime
    exact hcop.dvd_of_dvd_mul_right h2_dvd
  · rintro ⟨t, ht⟩
    have hq_eq : q = Rat.divInt t (s : ℤ) := by
      have hm_ne_q : ((m ! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
      have hs_ne_q : ((s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      dsimp only [q]
      rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_div_iff hm_ne_q hs_ne_q, hs_eq, ht]
      push_cast; ring
    have hdvd_den : q.den ∣ s := by
      have hd := Rat.den_dvd t (s : ℤ)
      rw [← hq_eq] at hd
      exact Int.natCast_dvd_natCast.mp hd
    exact hs_odd.of_dvd_nat hdvd_den

private lemma padicValInt_prime_mul {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (hm : ¬ p ∣ m) :
    padicValInt p ((p * m : ℕ) : ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    have h2 : 2 ≤ padicValInt p ((p * m : ℕ) : ℤ) := by omega
    have hdvd : ((p : ℤ) ^ 2) ∣ ((p * m : ℕ) : ℤ) :=
      (padicValInt_dvd_iff 2 ((p * m : ℕ) : ℤ)).mpr (Or.inr h2)
    have hnat : p ^ 2 ∣ p * m :=
      Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hdvd)
    rw [sq, Nat.mul_dvd_mul_iff_left hp.pos] at hnat
    exact hm hnat
  · have h1 := (padicValInt_dvd_iff 1 ((p * m : ℕ) : ℤ)).mp
      ⟨(m : ℤ), by push_cast; rw [pow_one]⟩
    rcases h1 with h0 | hle
    · exact absurd h0 (Int.natCast_ne_zero.mpr (mul_ne_zero hp.ne_zero hm0))
    · exact hle

/-- Conjecture `\ref{thm:5}`, stated $2$-adic logarithmic bound
$v_2(u(n)) \ge 2n - \lceil \log_2(n) \rceil$ for $n \ge 1$ (`main.tex`, lines 4600--4601). -/
def Thm5Part2Ceiling : Prop :=
  ∀ n : ℕ, 1 ≤ n → romikU n ≠ 0 →
    (2 * (n : ℤ) - ⌈Real.logb 2 (n : ℝ)⌉) ≤ (padicValInt 2 (romikU n) : ℤ)

/-- Refutation of `Thm5Part2Ceiling` at $n = 1$: $u(1) = 6$ has $v_2(u(1)) = 1 < 2 =
2 \cdot 1 - \lceil \log_2(1) \rceil$. -/
theorem not_thm5Part2Ceiling_at_one :
    (romikU 1 ≠ 0) ∧
      (padicValInt 2 (romikU 1) : ℤ) < 2 * (1 : ℤ) - ⌈Real.logb 2 (1 : ℝ)⌉ ∧
      ¬ Thm5Part2Ceiling := by
  have hu1 : romikU 1 = 6 := romikU_one
  have hu1_ne : romikU 1 ≠ 0 := by rw [hu1]; decide
  have hval : padicValInt 2 (romikU 1) = 1 := by
    rw [hu1, show (6 : ℤ) = ((2 * 3 : ℕ) : ℤ) by rfl]
    exact padicValInt_prime_mul Nat.prime_two (by decide) (by decide)
  have hlog : (2 * (1 : ℤ) - ⌈Real.logb 2 (1 : ℝ)⌉) = 2 := by simp
  have hlt : (padicValInt 2 (romikU 1) : ℤ) < 2 * (1 : ℤ) - ⌈Real.logb 2 (1 : ℝ)⌉ := by
    rw [hval, hlog]; decide
  refine ⟨hu1_ne, hlt, fun h ↦ not_le_of_gt hlt ?_⟩
  simpa using h 1 le_rfl hu1_ne

private lemma digits_two_sum_le_length (n : ℕ) :
    (Nat.digits 2 n).sum ≤ (Nat.digits 2 n).length := by
  suffices ∀ l : List ℕ, (∀ d ∈ l, d ≤ 1) → l.sum ≤ l.length from
    this _ fun d hd ↦ Nat.lt_succ_iff.mp (Nat.digits_lt_base (by decide) hd)
  intro l hl
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.sum_cons, List.length_cons]
    have hd1 : d ≤ 1 := hl d List.mem_cons_self
    have hl' : l.sum ≤ l.length := ih fun x hx ↦ hl x (List.mem_cons_of_mem d hx)
    omega

private lemma digits_two_length_eq_log_add_one {n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn2 | hn2
    · have : n = 1 := by omega
      subst this; decide
    · rw [Nat.digits_def' (by decide) hn, List.length_cons,
        ih (n / 2) (Nat.div_lt_self hn (by decide)) (Nat.div_pos hn2 (by decide)),
        Nat.log_of_one_lt_of_le (by decide) hn2]

private lemma digits_two_sum_two_pow (k : ℕ) : (Nat.digits 2 (2 ^ k)).sum = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.digits_def' (by decide) (pow_pos (by decide) (k + 1)), List.sum_cons,
      pow_succ', Nat.mul_mod_right, zero_add, Nat.mul_div_right _ (by decide : 0 < 2), ih]

private lemma digits_two_sum_le_clog {n : ℕ} (hn : 2 ≤ n) :
    (Nat.digits 2 n).sum ≤ Nat.clog 2 n := by
  by_cases hpow : ∃ k, n = 2 ^ k
  · rcases hpow with ⟨k, rfl⟩
    have hk : 1 ≤ k := by rcases eq_or_ne k 0 with rfl | hk0 <;> [simp at hn; omega]
    rw [digits_two_sum_two_pow, Nat.clog_pow _ _ (by decide)]
    exact hk
  · have hlen := digits_two_length_eq_log_add_one (by omega : 0 < n)
    have hlt_pow : 2 ^ Nat.log 2 n < n := lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega))
      (fun heq ↦ hpow ⟨Nat.log 2 n, heq.symm⟩)
    have hclog_gt : Nat.log 2 n < Nat.clog 2 n :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mpr hlt_pow
    exact (digits_two_sum_le_length n).trans (by omega)

private lemma digits_two_sum_le_clog_succ (n : ℕ) :
    (Nat.digits 2 n).sum ≤ Nat.clog 2 (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hlen := digits_two_length_eq_log_add_one (Nat.pos_of_ne_zero hn0)
    have hclog_eq : Nat.clog 2 (n + 1) = Nat.log 2 n + 1 := by
      have h1 : 2 ^ Nat.log 2 n < n + 1 :=
        Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hn0)
      have h2 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      exact le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr h2)
        ((Nat.lt_clog_iff_pow_lt (by decide)).mpr h1)
    exact (digits_two_sum_le_length n).trans (by omega)

private lemma padicValNat_two_two_mul_add_one_factorial (n : ℕ) :
    padicValNat 2 (2 * n + 1)! = 2 * n - (Nat.digits 2 n).sum := by
  have hleg := legendre_formula Nat.prime_two (2 * n + 1)
  rw [show 2 - 1 = 1 by rfl, one_mul] at hleg
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.padicValNat_def]
  · have hdig : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
      rw [Nat.digits_def' (by decide) (by omega), show (2 * n + 1) % 2 = 1 by omega,
        show (2 * n + 1) / 2 = n by omega]
    rw [hdig, List.sum_cons] at hleg
    omega

private lemma ceil_logb_two_eq_clog {n : ℕ} (hn : 1 ≤ n) :
    ⌈Real.logb 2 (n : ℝ)⌉ = (Nat.clog 2 n : ℤ) := by
  set c := Nat.clog 2 n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hupper : Real.logb 2 (n : ℝ) ≤ (c : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hn_pos, Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide) n
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [c]
  · have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) hn2
    have hpow_lt : 2 ^ (c - 1) < n := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : c - 1 < c)
    have hlower : ((c : ℝ) - 1) < Real.logb 2 (n : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hn_pos,
        show (c : ℝ) - 1 = ((c - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hc_pos, Nat.cast_one],
        Real.rpow_natCast]
      exact_mod_cast hpow_lt
    exact Int.ceil_eq_iff.mpr ⟨by exact_mod_cast hlower, by exact_mod_cast hupper⟩

/-- Assuming `Thm5Part1` ($u(n) / (2n + 1)! \in \mathbb{Z}_2$), the repaired logarithmic lower
bounds hold unconditionally: `2 ^ (2 * n - Nat.clog 2 (n + 1)) ∣ romikU n` for all $n \ge 0$
(matching $2n - \lceil \log_2(n + 1) \rceil$) and `2 ^ (2 * n - Nat.clog 2 n) ∣ romikU n` for all
$n \ge 2$ (matching $2n - \lceil \log_2(n) \rceil$), together with their `padicValInt` forms when
`romikU n ≠ 0`. -/
theorem thm5_log_bound_of_part1 (h1 : Thm5Part1) :
    (∀ n : ℕ, ((2 ^ (2 * n - Nat.clog 2 (n + 1)) : ℕ) : ℤ) ∣ romikU n) ∧
    (∀ n : ℕ, romikU n ≠ 0 →
      (2 * (n : ℤ) - ⌈Real.logb 2 ((n + 1 : ℕ) : ℝ)⌉) ≤ (padicValInt 2 (romikU n) : ℤ)) ∧
    (∀ n : ℕ, 2 ≤ n → ((2 ^ (2 * n - Nat.clog 2 n) : ℕ) : ℤ) ∣ romikU n) ∧
    (∀ n : ℕ, 2 ≤ n → romikU n ≠ 0 →
      (2 * (n : ℤ) - ⌈Real.logb 2 (n : ℝ)⌉) ≤ (padicValInt 2 (romikU n) : ℤ)) := by
  have hdvd_fact : ∀ n : ℕ, ((2 ^ (2 * n - (Nat.digits 2 n).sum) : ℕ) : ℤ) ∣ romikU n := fun n ↦ by
    rw [← padicValNat_two_two_mul_add_one_factorial n]
    exact (odd_rat_den_div_factorial_iff (romikU n) (2 * n + 1)).mp (h1 n)
  have hdvd_succ : ∀ n : ℕ, ((2 ^ (2 * n - Nat.clog 2 (n + 1)) : ℕ) : ℤ) ∣ romikU n := fun n ↦
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2
      (Nat.sub_le_sub_left (digits_two_sum_le_clog_succ n) _))).trans (hdvd_fact n)
  have hdvd_ge2 : ∀ n : ℕ, 2 ≤ n → ((2 ^ (2 * n - Nat.clog 2 n) : ℕ) : ℤ) ∣ romikU n :=
    fun n hn ↦ (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2
      (Nat.sub_le_sub_left (digits_two_sum_le_clog hn) _))).trans (hdvd_fact n)
  have val_le : ∀ {k n : ℕ}, k ≤ 2 * n → ((2 ^ (2 * n - k) : ℕ) : ℤ) ∣ romikU n →
      romikU n ≠ 0 → (2 * (n : ℤ) - (k : ℤ)) ≤ (padicValInt 2 (romikU n) : ℤ) := by
    intro k n hk hdvd hnez
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval := (padicValInt_dvd_iff (2 * n - k) (romikU n)).mp
      (by simpa only [Nat.cast_pow] using hdvd)
    have hle := hval.resolve_left hnez
    omega
  refine ⟨hdvd_succ, fun n hnez ↦ ?_, hdvd_ge2, fun n hn hnez ↦ ?_⟩
  · have hle : Nat.clog 2 (n + 1) ≤ 2 * n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (show n + 1 ≤ 2 ^ (2 * n) by
          have : n < 2 ^ n := Nat.lt_two_pow_self
          have : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
    rw [show (n + 1 : ℕ) = n + 1 by rfl, ceil_logb_two_eq_clog (Nat.succ_pos n)]
    exact val_le hle (hdvd_succ n) hnez
  · have hle : Nat.clog 2 n ≤ 2 * n := (Nat.clog_le_iff_le_pow (by decide)).mpr (by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    rw [ceil_logb_two_eq_clog (by omega)]
    exact val_le hle (hdvd_ge2 n hn) hnez

/-- Formal hypergeometric power series ${}_2F_1(a, b; c; 4t) =
\sum_{n \ge 0} \frac{(a)_n (b)_n}{n! (c)_n} (4t)^n$ over $\mathbb{Q}$. -/
noncomputable def ordinaryHypergeometricPowerSeries (a b c : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ordinaryHypergeometricCoefficient a b c n * (4 : ℚ) ^ n

/-- Definitional expansion of `ordinaryHypergeometricPowerSeries`. -/
theorem ordinaryHypergeometricPowerSeries_def (a b c : ℚ) :
    ordinaryHypergeometricPowerSeries a b c =
      PowerSeries.mk fun n ↦ ordinaryHypergeometricCoefficient a b c n * (4 : ℚ) ^ n := by
  rfl

/-- General hypergeometric quotient part of Conjecture `\ref{thm:5}`: for all non-negative
integers $a, b, c, d, e, f$, every coefficient of the formal power series quotient
${}_2F_1(3/4 + a, 3/4 + b; 3/2 + c; 4t) / {}_2F_1(1/4 + d, 1/4 + e; 1/2 + f; 4t)$ has odd
denominator. -/
def Thm5Part3 : Prop :=
  ∀ a b c d e f m : ℕ,
    Odd (PowerSeries.coeff m
      (ordinaryHypergeometricPowerSeries
          (3 / 4 + (a : ℚ)) (3 / 4 + (b : ℚ)) (3 / 2 + (c : ℚ)) *
        (ordinaryHypergeometricPowerSeries
          (1 / 4 + (d : ℚ)) (1 / 4 + (e : ℚ)) (1 / 2 + (f : ℚ)))⁻¹)).den

private lemma coeff_ordinaryHypergeometricPowerSeries_three_fourths (j : ℕ) :
    PowerSeries.coeff j (ordinaryHypergeometricPowerSeries (3 / 4) (3 / 4) (3 / 2)) =
      (pi1 j : ℚ) / ((2 * j + 1)! : ℚ) := by
  rw [ordinaryHypergeometricPowerSeries_def, PowerSeries.coeff_mk]
  have h1 := ascPochhammer_three_fourths j
  have h2 := factorial_mul_ascPochhammer_three_halves j
  have h16 : (16 : ℚ) ^ j = (4 : ℚ) ^ j * (4 : ℚ) ^ j := by rw [← mul_pow]; norm_num
  have h4_ne : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  rw [ordinaryHypergeometricCoefficient]
  calc ((j ! : ℚ)⁻¹ * (ascPochhammer ℚ j).eval (3 / 4) *
          (ascPochhammer ℚ j).eval (3 / 4) *
          ((ascPochhammer ℚ j).eval (3 / 2))⁻¹) * (4 : ℚ) ^ j
      = ((ascPochhammer ℚ j).eval (3 / 4) ^ 2 /
          ((j ! : ℚ) * (ascPochhammer ℚ j).eval (3 / 2))) * (4 : ℚ) ^ j := by ring
    _ = (((pi1 j : ℚ) / (16 : ℚ) ^ j) / (((2 * j + 1)! : ℚ) / (4 : ℚ) ^ j)) * (4 : ℚ) ^ j := by
        rw [h1, h2]
    _ = (pi1 j : ℚ) / ((2 * j + 1)! : ℚ) := by rw [h16]; field_simp

private lemma coeff_ordinaryHypergeometricPowerSeries_one_fourth (j : ℕ) :
    PowerSeries.coeff j (ordinaryHypergeometricPowerSeries (1 / 4) (1 / 4) (1 / 2)) =
      (pi3 j : ℚ) / ((2 * j)! : ℚ) := by
  rw [ordinaryHypergeometricPowerSeries_def, PowerSeries.coeff_mk]
  have h1 := ascPochhammer_one_fourth j
  have h2 := factorial_mul_ascPochhammer_one_half j
  have h16 : (16 : ℚ) ^ j = (4 : ℚ) ^ j * (4 : ℚ) ^ j := by rw [← mul_pow]; norm_num
  have h4_ne : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  rw [ordinaryHypergeometricCoefficient]
  calc ((j ! : ℚ)⁻¹ * (ascPochhammer ℚ j).eval (1 / 4) *
          (ascPochhammer ℚ j).eval (1 / 4) *
          ((ascPochhammer ℚ j).eval (1 / 2))⁻¹) * (4 : ℚ) ^ j
      = ((ascPochhammer ℚ j).eval (1 / 4) ^ 2 /
          ((j ! : ℚ) * (ascPochhammer ℚ j).eval (1 / 2))) * (4 : ℚ) ^ j := by ring
    _ = (((pi3 j : ℚ) / (16 : ℚ) ^ j) / (((2 * j)! : ℚ) / (4 : ℚ) ^ j)) * (4 : ℚ) ^ j := by
        rw [h1, h2]
    _ = (pi3 j : ℚ) / ((2 * j)! : ℚ) := by rw [h16]; field_simp

/-- At $a = b = c = d = e = f = 0$, the power-series quotient condition in `Thm5Part3` is
equivalent to `Thm5Part1`. -/
theorem thm5Part3_at_zero_iff_thm5Part1 :
    (∀ m : ℕ, Odd (PowerSeries.coeff m
      (ordinaryHypergeometricPowerSeries (3 / 4) (3 / 4) (3 / 2) *
        (ordinaryHypergeometricPowerSeries (1 / 4) (1 / 4) (1 / 2))⁻¹)).den) ↔
      Thm5Part1 := by
  let Q : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (romikU n : ℚ) / ((2 * n + 1)! : ℚ)
  let F1 : ℚ⟦X⟧ := ordinaryHypergeometricPowerSeries (3 / 4) (3 / 4) (3 / 2)
  let F3 : ℚ⟦X⟧ := ordinaryHypergeometricPowerSeries (1 / 4) (1 / 4) (1 / 2)
  have hmul : Q * F3 = F1 := by
    ext m
    rw [coeff_mul_eq_sum_range, coeff_ordinaryHypergeometricPowerSeries_three_fourths]
    have hcoeff_sum : ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff j Q * PowerSeries.coeff (m - j) F3 =
        PowerSeries.coeff (2 * m + 1) (seriesF3 ℚ * seriesU ℚ) := by
      rw [coeff_mul_eq_sum_range]
      have hsub : (Finset.range (m + 1)).image (fun j ↦ 2 * (m - j)) ⊆ Finset.range (2 * m + 2) :=
        fun k hk ↦ by
          simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
          rcases hk with ⟨j, hj, rfl⟩; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a ha b hb h ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [PowerSeries.coeff_mk, coeff_ordinaryHypergeometricPowerSeries_one_fourth,
          coeff_seriesF3, ite_eq_left (even_two_mul _),
          Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          show 2 * m + 1 - 2 * (m - j) = 2 * j + 1 by omega, seriesU_def, coeff_seriesUOf,
          ite_eq_left (by simp), show (2 * j + 1) / 2 = j by omega]
        ring
      · intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk2
        rcases Nat.even_or_odd k with ⟨a, rfl⟩ | hk_odd
        · exact absurd (by omega) (hk2 (m - a) (by omega))
        · simp [Nat.not_even_iff_odd.mpr hk_odd]
    rw [hcoeff_sum, seriesF3_mul_seriesU ℚ, coeff_seriesF1, ite_eq_left (by simp),
      show (2 * m + 1) / 2 = m by omega]
  have hconst : PowerSeries.constantCoeff F3 ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_ordinaryHypergeometricPowerSeries_one_fourth]
    simp
  have hQ_eq : Q = F1 * F3⁻¹ := (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr hmul
  have hcoeff_eq : ∀ m : ℕ, PowerSeries.coeff m (F1 * F3⁻¹) =
      (romikU m : ℚ) / ((2 * m + 1)! : ℚ) := fun m ↦ by
    rw [← hQ_eq, PowerSeries.coeff_mk]
  constructor
  · intro h m; rw [← hcoeff_eq m]; exact h m
  · intro h m; rw [hcoeff_eq m]; exact h m

end Section13Conjectures

section Lemma16And13ErrataCounterexamples

private lemma ex_factorial_twenty_two_div :
    (2 * 3 + 17 - 1)! /
      ((2 * 1 - 1)! * ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1),
        (i ! ^ (Finsupp.single 1 15 + Finsupp.single 3 2 : ℕ →₀ ℕ) i *
          ((Finsupp.single 1 15 + Finsupp.single 3 2 : ℕ →₀ ℕ) i)!)) =
      22 * 21 * 20 * 19 * 4 * 17 := by
  let c : ℕ →₀ ℕ := Finsupp.single 1 15 + Finsupp.single 3 2
  have hc1 : c 1 = 15 := by simp [c]
  have hc2 : c 2 = 0 := by simp [c]
  have hc3 : c 3 = 2 := by simp [c]
  have hc4 : c 4 = 0 := by simp [c]
  have hden : (2 * 1 - 1)! * ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1),
      (i ! ^ c i * (c i)!) = 15 ! * 72 := by
    rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3, hc4]
    norm_num [Nat.factorial]
  have hnum : (2 * 3 + 17 - 1)! = (15 ! * 72) * (22 * 21 * 20 * 19 * 4 * 17) := by
    rw [show 2 * 3 + 17 - 1 = 22 by rfl,
      Nat.factorial_succ 21, Nat.factorial_succ 20, Nat.factorial_succ 19,
      Nat.factorial_succ 18, Nat.factorial_succ 17, Nat.factorial_succ 16,
      Nat.factorial_succ 15]
    ring
  rw [hden, hnum, Nat.mul_div_right _ (mul_pos (Nat.factorial_pos 15) (by decide))]

private lemma ex_factorial_thirty_two_div :
    (2 * 3 + 27 - 1)! /
      ((2 * 1 - 1)! * ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1),
        (i ! ^ (Finsupp.single 1 25 + Finsupp.single 3 2 : ℕ →₀ ℕ) i *
          ((Finsupp.single 1 25 + Finsupp.single 3 2 : ℕ →₀ ℕ) i)!)) =
      12 * 31 * 30 * 29 * 28 * 26 := by
  let c : ℕ →₀ ℕ := Finsupp.single 1 25 + Finsupp.single 3 2
  have hc1 : c 1 = 25 := by simp [c]
  have hc2 : c 2 = 0 := by simp [c]
  have hc3 : c 3 = 2 := by simp [c]
  have hc4 : c 4 = 0 := by simp [c]
  have hden : (2 * 1 - 1)! * ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1),
      (i ! ^ c i * (c i)!) = 25 ! * 72 := by
    rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3, hc4]
    norm_num [Nat.factorial]
  have hnum : (2 * 3 + 27 - 1)! = (25 ! * 72) * (12 * 31 * 30 * 29 * 28 * 26) := by
    rw [show 2 * 3 + 27 - 1 = 32 by rfl,
      Nat.factorial_succ 31, Nat.factorial_succ 30, Nat.factorial_succ 29,
      Nat.factorial_succ 28, Nat.factorial_succ 27, Nat.factorial_succ 26,
      Nat.factorial_succ 25]
    ring
  rw [hden, hnum, Nat.mul_div_right _ (mul_pos (Nat.factorial_pos 25) (by decide))]

/-- Explicit counterexample to the literal compiled statement of Lemma `\ref{lem:16}` (`main.tex`,
lines 3475--3493) without the hypothesis $c_1 = 0$: taking $p = 5$, $n = 3$, $k = 1$, $m = 17$,
$y = u$, and $(c_1, c_3) = (15, 2)$ satisfies every hypothesis of Lemma `\ref{lem:16}`, yet the
$5$-adic valuation on the left-hand side is $1 < 11/8$. -/
theorem lem16_without_c1_eq_zero_counterexample :
    ∃ (p n k m : ℕ) (y : ℕ → ℤ) (c : ℕ →₀ ℕ),
      p.Prime ∧ p % 4 = 1 ∧
      (∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j) ∧
      1 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧
      c.support ⊆ Finset.Icc 1 (2 * n - 2 * k) ∧
      ∑ i ∈ Finset.Icc 1 (2 * n - 2 * k), i * c i = 2 * n - 2 * k + m ∧
      ∑ i ∈ Finset.Icc 1 (2 * n - 2 * k), c i = m ∧
      (∀ i ∈ Finset.Icc 1 (2 * n - 2 * k), Even i → c i = 0) ∧
      let term : ℤ :=
        (((2 * n + m - 1)! /
          ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k), (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
          ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k), y ((i - 1) / 2) ^ c i
      term ≠ 0 ∧
      (padicValInt p term : ℚ) <
        (Nat.padicCarries p (2 * n + m - 1 - p * c p) (p * c p) : ℚ) +
        (Nat.padicCarries p (2 * n - 2 * k + m - p * c p) (2 * k - 1) : ℚ) +
        ((2 * n - 2 * k + m - p * c p : ℕ) : ℚ) / (2 * ((p : ℚ) - 1)) -
        (((p.digits (2 * n - 2 * k + m - p * c p)).sum : ℕ) : ℚ) / ((p : ℚ) - 1) := by
  let c : ℕ →₀ ℕ := Finsupp.single 1 15 + Finsupp.single 3 2
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 15 := by simp [c]
  have hc2 : c 2 = 0 := by simp [c]
  have hc3 : c 3 = 2 := by simp [c]
  have hc4 : c 4 = 0 := by simp [c]
  have hc5 : c 5 = 0 := by simp [c]
  refine ⟨5, 3, 1, 17, romikU, c, by decide, by decide,
    fun _ _ h ↦ romikU_dvd_prime_pow_of_mod_four_eq_one (by decide) (by decide) h,
    by decide, le_rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finsupp.mem_support_iff] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
        rfl | rfl | rfl | rfl | rfl | hi5
    · exact absurd hc0 hi
    · exact by decide
    · exact absurd hc2 hi
    · exact by decide
    · exact absurd hc4 hi
    · exact absurd (by simp [c, Finsupp.single_eq_of_ne (by omega : i ≠ 1),
        Finsupp.single_eq_of_ne (by omega : i ≠ 3)]) hi
  · rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hc1, hc2, hc3, hc4]
    norm_num
  · rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hc1, hc2, hc3, hc4]
    norm_num
  · intro i hi he
    rw [show 2 * 3 - 2 * 1 = 4 by rfl, Finset.mem_Icc] at hi
    rw [Nat.even_iff] at he
    rcases (by omega : i = 2 ∨ i = 4) with rfl | rfl
    · exact hc2
    · exact hc4
  · have hprod_y : ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1), romikU ((i - 1) / 2) ^ c i = 36 := by
      rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
        or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3, hc4]
      rw [show (1 - 1) / 2 = 0 by rfl, show (3 - 1) / 2 = 1 by rfl, romikU_zero, romikU_one]
      norm_num
    have hterm_eq : (((2 * 3 + 17 - 1)! /
          ((2 * 1 - 1)! * ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1), (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
          ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1), romikU ((i - 1) / 2) ^ c i =
        ((5 * (22 * 21 * 4 * 19 * 4 * 17 * 36) : ℕ) : ℤ) := by
      rw [ex_factorial_twenty_two_div, hprod_y]; norm_num
    have hp5 : Nat.Prime 5 := by decide
    have hval1 : padicValInt 5 ((5 * (22 * 21 * 4 * 19 * 4 * 17 * 36) : ℕ) : ℤ) = 1 :=
      padicValInt_prime_mul hp5 (by decide) (by decide)
    have hcar1 : Nat.padicCarries 5 (2 * 3 + 17 - 1 - 5 * c 5) (5 * c 5) = 0 := by
      rw [hc5, mul_zero]; exact Nat.padicCarries_zero_right 5 _
    have hcar2 : Nat.padicCarries 5 (2 * 3 - 2 * 1 + 17 - 5 * c 5) (2 * 1 - 1) = 0 := by
      rw [hc5, mul_zero, show 2 * 3 - 2 * 1 + 17 - 0 = 21 by rfl, show 2 * 1 - 1 = 1 by rfl,
        Nat.padicCarries_comm,
        ← Nat.padicValNat_choose_eq_padicCarries hp5 (n := 22) (k := 1) (by decide),
        Nat.choose_one_right, Nat.padicValNat_def, ← Nat.factorization_def _ hp5,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    have hdig : (Nat.digits 5 (2 * 3 - 2 * 1 + 17 - 5 * c 5)).sum = 5 := by
      rw [hc5]; decide
    dsimp only
    rw [hterm_eq]
    refine ⟨by norm_num, ?_⟩
    rw [hval1, hcar1, hcar2, hdig, hc5]
    norm_num

/-- Explicit counterexample to the literal compiled statement of Lemma `\ref{lem:13}` (`main.tex`,
lines 3739--3756) without the hypothesis $c_1 = 0$: taking $p = 5$, $n = 3$, $k = 1$, $m = 27$,
$y = u$, and $(c_1, c_3) = (25, 2)$ satisfies every hypothesis of Lemma `\ref{lem:13}`, yet the
left-hand side equals $0 + 1 = 1 < 2 = 1 + \max_{0 < i \le 6} v_5(i)$. -/
theorem lem13_without_c1_eq_zero_counterexample :
    ∃ (p n k m : ℕ) (y : ℕ → ℤ) (c : ℕ →₀ ℕ),
      p.Prime ∧ p % 4 = 1 ∧
      (∀ e j : ℕ, (e * p + 1) / 2 ≤ j → ((p ^ e : ℕ) : ℤ) ∣ y j) ∧
      1 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧
      c.support ⊆ Finset.Icc 1 (2 * n - 2 * k) ∧
      ∑ i ∈ Finset.Icc 1 (2 * n - 2 * k), i * c i = 2 * n - 2 * k + m ∧
      ∑ i ∈ Finset.Icc 1 (2 * n - 2 * k), c i = m ∧
      (∀ i ∈ Finset.Icc 1 (2 * n - 2 * k), Even i → c i = 0) ∧
      let term : ℤ :=
        (((2 * n + m - 1)! /
          ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k), (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
          ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k), y ((i - 1) / 2) ^ c i
      term ≠ 0 ∧ c p < (2 * n + m - 1) / p ∧
      2 * k / p + padicValInt p term <
        1 + (Finset.Ioc (c p) ((2 * n + m - 1) / p)).sup (padicValNat p) := by
  let c : ℕ →₀ ℕ := Finsupp.single 1 25 + Finsupp.single 3 2
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 25 := by simp [c]
  have hc2 : c 2 = 0 := by simp [c]
  have hc3 : c 3 = 2 := by simp [c]
  have hc4 : c 4 = 0 := by simp [c]
  have hc5 : c 5 = 0 := by simp [c]
  refine ⟨5, 3, 1, 27, romikU, c, by decide, by decide,
    fun _ _ h ↦ romikU_dvd_prime_pow_of_mod_four_eq_one (by decide) (by decide) h,
    by decide, le_rfl, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finsupp.mem_support_iff] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
        rfl | rfl | rfl | rfl | rfl | hi5
    · exact absurd hc0 hi
    · exact by decide
    · exact absurd hc2 hi
    · exact by decide
    · exact absurd hc4 hi
    · exact absurd (by simp [c, Finsupp.single_eq_of_ne (by omega : i ≠ 1),
        Finsupp.single_eq_of_ne (by omega : i ≠ 3)]) hi
  · rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hc1, hc2, hc3, hc4]
    norm_num
  · rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hc1, hc2, hc3, hc4]
    norm_num
  · intro i hi he
    rw [show 2 * 3 - 2 * 1 = 4 by rfl, Finset.mem_Icc] at hi
    rw [Nat.even_iff] at he
    rcases (by omega : i = 2 ∨ i = 4) with rfl | rfl
    · exact hc2
    · exact hc4
  · have hprod_y : ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1), romikU ((i - 1) / 2) ^ c i = 36 := by
      rw [show 2 * 3 - 2 * 1 = 4 by rfl, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
        or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1, hc2, hc3, hc4]
      rw [show (1 - 1) / 2 = 0 by rfl, show (3 - 1) / 2 = 1 by rfl, romikU_zero, romikU_one]
      norm_num
    have hterm_eq : (((2 * 3 + 27 - 1)! /
          ((2 * 1 - 1)! * ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1), (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
          ∏ i ∈ Finset.Icc 1 (2 * 3 - 2 * 1), romikU ((i - 1) / 2) ^ c i =
        ((5 * (12 * 31 * 6 * 29 * 28 * 26 * 36) : ℕ) : ℤ) := by
      rw [ex_factorial_thirty_two_div, hprod_y]; norm_num
    have hp5 : Nat.Prime 5 := by decide
    have hval1 : padicValInt 5 ((5 * (12 * 31 * 6 * 29 * 28 * 26 * 36) : ℕ) : ℤ) = 1 :=
      padicValInt_prime_mul hp5 (by decide) (by decide)
    have hsup1 : 1 ≤ (Finset.Ioc (c 5) ((2 * 3 + 27 - 1) / 5)).sup (padicValNat 5) := by
      have hmem : 5 ∈ Finset.Ioc (c 5) ((2 * 3 + 27 - 1) / 5) := by rw [hc5]; decide
      exact le_trans (by
        rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp5, hp5.factorization_self])
        (Finset.le_sup hmem)
    dsimp only
    rw [hterm_eq, hval1]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [hc5]; decide
    · omega

end Lemma16And13ErrataCounterexamples

end Papers.arxiv_2304_11471

end
