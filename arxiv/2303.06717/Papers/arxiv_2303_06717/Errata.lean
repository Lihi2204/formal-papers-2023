module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.PartialOrder
public import Papers.arxiv_2303_06717.Bounds
public import Papers.arxiv_2303_06717.HigherDim
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses

Compiling Lean 4 counterexamples for the five discrepancies identified in `arXiv:2303.06717v1`
(`main.tex`), together with explicit intended-domain witnesses
confirming that the main theorems are jointly inhabited on non-degenerate tilings:

1. **Recursive rift index (`main.tex:178`)**: `erratum_rift_index_counterexample` evaluates the
   printed upper bound $\min(A \setminus \bigcup_{k=1}^{i-1} s_k)$ at $i = 2$ on the paper's
   running example $A = \{1, 2, 5, 6, 9, 10\}, B = \{0, 2\}, C = [12]$, yielding $\emptyset$
   instead of the intended second rift $r_2 = \{7, 8\}$ (obtained with $\bigcup_{k=1}^{i} s_k$).
2. **Lemma  at $n = 1$ (`main.tex:302–305`)**:
   `erratum_tightBound2_n_eq_one` shows that at $n = 1, \alpha = 1$, the left-hand side equals $1$
   while the inclusion-exclusion sum over $\mathcal{P}_{(1, k)}$ equals $0$.
3. **Corollary  (`main.tex:413–416`)**:
   `erratum_upperBoundCalculation_counterexample` and
   `erratum_upperBoundCalculation_eq_eps_counterexample` show at $n = 16$ (where every logarithm
   and denominator is strictly positive) that the stated second inequality fails for
   $\varepsilon = 1/4, \varepsilon' = 1/2$ ($456{,}976 > 4{,}096$) and for every $\varepsilon > 0$
   when $\varepsilon' = \varepsilon$; `erratum_wigert_upper_not_all_n` similarly shows that
   Wigert's divisor bound at $\varepsilon = 1/10$ fails at $n = 16$.
4. **Lemma  (`main.tex:489–491`)**: `erratum_2k9case_literal_zero` and
   `erratum_2k9case_literal_not_isLittleO` show that with the printed target interval $[2^k]$
   instead of $[2^k \cdot 3^2]$, $|\mathcal{T}(2^{\lfloor k/2 \rfloor} \cdot 3, [2^k])| = 0$ for
   all $k \in \mathbb{N}$ and is not $\omega(2^{0.79 k})$.
5. **Lemma  (`main.tex:553–556`)**:
   `erratum_lowerBoundCalculation_false_for_two` refutes every $c \ge 2$ directly via
   `card_tilings_le_two_mul_sq`, and `erratum_lowerBoundCalculation_false_of_one_lt` proves the
   sharp refutation for every $c > 1$ via `orderedFactorization_mul_prime_le` and
   `card_tilings_oddPrimeSqProd_le` (matching `lemma_lowerBoundCalculation` for $c \le 1$).
6. **Non-vacuity witnesses**: `witness_tilings_twelve`, `witness_partialOrder_36`,
   `witness_dDim_box`, and `witness_tile_noncontiguous_tiling`.
-/

public section

open scoped Pointwise BigOperators

namespace Papers.arxiv_2303_06717

/-! ### 1. Five Verified Source Discrepancies (`arXiv:2303.06717v1`) -/

/-! #### Erratum 1: Recursive rift index (`main.tex:178`) -/

private lemma exampleA_firstSegment : firstSegment {1, 2, 5, 6, 9, 10} 12 = {1, 2} := by
  rw [firstSegment_def, interval_def]; decide

private lemma exampleA_firstRift : firstRift {1, 2, 5, 6, 9, 10} 12 = {3, 4} := by
  rw [firstRift_def, exampleA_firstSegment, interval_def]; decide

private lemma exampleA_segment_two : segment {1, 2, 5, 6, 9, 10} 12 2 = {5, 6} := by
  rw [segment_succ_succ, rift_one, exampleA_firstRift, interval_def]
  split_ifs with h
  · have hmax : ({3, 4} : Finset ℤ).max' h = 4 := by rw [Finset.max'_eq_iff]; decide
    simp only [hmax]; decide
  · exact absurd (by decide) h

private lemma exampleA_rift_two : rift {1, 2, 5, 6, 9, 10} 12 2 = {7, 8} := by
  rw [rift_succ_succ, exampleA_segment_two, interval_def]
  split_ifs with h
  · have hmax : ({5, 6} : Finset ℤ).max' h = 6 := by rw [Finset.max'_eq_iff]; decide
    simp only [hmax]; decide
  · exact absurd (by decide) h

private lemma exampleA_segment_three : segment {1, 2, 5, 6, 9, 10} 12 3 = {9, 10} := by
  rw [segment_succ_succ, exampleA_rift_two, interval_def]
  split_ifs with h
  · have hmax : ({7, 8} : Finset ℤ).max' h = 8 := by rw [Finset.max'_eq_iff]; decide
    simp only [hmax]; decide
  · exact absurd (by decide) h

/-- Counterexample to the literal recursive rift formula at `main.tex:178`: on the paper's own
running example $A = \{1, 2, 5, 6, 9, 10\}$, $B = \{0, 2\}$, $C = [12]$ (`main.tex:183`), using
$\bigcup_{k=1}^{i-1} s_k$ at $i = 2$ yields $\max r_1 = 4$ and $\min(A \setminus s_1) = 5$, so
the printed set is empty, whereas replacing $i - 1$ by $i$ gives the intended second rift
$r_2 = \{7, 8\}$. -/
theorem erratum_rift_index_counterexample :
    let A : Finset ℤ := {1, 2, 5, 6, 9, 10}
    let B : Finset ℤ := {0, 2}
    (A, B) ∈ tilings 6 (interval 12) ∧
    ∃ (hr₁ : (rift A 12 1).Nonempty)
      (hrem₁ : (A \ (Finset.Icc 1 (2 - 1)).biUnion (segment A 12)).Nonempty)
      (hrem₂ : (A \ (Finset.Icc 1 2).biUnion (segment A 12)).Nonempty),
      (interval 12 \ A).filter (fun x ↦
        (rift A 12 1).max' hr₁ < x ∧
        x < (A \ (Finset.Icc 1 (2 - 1)).biUnion (segment A 12)).min' hrem₁) = ∅ ∧
      (interval 12 \ A).filter (fun x ↦
        (rift A 12 1).max' hr₁ < x ∧
        x < (A \ (Finset.Icc 1 2).biUnion (segment A 12)).min' hrem₂) = {7, 8} ∧
      rift A 12 2 = {7, 8} ∧
      (rift A 12 2).Nonempty := by
  dsimp only
  set A : Finset ℤ := {1, 2, 5, 6, 9, 10}
  have hmem : (A, ({0, 2} : Finset ℤ)) ∈ tilings 6 (interval 12) := by
    rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
  have hr₁_eq : rift A 12 1 = {3, 4} := by rw [rift_one, exampleA_firstRift]
  have hr₁ : (rift A 12 1).Nonempty := by rw [hr₁_eq]; decide
  have hmax1 : (rift A 12 1).max' hr₁ = 4 := by rw [Finset.max'_eq_iff, hr₁_eq]; decide
  have hrem₁_eq : A \ (Finset.Icc 1 (2 - 1)).biUnion (segment A 12) = {5, 6, 9, 10} := by
    rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.singleton_biUnion, segment_one,
      exampleA_firstSegment]
    decide
  have hrem₁ : (A \ (Finset.Icc 1 (2 - 1)).biUnion (segment A 12)).Nonempty := by
    rw [hrem₁_eq]; decide
  have hmin1 : (A \ (Finset.Icc 1 (2 - 1)).biUnion (segment A 12)).min' hrem₁ = 5 := by
    rw [Finset.min'_eq_iff, hrem₁_eq]; decide
  have hrem₂_eq : A \ (Finset.Icc 1 2).biUnion (segment A 12) = {9, 10} := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.biUnion_insert, Finset.singleton_biUnion,
      segment_one, exampleA_firstSegment, exampleA_segment_two]
    decide
  have hrem₂ : (A \ (Finset.Icc 1 2).biUnion (segment A 12)).Nonempty := by
    rw [hrem₂_eq]; decide
  have hmin2 : (A \ (Finset.Icc 1 2).biUnion (segment A 12)).min' hrem₂ = 9 := by
    rw [Finset.min'_eq_iff, hrem₂_eq]; decide
  refine ⟨hmem, hr₁, hrem₁, hrem₂, ?_, ?_, exampleA_rift_two, ?_⟩
  · rw [hmax1, hmin1, interval_def]; decide
  · rw [hmax1, hmin2, interval_def]; decide
  · rw [exampleA_rift_two]; decide

/-! #### Erratum 2: Lemma  at $n = 1$ (`main.tex:302–305`) -/

/-- Explicit evaluation of both sides of  (`main.tex:302–305`) at
$n = 1, \alpha = 1$: the left-hand side is $1$, while the right-hand sum is $0$ because $1$ has
no prime divisors ($\mathcal{P}_{(1, 1)} = \emptyset$). -/
theorem erratum_tightBound2_n_eq_one_eval :
    ((tilings 1 (interval 1)).card : ℤ) = 1 ∧
    (∑ k ∈ Finset.Icc 1 1, ∑ v ∈ primeProducts 1 k,
      (-1 : ℤ) ^ (k + 1) *
        (((tilings 1 (interval (1 / v))).card : ℤ) +
          ((tilings (1 / v) (interval (1 / v))).card : ℤ))) = 0 := by
  constructor
  · have h1 := card_tilings_prime_pow_choose Nat.prime_two (Nat.zero_le 0)
    simpa using congrArg (Nat.cast (R := ℤ)) h1
  · have hpp : primeProducts 1 1 = ∅ := by
      rw [primeProducts_def, Nat.primeFactors_one, Finset.image_eq_empty,
        Finset.powersetCard_eq_empty]
      simp
    simp [hpp]

/-- Counterexample to Lemma  (`main.tex:302–305`) without the hypothesis
$n \ge 2$: at $n = 1, \alpha = 1$, the two sides evaluate to $1$ and $0$ respectively. -/
theorem erratum_tightBound2_n_eq_one :
    ((tilings 1 (interval 1)).card : ℤ) ≠
      ∑ k ∈ Finset.Icc 1 1, ∑ v ∈ primeProducts 1 k,
        (-1 : ℤ) ^ (k + 1) *
          (((tilings 1 (interval (1 / v))).card : ℤ) +
            ((tilings (1 / v) (interval (1 / v))).card : ℤ)) := by
  obtain ⟨hlhs, hrhs⟩ := erratum_tightBound2_n_eq_one_eval
  rw [hlhs, hrhs]
  decide

/-! #### Erratum 3: Corollary  (`main.tex:413–416`) -/

private lemma sqrt_sixteen : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma logb_two_two : Real.logb 2 2 = 1 :=
  Real.logb_self_eq_one (by norm_num)

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, logb_two_two]; norm_num

private lemma logb_two_sixteen : Real.logb 2 16 = 4 := by
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow, logb_two_two]; norm_num

/-- Counterexample to Corollary  (`main.tex:413–416`) stated for
all $n$: at $n = 16$, $\varepsilon = 1/4$, $\varepsilon' = 1/2$, both iterated-logarithm
denominators are strictly positive ($\log_2 \log_2 \sqrt{16} = 1$ and $\log_2 \log_2 16 = 2$),
yet the middle expression evaluates to $26^4 = 456{,}976$ while the right-hand side evaluates to
$16^3 = 4{,}096$, reversing the stated strict inequality. -/
theorem erratum_upperBoundCalculation_counterexample :
    Real.logb 2 (Real.logb 2 (Real.sqrt 16)) = 1 ∧
    Real.logb 2 (Real.logb 2 16) = 2 ∧
    ((2 : ℝ) ^ ((1 + (1 / 4 : ℝ)) * Real.logb 2 16 /
        Real.logb 2 (Real.logb 2 (Real.sqrt 16))) -
      (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 16) /
        Real.logb 2 (Real.logb 2 (Real.sqrt 16)) + 1) + 2) ^ Real.logb 2 16 = 456976 ∧
    (16 : ℝ) ^ ((1 + (1 / 2 : ℝ)) * Real.logb 2 16 /
        Real.logb 2 (Real.logb 2 16)) = 4096 ∧
    ¬ (((2 : ℝ) ^ ((1 + (1 / 4 : ℝ)) * Real.logb 2 16 /
        Real.logb 2 (Real.logb 2 (Real.sqrt 16))) -
      (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 16) /
        Real.logb 2 (Real.logb 2 (Real.sqrt 16)) + 1) + 2) ^ Real.logb 2 16 <
      (16 : ℝ) ^ ((1 + (1 / 2 : ℝ)) * Real.logb 2 16 /
        Real.logb 2 (Real.logb 2 16))) := by
  have hd1 : Real.logb 2 (Real.logb 2 (Real.sqrt 16)) = 1 := by
    rw [sqrt_sixteen, logb_two_four, logb_two_two]
  have hd2 : Real.logb 2 (Real.logb 2 16) = 2 := by
    rw [logb_two_sixteen, logb_two_four]
  have hlhs :
      ((2 : ℝ) ^ ((1 + (1 / 4 : ℝ)) * Real.logb 2 16 /
          Real.logb 2 (Real.logb 2 (Real.sqrt 16))) -
        (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 16) /
          Real.logb 2 (Real.logb 2 (Real.sqrt 16)) + 1) + 2) ^ Real.logb 2 16 = 456976 := by
    rw [hd1, sqrt_sixteen, logb_two_four, logb_two_sixteen]
    norm_num
  have hrhs :
      (16 : ℝ) ^ ((1 + (1 / 2 : ℝ)) * Real.logb 2 16 /
          Real.logb 2 (Real.logb 2 16)) = 4096 := by
    rw [hd2, logb_two_sixteen]
    norm_num
  refine ⟨hd1, hd2, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- At $n = 16$ with $\varepsilon' = \varepsilon$, the second inequality of Corollary
 (`main.tex:413–416`) fails for every $\varepsilon > 0$. -/
theorem erratum_upperBoundCalculation_eq_eps_counterexample {ε : ℝ} (hε : 0 < ε) :
    ¬ (((2 : ℝ) ^ ((1 + ε) * Real.logb 2 16 /
        Real.logb 2 (Real.logb 2 (Real.sqrt 16))) -
      (2 : ℝ) ^ (Real.logb 2 (Real.sqrt 16) /
        Real.logb 2 (Real.logb 2 (Real.sqrt 16)) + 1) + 2) ^ Real.logb 2 16 <
      (16 : ℝ) ^ ((1 + ε) * Real.logb 2 16 /
        Real.logb 2 (Real.logb 2 16))) := by
  have hd1 : Real.logb 2 (Real.logb 2 (Real.sqrt 16)) = 1 := by
    rw [sqrt_sixteen, logb_two_four, logb_two_two]
  have hd2 : Real.logb 2 (Real.logb 2 16) = 2 := by
    rw [logb_two_sixteen, logb_two_four]
  rw [hd1, hd2, sqrt_sixteen, logb_two_four, logb_two_sixteen]
  set u : ℝ := (2 : ℝ) ^ (2 * (1 + ε))
  have hu : 4 < u := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ (2 * (1 + ε)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hsq : (2 : ℝ) ^ ((1 + ε) * 4 / 1) = u ^ 2 := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h16 : (16 : ℝ) ^ ((1 + ε) * 4 / 2) = u ^ (4 : ℝ) := by
    dsimp only [u]
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hconst : (2 : ℝ) ^ ((2 : ℝ) / 1 + 1) = 8 := by norm_num
  rw [hsq, h16, hconst]
  have hbase_le : u ≤ u ^ 2 - 8 + 2 := by nlinarith
  have hpow : u ^ (4 : ℝ) ≤ (u ^ 2 - 8 + 2) ^ (4 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hbase_le (by norm_num)
  linarith

/-- Witness that Wigert's upper bound (`main.tex:409`) holds only for sufficiently large $n$:
at $n = 16$ and $\varepsilon = 1/10$, $\sigma_0(16) = 5 > 2^{11/5} =
2^{(1 + 1/10)\log_2 16 / \log_2 \log_2 16}$. -/
theorem erratum_wigert_upper_not_all_n :
    ¬ ((ArithmeticFunction.sigma 0 16 : ℝ) <
      (2 : ℝ) ^ ((1 + (1 / 10 : ℝ)) * Real.logb 2 (16 : ℝ) /
        Real.logb 2 (Real.logb 2 (16 : ℝ)))) := by
  have hsig : ArithmeticFunction.sigma 0 16 = 5 := by
    rw [ArithmeticFunction.sigma_zero_apply]; decide
  rw [hsig, logb_two_sixteen, logb_two_four]
  norm_num
  by_contra hlt
  push Not at hlt
  have hpow : (5 : ℝ) ^ (5 : ℕ) < ((2 : ℝ) ^ (11 / 5 : ℝ)) ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (11 / 5 : ℝ)), ← Real.rpow_mul (by norm_num)] at hpow
  norm_num at hpow

/-! #### Erratum 4: Lemma  interval $[2^k]$ vs. $[2^k \cdot 3^2]$
(`main.tex:489–491`) -/

/-- Under the literal target interval $[2^k]$ printed in Lemma
(`main.tex:489–491`), $3 \mid 2^{\lfloor k/2 \rfloor} \cdot 3$ does not divide $2^k$, so the set
of valid tilings is empty for every $k \in \mathbb{N}$. -/
theorem erratum_2k9case_literal_zero (k : ℕ) :
    (tilings (2 ^ (k / 2) * 3) (interval (2 ^ k))).card = 0 := by
  have hndvd : ¬ 2 ^ (k / 2) * 3 ∣ (interval (2 ^ k)).card := by
    rw [card_interval]
    intro h
    have h3 : 3 ∣ 2 ^ k := dvd_trans (dvd_mul_left 3 (2 ^ (k / 2))) h
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
    omega
  rw [tilings_eq_empty_of_not_dvd hndvd, Finset.card_empty]

/-- Refutation of the literal asymptotic claim in Lemma  (`main.tex:489–491`)
with target interval $[2^k]$: an identically zero sequence is not $\omega(2^{0.79 k})$. -/
theorem erratum_2k9case_literal_not_isLittleO :
    ¬ Asymptotics.IsLittleO Filter.atTop
        (fun k : ℕ ↦ (2 : ℝ) ^ ((0.79 : ℝ) * (k : ℝ)))
        (fun k : ℕ ↦ ((tilings (2 ^ (k / 2) * 3) (interval (2 ^ k))).card : ℝ)) := by
  intro ho
  obtain ⟨k, hk⟩ := (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1)).exists
  rw [erratum_2k9case_literal_zero k, Nat.cast_zero, norm_zero, mul_zero,
    Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)] at hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((0.79 : ℝ) * (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-! #### Erratum 5: Lemma  is false for every $c > 1$
(`main.tex:553–556`) -/

/-- Direct refutation of Lemma  (`main.tex:553–556`) for every
$c \ge 2$ via the universal quadratic bound `card_tilings_le_two_mul_sq`. -/
theorem erratum_lowerBoundCalculation_false_for_two {c : ℝ} (hc : 2 ≤ c) :
    ¬ ∃ m : ℕ, 0 < m ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun k : ℕ ↦ (2 : ℝ) ^ (c * (k : ℝ)))
        (fun k : ℕ ↦
          ((tilings (2 ^ (k / 2) * oddPrimeProd m)
            (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ)) := by
  rintro ⟨m, _, ho⟩
  set P : ℝ := (oddPrimeSqProd m : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (oddPrimeSqProd_pos m)
  set ε : ℝ := 1 / (4 * P ^ 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨k, hk⟩ := (Asymptotics.isLittleO_iff.mp ho hε_pos).exists
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hk
  have hcard : ((tilings (2 ^ (k / 2) * oddPrimeProd m)
      (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ) ≤
      2 * P ^ 2 * (2 : ℝ) ^ (2 * k) := by
    have hnat := card_tilings_le_two_mul_sq
      (2 ^ (k / 2) * oddPrimeProd m) (2 ^ k * oddPrimeSqProd m)
    have hcast : ((tilings (2 ^ (k / 2) * oddPrimeProd m)
        (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ) ≤
        2 * ((2 : ℝ) ^ k * P) ^ 2 := by
      dsimp only [P]; exact_mod_cast hnat
    calc ((tilings (2 ^ (k / 2) * oddPrimeProd m)
          (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ)
        ≤ 2 * ((2 : ℝ) ^ k * P) ^ 2 := hcast
      _ = 2 * P ^ 2 * ((2 : ℝ) ^ k) ^ 2 := by ring
      _ = 2 * P ^ 2 * (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have h2ck : (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (c * (k : ℝ)) := by
    calc (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (c * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hsimp : ε * (2 * P ^ 2 * (2 : ℝ) ^ (2 * k)) = (1 / 2) * (2 : ℝ) ^ (2 * k) := by
    dsimp only [ε]; field_simp; ring
  have hle : (2 : ℝ) ^ (2 * k) ≤ (1 / 2) * (2 : ℝ) ^ (2 * k) := by
    calc (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (c * (k : ℝ)) := h2ck
      _ ≤ ε * ((tilings (2 ^ (k / 2) * oddPrimeProd m)
            (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ) := hk
      _ ≤ ε * (2 * P ^ 2 * (2 : ℝ) ^ (2 * k)) := mul_le_mul_of_nonneg_left hcard hε_pos.le
      _ = (1 / 2) * (2 : ℝ) ^ (2 * k) := hsimp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  linarith

private lemma sum_ordFactCount_add_pred_le {x N : ℕ} (hx : 0 < x) (hbo : bigOmega x ≤ N) :
    (∑ r ∈ Finset.Icc 1 N, ordFactCount r x) +
      (∑ r ∈ Finset.Icc 1 N, ordFactCount (r - 1) x) ≤
      2 * ArithmeticFunction.orderedFactorization x := by
  have h1 : ∑ r ∈ Finset.Icc 1 N, ordFactCount r x ≤
      ArithmeticFunction.orderedFactorization x := by
    rw [← sum_ordFactCount_eq_orderedFactorization hx hbo]
    exact Finset.sum_le_sum_of_subset fun r hr ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega)
  have h2 : ∑ r ∈ Finset.Icc 1 N, ordFactCount (r - 1) x ≤
      ArithmeticFunction.orderedFactorization x := by
    have hbij : ∑ r ∈ Finset.Icc 1 N, ordFactCount (r - 1) x =
        ∑ j ∈ Finset.range N, ordFactCount j x :=
      Finset.sum_bij (fun r _ ↦ r - 1)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun _ hr₁ _ hr₂ h ↦ by
          have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
          by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← sum_ordFactCount_eq_orderedFactorization hx hbo]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))
  omega

/-- Prime-multiplication upper bound for Kalmár's ordered-factorization function: for any prime
$p$ and any $x > 0$, $H(px) \le 2 \Omega(px) H(x)$. -/
theorem orderedFactorization_mul_prime_le {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    ArithmeticFunction.orderedFactorization (p * x) ≤
      2 * bigOmega (p * x) * ArithmeticFunction.orderedFactorization x := by
  set N := bigOmega (p * x)
  have hpx_pos : 0 < p * x := Nat.mul_pos hp.pos hx
  have hpx_gt1 : 1 < p * x := by nlinarith [hp.one_lt]
  have hbo : bigOmega x ≤ N := by
    dsimp only [N]
    rw [bigOmega_mul hp.ne_zero (Nat.ne_of_gt hx), bigOmega_prime hp]; omega
  have hsum_px : ArithmeticFunction.orderedFactorization (p * x) =
      ∑ r ∈ Finset.Icc 1 N, ordFactCount r (p * x) := by
    rw [← sum_ordFactCount_eq_orderedFactorization hpx_pos le_rfl]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ordFactCount_zero_of_one_lt hpx_gt1, zero_add]
  have hterm : ∀ r ∈ Finset.Icc 1 N,
      ordFactCount r (p * x) ≤ N * (ordFactCount r x + ordFactCount (r - 1) x) := by
    intro r hr
    obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
    set e := x.factorization p
    have hmul : (e + 1) * ordFactCount r (p * x) ≤
        (e + 1) * (r * (ordFactCount r x + ordFactCount (r - 1) x)) := by
      rw [ordFactCount_mul_prime hp hx hr1]
      have h1 : e + r ≤ (e + 1) * r := by nlinarith
      have h2 : r ≤ (e + 1) * r := by nlinarith
      calc (e + r) * ordFactCount r x + r * ordFactCount (r - 1) x
          ≤ (e + 1) * r * ordFactCount r x + (e + 1) * r * ordFactCount (r - 1) x :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
        _ = (e + 1) * (r * (ordFactCount r x + ordFactCount (r - 1) x)) := by ring
    exact (Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos e)).trans (Nat.mul_le_mul_right _ hrN)
  calc ArithmeticFunction.orderedFactorization (p * x)
      = ∑ r ∈ Finset.Icc 1 N, ordFactCount r (p * x) := hsum_px
    _ ≤ ∑ r ∈ Finset.Icc 1 N, N * (ordFactCount r x + ordFactCount (r - 1) x) :=
          Finset.sum_le_sum hterm
    _ = N * ((∑ r ∈ Finset.Icc 1 N, ordFactCount r x) +
          ∑ r ∈ Finset.Icc 1 N, ordFactCount (r - 1) x) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ N * (2 * ArithmeticFunction.orderedFactorization x) :=
          Nat.mul_le_mul_left N (sum_ordFactCount_add_pred_le hx hbo)
    _ = 2 * N * ArithmeticFunction.orderedFactorization x := by ring

/-- Upper bound on $|\mathcal{T}(a, [ab])|$ in terms of Kalmár's function: for all $a, b > 0$,
$|\mathcal{T}(a, [ab])| \le 4 H(a) H(b)$. -/
theorem card_tilings_le_four_mul_orderedFactorization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (tilings a (interval (a * b))).card ≤
      4 * ArithmeticFunction.orderedFactorization a *
        ArithmeticFunction.orderedFactorization b := by
  set N := a * b + 1
  have hsum_F : ∀ {x : ℕ}, 0 < x → bigOmega x ≤ N →
      ∑ r ∈ Finset.Icc 1 N, ordFactSum r x ≤ 2 * ArithmeticFunction.orderedFactorization x := by
    intro x hx hbo
    have hexp : ∑ r ∈ Finset.Icc 1 N, ordFactSum r x =
        (∑ r ∈ Finset.Icc 1 N, ordFactCount r x) +
        ∑ r ∈ Finset.Icc 1 N, ordFactCount (r - 1) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [ordFactSum_def, ite_eq_right_of_eq_false _ _ (eq_false hr0)]
    rw [hexp]; exact sum_ordFactCount_add_pred_le hx hbo
  have hbo_a : bigOmega a ≤ N := by
    have := bigOmega_le_self (n := a); have := Nat.le_mul_of_pos_right a hb; omega
  have hbo_b : bigOmega b ≤ N := by
    have := bigOmega_le_self (n := b); have := Nat.le_mul_of_pos_left b ha; omega
  calc (tilings a (interval (a * b))).card
      = ∑ r ∈ Finset.Icc 1 N, ordFactSum r a * ordFactSum r b :=
          card_tilings_eq_sum_ordFactSum ha hb
    _ ≤ ∑ r ∈ Finset.Icc 1 N, ordFactSum r a * (∑ j ∈ Finset.Icc 1 N, ordFactSum j b) :=
          Finset.sum_le_sum fun r hr ↦ Nat.mul_le_mul_left _
            (Finset.single_le_sum (f := fun j ↦ ordFactSum j b) (fun _ _ ↦ Nat.zero_le _) hr)
    _ = (∑ r ∈ Finset.Icc 1 N, ordFactSum r a) * (∑ r ∈ Finset.Icc 1 N, ordFactSum r b) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * ArithmeticFunction.orderedFactorization a) *
          (2 * ArithmeticFunction.orderedFactorization b) :=
          Nat.mul_le_mul (hsum_F ha hbo_a) (hsum_F hb hbo_b)
    _ = 4 * ArithmeticFunction.orderedFactorization a *
          ArithmeticFunction.orderedFactorization b := by ring

private lemma bigOmega_two_pow (s : ℕ) : bigOmega (2 ^ s) = s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', bigOmega_mul (by decide) (pow_ne_zero s (by decide)),
      bigOmega_prime Nat.prime_two, ih]
    omega

private lemma bigOmega_oddPrimeProd_succ (d : ℕ) : bigOmega (oddPrimeProd (d + 1)) = d := by
  induction d with
  | zero => simp [oddPrimeProd_one]
  | succ d ih =>
    rw [oddPrimeProd_step (by omega), show d + 1 + 1 - 1 = d + 1 by omega,
      bigOmega_mul (Nat.prime_nth_prime (d + 1)).ne_zero (Nat.ne_of_gt (oddPrimeProd_pos _)),
      bigOmega_prime (Nat.prime_nth_prime (d + 1)), ih]
    omega

private lemma orderedFactorization_two_pow_mul_oddPrimeProd_le (s d : ℕ) :
    ArithmeticFunction.orderedFactorization (2 ^ s * oddPrimeProd (d + 1)) ≤
      (2 * (s + d)) ^ d * 2 ^ s := by
  induction d with
  | zero =>
    simp only [Nat.zero_add, oddPrimeProd_one, mul_one, pow_zero, one_mul]
    cases s with
    | zero => simp
    | succ s' =>
      rw [ArithmeticFunction.orderedFactorization_prime_pow Nat.prime_two (Nat.succ_pos s'),
        Nat.succ_sub_one]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s')
  | succ d ih =>
    set p := Nat.nth Nat.Prime (d + 1)
    have hp : p.Prime := Nat.prime_nth_prime (d + 1)
    have hx_pos : 0 < 2 ^ s * oddPrimeProd (d + 1) :=
      Nat.mul_pos (pow_pos (by norm_num) s) (oddPrimeProd_pos (d + 1))
    have hstep : 2 ^ s * oddPrimeProd (d + 2) = p * (2 ^ s * oddPrimeProd (d + 1)) := by
      rw [oddPrimeProd_step (by omega), show d + 2 - 1 = d + 1 by omega]; ring
    have hbo : bigOmega (p * (2 ^ s * oddPrimeProd (d + 1))) = s + (d + 1) := by
      rw [← hstep, bigOmega_mul (pow_ne_zero s (by decide)) (Nat.ne_of_gt (oddPrimeProd_pos _)),
        bigOmega_two_pow, bigOmega_oddPrimeProd_succ]
    rw [hstep]
    calc ArithmeticFunction.orderedFactorization (p * (2 ^ s * oddPrimeProd (d + 1)))
        ≤ 2 * bigOmega (p * (2 ^ s * oddPrimeProd (d + 1))) *
            ArithmeticFunction.orderedFactorization (2 ^ s * oddPrimeProd (d + 1)) :=
          orderedFactorization_mul_prime_le hp hx_pos
      _ = 2 * (s + (d + 1)) *
            ArithmeticFunction.orderedFactorization (2 ^ s * oddPrimeProd (d + 1)) := by rw [hbo]
      _ ≤ 2 * (s + (d + 1)) * ((2 * (s + d)) ^ d * 2 ^ s) := Nat.mul_le_mul_left _ ih
      _ ≤ 2 * (s + (d + 1)) * ((2 * (s + (d + 1))) ^ d * 2 ^ s) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d))
      _ = (2 * (s + (d + 1))) ^ (d + 1) * 2 ^ s := by rw [pow_succ']; ring

private lemma oddPrimeProd_mul_self (m : ℕ) :
    oddPrimeProd m * oddPrimeProd m = oddPrimeSqProd m := by
  rw [oddPrimeProd_def, oddPrimeSqProd_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (sq _).symm

/-- Polynomial-times-$2^k$ upper bound for the family in Lemma :
for every fixed $m \ge 1$ and all $k \in \mathbb{N}$,
$$|\mathcal{T}(2^{\lfloor k/2 \rfloor} \prod_{i=2}^m p_i, [2^k \prod_{i=2}^m p_i^2])|
  \le 4 (2 (k + m - 1))^{2(m - 1)} \cdot 2^k.$$ -/
theorem card_tilings_oddPrimeSqProd_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (tilings (2 ^ (k / 2) * oddPrimeProd m) (interval (2 ^ k * oddPrimeSqProd m))).card ≤
      4 * (2 * (k + (m - 1))) ^ (2 * (m - 1)) * 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set a := 2 ^ (k / 2) * oddPrimeProd (d + 1)
  set b := 2 ^ (k - k / 2) * oddPrimeProd (d + 1)
  have ha : 0 < a := Nat.mul_pos (pow_pos (by norm_num) _) (oddPrimeProd_pos _)
  have hb : 0 < b := Nat.mul_pos (pow_pos (by norm_num) _) (oddPrimeProd_pos _)
  have hab : a * b = 2 ^ k * oddPrimeSqProd (d + 1) := by
    calc a * b = (2 ^ (k / 2) * 2 ^ (k - k / 2)) *
            (oddPrimeProd (d + 1) * oddPrimeProd (d + 1)) := by ring
      _ = 2 ^ (k / 2 + (k - k / 2)) * oddPrimeSqProd (d + 1) := by
            rw [← pow_add, oddPrimeProd_mul_self]
      _ = 2 ^ k * oddPrimeSqProd (d + 1) := by rw [Nat.add_sub_of_le (Nat.div_le_self k 2)]
  have hfa : ArithmeticFunction.orderedFactorization a ≤ (2 * (k + d)) ^ d * 2 ^ (k / 2) :=
    (orderedFactorization_two_pow_mul_oddPrimeProd_le (k / 2) d).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d))
  have hfb : ArithmeticFunction.orderedFactorization b ≤ (2 * (k + d)) ^ d * 2 ^ (k - k / 2) :=
    (orderedFactorization_two_pow_mul_oddPrimeProd_le (k - k / 2) d).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d))
  rw [← hab]
  calc (tilings a (interval (a * b))).card
      ≤ 4 * ArithmeticFunction.orderedFactorization a *
          ArithmeticFunction.orderedFactorization b :=
        card_tilings_le_four_mul_orderedFactorization ha hb
    _ ≤ 4 * ((2 * (k + d)) ^ d * 2 ^ (k / 2)) * ((2 * (k + d)) ^ d * 2 ^ (k - k / 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hfa) hfb
    _ = 4 * ((2 * (k + d)) ^ d * (2 * (k + d)) ^ d) * (2 ^ (k / 2) * 2 ^ (k - k / 2)) := by ring
    _ = 4 * (2 * (k + d)) ^ (2 * d) * 2 ^ k := by
        rw [← pow_add, ← two_mul, ← pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]

/-- Sharp refutation of Lemma  (`main.tex:553–556`) for every
$c > 1$: for every fixed $m \ge 1$, the tiling count is bounded by
$O_m(k^{2(m-1)} \cdot 2^k) = o(2^{ck})$ as $k \to \infty$, complementing the repaired
`lemma_lowerBoundCalculation` which holds for all $c \le 1$. -/
theorem erratum_lowerBoundCalculation_false_of_one_lt {c : ℝ} (hc : 1 < c) :
    ¬ ∃ m : ℕ, 0 < m ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun k : ℕ ↦ (2 : ℝ) ^ (c * (k : ℝ)))
        (fun k : ℕ ↦
          ((tilings (2 ^ (k / 2) * oddPrimeProd m)
            (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ)) := by
  rintro ⟨m, hm, ho⟩
  set d := m - 1
  set r : ℝ := (2 : ℝ) ^ (c - 1)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  set C : ℝ := 4 * (4 : ℝ) ^ (2 * d)
  have hC_pos : 0 < C := by positivity
  have h1 := Filter.eventually_ge_atTop (max 1 d)
  have h2 := Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1)
  have h3 := (tendsto_pow_const_div_const_pow_of_one_lt (2 * d) hr).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / C))
  obtain ⟨k, ⟨hk_ge, hko⟩, hkr⟩ := ((h1.and h2).and h3).exists
  have hkd : d ≤ k := le_trans (le_max_right 1 d) hk_ge
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hko
  have hbound_nat : (tilings (2 ^ (k / 2) * oddPrimeProd m)
      (interval (2 ^ k * oddPrimeSqProd m))).card ≤
      4 * 4 ^ (2 * d) * k ^ (2 * d) * 2 ^ k := by
    calc (tilings (2 ^ (k / 2) * oddPrimeProd m)
          (interval (2 ^ k * oddPrimeSqProd m))).card
        ≤ 4 * (2 * (k + d)) ^ (2 * d) * 2 ^ k := card_tilings_oddPrimeSqProd_le hm k
      _ ≤ 4 * (4 * k) ^ (2 * d) * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
            (Nat.pow_le_pow_left (by omega) (2 * d)))
      _ = 4 * 4 ^ (2 * d) * k ^ (2 * d) * 2 ^ k := by rw [mul_pow]; ring
  have hbound_r : ((tilings (2 ^ (k / 2) * oddPrimeProd m)
      (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ) ≤
      C * (k : ℝ) ^ (2 * d) * (2 : ℝ) ^ k := by
    dsimp only [C]; exact_mod_cast hbound_nat
  have hrk_pos : 0 < r ^ k := pow_pos (by linarith) k
  have hlt_rk : C * (k : ℝ) ^ (2 * d) < r ^ k := by
    have hmul := mul_lt_mul_of_pos_right hkr (mul_pos hC_pos hrk_pos)
    have hlhs : (k : ℝ) ^ (2 * d) / r ^ k * (C * r ^ k) = C * (k : ℝ) ^ (2 * d) := by
      field_simp
    have hrhs : 1 / C * (C * r ^ k) = r ^ k := by field_simp
    linarith
  have h2ck_eq : (2 : ℝ) ^ (c * (k : ℝ)) = r ^ k * (2 : ℝ) ^ k := by
    calc (2 : ℝ) ^ (c * (k : ℝ)) = (2 : ℝ) ^ ((c - 1) * (k : ℝ) + (k : ℝ)) := by
          congr 1; ring
      _ = (2 : ℝ) ^ ((c - 1) * (k : ℝ)) * (2 : ℝ) ^ (k : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = r ^ k * (2 : ℝ) ^ k := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  have hstrict : C * (k : ℝ) ^ (2 * d) * (2 : ℝ) ^ k < (2 : ℝ) ^ (c * (k : ℝ)) := by
    rw [h2ck_eq]
    exact mul_lt_mul_of_pos_right hlt_rk (by positivity)
  linarith

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Running-example witness (`main.tex:183`): $A = \{1, 2, 5, 6, 9, 10\}$, $B = \{0, 2\}$ is a
valid canonical tiling in $\mathcal{T}(6, [12])$ with $k_s = 2$, $k_r = 2$, $s_1 = \{1, 2\}$,
$r_1 = \{3, 4\}$, $s_2 = \{5, 6\}$, $r_2 = \{7, 8\}$, and $s_3 = \{9, 10\}$. -/
theorem witness_tilings_twelve :
    let A : Finset ℤ := {1, 2, 5, 6, 9, 10}
    let B : Finset ℤ := {0, 2}
    (A, B) ∈ tilings 6 (interval 12) ∧
    firstSegSize A 12 = 2 ∧
    firstRiftSize A 12 = 2 ∧
    firstSegment A 12 = {1, 2} ∧
    firstRift A 12 = {3, 4} ∧
    segment A 12 2 = {5, 6} ∧
    rift A 12 2 = {7, 8} ∧
    segment A 12 3 = {9, 10} := by
  dsimp only
  refine ⟨?_, ?_, ?_, exampleA_firstSegment, exampleA_firstRift,
    exampleA_segment_two, exampleA_rift_two, exampleA_segment_three⟩
  · rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
  · rw [firstSegSize_def, exampleA_firstSegment]; decide
  · rw [firstRiftSize_def, exampleA_firstRift]; decide

/-- Joint intended-domain witness for `lemma_partialOrder`: at $\alpha = 6$, $n = 36$, $p = 2$,
all hypotheses of  hold ($2 v_q(6) \le v_q(36)$ for every $q$), yielding
$|\mathcal{T}(3, [36])| < |\mathcal{T}(6, [36])|$. -/
theorem witness_partialOrder_36 :
    (tilings 3 (interval 36)).card < (tilings 6 (interval 36)).card := by
  have hval : ∀ q : ℕ, 2 * (6 : ℕ).factorization q ≤ (36 : ℕ).factorization q := fun q ↦ by
    rw [show (36 : ℕ) = 6 * 6 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply]
    omega
  simpa using lemma_partialOrder (α := 6) (n := 36) (p := 2)
    (by decide) (by decide) hval Nat.prime_two (by decide)

/-- Joint intended-domain witness for `lemma_dDim`: on $d = 2$, $C = [4] \times [6]$, and
$\alpha = (2, 2)$, $|\mathcal{T}((2, 2), [4] \times [6])| = 4$ and the product tiling
$(\{1, 2\} \times \{1, 4\},\, \{0, 2\} \times \{0, 1, 2\})$ lies in
$\mathcal{T}((2, 2), [4] \times [6])$. -/
theorem witness_dDim_box :
    (projTilings (![2, 2] : Fin 2 → ℕ) (box (![4, 6] : Fin 2 → ℕ))).card = 4 ∧
    (Fintype.piFinset (![{1, 2}, {1, 4}] : Fin 2 → Finset ℤ),
      Fintype.piFinset (![{0, 2}, {0, 1, 2}] : Fin 2 → Finset ℤ)) ∈
      projTilings (![2, 2] : Fin 2 → ℕ) (box (![4, 6] : Fin 2 → ℕ)) := by
  have hd := lemma_dDim (d := 2) (by decide)
    (α := (![2, 2] : Fin 2 → ℕ)) (n := (![4, 6] : Fin 2 → ℕ)) (by decide) (by decide)
  constructor
  · rw [hd.1, Fin.prod_univ_two]
    have h4 : (tilings 2 (interval 4)).card = 2 := by
      have h := card_tilings_prime_pow_choose Nat.prime_two (k := 2) (a := 1) (by decide)
      norm_num at h
      exact h
    change (tilings 2 (interval 4)).card * (tilings 2 (interval 6)).card = 4
    rw [h4, card_tilings_two_interval_six]
  · rw [hd.2.1]
    refine ⟨![{1, 2}, {1, 4}], ![{0, 2}, {0, 1, 2}], rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · change (({1, 2} : Finset ℤ), ({0, 2} : Finset ℤ)) ∈ tilings 2 (interval 4)
      rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
    · change (({1, 4} : Finset ℤ), ({0, 1, 2} : Finset ℤ)) ∈ tilings 2 (interval 6)
      rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide

/-- Joint intended-domain witness for tiling a genuinely non-contiguous tile of $[12]$:
$A = \{1, 2, 5, 6, 9, 10\}$ is a non-contiguous tile in $\mathcal{T}(6, [12])$, admits the unique
size-$2$ canonical tiling $(\{1, 2\}, \{0, 4, 8\}) \in \mathcal{T}(2, A)$, and strictly satisfies
$|\mathcal{T}(2, A)| = 1 < 2 = |\mathcal{T}(2, [|A|])|$. -/
theorem witness_tile_noncontiguous_tiling :
    let A : Finset ℤ := {1, 2, 5, 6, 9, 10}
    (A, ({0, 2} : Finset ℤ)) ∈ tilings 6 (interval 12) ∧
    (∀ m : ℕ, A ≠ interval m) ∧
    (({1, 2} : Finset ℤ), ({0, 4, 8} : Finset ℤ)) ∈ tilings 2 A ∧
    (tilings 2 A).card = 1 ∧
    (tilings 2 A).card < (tilings 2 (interval A.card)).card := by
  dsimp only
  set A : Finset ℤ := {1, 2, 5, 6, 9, 10}
  have hA_tile : (A, ({0, 2} : Finset ℤ)) ∈ tilings 6 (interval 12) := by
    rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff, interval_def]; decide
  have hnoncontig : ∀ m : ℕ, A ≠ interval m := by
    intro m heq
    have h10 : (10 : ℤ) ∈ interval m := heq ▸ (by decide : (10 : ℤ) ∈ A)
    have h3 : (3 : ℤ) ∈ interval m :=
      mem_interval.mpr ⟨by omega, by have := (mem_interval.mp h10).2; omega⟩
    rw [← heq] at h3
    exact (by decide : (3 : ℤ) ∉ A) h3
  have hT0 : (({1, 2} : Finset ℤ), ({0, 4, 8} : Finset ℤ)) ∈ tilings 2 A := by
    rw [mem_tilings (by decide), isValidTiling_iff, isCanonical_iff]; decide
  have hcard1 : (tilings 2 A).card = 1 := by
    have hset : tilings 2 A = {({1, 2}, {0, 4, 8})} := by
      ext ⟨X, Y⟩
      rw [Finset.mem_singleton]
      refine ⟨fun hp ↦ ?_, fun h ↦ by rw [h]; exact hT0⟩
      obtain ⟨hT, hcan, hXcard⟩ := (mem_tilings (by decide : 0 < 2)).mp hp
      have hXsub : X ⊆ A := subset_of_mem_tilings hp
      have h1X : (1 : ℤ) ∈ X := by
        have h1mem : (1 : ℤ) ∈ X + Y := hT.add_eq.symm ▸ (by decide : (1 : ℤ) ∈ A)
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp h1mem
        have hx1 : 1 ≤ x := by have := hXsub hx; fin_cases this <;> omega
        have hy0 : 0 ≤ y := hcan.nonneg hy
        have : x = 1 := by omega
        rwa [← this]
      have hcard_er : (X.erase 1).card = 1 := by rw [Finset.card_erase_of_mem h1X, hXcard]
      obtain ⟨x, hx_er⟩ := Finset.card_eq_one.mp hcard_er
      have hxX : x ∈ X := (Finset.mem_erase.mp (hx_er ▸ Finset.mem_singleton_self x)).2
      have hx_ne1 : x ≠ 1 := (Finset.mem_erase.mp (hx_er ▸ Finset.mem_singleton_self x)).1
      have hXeq : X = {1, x} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
        by_cases hz1 : z = 1
        · exact Or.inl hz1
        · exact Or.inr (Finset.mem_singleton.mp (hx_er ▸ Finset.mem_erase.mpr ⟨hz1, hz⟩))
      have h1Y_of_gt2 : 2 < x → (1 : ℤ) ∈ Y := fun hgt ↦ by
        have h2mem : (2 : ℤ) ∈ X + Y := hT.add_eq.symm ▸ (by decide : (2 : ℤ) ∈ A)
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h2mem
        have hb0 : 0 ≤ b := hcan.nonneg hb
        rw [hXeq] at ha
        rcases Finset.mem_insert.mp ha with rfl | hax
        · rwa [show b = 1 by omega] at hb
        · rw [Finset.mem_singleton.mp hax] at hab; omega
      have hxA : x ∈ A := hXsub hxX
      have hx_cases : x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 9 ∨ x = 10 := by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA; omega
      rcases hx_cases with rfl | rfl | rfl | rfl | rfl
      · exact Prod.ext hXeq
          (hT.right_unique_int ⟨1, h1X⟩ (hXeq.symm ▸ ((mem_tilings (by decide)).mp hT0).1))
      · have h9mem : (9 : ℤ) ∈ X + Y := hT.add_eq.symm ▸ (by decide : (9 : ℤ) ∈ A)
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h9mem
        rw [hXeq] at ha
        rcases Finset.mem_insert.mp ha with rfl | hax
        · have h8Y : (8 : ℤ) ∈ Y := by rwa [show b = 8 by omega] at hb
          exact absurd (hT.add_mem hxX h8Y) (by decide : (13 : ℤ) ∉ A)
        · rw [Finset.mem_singleton.mp hax] at hab
          have h4Y : (4 : ℤ) ∈ Y := by rwa [show b = 4 by omega] at hb
          have hinj := hT.add_injOn h1X h4Y hxX hcan.zero_mem (by norm_num); omega
      · exact absurd (hT.add_mem hxX (h1Y_of_gt2 (by norm_num))) (by decide : (7 : ℤ) ∉ A)
      · have h5mem : (5 : ℤ) ∈ X + Y := hT.add_eq.symm ▸ (by decide : (5 : ℤ) ∈ A)
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h5mem
        have hb0 : 0 ≤ b := hcan.nonneg hb
        rw [hXeq] at ha
        rcases Finset.mem_insert.mp ha with rfl | hax
        · have h4Y : (4 : ℤ) ∈ Y := by rwa [show b = 4 by omega] at hb
          exact absurd (hT.add_mem hxX h4Y) (by decide : (13 : ℤ) ∉ A)
        · rw [Finset.mem_singleton.mp hax] at hab; omega
      · exact absurd (hT.add_mem hxX (h1Y_of_gt2 (by norm_num))) (by decide : (11 : ℤ) ∉ A)
    rw [hset, Finset.card_singleton]
  have hAcard : A.card = 6 := by decide
  refine ⟨hA_tile, hnoncontig, hT0, hcard1, ?_⟩
  rw [hcard1, hAcard, card_tilings_two_interval_six]
  omega

end Papers.arxiv_2303_06717
