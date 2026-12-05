module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Jason Shi, Thotsaporn Aek
   Thanatipanonda, Andrew Tu, "Two Games on Arithmetic Functions: SALIQUANT and NONTOTIENT",
   arXiv:2309.01231v1, https://arxiv.org/abs/2309.01231. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01231.Defs
public import Papers.arxiv_2309_01231.Nontotient
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Arithmetic Verifications for SALIQUANT and NONTOTIENT

This module records Lean 4 counterexamples and arithmetic verifications for the four statement
discrepancies noted in `Games_Crew.tex` (see `README.md`), proved under standard Lean axioms:

1. **Theorem 4.2 (two-prime NONTOTIENT parity statement, lines 491–497, and Mersenne
   remark at line 503)**:
   - Part (a) writes `q is even` in place of `k is even` (`p = 2, q = 3, b = 2, k = 2, l = 1`
     gives `nontotientSG (2 ^ 2 * 3 ^ 1) = 0` while `q = 3` is odd; similarly for
     `(3, 7, 2, 2, 1)`). In addition, positivity `1 ≤ k` is required so that `p ^ (k - 1)` does
     not degenerate (`k = 0, l = 1` gives `nontotientSG (2 ^ 0 * 3 ^ 1) ≠ 0` despite `Even 0`).
   - Part (b) writes `q + l is even` in place of `k + l is even` (`p = 2, q = 7, b = 3, k = 2,
     l = 1` gives `Even (7 + 1)` while `nontotientSG (2 ^ 2 * 7 ^ 1) ≠ 0`).
   - The unrestricted remark that part (b) applies to `(2, 2 ^ p - 1)` for every Mersenne prime
     fails at `p = 2`, where `b = 2` is even rather than odd (`nontotientSG (2 ^ 2 * 3 ^ 1) = 0`
     while `Even (2 + 1)` is false, and `nontotientSG (2 ^ 1 * 3 ^ 1) ≠ 0` while
     `Even (3 + 1)` is true).
2. **Non-prime pair `(11, 14631)` (line 503)**:
   - Under the standing convention that `p` and `q` are primes (line 488), `(11, 14631)` satisfies
     `11 ^ 4 - 11 + 1 = 14631`, but `14631 = 3 * 4877` is composite and
     `nontotientStep (11 * 14631) = 63421 ≠ 11 ^ 4`.
3. **Table 1 entry at `b = 4, m = 0` (line 344)**:
   - Evaluating the general rational formula at `b = 4, m = 0` yields `15 * a + 7`, whereas the
     printed table entry is `5 * a + 7`. At `a = 1`, `(2 * 1 + 1) * 2 ^ 4 = 48` satisfies
     `saliquantSG 48 = 22 ≠ 5 * 1 + 7`.
4. **Minimal element of the dyadic class interval `S_i` in the proof of Theorem 4.8 (line 566)**:
   - Because `nontotientInterval i` includes `n = 2 ^ (i - 1)` (`nontotientClass (2 ^ (i - 1)) =
     i - 1`), for every `i ≥ 2` we have `i - 1 ∈ nontotientInterval i` with `i - 1 < i` (for
     example `1 ∈ nontotientInterval 2`), contradicting the claim in the proof (citing Lemma 4.6)
     that the minimal element of `S_i` is `i`.

## Main declarations

- `nontotient_even_exp_original_counterexample`, `nontotient_odd_exp_original_counterexample`,
  `nontotient_mersenne_two_counterexample`
- `pair_11_14631_not_prime`, `pair_11_14631_nontotientStep`
- `saliquant_fundamental_b4_m0_eq`, `saliquantSG_43`, `saliquantSG_48`,
  `saliquant_table_b4_m0_counterexample`
- `nontotientInterval_min_at_two`, `nontotientInterval_min_general`

## Source correspondence

- `Games_Crew.tex`:
  - Theorem 4.2 (lines 491–497) and Mersenne prime remark (line 503):
    `nontotient_even_exp_original_counterexample`,
    `nontotient_even_exp_original_not_iff`, `nontotient_even_exp_three_seven_counterexample`,
    `nontotient_even_exp_k_zero_counterexample`, `nontotient_odd_exp_original_counterexample`,
    `nontotient_odd_exp_original_not_iff`, `nontotient_mersenne_two_counterexample`,
    `nontotient_mersenne_two_original_not_iff`.
  - Listed pair `(11, 14631)` (line 503): `pair_11_14631_not_prime`,
    `pair_11_14631_nontotientStep`.
  - Table 1 `b = 4, m = 0` entry (line 344): `saliquant_fundamental_b4_m0_eq`,
    `saliquant_fundamental_b4_m0_nat_eq`, `saliquant_fundamental_b4_m0_at_one`,
    `saliquantSG_43`, `saliquantSG_48`, `saliquant_table_b4_m0_counterexample`,
    `saliquant_table_b4_m0_rat_counterexample`.
  - Minimal element remark for `S_i` in the proof of Theorem 4.8 (line 566):
    `nontotientInterval_min_at_two`, `nontotientInterval_min_general`,
    `nontotientInterval_min_lt`, `nontotientInterval_le_of_mem`.
-/

public section

namespace Papers.arxiv_2309_01231

/-! ### 1. Two-Prime NONTOTIENT Parity Statement and Mersenne Remark -/

section NontotientTwoPrimeErrata

/-- Counterexample to the literal even-exponent two-prime parity condition (`Even q`): for
`p = 2, q = 3, b = 2, k = 2, l = 1`, we have `q = p ^ b - p + 1` with `b` even and
`nontotientSG (2 ^ 2 * 3 ^ 1) = 0`, even though `q = 3` is odd. -/
theorem nontotient_even_exp_original_counterexample :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Even 2 ∧ (3 : ℕ) = 2 ^ 2 - 2 + 1 ∧
      1 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧
      nontotientSG (2 ^ 2 * 3 ^ 1) = 0 ∧ ¬ Even (3 : ℕ) := by
  refine ⟨Nat.prime_two, by norm_num, by decide, by decide, by decide, by decide, ?_, by decide⟩
  exact (nontotientSG_two_pow_mul_three_pow (k := 2) (l := 1) (by decide)).mpr (by decide)

/-- Negated equivalence form of `nontotient_even_exp_original_counterexample`. -/
theorem nontotient_even_exp_original_not_iff :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Even 2 ∧ (3 : ℕ) = 2 ^ 2 - 2 + 1 ∧
      ¬ (nontotientSG (2 ^ 2 * 3 ^ 1) = 0 ↔ Even (3 : ℕ)) := by
  obtain ⟨hp, hq, he, hrel, _, _, hsg, hne⟩ := nontotient_even_exp_original_counterexample
  exact ⟨hp, hq, he, hrel, fun hiff ↦ hne (hiff.mp hsg)⟩

/-- Second counterexample `(p, q, b, k, l) = (3, 7, 2, 2, 1)` to the literal even-exponent
condition `Even q`. -/
theorem nontotient_even_exp_three_seven_counterexample :
    Nat.Prime 3 ∧ Nat.Prime 7 ∧ Even 2 ∧ (7 : ℕ) = 3 ^ 2 - 3 + 1 ∧
      1 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧
      nontotientSG (3 ^ 2 * 7 ^ 1) = 0 ∧ ¬ Even (7 : ℕ) := by
  refine ⟨by norm_num, by norm_num, by decide, by decide, by decide, by decide, ?_, by decide⟩
  exact (nontotientSG_three_pow_mul_seven_pow (k := 2) (l := 1) (by decide)).mpr (by decide)

/-- Necessity of `1 ≤ k` in the repaired even-exponent parity formula: at `p = 2, q = 3,
b = 2, k = 0, l = 1`, `Even 0` holds, yet `nontotientSG (2 ^ 0 * 3 ^ 1) ≠ 0`. -/
theorem nontotient_even_exp_k_zero_counterexample :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Even 2 ∧ (3 : ℕ) = 2 ^ 2 - 2 + 1 ∧
      Even (0 : ℕ) ∧ nontotientSG (2 ^ 0 * 3 ^ 1) ≠ 0 := by
  refine ⟨Nat.prime_two, by norm_num, by decide, by decide, by decide, ?_⟩
  rw [show (2 ^ 0 * 3 ^ 1 : ℕ) = 3 by decide, nontotientSG_def, nontotientClass_3]
  decide

/-- Counterexample to the literal odd-exponent two-prime parity condition (`Even (q + l)`): for
`p = 2, q = 7, b = 3, k = 2, l = 1`, we have `q = p ^ b - p + 1` with `b` odd and
`Even (7 + 1)`, yet `nontotientSG (2 ^ 2 * 7 ^ 1) ≠ 0`. -/
theorem nontotient_odd_exp_original_counterexample :
    Nat.Prime 2 ∧ Nat.Prime 7 ∧ Odd 3 ∧ (7 : ℕ) = 2 ^ 3 - 2 + 1 ∧
      1 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧
      Even (7 + 1 : ℕ) ∧ nontotientSG (2 ^ 2 * 7 ^ 1) ≠ 0 := by
  refine ⟨Nat.prime_two, by norm_num, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  rw [nontotientSG_two_pow_mul_seven_pow (k := 2) (l := 1) (by decide)] at h
  revert h
  decide

/-- Negated equivalence form of `nontotient_odd_exp_original_counterexample`. -/
theorem nontotient_odd_exp_original_not_iff :
    Nat.Prime 2 ∧ Nat.Prime 7 ∧ Odd 3 ∧ (7 : ℕ) = 2 ^ 3 - 2 + 1 ∧
      ¬ (nontotientSG (2 ^ 2 * 7 ^ 1) = 0 ↔ Even (7 + 1 : ℕ)) := by
  obtain ⟨hp, hq, ho, hrel, _, _, he, hne⟩ := nontotient_odd_exp_original_counterexample
  exact ⟨hp, hq, ho, hrel, fun hiff ↦ hne (hiff.mpr he)⟩

/-- Counterexample to applying the odd-exponent parity characterization unconditionally to every
Mersenne prime `2 ^ p - 1`: at `p = 2` (`2 ^ 2 - 1 = 3` is prime), `k = 2, l = 1` satisfies
`nontotientSG (2 ^ 2 * (2 ^ 2 - 1) ^ 1) = 0` whereas `2 + 1` is odd. -/
theorem nontotient_mersenne_two_counterexample :
    Nat.Prime 2 ∧ Nat.Prime (2 ^ 2 - 1) ∧ 1 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧
      ¬ ((nontotientSG (2 ^ 2 * (2 ^ 2 - 1) ^ 1) = 0) ↔ Even (2 + 1 : ℕ)) := by
  refine ⟨Nat.prime_two, by norm_num, by decide, by decide, ?_⟩
  have hsg : nontotientSG (2 ^ 2 * (2 ^ 2 - 1) ^ 1) = 0 := by
    rw [show (2 ^ 2 * (2 ^ 2 - 1) ^ 1 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide]
    exact (nontotientSG_two_pow_mul_three_pow (k := 2) (l := 1) (by decide)).mpr (by decide)
  have hne : ¬ Even (2 + 1 : ℕ) := by decide
  exact fun hiff ↦ hne (hiff.mp hsg)

/-- At `p = 2, k = 1, l = 1`, the literal `Even (q + l)` condition also fails for the Mersenne
prime `q = 2 ^ 2 - 1 = 3`. -/
theorem nontotient_mersenne_two_original_not_iff :
    Nat.Prime 2 ∧ Nat.Prime (2 ^ 2 - 1) ∧ 1 ≤ (1 : ℕ) ∧
      ¬ ((nontotientSG (2 ^ 1 * (2 ^ 2 - 1) ^ 1) = 0) ↔ Even ((2 ^ 2 - 1) + 1 : ℕ)) := by
  refine ⟨Nat.prime_two, by norm_num, by decide, ?_⟩
  have hsg : nontotientSG (2 ^ 1 * (2 ^ 2 - 1) ^ 1) ≠ 0 := by
    intro h
    rw [show (2 ^ 1 * (2 ^ 2 - 1) ^ 1 : ℕ) = 2 ^ 1 * 3 ^ 1 by decide,
      nontotientSG_two_pow_mul_three_pow (k := 1) (l := 1) (by decide)] at h
    revert h
    decide
  have he : Even ((2 ^ 2 - 1) + 1 : ℕ) := by decide
  exact fun hiff ↦ hsg (hiff.mpr he)

end NontotientTwoPrimeErrata

/-! ### 2. Composite Pair (11, 14631) -/

section CompositePairErratum

/-- The pair `(11, 14631)` satisfies `11 ^ 4 - 11 + 1 = 14631`, but `14631 = 3 * 4877` is not
prime. -/
theorem pair_11_14631_not_prime :
    (11 ^ 4 - 11 + 1 : ℕ) = 14631 ∧ ¬ Nat.Prime 14631 ∧ 14631 = 3 * 4877 := by
  refine ⟨by decide, ?_, by decide⟩
  intro hprime
  have hmul : Nat.Prime (3 * 4877) := by
    rwa [show (3 * 4877 : ℕ) = 14631 by decide]
  exact Nat.not_prime_mul (by decide) (by decide) hmul

/-- Because `14631 = 3 * 4877` is composite, `nontotientStep (11 * 14631) = 63421 ≠ 11 ^ 4`, so
the two-prime step formula `g(p * q) = p ^ b` does not apply to `(11, 14631)`. -/
theorem pair_11_14631_nontotientStep :
    nontotientStep (11 * 14631) = 63421 ∧ nontotientStep (11 * 14631) ≠ 11 ^ 4 := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp4877 : Nat.Prime 4877 := by norm_num
  have hcop311 : Nat.Coprime 3 11 := (Nat.coprime_primes hp3 hp11).mpr (by decide)
  have hcop3 : Nat.Coprime 3 4877 := (Nat.coprime_primes hp3 hp4877).mpr (by decide)
  have hcop11 : Nat.Coprime 11 4877 := (Nat.coprime_primes hp11 hp4877).mpr (by decide)
  have hcop : Nat.Coprime (3 * 11) 4877 := hcop3.mul_left hcop11
  have htot : (11 * 14631).totient = 97520 := by
    rw [show (11 * 14631 : ℕ) = (3 * 11) * 4877 by decide,
      Nat.totient_mul hcop, Nat.totient_mul hcop311,
      Nat.totient_prime hp3, Nat.totient_prime hp11, Nat.totient_prime hp4877]
  have hstep : nontotientStep (11 * 14631) = 63421 := by
    rw [nontotientStep_def, htot]
  refine ⟨hstep, ?_⟩
  rw [hstep]
  decide

end CompositePairErratum

/-! ### 3. Table Entry for b = 4, m = 0 in SALIQUANT -/

section TableSalB4M0Erratum

/-- Evaluating the fundamental SALIQUANT formula at `b = 4` and `m = 0` yields `15 * a + 7` for
every rational `a` (rather than the printed `5 * a + 7`). -/
theorem saliquant_fundamental_b4_m0_eq (a : ℚ) :
    (0 : ℚ) / (2 * 0 + 1) * ((2 * a + 1) * 2 ^ 4 - 1) +
      1 / (2 * 0 + 1) * ((2 * a + 1) * 2 ^ 3 - a - 1) = 15 * a + 7 := by
  ring

/-- Natural-number parameter form of `saliquant_fundamental_b4_m0_eq`. -/
theorem saliquant_fundamental_b4_m0_nat_eq (a : ℕ) :
    (0 : ℚ) / (2 * 0 + 1) * ((2 * (a : ℚ) + 1) * 2 ^ 4 - 1) +
      1 / (2 * 0 + 1) * ((2 * (a : ℚ) + 1) * 2 ^ 3 - a - 1) = 15 * a + 7 :=
  saliquant_fundamental_b4_m0_eq a

/-- At `a = 1`, the true `b = 4, m = 0` value is `22`, distinct from `5 * 1 + 7 = 12`. -/
theorem saliquant_fundamental_b4_m0_at_one :
    (0 : ℚ) / (2 * 0 + 1) * ((2 * (1 : ℚ) + 1) * 2 ^ 4 - 1) +
      1 / (2 * 0 + 1) * ((2 * (1 : ℚ) + 1) * 2 ^ 3 - 1 - 1) = 22 ∧
      (22 : ℚ) ≠ 5 * 1 + 7 := by
  constructor <;> norm_num

private lemma table42_le_20 :
    ∀ x < 43, saliquantSG x ≤ 20 := by
  have hall : ([0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11, 10,
      12, 12, 13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] : List ℕ).all
      (· ≤ 20) = true := by decide
  intro x hx
  have hlen : x < ([0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11,
      10, 12, 12, 13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] :
      List ℕ).length := hx
  have hget : saliquantSG x =
      ([0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11, 10, 12, 12,
        13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] : List ℕ)[x] := by
    have hmap : ((List.range 43).map saliquantSG)[x]'(by simpa using hx) =
        ([0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11, 10, 12,
          12, 13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] : List ℕ)[x] := by
      simp [saliquantSG_table_42]
    simpa [List.getElem_map, List.getElem_range] using hmap
  have hmem := (List.all_eq_true.mp hall) _ (List.getElem_mem hlen)
  simp only [decide_eq_true_eq] at hmem
  rwa [hget]

private lemma odd_table42_eq :
    ∀ b < 21, saliquantSG (2 * b + 1) = b := by
  have hall : (List.range 21).all (fun b ↦
      ([0, 0, 0, 1, 1, 2, 1, 3, 3, 4, 2, 5, 4, 6, 6, 7, 7, 8, 4, 9, 7, 10, 5, 11, 10, 12, 12,
        13, 10, 14, 13, 15, 15, 16, 8, 17, 13, 18, 9, 19, 17, 20, 17] : List ℕ)[2 * b + 1]? ==
      some b) = true := by decide
  intro b hb
  have hmem := (List.all_eq_true.mp hall) b (List.mem_range.mpr hb)
  simp only [beq_iff_eq] at hmem
  exact saliquantSG_eq_of_table_42 (by omega) hmem

/-- Exact Sprague–Grundy evaluation `saliquantSG 43 = 21`. -/
theorem saliquantSG_43 : saliquantSG 43 = 21 := by
  rw [saliquantSG_eq_iff]
  constructor
  · intro x hx
    rw [saliquantNatDigraph_adj_iff] at hx
    have hle := table42_le_20 x hx.2.1
    omega
  · intro b hb
    refine ⟨2 * b + 1, ?_, odd_table42_eq b hb⟩
    rw [saliquantNatDigraph_adj_iff]
    refine ⟨by omega, by omega, fun hdvd ↦ ?_⟩
    have hp43 : Nat.Prime 43 := by norm_num
    rcases (Nat.dvd_prime hp43).mp hdvd with h1 | h43 <;> omega

/-- Exact Sprague–Grundy evaluation `saliquantSG 48 = 22`. -/
theorem saliquantSG_48 : saliquantSG 48 = 22 := by
  rw [saliquantSG_eq_iff]
  constructor
  · intro x hx
    rw [saliquantNatDigraph_adj_iff] at hx
    obtain ⟨hx1, hx48, hdvd⟩ := hx
    by_cases hx43 : x < 43
    · have hle := table42_le_20 x hx43
      omega
    · rcases show x = 43 ∨ x = 44 ∨ x = 45 ∨ x = 46 ∨ x = 47 by omega with
        rfl | rfl | rfl | rfl | rfl
      · rw [saliquantSG_43]
        decide
      · exact (hdvd (by decide)).elim
      · exact (hdvd (by decide)).elim
      · exact (hdvd (by decide)).elim
      · exact (hdvd (by decide)).elim
  · intro b hb
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hb21 | rfl
    · refine ⟨2 * b + 1, ?_, odd_table42_eq b hb21⟩
      rw [saliquantNatDigraph_adj_iff]
      have hndvd : ∀ m ∈ List.range 21, ¬ (48 - (2 * m + 1) ∣ 48) := by
        have hall : (List.range 21).all (fun m ↦ !decide (48 - (2 * m + 1) ∣ 48)) = true := by
          decide
        intro m hm
        have h := (List.all_eq_true.mp hall) m hm
        simpa using h
      exact ⟨by omega, by omega, hndvd b (List.mem_range.mpr hb21)⟩
    · refine ⟨43, ?_, saliquantSG_43⟩
      rw [saliquantNatDigraph_adj_iff]
      refine ⟨by decide, by decide, by decide⟩

/-- Direct natural-number counterexample to the printed `b = 4, m = 0` entry `5 * a + 7`: at
`a = 1`, `(2 * 1 + 1) * 2 ^ 4 = 48` has `saliquantSG 48 = 22 ≠ 5 * 1 + 7`. -/
theorem saliquant_table_b4_m0_counterexample :
    (2 * 1 + 1) * 2 ^ 4 = 48 ∧ saliquantSG 48 = 22 ∧ 22 ≠ 5 * 1 + 7 :=
  ⟨by decide, saliquantSG_48, by decide⟩

/-- Rational comparison at `a = 1, b = 4`: `(saliquantSG ((2 * 1 + 1) * 2 ^ 4) : ℚ)` equals
the true `m = 0` formula `15 * 1 + 7 = 22`, not `5 * 1 + 7 = 12`. -/
theorem saliquant_table_b4_m0_rat_counterexample :
    (saliquantSG ((2 * 1 + 1) * 2 ^ 4) : ℚ) = 15 * (1 : ℚ) + 7 ∧
      (saliquantSG ((2 * 1 + 1) * 2 ^ 4) : ℚ) ≠ 5 * (1 : ℚ) + 7 := by
  rw [show (2 * 1 + 1) * 2 ^ 4 = 48 by decide, saliquantSG_48]
  constructor <;> norm_num

end TableSalB4M0Erratum

/-! ### 4. Minimal Element of the Dyadic Class Interval -/

section IntervalMinErratum

/-- At `i = 2`, `1 = nontotientClass 2` belongs to `nontotientInterval 2` and is strictly less
than `2`. -/
theorem nontotientInterval_min_at_two :
    1 ∈ nontotientInterval 2 ∧ (1 : ℕ) < 2 := by
  refine ⟨?_, by decide⟩
  rw [mem_nontotientInterval]
  exact ⟨2, even_two_mul 1, by decide, by decide, nontotientClass_two⟩

/-- For every `i ≥ 2`, `2 ^ (i - 1)` is even and lies in `[2 ^ (i - 1), 2 ^ i]`, so
`i - 1 ∈ nontotientInterval i` with `i - 1 < i`. -/
theorem nontotientInterval_min_general {i : ℕ} (hi : 2 ≤ i) :
    i - 1 ∈ nontotientInterval i ∧ i - 1 < i := by
  refine ⟨?_, by omega⟩
  rw [mem_nontotientInterval]
  refine ⟨2 ^ (i - 1), ?_, le_rfl, Nat.pow_le_pow_right (by decide) (by omega),
    nontotientClass_two_pow (i - 1)⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i - 1)
  rw [hr, pow_succ']
  exact even_two_mul (2 ^ r)

/-- For every `i ≥ 2`, `nontotientInterval i` contains an element strictly below `i`. -/
theorem nontotientInterval_min_lt {i : ℕ} (hi : 2 ≤ i) :
    ∃ k ∈ nontotientInterval i, k < i :=
  ⟨i - 1, nontotientInterval_min_general hi⟩

/-- For every `i ≥ 2`, `i - 1` is a lower bound for all elements of `nontotientInterval i` (so
the exact minimum of `nontotientInterval i` is `i - 1`, not `i`). -/
theorem nontotientInterval_le_of_mem {i k : ℕ} (hi : 2 ≤ i) (hk : k ∈ nontotientInterval i) :
    i - 1 ≤ k := by
  obtain ⟨M, _, hEq⟩ := nontotientInterval_eq_Icc (by omega : 1 ≤ i)
  rw [hEq, ite_eq_right (by omega)] at hk
  exact hk.1

end IntervalMinErratum

end Papers.arxiv_2309_01231
