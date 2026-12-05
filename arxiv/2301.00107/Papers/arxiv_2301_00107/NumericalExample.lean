module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar, "Another
   irreducibility criterion", arXiv:2301.00107, https://arxiv.org/abs/2301.00107. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Pseudoprime.Pocklington
public import Papers.arxiv_2301_00107.IrreducibilityCriterion

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Numerical Irreducibility Example $Z = 9 - x + 72 x^{18}$ (Example 3)

This module formalizes Example 3 (`Z = 9 - x + 72 x^{18}`) in full:
- Irreducibility of $Z$ via the main theorem at $\alpha = 1, n = 9, d = 8$, where
  $Z(9)/8 = 3^{38}$ and $\gcd(3^{38}, |Z'(9)|) = 1$.
- Minimality of $n = 9$ for the main theorem: for every $n < 9$, $\alpha > 0$,
  and $d > 0$ with $n \ge \alpha + d$ and $d \mid |Z(n)|$, $|Z(n)| / d$ is neither prime nor a
  prime power.
- Evaluation $Z(28)/13 = 619774506599223645785433953$ and certified Pocklington primality via
  `Nat.prime_of_pocklington` (with auxiliary primes certified via
  `Nat.prime_of_checkPocklingtonSingleBase`), showing applicability of  and
   at $n = 28, d = 13$.
- Minimality of $n = 28$ for  and : for every $n < 28$, $\alpha > 0$,
  and $d > 0$ with $n \ge \alpha + d$ and $d \mid |Z(n)|$, $|Z(n)| / d$ is not prime.
- Disproof of the literal 18-digit label (`main.tex:179`) and proof that
  $619774506599223645785433953$ has 27 decimal digits.

## Main declarations

- `Papers.arxiv_2301_00107.example3Poly`: the polynomial $Z = 9 - x + 72 x^{18}$.
- `Papers.arxiv_2301_00107.irreducible_example3Poly`,
  `Papers.arxiv_2301_00107.irreducible_example3Poly_of_eval`,
  `Papers.arxiv_2301_00107.irreducible_example3Poly_of_theorem_A`,
  `Papers.arxiv_2301_00107.irreducible_example3Poly_of_theorem_B`: irreducibility of $Z$ in
  $\mathbb{Z}[x]$ via the multiplicative, division, prime-value, and Cauchy-bound criteria.
- `Papers.arxiv_2301_00107.example3Poly_minimal_theorem_1`: minimality of $n = 9$ for
  .
- `Papers.arxiv_2301_00107.prime_example3Poly_twentyEight_div_thirteen`: certified primality of
  $Z(28)/13 = 619774506599223645785433953$.
- `Papers.arxiv_2301_00107.example3Poly_minimal_theorem_A`,
  `Papers.arxiv_2301_00107.example3Poly_minimal_theorem_B`: minimality of $n = 28$ for
   and .
- `Papers.arxiv_2301_00107.example3Poly_twentyEight_div_thirteen_not_eighteen_digit`,
  `Papers.arxiv_2301_00107.example3Poly_twentyEight_div_thirteen_twentySeven_digits`:
  disproof of the 18-digit claim and 27-digit repair.

## Source correspondence

- `main.tex` (`arXiv:2301.00107`):
  - Example 3 (`main.tex:169-180`) ↔ `Papers.arxiv_2301_00107.example3Poly` and all theorems
    in this module.

## Formalization Notes

- Example 3 (`main.tex:174`): the text prints `Y(9)/8 = 3^{38}` where `Z(9)/8 = 3^{38}` is meant.
- Example 3 (`main.tex:179`): the text describes $Z(28)/13 = 619774506599223645785433953$ as an
  "18-digit prime number", whereas it has 27 decimal digits
  ($10^{26} \le 619774506599223645785433953 < 10^{27}$).
-/

public section

namespace Papers.arxiv_2301_00107

open Polynomial NNReal

/-- The degree-18 integer polynomial $Z = 9 - x + 72 x^{18}$. -/
noncomputable def example3Poly : ℤ[X] :=
  C 9 - X + C 72 * X ^ 18

/-- Definitional unfolding of `example3Poly`. -/
theorem example3Poly_def : example3Poly = C 9 - X + C 72 * X ^ 18 := by
  delta example3Poly
  rfl

@[simp]
theorem example3Poly_coeff_zero : example3Poly.coeff 0 = 9 := by
  rw [example3Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  simp

@[simp]
theorem example3Poly_coeff_one : example3Poly.coeff 1 = -1 := by
  rw [example3Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  simp

theorem example3Poly_coeff_of_two_le_lt {i : ℕ} (hi2 : 2 ≤ i) (hi18 : i < 18) :
    example3Poly.coeff i = 0 := by
  rw [example3Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  split_ifs <;> omega

@[simp]
theorem example3Poly_coeff_eighteen : example3Poly.coeff 18 = 72 := by
  rw [example3Poly_def, coeff_add, coeff_sub, coeff_C, coeff_X, coeff_C_mul_X_pow]
  simp

theorem example3Poly_natDegree : example3Poly.natDegree = 18 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [example3Poly_coeff_eighteen]; decide)
  rw [example3Poly_def]
  have h1 : (C (9 : ℤ) - X).natDegree ≤ 18 := by
    rw [sub_eq_add_neg]
    exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have h2 : (C (72 : ℤ) * X ^ 18).natDegree ≤ 18 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 18)
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

theorem example3Poly_leadingCoeff : example3Poly.leadingCoeff = 72 := by
  rw [Polynomial.leadingCoeff, example3Poly_natDegree, example3Poly_coeff_eighteen]

theorem example3Poly_isPrimitive : example3Poly.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨g, hg⟩
  have h1 : r ∣ example3Poly.coeff 1 := ⟨g.coeff 1, by rw [hg, coeff_C_mul]⟩
  rw [example3Poly_coeff_one] at h1
  exact isUnit_of_dvd_one (by simpa using dvd_neg.mpr h1)

theorem example3Poly_coeffRatioMax : coeffRatioMax example3Poly = (1 : ℝ) / 8 := by
  have h0 : |(example3Poly.coeff 0 : ℝ) / (example3Poly.leadingCoeff : ℝ)| = 1 / 8 := by
    rw [example3Poly_coeff_zero, example3Poly_leadingCoeff]
    norm_num
  have hle : coeffRatioMax example3Poly ≤ 1 / 8 := by
    rw [coeffRatioMax_def]
    have hsup : (Finset.range example3Poly.natDegree).sup
        (fun i ↦ ‖(example3Poly.coeff i : ℝ) / (example3Poly.leadingCoeff : ℝ)‖₊) ≤
        ((1 / 8 : ℝ≥0)) := by
      refine Finset.sup_le fun i hi ↦ ?_
      rw [Finset.mem_range, example3Poly_natDegree] at hi
      rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 18) by omega) with rfl | rfl | ⟨hi2, hi18⟩
      · rw [example3Poly_coeff_zero, example3Poly_leadingCoeff, ← NNReal.coe_le_coe]
        norm_num
      · rw [example3Poly_coeff_one, example3Poly_leadingCoeff, ← NNReal.coe_le_coe]
        norm_num
      · rw [example3Poly_coeff_of_two_le_lt hi2 hi18]
        simp
    exact_mod_cast hsup
  have hge : 1 / 8 ≤ coeffRatioMax example3Poly := by
    rw [← h0]
    exact coeff_div_leadingCoeff_abs_le_coeffRatioMax (by rw [example3Poly_natDegree]; omega)
  linarith

@[simp]
theorem example3Poly_eval_nat (n : ℕ) :
    example3Poly.eval (n : ℤ) = 9 - (n : ℤ) + 72 * (n : ℤ) ^ 18 := by
  rw [example3Poly_def]
  simp

theorem example3Poly_eval_nine : example3Poly.eval 9 = 8 * 3 ^ 38 := by
  rw [show (9 : ℤ) = ((9 : ℕ) : ℤ) by rfl, example3Poly_eval_nat]
  norm_num

theorem example3Poly_eval_nine_div_eight :
    (example3Poly.eval 9).natAbs / 8 = 3 ^ 38 := by
  rw [example3Poly_eval_nine]
  norm_num

theorem example3Poly_derivative_eval_nine :
    example3Poly.derivative.eval 9 = -1 + 1296 * 9 ^ 17 := by
  rw [example3Poly_def, derivative_add, derivative_sub, derivative_C, zero_sub, derivative_X,
    derivative_C_mul, derivative_X_pow]
  simp

private lemma example3Poly_domCoeff_one :
    ∑ i ∈ Finset.range example3Poly.natDegree, |(example3Poly.coeff i : ℝ)| * (1 : ℝ) ^ i <
      |(example3Poly.leadingCoeff : ℝ)| * (1 : ℝ) ^ example3Poly.natDegree := by
  rw [example3Poly_natDegree, example3Poly_leadingCoeff]
  have hsplit : ∑ i ∈ Finset.range 18, |(example3Poly.coeff i : ℝ)| * (1 : ℝ) ^ i =
      |(example3Poly.coeff 0 : ℝ)| + |(example3Poly.coeff 1 : ℝ)| +
        ∑ i ∈ Finset.Ico 2 18, |(example3Poly.coeff i : ℝ)| := by
    have h01 : Finset.range 18 = insert 0 (insert 1 (Finset.Ico 2 18)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    simp only [one_pow, mul_one]
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hzero : ∑ i ∈ Finset.Ico 2 18, |(example3Poly.coeff i : ℝ)| = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rcases Finset.mem_Ico.mp hi with ⟨hi2, hi18⟩
      rw [example3Poly_coeff_of_two_le_lt hi2 hi18]
      simp
  rw [hsplit, hzero, add_zero, example3Poly_coeff_zero, example3Poly_coeff_one]
  norm_num

/-- Irreducibility of $Z = 9 - x + 72 x^{18}$ deduced at $\alpha = 1, n = 9, d = 8$. -/
theorem irreducible_example3Poly : Irreducible example3Poly := by
  have h3_prime : Nat.Prime 3 := by decide
  have heval : example3Poly.eval (9 : ℤ) = (3 : ℤ) ^ 38 * 8 ∨
      example3Poly.eval (9 : ℤ) = -((3 : ℤ) ^ 38 * 8) :=
    Or.inl (by rw [example3Poly_eval_nine]; norm_num)
  have hndvd : ¬ 3 ∣ (example3Poly.derivative.eval 9).natAbs := by
    rw [example3Poly_derivative_eval_nine]
    decide
  have hcop : Nat.Coprime (3 ^ 38) (example3Poly.derivative.eval 9).natAbs :=
    (h3_prime.coprime_pow_of_not_dvd hndvd).symm
  exact irreducible_of_domCoeff_primePow_mul example3Poly_isPrimitive one_pos
    example3Poly_domCoeff_one (by decide : 0 < 8) (by norm_num) h3_prime (by decide : 0 < 38)
    heval (Or.inr hcop)

/-- Irreducibility of $Z = 9 - x + 72 x^{18}$ deduced via the division form
`irreducible_of_domCoeff_primePow_eval` at $\alpha = 1, n = 9, d = 8$. -/
theorem irreducible_example3Poly_of_eval : Irreducible example3Poly := by
  have hdvd : 8 ∣ (example3Poly.eval 9).natAbs := by
    rw [example3Poly_eval_nine]
    norm_num
  have h3_prime : Nat.Prime 3 := by decide
  have hpp : IsPrimePow ((example3Poly.eval 9).natAbs / 8) := by
    rw [example3Poly_eval_nine_div_eight]
    exact h3_prime.isPrimePow.pow (by decide)
  have hndvd : ¬ 3 ∣ (example3Poly.derivative.eval 9).natAbs := by
    rw [example3Poly_derivative_eval_nine]
    decide
  have hcop : Nat.Coprime ((example3Poly.eval 9).natAbs / 8)
      (example3Poly.derivative.eval 9).natAbs := by
    rw [example3Poly_eval_nine_div_eight]
    exact (h3_prime.coprime_pow_of_not_dvd hndvd).symm
  exact irreducible_of_domCoeff_primePow_eval example3Poly_isPrimitive one_pos
    example3Poly_domCoeff_one (by decide : 0 < 8) (by norm_num) hdvd (Or.inr ⟨hpp, hcop⟩)

private lemma mem_of_prime_dvd_list {q : ℕ} :
    ∀ {ps : List ℕ}, q.Prime → (∀ p ∈ ps, p.Prime) → q ∣ ps.prod → q ∈ ps
  | [], hq, _, hdvd => False.elim (hq.not_dvd_one hdvd)
  | p :: rest, hq, hps, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hp | hrest
    · have hqp : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq (hps p List.mem_cons_self)).mp hp
      exact hqp ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem p
        (mem_of_prime_dvd_list hq (fun r hr ↦ hps r (List.mem_cons_of_mem p hr)) hrest)

private lemma prime_19559 : (19559 : ℕ).Prime := by
  refine Nat.prime_of_checkPocklingtonSingleBase (F := 154) (a := 13) (primes := [2, 7, 11])
    ?_ (by decide)
  intro q hq hdvd
  exact mem_of_prime_dvd_list hq (by decide) (by simpa using hdvd)

private lemma prime_2972969 : (2972969 : ℕ).Prime := by
  refine Nat.prime_of_checkPocklingtonSingleBase (F := 156472) (a := 3) (primes := [2, 19559])
    ?_ (by decide)
  intro q hq hdvd
  have hps : ∀ p ∈ ([2, 2, 2, 19559] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact prime_19559
  have hmem := mem_of_prime_dvd_list hq hps (by simpa using hdvd)
  simpa using hmem

private lemma prime_79 : (79 : ℕ).Prime := by decide

private lemma prime_5197 : (5197 : ℕ).Prime := by norm_num

/-- Exact evaluation $Z(28) / 13 = 619774506599223645785433953$ and exact divisibility. -/
theorem example3Poly_eval_twentyEight_div_thirteen :
    13 ∣ (example3Poly.eval 28).natAbs ∧
      (example3Poly.eval 28).natAbs / 13 = 619774506599223645785433953 := by
  rw [show (28 : ℤ) = ((28 : ℕ) : ℤ) by rfl, example3Poly_eval_nat]
  norm_num

private def powModHex (N : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, acc, [] => acc % N
  | b, acc, d :: ds =>
    let b2 := b * b % N
    let b4 := b2 * b2 % N
    let b8 := b4 * b4 % N
    let b16 := b8 * b8 % N
    powModHex N b16 (acc * (b ^ d % N) % N) ds

private def hexToNat : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 16 * hexToNat ds

private lemma cast_powModHex (N : ℕ) :
    ∀ (ds : List ℕ) (b acc : ℕ),
      (powModHex N b acc ds : ZMod N) = (acc : ZMod N) * (b : ZMod N) ^ hexToNat ds
  | [], _, acc => by simp [powModHex, hexToNat, ZMod.natCast_mod]
  | d :: ds, b, acc => by
    rw [powModHex, cast_powModHex N ds, hexToNat, pow_add, pow_mul]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
    ring

private lemma isUnit_zmod_pow_sub_one {N E : ℕ} (ds : List ℕ) (val : ℕ)
    (hE : hexToNat ds = E) (hval : powModHex N 3 1 ds = val) (hpos : 0 < val)
    (hcop : Nat.Coprime (val - 1) N) :
    IsUnit ((3 : ZMod N) ^ E - 1) := by
  have hpow : (3 : ZMod N) ^ E = (val : ZMod N) := by
    have hc := cast_powModHex N ds 3 1
    rw [hval, hE, Nat.cast_one, one_mul] at hc
    exact hc.symm
  have hsub : ((val - 1 : ℕ) : ZMod N) = (val : ZMod N) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hpow, ← hsub]
  exact (ZMod.isUnit_iff_coprime (val - 1) N).mpr hcop

/-- Certified primality of $Z(28) / 13 = 619774506599223645785433953$ via Pocklington's
criterion with $F = 2^5 \cdot 79 \cdot 5197 \cdot 2972969 = 39058914289504$ and base $a = 3$. -/
theorem prime_example3Poly_twentyEight_div_thirteen :
    (619774506599223645785433953 : ℕ).Prime := by
  set N : ℕ := 619774506599223645785433953
  refine Nat.prime_of_pocklington (F := 39058914289504) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have hpowN1 : (3 : ZMod N) ^ (N - 1) = 1 := by
    let ds := [0, 6, 7, 2, 6, 7, 2, 6, 7, 10, 4, 14, 6, 4, 3, 5, 11, 5, 10, 10, 0, 0, 2]
    have hc := cast_powModHex N ds 3 1
    have hE : hexToNat ds = N - 1 := by norm_num [ds, hexToNat, N]
    have hval : powModHex N 3 1 ds = 1 := by decide
    rw [hE, hval, Nat.cast_one, one_mul] at hc
    exact hc.symm
  intro q hq hdvd
  have hps : ∀ p ∈ ([2, 2, 2, 2, 2, 79, 5197, 2972969] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact prime_79
    · exact prime_5197
    · exact prime_2972969
  have hmem := mem_of_prime_dvd_list hq hps (by simpa using hdvd)
  have hmem' : q ∈ ([2, 79, 5197, 2972969] : List ℕ) := by simpa using hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
  refine ⟨(3 : ZMod N), hpowN1, ?_⟩
  rcases hmem' with rfl | rfl | rfl | rfl
  · exact isUnit_zmod_pow_sub_one
      [0, 11, 3, 1, 11, 3, 1, 11, 3, 5, 2, 7, 3, 10, 9, 10, 13, 2, 5, 5, 0, 0, 1]
      619774506599223645785433952 (by norm_num [hexToNat, N]) (by decide) (by norm_num)
      (by decide)
  · exact isUnit_zmod_pow_sub_one
      [0, 10, 10, 2, 7, 12, 11, 4, 0, 7, 14, 9, 10, 0, 0, 11, 11, 4, 13, 7, 6]
      28951774371480596625868615 (by norm_num [hexToNat, N]) (by decide) (by norm_num)
      (by decide)
  · exact isUnit_zmod_pow_sub_one
      [0, 14, 4, 15, 7, 11, 12, 15, 1, 9, 5, 1, 5, 5, 4, 14, 0, 4, 9, 1]
      283225520829078931410294815 (by norm_num [hexToNat, N]) (by decide) (by norm_num)
      (by decide)
  · exact isUnit_zmod_pow_sub_one
      [0, 6, 8, 7, 8, 8, 0, 1, 6, 3, 0, 13, 9, 1, 13, 4, 11]
      546015598244553645425004779 (by norm_num [hexToNat, N]) (by decide) (by norm_num)
      (by decide)

/-- Explicit evaluation, Cauchy-bound inequality, and coprimality check for
$Z = 9 - x + 72 x^{18}$ at $n = 28, d = 13$. -/
theorem example3Poly_applicable_twentyEight :
    (1 : ℝ) + coeffRatioMax example3Poly + 13 ≤ 28 ∧
      (example3Poly.eval 28 = (619774506599223645785433953 : ℤ) * 13) ∧
      ¬ (619774506599223645785433953 : ℕ) ∣ 13 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [example3Poly_coeffRatioMax]
    norm_num
  · rw [show (28 : ℤ) = ((28 : ℕ) : ℤ) by rfl, example3Poly_eval_nat]
    norm_num

/-- Irreducibility of $Z = 9 - x + 72 x^{18}$ deduced via `jakhar_irreducible` at
$\alpha = 1, n = 28, d = 13$ with $p = 619774506599223645785433953$. -/
theorem irreducible_example3Poly_of_theorem_A : Irreducible example3Poly := by
  have hn : (1 : ℝ) + 13 ≤ 28 := by norm_num
  exact jakhar_irreducible example3Poly_isPrimitive one_pos example3Poly_domCoeff_one hn
    prime_example3Poly_twentyEight_div_thirteen
    (Or.inl example3Poly_applicable_twentyEight.2.1)

/-- Irreducibility of $Z = 9 - x + 72 x^{18}$ deduced via `singhKumar2022_irreducible` at
$n = 28, d = 13, k = 1$ with $p = 619774506599223645785433953$. -/
theorem irreducible_example3Poly_of_theorem_B : Irreducible example3Poly := by
  have ⟨hn, heval, hnd⟩ := example3Poly_applicable_twentyEight
  have heval' : example3Poly.eval (28 : ℤ) =
      (619774506599223645785433953 : ℤ) ^ 1 * 13 ∨
      example3Poly.eval (28 : ℤ) =
        -((619774506599223645785433953 : ℤ) ^ 1 * 13) := by
    simpa using Or.inl heval
  exact singhKumar2022_irreducible example3Poly_isPrimitive one_pos
    prime_example3Poly_twentyEight_div_thirteen hnd hn heval' (fun hk ↦ absurd hk (by decide))

/-- Disproof that $Z(28)/13 = 619774506599223645785433953$ has at most 18 decimal digits:
it is not strictly less than $10^{18}$. -/
theorem example3Poly_twentyEight_div_thirteen_not_eighteen_digit :
    ¬ ((example3Poly.eval 28).natAbs / 13 < 10 ^ 18) := by
  rw [example3Poly_eval_twentyEight_div_thirteen.2]
  norm_num

/-- Sharp 27-digit prime characterization of $Z(28)/13$:
$10^{26} \le Z(28)/13 < 10^{27}$ and $Z(28)/13$ is prime. -/
theorem example3Poly_twentyEight_div_thirteen_twentySeven_digits :
    10 ^ 26 ≤ (example3Poly.eval 28).natAbs / 13 ∧
      (example3Poly.eval 28).natAbs / 13 < 10 ^ 27 ∧
      ((example3Poly.eval 28).natAbs / 13).Prime := by
  rw [example3Poly_eval_twentyEight_div_thirteen.2]
  exact ⟨by norm_num, by norm_num, prime_example3Poly_twentyEight_div_thirteen⟩

private lemma not_prime_and_not_isPrimePow_div_of_coprime_dvd (A B : ℕ) {Z n d : ℕ} (hZ : 0 < Z)
    (hd : 0 < d) (hdn : d < n) (hdZ : d ∣ Z) (hcop : Nat.Coprime A B)
    (hA : n ≤ A) (hB : n ≤ B) (hAB : A * B ∣ Z) :
    ¬ (Z / d).Prime ∧ ¬ IsPrimePow (Z / d) := by
  set g₁ := d.gcd A
  set g₂ := d.gcd B
  set a := A / g₁
  set b := B / g₂
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left A hd
  have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left B hd
  have ha_ge2 : 2 ≤ a := by
    have hg₁_le_d : g₁ ≤ d := Nat.gcd_le_left A hd
    have ha_ne0 : a ≠ 0 := by
      have : g₁ ≤ A := Nat.gcd_le_right d (by omega)
      exact Nat.div_ne_zero_iff.mpr ⟨hg₁_pos.ne', this⟩
    have ha_ne1 : a ≠ 1 := by
      intro h1
      have hAg : A = g₁ := by
        have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_right d A)
        change a * g₁ = A at hmul
        rw [h1, one_mul] at hmul
        exact hmul.symm
      have : A ≤ d := hAg ▸ hg₁_le_d
      omega
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero ha_ne0) ha_ne1.symm)
  have hb_ge2 : 2 ≤ b := by
    have hg₂_le_d : g₂ ≤ d := Nat.gcd_le_left B hd
    have hb_ne0 : b ≠ 0 := by
      have : g₂ ≤ B := Nat.gcd_le_right d (by omega)
      exact Nat.div_ne_zero_iff.mpr ⟨hg₂_pos.ne', this⟩
    have hb_ne1 : b ≠ 1 := by
      intro h1
      have hBg : B = g₂ := by
        have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_right d B)
        change b * g₂ = B at hmul
        rw [h1, one_mul] at hmul
        exact hmul.symm
      have : B ≤ d := hBg ▸ hg₂_le_d
      omega
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hb_ne0) hb_ne1.symm)
  have ha_dvd_A : a ∣ A := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d A)
  have hb_dvd_B : b ∣ B := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d B)
  have hab_cop : Nat.Coprime a b := hcop.coprime_dvd_left ha_dvd_A |>.coprime_dvd_right hb_dvd_B
  have ha_dvd_Q : a ∣ Z / d := by
    have hAZ : A ∣ Z := dvd_trans (dvd_mul_right A B) hAB
    have hmul_A : a * g₁ = A := Nat.div_mul_cancel (Nat.gcd_dvd_right d A)
    have hmul_d : (d / g₁) * g₁ = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d A)
    have hmul_Z : d * (Z / d) = Z := Nat.mul_div_cancel' hdZ
    have hdiv_g : a * g₁ ∣ ((d / g₁) * (Z / d)) * g₁ := by
      rw [hmul_A, mul_right_comm, hmul_d, hmul_Z]
      exact hAZ
    have ha_dvd_mul : a ∣ (d / g₁) * (Z / d) := (Nat.mul_dvd_mul_iff_right hg₁_pos).mp hdiv_g
    have hcop_ad : Nat.Coprime (d / g₁) a :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left A hd)
    exact hcop_ad.symm.dvd_of_dvd_mul_left ha_dvd_mul
  have hb_dvd_Q : b ∣ Z / d := by
    have hBZ : B ∣ Z := dvd_trans (dvd_mul_left B A) hAB
    have hmul_B : b * g₂ = B := Nat.div_mul_cancel (Nat.gcd_dvd_right d B)
    have hmul_d : (d / g₂) * g₂ = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d B)
    have hmul_Z : d * (Z / d) = Z := Nat.mul_div_cancel' hdZ
    have hdiv_g : b * g₂ ∣ ((d / g₂) * (Z / d)) * g₂ := by
      rw [hmul_B, mul_right_comm, hmul_d, hmul_Z]
      exact hBZ
    have hb_dvd_mul : b ∣ (d / g₂) * (Z / d) := (Nat.mul_dvd_mul_iff_right hg₂_pos).mp hdiv_g
    have hcop_bd : Nat.Coprime (d / g₂) b :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left B hd)
    exact hcop_bd.symm.dvd_of_dvd_mul_left hb_dvd_mul
  have hab_dvd_Q : a * b ∣ Z / d := hab_cop.mul_dvd_of_dvd_of_dvd ha_dvd_Q hb_dvd_Q
  have hQ_pos : 0 < Z / d := Nat.div_pos (Nat.le_of_dvd hZ hdZ) hd
  have hab_le_Q : a * b ≤ Z / d := Nat.le_of_dvd hQ_pos hab_dvd_Q
  constructor
  · exact Nat.not_prime_of_dvd_of_lt ha_dvd_Q ha_ge2 (by nlinarith)
  · intro hpp
    obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff _).mp hpp
    set qa := a.minFac
    set qb := b.minFac
    have hqa_prime : qa.Prime := Nat.minFac_prime (by omega)
    have hqb_prime : qb.Prime := Nat.minFac_prime (by omega)
    have hqa_eq : qa = p :=
      Nat.prime_eq_prime_of_dvd_pow hqa_prime hp (hpk ▸ dvd_trans (Nat.minFac_dvd a) ha_dvd_Q)
    have hqb_eq : qb = p :=
      Nat.prime_eq_prime_of_dvd_pow hqb_prime hp (hpk ▸ dvd_trans (Nat.minFac_dvd b) hb_dvd_Q)
    have hp_dvd_a : p ∣ a := hqa_eq ▸ Nat.minFac_dvd a
    have hp_dvd_b : p ∣ b := hqb_eq ▸ Nat.minFac_dvd b
    have hp_dvd_1 : p ∣ 1 := hab_cop ▸ Nat.dvd_gcd hp_dvd_a hp_dvd_b
    exact hp.not_dvd_one hp_dvd_1

private lemma example3_not_prime_and_not_isPrimePow_of_lt_nine {n d : ℕ} (hn : n < 9)
    (hd : 0 < d) (hdn : d < n) (hdZ : d ∣ (example3Poly.eval (n : ℤ)).natAbs) :
    ¬ ((example3Poly.eval (n : ℤ)).natAbs / d).Prime ∧
      ¬ IsPrimePow ((example3Poly.eval (n : ℤ)).natAbs / d) := by
  have hZ : ∀ m : ℕ, (example3Poly.eval (m : ℤ)).natAbs = (9 - m + 72 * m ^ 18 : ℤ).natAbs := by
    intro m; rw [example3Poly_eval_nat]
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 13 23 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num) ⟨63125, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 3 13 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num) ⟨715237826, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 49 53 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num) ⟨1905199201, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 19 146609 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num) ⟨98600324, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 15 351971 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num) ⟨1385022607, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 10 37 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num) ⟨316880483917709, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 73 3659 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num) ⟨4855869343307, by rw [hZ]; norm_num⟩

private lemma example3_not_prime_nine {d : ℕ} (hd : 0 < d) (hdn : d < 9)
    (hdZ : d ∣ (example3Poly.eval 9).natAbs) :
    ¬ ((example3Poly.eval 9).natAbs / d).Prime := by
  have hev : (example3Poly.eval 9).natAbs = 8 * 3 ^ 38 := by
    rw [example3Poly_eval_nine]; norm_num
  rw [hev]
  have hcop : Nat.Coprime d (3 ^ 38) ∨ d = 3 ∨ d = 6 := by
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by decide) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  have hdvd9 : 9 ∣ 8 * 3 ^ 38 / d := by
    rcases hcop with hcop | rfl | rfl
    · have hd8 : d ∣ 8 := hcop.dvd_of_dvd_mul_right (hev ▸ hdZ)
      have hmul : 8 * 3 ^ 38 / d = (8 / d) * 3 ^ 38 := by
        rw [Nat.div_mul_right_comm hd8]
      rw [hmul]
      exact dvd_mul_of_dvd_right (by norm_num : 9 ∣ 3 ^ 38) _
    · norm_num
    · norm_num
  have hgt9 : 9 < 8 * 3 ^ 38 / d := by
    have hle : 8 * 3 ^ 38 / 8 ≤ 8 * 3 ^ 38 / d := Nat.div_le_div_left (by omega) hd
    have hgt : 9 < 8 * 3 ^ 38 / 8 := by norm_num
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd9 (by decide) hgt9

private lemma example3_not_prime_and_not_isPrimePow_of_ten_le_lt_twentyEight {n d : ℕ}
    (hn10 : 10 ≤ n) (hn28 : n < 28) (hd : 0 < d) (hdn : d < n)
    (hdZ : d ∣ (example3Poly.eval (n : ℤ)).natAbs) :
    ¬ ((example3Poly.eval (n : ℤ)).natAbs / d).Prime ∧
      ¬ IsPrimePow ((example3Poly.eval (n : ℤ)).natAbs / d) := by
  have hZ : ∀ m : ℕ, (example3Poly.eval (m : ℤ)).natAbs = (9 - m + 72 * m ^ 18 : ℤ).natAbs := by
    intro m; rw [example3Poly_eval_nat]
  rcases (show n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
      n = 27 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 103 26777 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨26105580394129, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 14 23 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨1243211324756026915, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 15 547 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨233623399905391537, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 23 325729 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨1080758291140252, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 31 53 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨18706803106004775089, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 26 1364207889263446514423
      (by rw [hZ]; norm_num) hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨3, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 65 281 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨18615405790671473057, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 64 179 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨88385307310481511815, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 31 63 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨1450558823052406915223, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 111366207829 33659982536899
      (by rw [hZ]; norm_num) hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨2, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 29 10009873 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨65019833504587817, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 60 4759397 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨159065728468555709, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 1681502357 12481686390454907
      (by rw [hZ]; norm_num) hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨5, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 337 346556180285545810892621
      (by rw [hZ]; norm_num) hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨2, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 57 40285589 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨218831720000583509, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 56 49369 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨378974767437349829881, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 1543 21227 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨64803462910181742155, by rw [hZ]; norm_num⟩
  · refine not_prime_and_not_isPrimePow_div_of_coprime_dvd 50 227 (by rw [hZ]; norm_num)
      hd hdn hdZ (by decide) (by norm_num) (by norm_num)
      ⟨368879388917963374247409, by rw [hZ]; norm_num⟩

private lemma example3_not_prime_of_lt_twentyEight {n d : ℕ} (hn : n < 28)
    (hd : 0 < d) (hdn : d < n) (hdZ : d ∣ (example3Poly.eval (n : ℤ)).natAbs) :
    ¬ ((example3Poly.eval (n : ℤ)).natAbs / d).Prime := by
  rcases Nat.lt_trichotomy n 9 with h9 | rfl | hgt9
  · exact (example3_not_prime_and_not_isPrimePow_of_lt_nine h9 hd hdn hdZ).1
  · exact example3_not_prime_nine hd hdn hdZ
  · exact (example3_not_prime_and_not_isPrimePow_of_ten_le_lt_twentyEight hgt9 hn hd hdn hdZ).1

/-- Minimality of $n = 9$ for the prime-power irreducibility criterion on
$Z = 9 - x + 72 x^{18}$: no $n < 9$ satisfies its divisibility and prime-power hypotheses
for any $\alpha > 0$ and $d > 0$. -/
theorem example3Poly_minimal_theorem_1 {n d : ℕ} (hn9 : n < 9) {α : ℝ} (hα : 0 < α)
    (hd : 0 < d) (hnd : α + (d : ℝ) ≤ (n : ℝ)) (hdZ : d ∣ (example3Poly.eval (n : ℤ)).natAbs) :
    ¬ (((example3Poly.eval (n : ℤ)).natAbs / d).Prime ∨
      (IsPrimePow ((example3Poly.eval (n : ℤ)).natAbs / d) ∧
        Nat.Coprime ((example3Poly.eval (n : ℤ)).natAbs / d)
          (example3Poly.derivative.eval (n : ℤ)).natAbs)) := by
  have hdn : d < n := by
    have hlt : (d : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hlt
  have hboth := example3_not_prime_and_not_isPrimePow_of_lt_nine hn9 hd hdn hdZ
  rintro (hp | ⟨hpp, _⟩)
  · exact hboth.1 hp
  · exact hboth.2 hpp

/-- Minimality of $n = 28$ for the prime-value criterion on $Z = 9 - x + 72 x^{18}$:
no $n < 28$ satisfies $n \ge \alpha + d$ and $Z(n) = \pm p d$ for any $\alpha > 0$,
$d \in \mathbb{N}$, and prime $p$. -/
theorem example3Poly_minimal_theorem_A {n d p : ℕ} (hn28 : n < 28) {α : ℝ} (hα : 0 < α)
    (hp : p.Prime) (hnd : α + (d : ℝ) ≤ (n : ℝ)) :
    ¬ (example3Poly.eval (n : ℤ) = (p : ℤ) * d ∨
      example3Poly.eval (n : ℤ) = -((p : ℤ) * d)) := by
  intro heval
  have hnat : (example3Poly.eval (n : ℤ)).natAbs = p * d := by
    rcases heval with h | h <;> rw [h]
    · rw [← Int.natCast_mul, Int.natAbs_natCast]
    · rw [Int.natAbs_neg, ← Int.natCast_mul, Int.natAbs_natCast]
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have h0 : (example3Poly.eval (n : ℤ)).natAbs = 0 := by simpa using hnat
      have hpos : 0 < (example3Poly.eval (n : ℤ)).natAbs := by
        rw [example3Poly_eval_nat]
        rcases (show n ≤ 9 ∨ 10 ≤ n by omega) with hle9 | hge10
        · have h1 : (0 : ℤ) ≤ 9 - (n : ℤ) := by omega
          have h2 : (0 : ℤ) < 72 * (n : ℤ) ^ 18 := by
            have hn_pos : (0 : ℤ) < n := by
              have : (0 : ℝ) < (n : ℝ) := by linarith
              exact_mod_cast this
            positivity
          omega
        · have h1 : (n : ℤ) ≤ (n : ℤ) ^ 18 := by
            exact_mod_cast Nat.le_self_pow (by decide : 18 ≠ 0) n
          have : (0 : ℤ) < 9 - (n : ℤ) + 72 * (n : ℤ) ^ 18 := by linarith
          omega
      omega
    · exact hd_pos
  have hdn : d < n := by
    have hlt : (d : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hlt
  have hdZ : d ∣ (example3Poly.eval (n : ℤ)).natAbs := ⟨p, by rw [hnat, mul_comm]⟩
  have hnot := example3_not_prime_of_lt_twentyEight hn28 hd_pos hdn hdZ
  have hquot : (example3Poly.eval (n : ℤ)).natAbs / d = p := by
    rw [hnat, Nat.mul_div_cancel p hd_pos]
  exact hnot (hquot ▸ hp)

/-- Minimality of $n = 28$ for the Cauchy-bound criterion on $Z = 9 - x + 72 x^{18}$:
no $n < 28$ satisfies $n \ge 1 + H + d$ and $Z(n) = \pm p^k d$ for any $d \in \mathbb{N}$,
$k \ge 1$, and prime $p \nmid d$. -/
theorem example3Poly_minimal_theorem_B {n d k p : ℕ} (hn28 : n < 28) (hk : 0 < k)
    (hp : p.Prime) (hnd : ¬ p ∣ d)
    (hn : 1 + coeffRatioMax example3Poly + (d : ℝ) ≤ (n : ℝ))
    (heval : example3Poly.eval (n : ℤ) = (p : ℤ) ^ k * d ∨
      example3Poly.eval (n : ℤ) = -((p : ℤ) ^ k * d)) :
    False := by
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact False.elim (hnd (dvd_zero p))
    · exact hd_pos
  have hdn : d < n := by
    have := coeffRatioMax_nonneg example3Poly
    have hlt : (d : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hlt
  have hnat : (example3Poly.eval (n : ℤ)).natAbs = p ^ k * d := by
    rcases heval with h | h <;> rw [h]
    · rw [← Int.natCast_pow, ← Int.natCast_mul, Int.natAbs_natCast]
    · rw [Int.natAbs_neg, ← Int.natCast_pow, ← Int.natCast_mul, Int.natAbs_natCast]
  have hdZ : d ∣ (example3Poly.eval (n : ℤ)).natAbs := ⟨p ^ k, by rw [hnat, mul_comm]⟩
  have hquot : (example3Poly.eval (n : ℤ)).natAbs / d = p ^ k := by
    rw [hnat, Nat.mul_div_cancel (p ^ k) hd_pos]
  rcases Nat.lt_trichotomy n 9 with h9 | rfl | hgt9
  · have hboth := example3_not_prime_and_not_isPrimePow_of_lt_nine h9 hd_pos hdn hdZ
    rw [hquot] at hboth
    exact hboth.2 (hp.isPrimePow.pow hk.ne')
  · have hev9 : (example3Poly.eval 9).natAbs = 8 * 3 ^ 38 := by
      rw [example3Poly_eval_nine]; norm_num
    change (example3Poly.eval 9).natAbs = p ^ k * d at hnat
    rw [hev9] at hnat
    have hcop_p3 : p = 3 ∨ Nat.Coprime p 3 := (Nat.coprime_or_dvd_of_prime hp 3).symm.imp
      (fun hdvd3 ↦ (Nat.prime_dvd_prime_iff_eq hp (by decide : (3 : ℕ).Prime)).mp hdvd3) id
    rcases hcop_p3 with rfl | hcop
    · have hd8 : d ∣ 8 := by
        have hcop_d3 : Nat.Coprime d (3 ^ 38) := by
          rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · exact absurd (dvd_refl 3) hnd
          · decide
          · decide
          · exact absurd (by decide : 3 ∣ 6) hnd
          · decide
          · decide
        exact hcop_d3.dvd_of_dvd_mul_right ⟨3 ^ k, by rw [hnat, mul_comm]⟩
      have hd_eq : d = 8 := by
        rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h2 : 2 ∣ 3 ^ k := ⟨4 * 3 ^ 38, by omega⟩
          exact absurd (Nat.prime_eq_prime_of_dvd_pow (by decide) hp h2) (by decide)
        · have h2 : 2 ∣ 3 ^ k := ⟨2 * 3 ^ 38, by omega⟩
          exact absurd (Nat.prime_eq_prime_of_dvd_pow (by decide) hp h2) (by decide)
        · exact absurd (dvd_refl 3) hnd
        · have h2 : 2 ∣ 3 ^ k := ⟨3 ^ 38, by omega⟩
          exact absurd (Nat.prime_eq_prime_of_dvd_pow (by decide) hp h2) (by decide)
        · exact absurd hd8 (by decide)
        · exact absurd (by decide : 3 ∣ 6) hnd
        · exact absurd hd8 (by decide)
        · rfl
      rw [hd_eq, example3Poly_coeffRatioMax] at hn
      norm_num at hn
    · have hp_dvd : p ∣ 8 * 3 ^ 38 := by
        rw [hnat]
        exact dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') d
      have hp_dvd_8 : p ∣ 8 := (hcop.pow_right 38).dvd_of_dvd_mul_right hp_dvd
      have hp2 : p = 2 := by
        have h2 : p ∣ 2 ^ 3 := by simpa using hp_dvd_8
        exact Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h2
      subst hp2
      have h8 : 2 ^ k * d = 8 * 3 ^ 38 := hnat.symm
      have h3k_dvd : 3 ^ 38 ∣ d := by
        have hcop_23 : Nat.Coprime (2 ^ k) (3 ^ 38) :=
          Nat.coprime_pow_primes k 38 Nat.prime_two (by decide) (by decide)
        exact hcop_23.symm.dvd_of_dvd_mul_left ⟨8, by rw [h8, mul_comm]⟩
      have : 3 ^ 38 ≤ d := Nat.le_of_dvd hd_pos h3k_dvd
      omega
  · have hboth := example3_not_prime_and_not_isPrimePow_of_ten_le_lt_twentyEight hgt9 hn28
      hd_pos hdn hdZ
    rw [hquot] at hboth
    exact hboth.2 (hp.isPrimePow.pow hk.ne')

end Papers.arxiv_2301_00107
