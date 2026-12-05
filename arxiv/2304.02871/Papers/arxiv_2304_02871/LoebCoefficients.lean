module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bunder, Joseph Tonien, "On the
   linear space of the two-sided generalized Fibonacci sequences", arXiv:2304.02871,
   https://arxiv.org/abs/2304.02871v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LabeledCounting
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Cast.Field
import Mathlib.Tactic.Ring

/-!
# Loeb Generalized Binomial and Multinomial Coefficients

This module formalizes the integer-indexed generalized binomial coefficients
$\left\langle \binom{n}{i} \right\rangle$ of Loeb and the generalized multinomial coefficients
$\left\langle (i_1, \dots, i_t) \right\rangle$ introduced by Bunder and Tonien to express
two-sided generalized Fibonacci sequences across all integer indices, proved in Lean with
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_02871.genBinom`: Loeb generalized binomial coefficient
  $\left\langle \binom{n}{i} \right\rangle$ for $(n, i) \in \mathbb{Z}^2$, defined via
  `Ring.choose`.
* `Papers.arxiv_2304_02871.genBinom_sub_one_add`: Pascal recursion
  $\left\langle \binom{n-1}{i} \right\rangle + \left\langle \binom{n-1}{i-1} \right\rangle =
  \left\langle \binom{n}{i} \right\rangle$ for all $n, i \in \mathbb{Z}$.
* `Papers.arxiv_2304_02871.genBinom_eq_intFallingFactorial_div` and
  `Papers.arxiv_2304_02871.genBinom_eq_piecewise`: falling-factorial quotient and piecewise
  classical binomial representations on $0 \le i \le n$ and $i \le n \le -1$.
* `Papers.arxiv_2304_02871.not_unique_genBinom_of_diag_and_pascal`: counterexample showing
  unit diagonal and Pascal recursion alone do not uniquely determine `genBinom`.
* `Papers.arxiv_2304_02871.eq_genBinom_of_pascal`: uniqueness characterization of `genBinom`
  from unit diagonal, Pascal recursion, and classical zero-column values.
* `Papers.arxiv_2304_02871.suffixSum`, `Papers.arxiv_2304_02871.weightedSum`, and
  `Papers.arxiv_2304_02871.suffixSumEquiv`: suffix-sum equivalence on
  $\mathrm{Fin}\,t \to \mathbb{Z}$ and the identity $\sum_r s_r = \sum_r (r + 1) a_r$.
* `Papers.arxiv_2304_02871.genMultinom`: generalized multinomial coefficient
  $\left\langle (a_1, \dots, a_t) \right\rangle = \prod_r \left\langle \binom{s_r}{s_{r+1}}
  \right\rangle$.
* `Papers.arxiv_2304_02871.genMultinom_eq_sum_sub_one`: generalized Pascal recursion for
  generalized multinomial coefficients.
* `Papers.arxiv_2304_02871.genMultinom_eq_piecewise`: piecewise formula expressing
  generalized multinomial coefficients via classical multinomial coefficients.

## Source correspondence

* Section 3 (`arXiv:2304.02871`, equations (3)–(5) and value table): `genBinom`,
  `genBinom_sub_one_add`, `genBinom_mul_factorial`, `genBinom_eq_intFallingFactorial_div`,
  `cast_genBinom_eq_intFallingFactorial_div`, `genBinom_eq_piecewise`,
  `not_unique_genBinom_of_diag_and_pascal`, `eq_genBinom_of_pascal`.
* Section 4 (`arXiv:2304.02871`, Definition 3, equation (10), and the unnumbered classification
  theorem connecting generalized and classical multinomials): `suffixSum`, `weightedSum`,
  `suffixSumEquiv`, `genMultinom`, `multinomial_univ_eq_prod_choose`, `genMultinom_natCast`,
  `genMultinom_eq_prod_intFallingFactorial_div`,
  `cast_genMultinom_eq_prod_intFallingFactorial_div`, `genMultinom_eq_sum_sub_one`,
  `genMultinom_ne_zero_iff`, `genMultinom_eq_piecewise`.

## Formalization Notes

* Section 3 (`main.tex` lines 159–164 and 682–698): the paper asserts that the diagonal
  condition $\left\langle \binom{n}{n} \right\rangle = 1$ for all $n \in \mathbb{Z}$ together
  with Pascal's recursion $\left\langle \binom{n-1}{i} \right\rangle +
  \left\langle \binom{n-1}{i-1} \right\rangle = \left\langle \binom{n}{i} \right\rangle$
  uniquely determines $\left\langle \binom{n}{i} \right\rangle$. In fact,
  $f(n, i) = \left\langle \binom{n}{i} \right\rangle + \left\langle \binom{n-1}{i} \right\rangle$
  satisfies $f(n, n) = 1$ for all $n \in \mathbb{Z}$, Pascal's recursion for all
  $n, i \in \mathbb{Z}$, and $f(n, i) = 0$ for all $n < i$, yet $f(1, 0) = 2 \neq 1$
  (`not_unique_genBinom_of_diag_and_pascal`). Requiring additionally that
  $\left\langle \binom{n}{0} \right\rangle = 1$ for all $n \in \mathbb{N}$ repairs uniqueness
  (`eq_genBinom_of_pascal`).
-/

public section

open scoped Nat

namespace Papers.arxiv_2304_02871

open SimpleGraph

/-! ### Loeb generalized binomial coefficient -/

/-- Linking `SimpleGraph.intFallingFactorial` to `Ring.choose` on `ℤ`:
`Ring.choose n m * m ! = intFallingFactorial n m`. -/
private theorem choose_mul_factorial_eq_intFallingFactorial (n : ℤ) (m : ℕ) :
    Ring.choose n m * (m ! : ℤ) = intFallingFactorial n m := by
  have hpoch : (descPochhammer ℤ m).smeval n = intFallingFactorial n m := by
    induction m with
    | zero => simp [descPochhammer_zero, intFallingFactorial_zero]
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, ih, intFallingFactorial_succ]
      simp [mul_comm]
  have hring := Ring.descPochhammer_eq_factorial_smul_choose n m
  rw [hpoch, nsmul_eq_mul, mul_comm] at hring
  exact hring.symm

/-- The Loeb generalized binomial coefficient $\left\langle \binom{n}{i} \right\rangle$ on
all integer pairs `(n, i)`, given by `Ring.choose n (n - i).natAbs` when `i ≤ n` and `0`
otherwise. -/
def genBinom (n i : ℤ) : ℤ :=
  if i ≤ n then Ring.choose n (n - i).natAbs else 0

/-- Unfolding lemma for `genBinom`. -/
theorem genBinom_def (n i : ℤ) :
    genBinom n i = if i ≤ n then Ring.choose n (n - i).natAbs else 0 := by
  rfl

/-- Multiplicative falling-factorial law $\left\langle \binom{n}{i} \right\rangle (n - i)! =
n^{\underline{n-i}}$ for `i ≤ n`. -/
theorem genBinom_mul_factorial (n i : ℤ) (h : i ≤ n) :
    genBinom n i * (((n - i).natAbs)! : ℤ) = intFallingFactorial n (n - i).natAbs := by
  rw [genBinom, ite_eq_left h]
  exact choose_mul_factorial_eq_intFallingFactorial n (n - i).natAbs

/-- Exact integer quotient formula for `genBinom` in terms of `intFallingFactorial`. -/
theorem genBinom_eq_intFallingFactorial_div (n i : ℤ) :
    genBinom n i =
      if i ≤ n then intFallingFactorial n (n - i).natAbs / (((n - i).natAbs)! : ℤ) else 0 := by
  split_ifs with h
  · rw [← genBinom_mul_factorial n i h,
      Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · rw [genBinom, ite_eq_right h]

/-- Exact rational quotient formula for `genBinom` in terms of `intFallingFactorial`. -/
theorem cast_genBinom_eq_intFallingFactorial_div (n i : ℤ) :
    (genBinom n i : ℚ) =
      if i ≤ n then
        (intFallingFactorial n (n - i).natAbs : ℚ) / (((n - i).natAbs)! : ℚ)
      else 0 := by
  split_ifs with h
  · rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact_mod_cast genBinom_mul_factorial n i h
  · rw [genBinom, ite_eq_right h, Int.cast_zero]

/-- `genBinom n i` vanishes whenever `n < i`. -/
theorem genBinom_eq_zero_of_lt {n i : ℤ} (h : n < i) : genBinom n i = 0 := by
  rw [genBinom, ite_eq_right (not_le.mpr h)]

/-- Diagonal identity $\left\langle \binom{n}{n} \right\rangle = 1$ for all integers `n`. -/
@[simp, grind =]
theorem genBinom_self (n : ℤ) : genBinom n n = 1 := by
  simp [genBinom]

/-- Pascal recursion $\left\langle \binom{n-1}{i} \right\rangle +
\left\langle \binom{n-1}{i-1} \right\rangle = \left\langle \binom{n}{i} \right\rangle$ for all
integers `n` and `i`. -/
theorem genBinom_sub_one_add (n i : ℤ) :
    genBinom (n - 1) i + genBinom (n - 1) (i - 1) = genBinom n i := by
  rcases lt_trichotomy n i with hlt | rfl | hgt
  · rw [genBinom_eq_zero_of_lt (by omega), genBinom_eq_zero_of_lt (by omega),
      genBinom_eq_zero_of_lt hlt, add_zero]
  · rw [genBinom_eq_zero_of_lt (by omega), genBinom_self, genBinom_self, zero_add]
  · set k := (n - 1 - i).natAbs
    have hk1 : (n - 1 - (i - 1)).natAbs = k + 1 := by omega
    have hk2 : (n - i).natAbs = k + 1 := by omega
    rw [genBinom, ite_eq_left (by omega), genBinom, ite_eq_left (by omega),
      genBinom, ite_eq_left (by omega)]
    change Ring.choose (n - 1) k + Ring.choose (n - 1) (n - 1 - (i - 1)).natAbs =
      Ring.choose n (n - i).natAbs
    rw [hk1, hk2]
    have hn : n = (n - 1) + 1 := by ring
    conv_rhs => rw [hn, Ring.choose_succ_succ]

/-- On natural numbers, `genBinom` agrees with the classical binomial coefficient `Nat.choose`. -/
@[simp, grind =]
theorem genBinom_natCast (n i : ℕ) : genBinom (n : ℤ) (i : ℤ) = (n.choose i : ℤ) := by
  by_cases h : i ≤ n
  · rw [genBinom, ite_eq_left (by exact_mod_cast h)]
    have habs : ((n : ℤ) - (i : ℤ)).natAbs = n - i := by omega
    rw [habs, Ring.choose_natCast, Nat.choose_symm h]
  · rw [genBinom_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- On the nonnegative quadrant `0 ≤ i ≤ n`, `genBinom n i` equals `(n.natAbs).choose i.natAbs`. -/
theorem genBinom_of_nonneg {n i : ℤ} (hi : 0 ≤ i) (hin : i ≤ n) :
    genBinom n i = (n.natAbs.choose i.natAbs : ℤ) := by
  have hn_eq : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_trans hi hin)).symm
  have hi_eq : i = (i.natAbs : ℤ) := (Int.natAbs_of_nonneg hi).symm
  conv_lhs => rw [hn_eq, hi_eq]
  exact genBinom_natCast n.natAbs i.natAbs

/-- For `0 ≤ n`, $\left\langle \binom{n}{0} \right\rangle = 1$. -/
@[simp]
theorem genBinom_zero_right_of_nonneg {n : ℤ} (hn : 0 ≤ n) : genBinom n 0 = 1 := by
  rw [genBinom_of_nonneg le_rfl hn]; simp

/-- In the mixed quadrant `0 ≤ n` and `i < 0`, `genBinom n i = 0`. -/
theorem genBinom_eq_zero_of_nonneg_of_neg {n i : ℤ} (hn : 0 ≤ n) (hi : i < 0) :
    genBinom n i = 0 := by
  have hlt : n.natAbs < (n - i).natAbs := by omega
  have hn_eq : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hn).symm
  rw [genBinom, ite_eq_left (by omega)]
  conv_lhs => arg 1; rw [hn_eq]
  rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- On the negative quadrant `i ≤ n ≤ -1`, `genBinom n i` equals
$(-1)^{i+n} \binom{-i-1}{-n-1}$. -/
theorem genBinom_of_neg {n i : ℤ} (hn : n ≤ -1) (hin : i ≤ n) :
    genBinom n i =
      (-1 : ℤ) ^ (i + n).natAbs * ((-i - 1).natAbs.choose (-n - 1).natAbs : ℤ) := by
  set u := (-n - 1).natAbs
  set m := (n - i).natAbs
  have hneg_n : n = -((u + 1 : ℕ) : ℤ) := by omega
  have hmu : (-i - 1).natAbs = m + u := by omega
  have hsum_um : ((u + 1 : ℕ) : ℤ) + (m : ℤ) - 1 = ((-i - 1).natAbs : ℤ) := by
    rw [hmu]; push_cast; ring
  have hchoose_symm : (-i - 1).natAbs.choose m = (-i - 1).natAbs.choose u :=
    Nat.choose_symm_of_eq_add hmu
  have hpar : (i + n).natAbs = m + 2 * (u + 1) := by omega
  rw [genBinom, ite_eq_left hin]
  change Ring.choose n m = _
  rw [hpar, hneg_n, Ring.choose_neg]
  simp only [Units.smul_def, Int.negOnePow_def, zpow_natCast, hsum_um, Ring.choose_natCast,
    hchoose_symm, pow_add, pow_mul]
  norm_num

/-- Equivalent negative-quadrant formula with sign exponent `(n - i).natAbs`. -/
theorem genBinom_of_neg' {n i : ℤ} (hn : n ≤ -1) (hin : i ≤ n) :
    genBinom n i =
      (-1 : ℤ) ^ (n - i).natAbs * ((-i - 1).natAbs.choose (-n - 1).natAbs : ℤ) := by
  rw [genBinom_of_neg hn hin]
  have hpar : (i + n).natAbs = (n - i).natAbs + 2 * ((-n - 1).natAbs + 1) := by omega
  rw [hpar, pow_add, pow_mul]; norm_num

/-- Piecewise expression of `genBinom` in terms of classical binomial coefficients. -/
theorem genBinom_eq_piecewise (n i : ℤ) :
    genBinom n i =
      if 0 ≤ i ∧ i ≤ n then
        (n.natAbs.choose i.natAbs : ℤ)
      else if i ≤ n ∧ n ≤ -1 then
        (-1 : ℤ) ^ (i + n).natAbs * ((-i - 1).natAbs.choose (-n - 1).natAbs : ℤ)
      else 0 := by
  split_ifs with h1 h2
  · exact genBinom_of_nonneg h1.1 h1.2
  · exact genBinom_of_neg h2.2 h2.1
  · by_cases hle : i ≤ n
    · exact genBinom_eq_zero_of_nonneg_of_neg (by omega) (by omega)
    · exact genBinom_eq_zero_of_lt (by omega)

/-- Characterization of the nonvanishing locus of `genBinom`. -/
theorem genBinom_ne_zero_iff {n i : ℤ} :
    genBinom n i ≠ 0 ↔ (0 ≤ i ∧ i ≤ n) ∨ (i ≤ n ∧ n ≤ -1) := by
  rw [genBinom_eq_piecewise]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ Or.inl h1,
      fun _ ↦ Int.natCast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'⟩
  · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ mul_ne_zero (pow_ne_zero _ (by decide))
      (Int.natCast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')⟩
  · simp [h1, h2]

/-! ### Uniqueness characterization and Case-1 counterexample for `genBinom` -/

/-- Counterexample showing that unit diagonal $\left\langle \binom{n}{n} \right\rangle = 1$
and Pascal's recursion alone (even together with vanishing for $n < i$) do not uniquely
determine `genBinom`: $f(n, i) = \left\langle \binom{n}{i} \right\rangle +
\left\langle \binom{n-1}{i} \right\rangle$ satisfies all three conditions while
$f(1, 0) = 2 \neq 1 = \left\langle \binom{1}{0} \right\rangle$. -/
theorem not_unique_genBinom_of_diag_and_pascal :
    ∃ f : ℤ → ℤ → ℤ,
      (∀ n : ℤ, f n n = 1) ∧
      (∀ n i : ℤ, f (n - 1) i + f (n - 1) (i - 1) = f n i) ∧
      (∀ n i : ℤ, n < i → f n i = 0) ∧
      f ≠ genBinom := by
  refine ⟨fun n i ↦ genBinom n i + genBinom (n - 1) i, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    rw [genBinom_self, genBinom_eq_zero_of_lt (by omega), add_zero]
  · intro n i
    calc (genBinom (n - 1) i + genBinom (n - 1 - 1) i) +
            (genBinom (n - 1) (i - 1) + genBinom (n - 1 - 1) (i - 1))
        = (genBinom (n - 1) i + genBinom (n - 1) (i - 1)) +
            (genBinom (n - 1 - 1) i + genBinom (n - 1 - 1) (i - 1)) := by ring
      _ = genBinom n i + genBinom (n - 1) i := by
          rw [genBinom_sub_one_add n i, genBinom_sub_one_add (n - 1) i]
  · intro n i hlt
    dsimp only
    rw [genBinom_eq_zero_of_lt hlt, genBinom_eq_zero_of_lt (by omega), add_zero]
  · intro heq
    have h10 : genBinom 1 0 + genBinom 0 0 = genBinom 1 0 := by
      simpa using congrFun (congrFun heq 1) 0
    have hgb10 : genBinom 1 0 = 1 := by decide
    have hgb00 : genBinom 0 0 = 1 := genBinom_self 0
    omega

/-- Any integer kernel `f : ℤ → ℤ → ℤ` satisfying unit diagonal, Pascal's recursion, and
`f n 0 = 1` for all `n : ℕ` coincides with `genBinom`. -/
theorem eq_genBinom_of_pascal {f : ℤ → ℤ → ℤ}
    (hdiag : ∀ n : ℤ, f n n = 1)
    (hpascal : ∀ n i : ℤ, f (n - 1) i + f (n - 1) (i - 1) = f n i)
    (hzero : ∀ n : ℕ, f (n : ℤ) 0 = 1) :
    f = genBinom := by
  let d : ℤ → ℤ → ℤ := fun n i ↦ f n i - genBinom n i
  have hd_diag : ∀ n : ℤ, d n n = 0 := fun n ↦ by simp [d, hdiag n]
  have hd_pascal : ∀ n i : ℤ, d (n - 1) i + d (n - 1) (i - 1) = d n i := fun n i ↦ by
    simp only [d]; linarith [hpascal n i, genBinom_sub_one_add n i]
  have hd_zero : ∀ n : ℕ, d (n : ℤ) 0 = 0 := fun n ↦ by
    simp [d, hzero n, genBinom_zero_right_of_nonneg (Int.natCast_nonneg n)]
  have h_gt : ∀ (k : ℕ) (n : ℤ), d n (n + (k : ℤ) + 1) = 0 := by
    intro k; induction k with
    | zero =>
      intro n; have hp := hd_pascal (n + 1) (n + 1)
      rw [Nat.cast_zero, add_zero]; simp only [add_sub_cancel_right, hd_diag] at hp; linarith
    | succ k ih =>
      intro n; have hp := hd_pascal (n + 1) (n + 1 + (k : ℤ) + 1)
      have h1 : n + 1 - 1 = n := by omega
      have h2 : n + 1 + (k : ℤ) + 1 - 1 = n + (k : ℤ) + 1 := by omega
      have h3 : n + 1 + (k : ℤ) + 1 = n + ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [h1, h2, ih n, ih (n + 1), h3] at hp; linarith
  have h_ge : ∀ n i : ℤ, n ≤ i → d n i = 0 := fun n i hle ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hd_diag n
    · have hi : i = n + ((i - n - 1).natAbs : ℤ) + 1 := by omega
      rw [hi]; exact h_gt _ n
  have h_nonpos : ∀ (k a : ℕ), d (a : ℤ) (-(k : ℤ)) = 0 := by
    intro k; induction k with
    | zero => intro a; simpa using hd_zero a
    | succ k ih =>
      intro a; have hp := hd_pascal ((a + 1 : ℕ) : ℤ) (-(k : ℤ))
      have h1 : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
      have h2 : -(k : ℤ) - 1 = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [h1, h2, ih a, ih (a + 1)] at hp; linarith
  have h_row0 : ∀ i : ℤ, d 0 i = 0 := fun i ↦ by
    by_cases hi : 0 ≤ i
    · exact h_ge 0 i hi
    · have hi_eq : i = -(((-i).natAbs : ℤ)) := by omega
      rw [hi_eq]; exact h_nonpos (-i).natAbs 0
  have h_up : ∀ (a : ℕ) (i : ℤ), d (a : ℤ) i = 0 := by
    intro a; induction a with
    | zero => exact h_row0
    | succ a ih =>
      intro i; have hp := hd_pascal ((a + 1 : ℕ) : ℤ) i
      have h1 : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
      rw [h1, ih i, ih (i - 1)] at hp; linarith
  have h_down : ∀ (m : ℕ) (i : ℤ), d (-(m : ℤ)) i = 0 := by
    intro m; induction m with
    | zero => simpa using h_row0
    | succ m ihm =>
      have h_step : ∀ (r : ℕ) (i : ℤ), -(((m + 1 : ℕ) : ℤ)) - i ≤ (r : ℤ) →
          d (-(((m + 1 : ℕ) : ℤ))) i = 0 := by
        intro r; induction r with
        | zero => intro i hr; exact h_ge _ _ (by omega)
        | succ r ihr =>
          intro i hr
          by_cases hle : -(((m + 1 : ℕ) : ℤ)) - i ≤ (r : ℤ)
          · exact ihr i hle
          · have hp := hd_pascal (-(m : ℤ)) (i + 1)
            have h1 : -(m : ℤ) - 1 = -(((m + 1 : ℕ) : ℤ)) := by push_cast; ring
            have h2 : i + 1 - 1 = i := by omega
            rw [h1, h2, ihr (i + 1) (by omega), ihm (i + 1)] at hp; linarith
      exact fun i ↦ h_step (-(((m + 1 : ℕ) : ℤ)) - i).natAbs i (by omega)
  funext n i
  suffices d n i = 0 by dsimp [d] at this; linarith
  by_cases hn : 0 ≤ n
  · rw [← Int.natAbs_of_nonneg hn]; exact h_up n.natAbs i
  · have hn_eq : n = -(((-n).natAbs : ℤ)) := by omega
    rw [hn_eq]; exact h_down (-n).natAbs i

/-- Any integer extension of `Nat.choose` satisfying unit diagonal and Pascal's recursion
coincides with `genBinom`. -/
theorem eq_genBinom_of_extends_choose {f : ℤ → ℤ → ℤ}
    (hdiag : ∀ n : ℤ, f n n = 1)
    (hpascal : ∀ n i : ℤ, f (n - 1) i + f (n - 1) (i - 1) = f n i)
    (hchoose : ∀ n i : ℕ, f (n : ℤ) (i : ℤ) = (n.choose i : ℤ)) :
    f = genBinom :=
  eq_genBinom_of_pascal hdiag hpascal fun n ↦ by simpa using hchoose n 0

/-! ### Value table spot-checks -/

/-- Spot-check $\left\langle \binom{-1}{-6} \right\rangle = -1$. -/
theorem genBinom_neg_one_neg_six : genBinom (-1) (-6) = -1 := by decide

/-- Spot-check $\left\langle \binom{-2}{-6} \right\rangle = 5$. -/
theorem genBinom_neg_two_neg_six : genBinom (-2) (-6) = 5 := by decide

/-- Spot-check $\left\langle \binom{-3}{-6} \right\rangle = -10$. -/
theorem genBinom_neg_three_neg_six : genBinom (-3) (-6) = -10 := by decide

/-- Spot-check $\left\langle \binom{-4}{-6} \right\rangle = 10$. -/
theorem genBinom_neg_four_neg_six : genBinom (-4) (-6) = 10 := by decide

/-- Spot-check $\left\langle \binom{6}{3} \right\rangle = 20$. -/
theorem genBinom_six_three : genBinom 6 3 = 20 := by decide

/-- Spot-check $\left\langle \binom{0}{-1} \right\rangle = 0$. -/
theorem genBinom_zero_neg_one : genBinom 0 (-1) = 0 := by decide

/-! ### Suffix sums and weighted sums on `Fin t → ℤ` -/

/-- The suffix sum $s_r = \sum_{m \ge r} a_m$ of a tuple `a : Fin t → ℤ` starting at `r`. -/
def suffixSum {t : ℕ} (a : Fin t → ℤ) (r : Fin t) : ℤ :=
  ∑ m ∈ Finset.Ici r, a m

/-- The index-weighted sum $\sum_{r=0}^{t-1} (r + 1) a_r$ of a tuple `a : Fin t → ℤ`. -/
def weightedSum {t : ℕ} (a : Fin t → ℤ) : ℤ :=
  ∑ r : Fin t, ((r : ℤ) + 1) * a r

/-- Unfolding lemma for `suffixSum`. -/
theorem suffixSum_def {t : ℕ} (a : Fin t → ℤ) (r : Fin t) :
    suffixSum a r = ∑ m ∈ Finset.Ici r, a m := by rfl

/-- Unfolding lemma for `weightedSum`. -/
theorem weightedSum_def {t : ℕ} (a : Fin t → ℤ) :
    weightedSum a = ∑ r : Fin t, ((r : ℤ) + 1) * a r := by rfl

/-- The initial suffix sum at index `0` equals the full sum of `a`. -/
theorem suffixSum_zero {t : ℕ} (ht : 1 ≤ t) (a : Fin t → ℤ) :
    suffixSum a ⟨0, ht⟩ = ∑ m : Fin t, a m := by
  rw [suffixSum]; congr 1; ext m; simp [Fin.le_def]

/-- The final suffix sum at index `t - 1` equals the last entry `a (t - 1)`. -/
theorem suffixSum_last {t : ℕ} (ht : 1 ≤ t) (a : Fin t → ℤ) :
    suffixSum a ⟨t - 1, by omega⟩ = a ⟨t - 1, by omega⟩ := by
  have hset : Finset.Ici (⟨t - 1, by omega⟩ : Fin t) = {⟨t - 1, by omega⟩} := by
    ext m; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [suffixSum, hset, Finset.sum_singleton]

/-- Consecutive suffix sums telescope: $s_r - s_{r+1} = a_r$. -/
theorem suffixSum_sub_succ {t : ℕ} (a : Fin t → ℤ) {r : ℕ} (hr : r + 1 < t) :
    suffixSum a ⟨r, by omega⟩ - suffixSum a ⟨r + 1, hr⟩ = a ⟨r, by omega⟩ := by
  have hset : Finset.Ici (⟨r, by omega⟩ : Fin t) =
      insert (⟨r, by omega⟩ : Fin t) (Finset.Ici ⟨r + 1, hr⟩) := by
    ext m; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  have hnotmem : (⟨r, by omega⟩ : Fin t) ∉ Finset.Ici (⟨r + 1, hr⟩ : Fin t) := by
    simp [Fin.le_def]
  rw [suffixSum, suffixSum, hset, Finset.sum_insert hnotmem]; ring

/-- The sum of all suffix sums equals the weighted sum $\sum_{r=0}^{t-1} (r + 1) a_r$. -/
theorem sum_suffixSum {t : ℕ} (a : Fin t → ℤ) :
    ∑ r : Fin t, suffixSum a r = weightedSum a := by
  have hsum : (∑ r : Fin t, suffixSum a r) =
      ∑ r : Fin t, ∑ m : Fin t, if r ≤ m then a m else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [suffixSum, ← Finset.sum_filter]; congr 1; ext; simp
  rw [hsum, Finset.sum_comm, weightedSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfilt : Finset.univ.filter (fun r : Fin t ↦ r ≤ m) = Finset.Iic m := by ext; simp
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Fin.card_Iic]
  push_cast; ring

/-- Equivalence on `Fin t → ℤ` mapping a tuple `a` to its tuple of suffix sums `suffixSum a`. -/
def suffixSumEquiv (t : ℕ) : (Fin t → ℤ) ≃ (Fin t → ℤ) where
  toFun := suffixSum
  invFun s r := if hr : r.1 + 1 < t then s r - s ⟨r.1 + 1, hr⟩ else s r
  left_inv a := by
    funext r; dsimp only; split_ifs with hr
    · exact suffixSum_sub_succ a hr
    · have ht : 1 ≤ t := by have := r.2; omega
      have hr_eq : r = ⟨t - 1, by omega⟩ := by ext; simp only; have := r.2; omega
      rw [hr_eq, suffixSum_last ht]
  right_inv s := by
    have hrec : ∀ (k : ℕ) (r : Fin t), t - 1 - r.1 ≤ k →
        suffixSum (fun m : Fin t ↦
          if hm : m.1 + 1 < t then s m - s ⟨m.1 + 1, hm⟩ else s m) r = s r := by
      intro k; induction k with
      | zero =>
        intro r hr
        have ht : 1 ≤ t := by have := r.2; omega
        have hr_eq : r = ⟨t - 1, by omega⟩ := by ext; simp only; have := r.2; omega
        rw [hr_eq, suffixSum_last ht]
        have hnot : ¬ ((t - 1) + 1 < t) := by omega
        simp [hnot]
      | succ k ih =>
        intro r hr
        by_cases hlt : r.1 + 1 < t
        · have hsub := suffixSum_sub_succ
            (fun m : Fin t ↦ if hm : m.1 + 1 < t then s m - s ⟨m.1 + 1, hm⟩ else s m) hlt
          have hbound : t - 1 - (⟨r.1 + 1, hlt⟩ : Fin t).1 ≤ k := by
            change t - 1 - (r.1 + 1) ≤ k; omega
          have hnext := ih ⟨r.1 + 1, hlt⟩ hbound
          have hcur : (if hm : r.1 + 1 < t then s r - s ⟨r.1 + 1, hm⟩ else s r) =
              s r - s ⟨r.1 + 1, hlt⟩ := dite_eq_left hlt
          have hr_eta : (⟨r.1, by omega⟩ : Fin t) = r := rfl
          rw [hr_eta, hnext, hcur] at hsub; linarith
        · exact ih r (by have := r.2; omega)
    exact funext fun r ↦ hrec (t - 1 - r.1) r le_rfl

/-- Evaluation of `suffixSumEquiv` at `a` and `r` equals `suffixSum a r`. -/
@[simp, grind =]
theorem suffixSumEquiv_apply {t : ℕ} (a : Fin t → ℤ) (r : Fin t) :
    suffixSumEquiv t a r = suffixSum a r := by rfl

/-- Suffix sum of `Fin.cons x b` at a successor index shifts to `suffixSum b`. -/
private theorem suffixSum_cons_succ {n : ℕ} (x : ℤ) (b : Fin n → ℤ) (r : Fin n) :
    suffixSum (Fin.cons x b) r.succ = suffixSum b r := by
  have h1 : suffixSum (Fin.cons x b) r.succ =
      ∑ k : Fin (n + 1), if r.succ ≤ k then Fin.cons x b k else 0 := by
    rw [suffixSum, ← Finset.sum_filter]; congr 1; ext; simp
  have h2 : suffixSum b r = ∑ k : Fin n, if r ≤ k then b k else 0 := by
    rw [suffixSum, ← Finset.sum_filter]; congr 1; ext; simp
  have h0 : ¬ (r.succ ≤ (0 : Fin (n + 1))) := by simp
  rw [h1, h2, Fin.sum_univ_succ, ite_eq_right h0, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.succ_le_succ_iff]

/-! ### Generalized multinomial coefficients -/

/-- The generalized multinomial coefficient $\left\langle (a_1, \dots, a_t) \right\rangle =
\prod_{r=0}^{t-2} \left\langle \binom{s_r}{s_{r+1}} \right\rangle$ in terms of suffix sums of
`a : Fin t → ℤ`. -/
def genMultinom {t : ℕ} (a : Fin t → ℤ) : ℤ :=
  ∏ r : Fin (t - 1), genBinom (suffixSum a ⟨r.1, by omega⟩) (suffixSum a ⟨r.1 + 1, by omega⟩)

/-- Unfolding lemma for `genMultinom`. -/
theorem genMultinom_def {t : ℕ} (a : Fin t → ℤ) :
    genMultinom a =
      ∏ r : Fin (t - 1),
        genBinom (suffixSum a ⟨r.1, by omega⟩) (suffixSum a ⟨r.1 + 1, by omega⟩) := by
  rfl

/-- On a tuple of length `0` or `1`, `genMultinom` equals `1`. -/
private theorem genMultinom_of_le_one {t : ℕ} (ht : t ≤ 1) (a : Fin t → ℤ) :
    genMultinom a = 1 :=
  Finset.prod_eq_one fun r _ ↦ Fin.elim0 (r.cast (by omega))

/-- For a pair `![x, y]`, $\left\langle (x, y) \right\rangle =
\left\langle \binom{x + y}{y} \right\rangle$. -/
@[simp]
theorem genMultinom_two (x y : ℤ) : genMultinom ![x, y] = genBinom (x + y) y := by
  rw [genMultinom]
  change (∏ r : Fin 1,
    genBinom (suffixSum ![x, y] ⟨r.1, by omega⟩) (suffixSum ![x, y] ⟨r.1 + 1, by omega⟩)) = _
  rw [Fin.prod_univ_one]
  have hs0 : suffixSum ![x, y] ⟨(0 : Fin 1).1, by omega⟩ = x + y := by
    change suffixSum ![x, y] ⟨0, by omega⟩ = x + y
    rw [suffixSum_zero (by omega), Fin.sum_univ_two]; rfl
  have hs1 : suffixSum ![x, y] ⟨(0 : Fin 1).1 + 1, by omega⟩ = y := by
    simpa using suffixSum_last (t := 2) (by omega) ![x, y]
  rw [hs0, hs1]

/-- Head-splitting recurrence for `genMultinom` on `Fin.cons x b` of length `m + 2`. -/
theorem genMultinom_cons {m : ℕ} (x : ℤ) (b : Fin (m + 1) → ℤ) :
    genMultinom (Fin.cons x b) =
      genBinom (x + ∑ r : Fin (m + 1), b r) (∑ r : Fin (m + 1), b r) * genMultinom b := by
  rw [genMultinom, genMultinom]
  change (∏ r : Fin (m + 1),
    genBinom (suffixSum (Fin.cons x b) ⟨r.1, by omega⟩)
      (suffixSum (Fin.cons x b) ⟨r.1 + 1, by omega⟩)) =
    genBinom (x + ∑ r : Fin (m + 1), b r) (∑ r : Fin (m + 1), b r) *
      ∏ r : Fin m, genBinom (suffixSum b ⟨r.1, by omega⟩) (suffixSum b ⟨r.1 + 1, by omega⟩)
  rw [Fin.prod_univ_succ]
  congr 1
  · have hs0 : suffixSum (Fin.cons x b) ⟨(0 : Fin (m + 1)).1, by omega⟩ =
        x + ∑ r : Fin (m + 1), b r := by
      change suffixSum (Fin.cons x b) ⟨0, by omega⟩ = _
      rw [suffixSum_zero (by omega), Fin.sum_univ_succ]; simp
    have hs1 : suffixSum (Fin.cons x b) ⟨(0 : Fin (m + 1)).1 + 1, by omega⟩ =
        ∑ r : Fin (m + 1), b r := by
      change suffixSum (Fin.cons x b) (0 : Fin (m + 1)).succ = _
      rw [suffixSum_cons_succ]; exact suffixSum_zero (Nat.succ_pos m) b
    rw [hs0, hs1]
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hl : (⟨(r.succ).1, by omega⟩ : Fin (m + 2)) = (⟨r.1, by omega⟩ : Fin (m + 1)).succ := rfl
    have hr : (⟨(r.succ).1 + 1, by omega⟩ : Fin (m + 2)) =
        (⟨r.1 + 1, by omega⟩ : Fin (m + 1)).succ := rfl
    rw [hl, hr, suffixSum_cons_succ, suffixSum_cons_succ]

/-- Classical multinomial coefficient on `Fin t` expressed as a product of binomial coefficients
of suffix sums. -/
theorem multinomial_univ_eq_prod_choose {t : ℕ} (a : Fin t → ℕ) :
    Nat.multinomial Finset.univ a =
      ∏ r : Fin (t - 1),
        (∑ m ∈ Finset.Ici (⟨r.1, by omega⟩ : Fin t), a m).choose
          (∑ m ∈ Finset.Ici (⟨r.1 + 1, by omega⟩ : Fin t), a m) := by
  induction t with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      let emb : Fin (m + 1) ↪ Fin (m + 2) := ⟨Fin.succ, Fin.succ_injective (m + 1)⟩
      have huniv : (Finset.univ : Finset (Fin (m + 2))) = insert 0 (Finset.univ.map emb) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
      have hnotmem : (0 : Fin (m + 2)) ∉ Finset.univ.map emb := by simp [emb]
      have hmap : Nat.multinomial (Finset.univ.map emb) a =
          Nat.multinomial Finset.univ (Fin.tail a) := by simp [Nat.multinomial, Fin.tail, emb]
      rw [huniv, Nat.multinomial_insert hnotmem, Finset.sum_map, hmap, ih (Fin.tail a)]
      change (a 0 + ∑ i : Fin (m + 1), a i.succ).choose (a 0) *
          (∏ r : Fin m,
            (∑ k ∈ Finset.Ici (⟨r.1, by omega⟩ : Fin (m + 1)), Fin.tail a k).choose
              (∑ k ∈ Finset.Ici (⟨r.1 + 1, by omega⟩ : Fin (m + 1)), Fin.tail a k)) =
        ∏ r : Fin (m + 1),
          (∑ k ∈ Finset.Ici (⟨r.1, by omega⟩ : Fin (m + 2)), a k).choose
            (∑ k ∈ Finset.Ici (⟨r.1 + 1, by omega⟩ : Fin (m + 2)), a k)
      rw [Fin.prod_univ_succ, Nat.choose_symm_add]
      have hsum_eq : ∀ j : Fin (m + 1),
          (∑ k ∈ Finset.Ici j.succ, a k) = ∑ k ∈ Finset.Ici j, Fin.tail a k := fun j ↦ by
        have hIci : Finset.Ici j.succ = (Finset.Ici j).map emb := by
          ext k; simp only [Finset.mem_Ici, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
          refine ⟨fun hk ↦ ?_, fun ⟨i, hi, hki⟩ ↦ hki ▸ Fin.succ_le_succ_iff.mpr hi⟩
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
          · simp at hk
          · exact ⟨i, Fin.succ_le_succ_iff.mp hk, rfl⟩
        rw [hIci, Finset.sum_map]; rfl
      congr 1
      · have hs0 : (∑ k ∈ Finset.Ici (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)), a k) =
            a 0 + ∑ i : Fin (m + 1), a i.succ := by
          have hIci : Finset.Ici (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)) = Finset.univ := by
            ext; simp
          rw [hIci, Fin.sum_univ_succ]
        have hs1 : (∑ k ∈ Finset.Ici (⟨(0 : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 2)), a k) =
            ∑ i : Fin (m + 1), a i.succ := by
          change (∑ k ∈ Finset.Ici (0 : Fin (m + 1)).succ, a k) = _
          rw [hsum_eq 0]
          have hIci : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by ext; simp
          rw [hIci]; rfl
        rw [hs0, hs1]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hl : (⟨(r.succ).1, by omega⟩ : Fin (m + 2)) =
            (⟨r.1, by omega⟩ : Fin (m + 1)).succ := rfl
        have hr : (⟨(r.succ).1 + 1, by omega⟩ : Fin (m + 2)) =
            (⟨r.1 + 1, by omega⟩ : Fin (m + 1)).succ := rfl
        rw [hl, hr, hsum_eq, hsum_eq]

/-- On natural-number tuples, `genMultinom` agrees with `Nat.multinomial Finset.univ`. -/
@[simp]
theorem genMultinom_natCast {t : ℕ} (a : Fin t → ℕ) :
    genMultinom (fun r ↦ (a r : ℤ)) = (Nat.multinomial Finset.univ a : ℤ) := by
  rw [genMultinom, multinomial_univ_eq_prod_choose, Nat.cast_prod]
  exact Finset.prod_congr rfl fun r _ ↦ by simp only [suffixSum, ← Nat.cast_sum, genBinom_natCast]

/-- Exact integer falling-factorial quotient formula for `genMultinom`. -/
theorem genMultinom_eq_prod_intFallingFactorial_div {t : ℕ} (ht : 2 ≤ t) (a : Fin t → ℤ) :
    genMultinom a =
      if ∀ r : Fin (t - 1), 0 ≤ a ⟨r.1, by omega⟩ then
        (∏ r : Fin (t - 1),
          intFallingFactorial (suffixSum a ⟨r.1, by omega⟩) (a ⟨r.1, by omega⟩).natAbs) /
        (∏ r : Fin (t - 1), (((a ⟨r.1, by omega⟩).natAbs)! : ℤ))
      else 0 := by
  split_ifs with h
  · have hfac_pos : (∏ r : Fin (t - 1), (((a ⟨r.1, by omega⟩).natAbs)! : ℤ)) ≠ 0 := by
      rw [← Nat.cast_prod]; exact Int.natCast_ne_zero.mpr (Nat.prod_factorial_pos _ _).ne'
    have hdvd : (∏ r : Fin (t - 1), (((a ⟨r.1, by omega⟩).natAbs)! : ℤ)) ∣
        ∏ r : Fin (t - 1),
          intFallingFactorial (suffixSum a ⟨r.1, by omega⟩) (a ⟨r.1, by omega⟩).natAbs :=
      Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦
        ⟨Ring.choose _ _, by
          rw [mul_comm]; exact (choose_mul_factorial_eq_intFallingFactorial _ _).symm⟩
    apply mul_right_cancel₀ hfac_pos
    rw [Int.ediv_mul_cancel hdvd, genMultinom, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hdiff := suffixSum_sub_succ a (r := r.1) (by omega)
    have hle : suffixSum a ⟨r.1 + 1, by omega⟩ ≤ suffixSum a ⟨r.1, by omega⟩ := by linarith [h r]
    simpa [hdiff] using genBinom_mul_factorial _ _ hle
  · push Not at h
    rcases h with ⟨r, hr⟩
    have hr_lt : r.1 + 1 < t := Nat.lt_of_lt_of_le (Nat.add_lt_add_right r.2 1)
      (by omega : t - 1 + 1 ≤ t)
    have hdiff := suffixSum_sub_succ a hr_lt
    exact Finset.prod_eq_zero (Finset.mem_univ r) (genBinom_eq_zero_of_lt (by linarith))

/-- Exact rational falling-factorial formula for `genMultinom` for `2 ≤ t`. -/
theorem cast_genMultinom_eq_prod_intFallingFactorial_div {t : ℕ} (ht : 2 ≤ t) (a : Fin t → ℤ) :
    (genMultinom a : ℚ) =
      if ∀ r : Fin (t - 1), 0 ≤ a ⟨r.1, by omega⟩ then
        (∏ r : Fin (t - 1),
          (intFallingFactorial (suffixSum a ⟨r.1, by omega⟩) (a ⟨r.1, by omega⟩).natAbs : ℚ)) /
        (∏ r : Fin (t - 1), (((a ⟨r.1, by omega⟩).natAbs)! : ℚ))
      else 0 := by
  split_ifs with h
  · rw [genMultinom, Int.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hdiff := suffixSum_sub_succ a (r := r.1) (by omega)
    have hle : suffixSum a ⟨r.1 + 1, by omega⟩ ≤ suffixSum a ⟨r.1, by omega⟩ := by linarith [h r]
    rw [cast_genBinom_eq_intFallingFactorial_div, ite_eq_left hle, hdiff]
  · rw [genMultinom_eq_prod_intFallingFactorial_div ht a, ite_eq_right h, Int.cast_zero]

/-! ### Generalized Pascal recursion for `genMultinom` -/

/-- Generalized Pascal recursion for `genMultinom` for all `1 ≤ t`. -/
theorem genMultinom_eq_sum_sub_one_of_one_le {t : ℕ} (ht : 1 ≤ t) (a : Fin t → ℤ) :
    genMultinom a = ∑ m : Fin t, genMultinom (Function.update a m (a m - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction n with
  | zero => simp [genMultinom_of_le_one le_rfl]
  | succ m ih =>
    change genMultinom a = ∑ k : Fin (m + 1 + 1), genMultinom (Function.update a k (a k - 1))
    let x : ℤ := a (0 : Fin (m + 1 + 1))
    let b : Fin (m + 1) → ℤ := Fin.tail a
    have ha : a = @Fin.cons (m + 1) (fun _ ↦ ℤ) x b := (Fin.cons_self_tail a).symm
    rw [ha, Fin.sum_univ_succ]
    have hupd0 : Function.update (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b) 0
        (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b 0 - 1) =
        @Fin.cons (m + 1) (fun _ ↦ ℤ) (x - 1) b := by
      ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩ <;> simp
    have hupds : ∀ r : Fin (m + 1),
        Function.update (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b) r.succ
          (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b r.succ - 1) =
          @Fin.cons (m + 1) (fun _ ↦ ℤ) x (Function.update b r (b r - 1)) := fun r ↦ by
      ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero r).symm]; rfl
      · by_cases hjr : j = r
        · subst hjr; simp
        · simp [hjr, (Fin.succ_injective _).ne hjr]
    have hsum_upd : ∀ r : Fin (m + 1),
        (∑ j : Fin (m + 1), Function.update b r (b r - 1) j) = (∑ j : Fin (m + 1), b j) - 1 := by
      intro r
      have h1 := Finset.add_sum_erase Finset.univ (Function.update b r (b r - 1))
        (Finset.mem_univ r)
      have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ r)
      have herase : ∑ j ∈ Finset.univ.erase r, Function.update b r (b r - 1) j =
          ∑ j ∈ Finset.univ.erase r, b j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [Function.update_self, herase] at h1; linarith
    set S := ∑ j : Fin (m + 1), b j
    rw [hupd0, genMultinom_cons, genMultinom_cons]
    have htail : (∑ r : Fin (m + 1),
          genMultinom (Function.update (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b) r.succ
            (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b r.succ - 1))) =
        genBinom (x + S - 1) (S - 1) * genMultinom b := by
      have hcongr : (∑ r : Fin (m + 1),
            genMultinom (Function.update (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b) r.succ
              (@Fin.cons (m + 1) (fun _ ↦ ℤ) x b r.succ - 1))) =
          ∑ r : Fin (m + 1),
            genBinom (x + S - 1) (S - 1) * genMultinom (Function.update b r (b r - 1)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [hupds r, genMultinom_cons, hsum_upd r]
          have hxS : x + (S - 1) = x + S - 1 := by ring
          rw [hxS]
      rw [hcongr, ← Finset.mul_sum, ← ih (Nat.succ_pos m) b]
    have hxS0 : x - 1 + S = x + S - 1 := by ring
    rw [htail, hxS0, ← add_mul, genBinom_sub_one_add]

/-- Generalized Pascal recursion $\left\langle (a_1, \dots, a_t) \right\rangle =
\sum_{m=1}^t \left\langle (a_1, \dots, a_m - 1, \dots, a_t) \right\rangle$ for `2 ≤ t`. -/
theorem genMultinom_eq_sum_sub_one {t : ℕ} (ht : 2 ≤ t) (a : Fin t → ℤ) :
    genMultinom a = ∑ m : Fin t, genMultinom (Function.update a m (a m - 1)) :=
  genMultinom_eq_sum_sub_one_of_one_le (by omega) a

/-- Specialization of the multinomial Pascal recursion to `t = 2`:
$\left\langle (x, y) \right\rangle = \left\langle (x - 1, y) \right\rangle +
\left\langle (x, y - 1) \right\rangle$. -/
theorem genMultinom_two_pascal (x y : ℤ) :
    genMultinom ![x, y] = genMultinom ![x - 1, y] + genMultinom ![x, y - 1] := by
  simp only [genMultinom_two]
  have h1 : x - 1 + y = x + y - 1 := by ring
  have h2 : x + (y - 1) = x + y - 1 := by ring
  rw [h1, h2, genBinom_sub_one_add]

/-! ### Support characterization and classical-multinomial representation -/

/-- Antitonicity of suffix sums when consecutive suffix sums are nonincreasing. -/
private theorem suffixSum_antitone {t : ℕ} {a : Fin t → ℤ}
    (hmono : ∀ r : Fin (t - 1),
      suffixSum a ⟨r.1 + 1, by omega⟩ ≤ suffixSum a ⟨r.1, by omega⟩) :
    ∀ ⦃i j : Fin t⦄, i ≤ j → suffixSum a j ≤ suffixSum a i := by
  have hstep : ∀ (d : ℕ) (i j : Fin t), i ≤ j → j.1 - i.1 ≤ d →
      suffixSum a j ≤ suffixSum a i := by
    intro d; induction d with
    | zero =>
      intro i j hij hd
      have heq : i = j := by ext; rw [Fin.le_def] at hij; omega
      rw [heq]
    | succ d ih =>
      intro i j hij hd; rw [Fin.le_def] at hij
      by_cases hle : j.1 - i.1 ≤ d
      · exact ih i j (Fin.le_def.mpr hij) hle
      · have hj2 := j.2
        have hlast := hmono ⟨j.1 - 1, by omega⟩
        change suffixSum a ⟨j.1 - 1 + 1, _⟩ ≤ suffixSum a ⟨j.1 - 1, _⟩ at hlast
        have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin t) = j := by ext; simp only; omega
        rw [hj_eq] at hlast
        have hprev_le : i ≤ (⟨j.1 - 1, by omega⟩ : Fin t) := by
          rw [Fin.le_def]; change i.1 ≤ j.1 - 1; omega
        have hprev_d : (⟨j.1 - 1, by omega⟩ : Fin t).1 - i.1 ≤ d := by
          change j.1 - 1 - i.1 ≤ d; omega
        exact le_trans hlast (ih i ⟨j.1 - 1, by omega⟩ hprev_le hprev_d)
  exact fun i j hij ↦ hstep (j.1 - i.1) i j hij le_rfl

/-- Characterization of `genMultinom a ≠ 0` in terms of suffix sums. -/
theorem genMultinom_ne_zero_iff_suffixSum {t : ℕ} (ht : 2 ≤ t) (a : Fin t → ℤ) :
    genMultinom a ≠ 0 ↔
      (0 ≤ suffixSum a ⟨t - 1, by omega⟩ ∧
          ∀ r : Fin (t - 1), suffixSum a ⟨r.1 + 1, by omega⟩ ≤ suffixSum a ⟨r.1, by omega⟩) ∨
        (suffixSum a ⟨0, by omega⟩ ≤ -1 ∧
          ∀ r : Fin (t - 1), suffixSum a ⟨r.1 + 1, by omega⟩ ≤ suffixSum a ⟨r.1, by omega⟩) := by
  rw [genMultinom, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, genBinom_ne_zero_iff]
  constructor
  · intro hall
    have hmono : ∀ r : Fin (t - 1),
        suffixSum a ⟨r.1 + 1, by omega⟩ ≤ suffixSum a ⟨r.1, by omega⟩ := fun r ↦ by
      rcases hall r with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h
    by_cases h0 : 0 ≤ suffixSum a ⟨0, by omega⟩
    · left; refine ⟨?_, hmono⟩
      have hprop : ∀ (k : ℕ) (hk : k < t), 0 ≤ suffixSum a ⟨k, hk⟩ := by
        intro k; induction k with
        | zero => exact fun _ ↦ h0
        | succ k ih =>
          intro hk
          have hk0 : 0 ≤ suffixSum a ⟨k, by omega⟩ := ih (by omega)
          have hstep := hall ⟨k, by omega⟩
          change (0 ≤ suffixSum a ⟨k + 1, hk⟩ ∧ suffixSum a ⟨k + 1, hk⟩ ≤ suffixSum a ⟨k, _⟩) ∨
            (suffixSum a ⟨k + 1, hk⟩ ≤ suffixSum a ⟨k, _⟩ ∧ suffixSum a ⟨k, _⟩ ≤ -1) at hstep
          rcases hstep with ⟨hpos, _⟩ | ⟨_, hneg⟩ <;> omega
      exact hprop (t - 1) (by omega)
    · exact Or.inr ⟨by omega, hmono⟩
  · rintro (⟨hlast, hmono⟩ | ⟨hfirst, hmono⟩) r
    · refine Or.inl ⟨le_trans hlast (suffixSum_antitone hmono ?_), hmono r⟩
      rw [Fin.le_def]; change r.1 + 1 ≤ t - 1; omega
    · refine Or.inr ⟨hmono r, le_trans (suffixSum_antitone hmono ?_) hfirst⟩
      rw [Fin.le_def]; exact Nat.zero_le _

/-- Characterization of `genMultinom a ≠ 0` directly in terms of the entries of `a`. -/
theorem genMultinom_ne_zero_iff {t : ℕ} (ht : 2 ≤ t) (a : Fin t → ℤ) :
    genMultinom a ≠ 0 ↔
      (∀ r : Fin t, 0 ≤ a r) ∨
        ((∀ r : Fin t, r.1 + 1 < t → 0 ≤ a r) ∧ ∑ r : Fin t, a r ≤ -1) := by
  rw [genMultinom_ne_zero_iff_suffixSum ht a]
  have hmono_iff :
      (∀ r : Fin (t - 1), suffixSum a ⟨r.1 + 1, by omega⟩ ≤ suffixSum a ⟨r.1, by omega⟩) ↔
        ∀ r : Fin t, r.1 + 1 < t → 0 ≤ a r := by
    constructor
    · intro h r hr
      have hdiff := suffixSum_sub_succ a hr
      have hle := h ⟨r.1, by omega⟩
      change suffixSum a ⟨r.1 + 1, hr⟩ ≤ suffixSum a r at hle
      have hr_eta : (⟨r.1, by omega⟩ : Fin t) = r := rfl
      rw [hr_eta] at hdiff; linarith
    · intro h r
      have hr_lt : r.1 + 1 < t := by omega
      linarith [suffixSum_sub_succ a hr_lt, h ⟨r.1, by omega⟩ hr_lt]
  rw [hmono_iff, suffixSum_last (by omega), suffixSum_zero (by omega)]
  constructor
  · rintro (⟨hlast, hinit⟩ | ⟨hsum, hinit⟩)
    · left; intro r
      by_cases hr : r.1 + 1 < t
      · exact hinit r hr
      · have hr_eq : r = ⟨t - 1, by omega⟩ := by ext; simp only; have := r.2; omega
        rwa [hr_eq]
    · exact Or.inr ⟨hinit, hsum⟩
  · rintro (hall | ⟨hinit, hsum⟩)
    · exact Or.inl ⟨hall _, fun r _ ↦ hall r⟩
    · exact Or.inr ⟨hsum, hinit⟩

/-- When all entries of `a` are nonnegative, `genMultinom a` equals the classical multinomial
coefficient of `(a r).natAbs`. -/
theorem genMultinom_of_all_nonneg {t : ℕ} {a : Fin t → ℤ} (ha : ∀ r : Fin t, 0 ≤ a r) :
    genMultinom a = (Nat.multinomial Finset.univ (fun r ↦ (a r).natAbs) : ℤ) := by
  have ha_eq : a = fun r ↦ (((a r).natAbs : ℕ) : ℤ) :=
    funext fun r ↦ (Int.natAbs_of_nonneg (ha r)).symm
  conv_lhs => rw [ha_eq]
  exact genMultinom_natCast (fun r ↦ (a r).natAbs)

/-- Embedding `Fin (t - 1) ↪ Fin t` preserving index values for `1 ≤ t`. -/
private def castPredEmb {t : ℕ} (ht : 1 ≤ t) : Fin (t - 1) ↪ Fin t where
  toFun r := ⟨r.1, by omega⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

/-- When `a_0, …, a_{t-2} ≥ 0` and `∑ a ≤ -1`, `genMultinom a` equals the signed classical
multinomial coefficient with final entry replaced by `-1 - ∑ a`. -/
theorem genMultinom_of_sum_neg {t : ℕ} (ht : 2 ≤ t) {a : Fin t → ℤ}
    (ha : ∀ r : Fin t, r.1 + 1 < t → 0 ≤ a r) (hsum : ∑ r : Fin t, a r ≤ -1) :
    genMultinom a =
      (-1 : ℤ) ^ (∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 + 1 < t), (a r).natAbs) *
        (Nat.multinomial Finset.univ
          (Function.update (fun r : Fin t ↦ (a r).natAbs) ⟨t - 1, by omega⟩
            (-1 - ∑ r : Fin t, a r).natAbs) : ℤ) := by
  set last : Fin t := ⟨t - 1, by omega⟩
  set b : Fin t → ℕ :=
    Function.update (fun r : Fin t ↦ (a r).natAbs) last (-1 - ∑ r : Fin t, a r).natAbs
  have hb_lt : ∀ r : Fin t, r.1 + 1 < t → b r = (a r).natAbs := fun r hr ↦
    Function.update_of_ne (fun heq ↦ by
      have := congrArg Fin.val heq; change r.1 = t - 1 at this; omega) _ _
  have hb_last : b last = (-1 - ∑ r : Fin t, a r).natAbs := Function.update_self _ _ _
  let u : ℕ → ℕ := fun k ↦ b last + ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 < k), b r
  have hu_zero : u 0 = b last := by simp [u]
  have hu_step : ∀ (k : ℕ) (hk : k + 1 < t), u (k + 1) = u k + b ⟨k, by omega⟩ := fun k hk ↦ by
    have hfilt : Finset.univ.filter (fun r : Fin t ↦ r.1 < k + 1) =
        insert (⟨k, by omega⟩ : Fin t) (Finset.univ.filter (fun r : Fin t ↦ r.1 < k)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : (⟨k, by omega⟩ : Fin t) ∉ Finset.univ.filter (fun r : Fin t ↦ r.1 < k) := by
      simp
    simp only [u, hfilt, Finset.sum_insert hnotmem]; omega
  have hu_top : u (t - 1) = ∑ r : Fin t, b r := by
    have huniv : (Finset.univ : Finset (Fin t)) =
        insert last (Finset.univ.filter (fun r : Fin t ↦ r.1 < t - 1)) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]; change r.1 = t - 1 ∨ r.1 < t - 1; omega
    have hnotmem : last ∉ Finset.univ.filter (fun r : Fin t ↦ r.1 < t - 1) := by simp [last]
    rw [huniv, Finset.sum_insert hnotmem]
  have hu_val : ∀ (k : ℕ) (hk : k < t), (u k : ℤ) = -suffixSum a ⟨k, hk⟩ - 1 := fun k hk ↦ by
    have hcast_last : (b last : ℤ) = -1 - ∑ r : Fin t, a r := by
      rw [hb_last]; exact Int.natAbs_of_nonneg (by omega)
    have hcast_sum : (∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 < k), (b r : ℤ)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 < k), a r :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_filter] at hr
        rw [hb_lt r (by omega)]; exact Int.natAbs_of_nonneg (ha r (by omega))
    have hpart : (∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 < k), a r) +
        suffixSum a ⟨k, hk⟩ = ∑ r : Fin t, a r := by
      rw [suffixSum, ← Finset.sum_union]
      · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ici, Fin.le_def, iff_true]; omega
      · rw [Finset.disjoint_left]; intro r hr1 hr2
        rw [Finset.mem_filter] at hr1; rw [Finset.mem_Ici, Fin.le_def] at hr2
        change k ≤ r.1 at hr2; omega
    simp only [u, Nat.cast_add, Nat.cast_sum, hcast_last, hcast_sum]; linarith
  have hterm : ∀ r : Fin (t - 1),
      genBinom (suffixSum a ⟨r.1, by omega⟩) (suffixSum a ⟨r.1 + 1, by omega⟩) =
        (-1 : ℤ) ^ (a ⟨r.1, by omega⟩).natAbs * ((u (r.1 + 1)).choose (u r.1) : ℤ) := fun r ↦ by
    have hr_lt : r.1 + 1 < t := by omega
    have hdiff := suffixSum_sub_succ a hr_lt
    have hle : suffixSum a ⟨r.1 + 1, hr_lt⟩ ≤ suffixSum a ⟨r.1, by omega⟩ :=
      by linarith [ha ⟨r.1, by omega⟩ hr_lt]
    have hur := hu_val r.1 (by omega)
    have hur1 := hu_val (r.1 + 1) hr_lt
    have habs_sr : (-suffixSum a ⟨r.1, by omega⟩ - 1).natAbs = u r.1 := by
      rw [← hur]; exact Int.natAbs_natCast _
    have habs_sr1 : (-suffixSum a ⟨r.1 + 1, hr_lt⟩ - 1).natAbs = u (r.1 + 1) := by
      rw [← hur1]; exact Int.natAbs_natCast _
    rw [genBinom_of_neg' (by omega) hle, hdiff, habs_sr, habs_sr1]
  let emb := castPredEmb (t := t) (by omega)
  have hprod_choose :
      (∏ r : Fin (t - 1), (u (r.1 + 1)).choose (u r.1)) = Nat.multinomial Finset.univ b := by
    apply Nat.mul_left_cancel (Nat.prod_factorial_pos Finset.univ b)
    rw [Nat.multinomial_spec, ← hu_top]
    have hfac_split : (∏ r : Fin t, (b r)!) = (u 0)! * ∏ r : Fin (t - 1), (b ⟨r.1, by omega⟩)! := by
      have huniv : (Finset.univ : Finset (Fin t)) = insert last (Finset.univ.map emb) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
        by_cases hr : r.1 = t - 1
        · exact Or.inl (Fin.ext hr)
        · exact Or.inr ⟨⟨r.1, by omega⟩, Fin.ext rfl⟩
      have hnotmem : last ∉ Finset.univ.map emb := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
        intro x hx; have hval := congrArg Fin.val hx; change x.1 = t - 1 at hval; omega
      rw [huniv, Finset.prod_insert hnotmem, Finset.prod_map, hu_zero]; rfl
    have hrec : ∀ (k : ℕ) (hk : k ≤ t - 1),
        (u 0)! * (∏ r ∈ Finset.range k,
          (if h : r < t then (b ⟨r, h⟩)! else 1) * (u (r + 1)).choose (u r)) = (u k)! := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro hk; have hkt : k < t := by omega
        rw [Finset.prod_range_succ, ← mul_assoc, ih (by omega), dite_eq_left hkt,
          hu_step k (by omega)]
        have hchoose := Nat.add_choose_mul_factorial_mul_factorial (b ⟨k, hkt⟩) (u k)
        rw [add_comm (b ⟨k, hkt⟩) (u k)] at hchoose; linarith
    have hprod_range :
        (∏ r : Fin (t - 1), (b ⟨r.1, by omega⟩)! * (u (r.1 + 1)).choose (u r.1)) =
          ∏ r ∈ Finset.range (t - 1),
            (if h : r < t then (b ⟨r, h⟩)! else 1) * (u (r + 1)).choose (u r) := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [dite_eq_left (by omega)]
    rw [hfac_split, mul_assoc, ← Finset.prod_mul_distrib, hprod_range, hrec (t - 1) le_rfl]
  have hsum_exp : (∑ r : Fin (t - 1), (a ⟨r.1, by omega⟩).natAbs) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 + 1 < t), (a r).natAbs := by
    have hfilt : Finset.univ.filter (fun r : Fin t ↦ r.1 + 1 < t) = Finset.univ.map emb := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hr ↦ ⟨⟨r.1, by omega⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      have hval := congrArg Fin.val hj; change j.1 = r.1 at hval; omega
    rw [hfilt, Finset.sum_map]; rfl
  rw [genMultinom]
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_exp,
    ← Nat.cast_prod, hprod_choose]

/-- Piecewise expression of `genMultinom` in terms of classical multinomial coefficients for
`2 ≤ t`. -/
theorem genMultinom_eq_piecewise {t : ℕ} (ht : 2 ≤ t) (a : Fin t → ℤ) :
    genMultinom a =
      if ∀ r : Fin t, 0 ≤ a r then
        (Nat.multinomial Finset.univ (fun r ↦ (a r).natAbs) : ℤ)
      else if (∀ r : Fin t, r.1 + 1 < t → 0 ≤ a r) ∧ ∑ r : Fin t, a r ≤ -1 then
        (-1 : ℤ) ^ (∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 + 1 < t), (a r).natAbs) *
          (Nat.multinomial Finset.univ
            (Function.update (fun r : Fin t ↦ (a r).natAbs) ⟨t - 1, by omega⟩
              (-1 - ∑ r : Fin t, a r).natAbs) : ℤ)
      else 0 := by
  split_ifs with h1 h2
  · exact genMultinom_of_all_nonneg h1
  · exact genMultinom_of_sum_neg ht h2.1 h2.2
  · by_contra hne
    rcases (genMultinom_ne_zero_iff ht a).mp hne with h1' | h2'
    · exact h1 h1'
    · exact h2 h2'

/-- Spot-check $\left\langle (0, \dots, 0, -1) \right\rangle = 1$ on `Fin t` for `1 ≤ t`. -/
@[simp]
theorem genMultinom_update_zero_last_neg_one {t : ℕ} (ht : 1 ≤ t) :
    genMultinom (Function.update (0 : Fin t → ℤ) ⟨t - 1, by omega⟩ (-1)) = 1 := by
  rw [genMultinom]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  have hs : ∀ k : Fin t,
      suffixSum (Function.update (0 : Fin t → ℤ) ⟨t - 1, by omega⟩ (-1)) k = -1 := fun k ↦ by
    rw [suffixSum, Finset.sum_eq_single ⟨t - 1, by omega⟩]
    · exact Function.update_self _ _ _
    · exact fun m _ hne ↦ Function.update_of_ne hne _ _
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_Ici, Fin.le_def]; change k.1 ≤ t - 1; omega
  rw [hs, hs, genBinom_self]

end Papers.arxiv_2304_02871
