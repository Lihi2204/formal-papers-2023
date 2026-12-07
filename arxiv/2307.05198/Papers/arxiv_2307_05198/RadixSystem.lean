module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, and Hilal Karakus
Arslan, "An Inversion Statistic on the Hyperoctahedral Group", arXiv:2307.05198 (v2),
https://arxiv.org/abs/2307.05198. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SignedPermutation.Basic

/-!
# The $B_n$-Type Radix Number System and $q$-Integers

This module formalizes the $q$-integer notation $[m]_q$ and the $B_n$-type mixed-radix number
system from Section 2 of Hasan Arslan, Alnour Altoum, and Hilal Karakus Arslan,
*"An Inversion Statistic on the Hyperoctahedral Group"* (`arXiv:2307.05198v2`).

In the $B_n$-type number system with radix bases $B_i = 2^i i!$ and bounded digits
$d_i \in \{0, 1, \dots, 2i + 1\}$ for $0 \le i < n$:
- Fixed-width $n$-digit tuples biject onto $\{0, 1, \dots, 2^n n! - 1\}$ via mixed-radix evaluation
  $\sum_{i=0}^{n-1} d_i B_i$ and iterative Euclidean division $q_{i-1} = 2(i+1) q_i + r_i$.
- Every positive integer $x > 0$ admits a unique variable-width representation
  $x = \sum_{i=0}^{n-1} d_i B_i$ with $n \ge 1$ and nonzero leading digit $d_{n-1} \ne 0$.

## Main declarations

- `qNumber`, `qNumber_add_pow_mul`, `one_sub_mul_qNumber`,
  `qNumber_eq_div`: $q$-integers $[m]_q = \sum_{j=0}^{m-1} q^j$, additive-multiplicative
  splitting $[m]_q + q^m [k]_q = [m + k]_q$, telescoping identity $(1 - q)[m]_q = 1 - q^m$, and
  rational form $(1 - q^m) / (1 - q)$ for $q \ne 1$.
- `radixBase`, `sum_maxDigit_mul_radixBase`, `radixEval`,
  `radixEval_lt`: radix base $B_i = 2^i i!$, telescopic sum
  $\sum_{i=0}^{n-1} (2i + 1) B_i + 1 = B_n$, evaluation map, and strict bound $< 2^n n!$.
- `radixQuotient`, `radixDigits`,
  `eq_radixBase_mul_radixQuotient_add_radixEval`, `radixEval_radixDigits`,
  `radixDigits_radixEval`, `radixEquiv`: iterative Euclidean quotient and
  digit extraction, remainder identity for all $n, x \in \mathbb{N}$, and two-sided mixed-radix
  bijection with `Fin (2 ^ n * n.factorial)`.
- `radixLength`, `existsUnique_pos_radixEval`,
  `radixEval_pos_not_unique_without_leading_ne_zero`,
  `radixFromBigEndian`, `radixToBigEndian`: canonical radix width of a
  nonnegative integer, unique canonical positive-integer representation with nonzero leading digit
  (together with leading-zero non-uniqueness counterexample), and big-endian
  $(d_{n-1} : \dots : d_0)$ conversion.
- `radixEval_example_163`, `radixDigits_163`,
  `radixEval_example_1984199097`, `radixDigits_1984199097`,
  `algorithm1_loop_bound_counterexample`: worked numerical evaluations ($163$ in $B_4$
  and $1984199097$ in $B_{10}$) and counterexample to a `range(1, x)` loop bound at $x = 1, 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.05198v2`, Section 2):
- Line 141 (`\label{flag2}` $q$-integer notation $[m]_q$): `qNumber`,
  `qNumber_eval_one`, `qNumber_add_pow_mul`,
  `one_sub_mul_qNumber`, `qNumber_eq_div`,
  `sum_pow_digitSum_eq_prod_qNumber`.
- Definition 2.3 (`\label{def}`, lines 161–167): `radixBase`, `radixEval`,
  `radixLength`, `existsUnique_pos_radixEval`,
  `radixEval_pos_not_unique_without_leading_ne_zero`.
- Iterative division and big-endian notation (`\label{intrep}`, lines 168–194):
  `radixQuotient`, `radixQuotient_eq_div_radixBase`,
  `radixQuotient_step`, `radixDigits`,
  `eq_radixBase_mul_radixQuotient_add_radixEval`, `radixEquiv`,
  `radixFromBigEndian`, `radixToBigEndian`.
- Algorithm 1 and Example 2.4 (lines 199–217): `algorithm1_loop_bound_counterexample`,
  `radixEval_example_163`, `radixLength_163`, `radixDigits_163`,
  `radixToBigEndian_radixDigits_163`.
- Algorithm 2 and Example 2.5 (lines 221–238): `radixEval_example_1984199097`,
  `radixLength_1984199097`, `radixDigits_1984199097`,
  `radixToBigEndian_radixDigits_1984199097`.

## Formalization Notes

Two formalization notes apply to Section 2 of `main.tex`:
1. In Definition 2.3 (`\label{def}`, lines 161–167), uniqueness of $x = \sum_{i=0}^{n-1} d_i B_i$
   over variable positive width $n \in \mathbb{Z}^+$ requires the leading digit to be nonzero
   ($d_{n-1} \ne 0$, matching the first-zero quotient stopping rule $q_{n-1} = 0$ on lines
   186–190), since prepending leading zeros preserves $\sum_{i=0}^{n-1} d_i B_i$ (see
   `radixEval_pos_not_unique_without_leading_ne_zero`). Fixed-width $n$-digit tuples
   (allowing leading zeros) biject onto $\{0, \dots, 2^n n! - 1\}$ (`radixEquiv`),
   while canonical positive-integer uniqueness with $d_{n-1} \ne 0$ is established in
   `existsUnique_pos_radixEval`.
2. In the Python listing for Algorithm 1 (lines 199–210), line 206 writes `x=x//h` with an
   undefined identifier `h` in place of the divisor variable `m`, and line 203 bounds the loop by
   `for i in range(1, x):` (`x - 1` iterations). At $x = 1$ this performs $0$ iterations rather
   than `radixLength 1 = 1`, and at $x = 2$ it performs $1$ iteration (extracting only $d_0 = 0$
   while leaving nonzero quotient $q_0 = 1$) rather than `radixLength 2 = 2`; see
   `algorithm1_loop_bound_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05198

open SignedPerm

/-! ### $q$-integers $[m]_q$ -/

section QNumberSemiring

variable {R : Type*} [Semiring R]

/-- The $q$-integer $[m]_q = \sum_{j=0}^{m-1} q^j$ in a semiring `R`. -/
def qNumber (m : ℕ) (q : R) : R :=
  ∑ j ∈ Finset.range m, q ^ j

lemma qNumber_def (m : ℕ) (q : R) : qNumber m q = ∑ j ∈ Finset.range m, q ^ j := rfl

@[simp, grind =]
lemma qNumber_zero (q : R) : qNumber 0 q = 0 := by
  simp [qNumber_def]

@[simp, grind =]
lemma qNumber_one (q : R) : qNumber 1 q = 1 := by
  simp [qNumber_def]

/-- Two-term expansion $[2]_q = 1 + q$. -/
theorem qNumber_two (q : R) : qNumber 2 q = 1 + q := by
  rw [qNumber_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

/-- Right step recurrence $[m + 1]_q = [m]_q + q^m$. -/
theorem qNumber_succ (m : ℕ) (q : R) : qNumber (m + 1) q = qNumber m q + q ^ m :=
  Finset.sum_range_succ (fun j ↦ q ^ j) m

/-- Horner step recurrence $[m + 1]_q = 1 + q [m]_q$. -/
theorem qNumber_succ' (m : ℕ) (q : R) : qNumber (m + 1) q = 1 + q * qNumber m q := by
  rw [qNumber_def, qNumber_def, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ']

/-- Evaluating $[m]_q$ at $q = 1$ recovers the natural number $m$. -/
@[simp]
theorem qNumber_eval_one (m : ℕ) : qNumber m (1 : R) = m := by
  simp [qNumber_def]

/-- Evaluating $[m]_q$ at $q = 0$ yields $1$ whenever $m > 0$. -/
theorem qNumber_eval_zero {m : ℕ} (hm : 0 < m) : qNumber m (0 : R) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [qNumber_succ', zero_mul, add_zero]

/-- Splitting identity $[m]_q + q^m [k]_q = [m + k]_q$ for $q$-integers in any semiring. -/
theorem qNumber_add_pow_mul (m k : ℕ) (q : R) :
    qNumber m q + q ^ m * qNumber k q = qNumber (m + k) q := by
  rw [qNumber_def, qNumber_def, qNumber_def, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_add]

/-- Semiring homomorphisms preserve $q$-integers. -/
theorem map_qNumber {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (m : ℕ) (q : R) : f (qNumber m q) = qNumber m (f q) := by
  simp [qNumber_def]

end QNumberSemiring

section QNumberCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Summing $q^{\sum_{i=0}^{n-1} d_i}$ over all bounded $B_n$-type digit tuples factors as the
product $\prod_{i=0}^{n-1} [2(i + 1)]_q$. -/
theorem sum_pow_digitSum_eq_prod_qNumber (n : ℕ) (q : R) :
    (∑ d : ((i : Fin n) → Fin (2 * i.val + 2)), q ^ (∑ i : Fin n, (d i).val)) =
      ∏ i ∈ Finset.range n, qNumber (2 * (i + 1)) q := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : Fin (2 * n + 2) × ((i : Fin n) → Fin (2 * i.val + 2)) ≃
        ((i : Fin (n + 1)) → Fin (2 * i.val + 2)) :=
      Fin.snocEquiv fun i : Fin (n + 1) ↦ Fin (2 * i.val + 2)
    rw [← Equiv.sum_comp e]
    simp only [e, Fin.snocEquiv_apply, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin (2 * n + 2)) (d : (i : Fin n) → Fin (2 * i.val + 2)),
        (∑ i : Fin (n + 1),
          (@Fin.snoc n (fun i : Fin (n + 1) ↦ Fin (2 * i.val + 2)) d a i).val) =
          (∑ i : Fin n, (d i).val) + a.val := by
      intro a d
      rw [Fin.sum_univ_castSucc]
      simp
    simp_rw [hsplit, pow_add, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [qNumber_def, Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) (2 * n + 2)]
    rfl

end QNumberCommSemiring

section QNumberRing

variable {R : Type*} [Ring R]

/-- Left telescoping identity $(1 - q)[m]_q = 1 - q^m$ in any ring. -/
theorem one_sub_mul_qNumber (m : ℕ) (q : R) : (1 - q) * qNumber m q = 1 - q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qNumber_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    exact sub_add_sub_cancel 1 (q ^ m) (q ^ (m + 1))

/-- Right telescoping identity $[m]_q (1 - q) = 1 - q^m$ in any ring. -/
theorem qNumber_mul_one_sub (m : ℕ) (q : R) : qNumber m q * (1 - q) = 1 - q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qNumber_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    exact sub_add_sub_cancel 1 (q ^ m) (q ^ (m + 1))

end QNumberRing

section QNumberField

variable {K : Type*} [Field K]

/-- Rational closed form $[m]_q = (1 - q^m) / (1 - q)$ over a field when $q \ne 1$. -/
theorem qNumber_eq_div (m : ℕ) {q : K} (hq : q ≠ 1) :
    qNumber m q = (1 - q ^ m) / (1 - q) :=
  (eq_div_iff (sub_ne_zero.mpr hq.symm)).mpr (qNumber_mul_one_sub m q)

end QNumberField

/-! ### $B_n$-type radix base $B_i = 2^i i!$ and bounded mixed-radix bijection -/

/-- The $i$-th radix base $B_i = 2^i i!$ of the $B_n$-type mixed-radix number system. -/
def radixBase (i : ℕ) : ℕ :=
  2 ^ i * i.factorial

lemma radixBase_def (i : ℕ) : radixBase i = 2 ^ i * i.factorial := rfl

@[simp, grind =]
lemma radixBase_zero : radixBase 0 = 1 := rfl

@[simp, grind =]
lemma radixBase_one : radixBase 1 = 2 := rfl

/-- Every radix base $B_i = 2^i i!$ is strictly positive. -/
@[simp]
theorem radixBase_pos (i : ℕ) : 0 < radixBase i :=
  Nat.mul_pos (Nat.two_pow_pos i) i.factorial_pos

/-- Every radix base $B_i = 2^i i!$ is nonzero. -/
theorem radixBase_ne_zero (i : ℕ) : radixBase i ≠ 0 :=
  (radixBase_pos i).ne'

/-- Multiplicative step recurrence $B_{i+1} = 2(i + 1) B_i$. -/
theorem radixBase_succ (i : ℕ) : radixBase (i + 1) = 2 * (i + 1) * radixBase i := by
  rw [radixBase_def, radixBase_def, Nat.pow_succ, Nat.factorial_succ]
  ring

/-- The sequence of radix bases $B_i = 2^i i!$ is strictly increasing. -/
theorem radixBase_strictMono : StrictMono radixBase := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hpos : 0 < radixBase i := radixBase_pos i
  rw [radixBase_succ]
  calc
    radixBase i = 1 * radixBase i := (one_mul _).symm
    _ < (2 * (i + 1)) * radixBase i :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos

/-- Monotonicity of `radixBase`. -/
theorem radixBase_mono : Monotone radixBase :=
  radixBase_strictMono.monotone

/-- Every natural number $x$ satisfies $x < B_x = 2^x x!$. -/
theorem lt_radixBase_self (x : ℕ) : x < radixBase x := by
  rw [radixBase_def]
  calc
    x < 2 ^ x := Nat.lt_two_pow_self
    _ = 2 ^ x * 1 := (mul_one _).symm
    _ ≤ 2 ^ x * x.factorial := Nat.mul_le_mul_left _ x.factorial_pos

/-- The cardinality of the hyperoctahedral group `SignedPerm n` equals `radixBase n`. -/
theorem card_signedPerm_eq_radixBase (n : ℕ) :
    Fintype.card (SignedPerm n) = radixBase n := by
  rw [SignedPerm.card_eq, radixBase_def]

/-- Telescopic identity $\sum_{i=0}^{n-1} (2i + 1) B_i + 1 = B_n$ for the maximal $B_n$-type
digit tuple. -/
theorem sum_maxDigit_mul_radixBase (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 * i + 1) * radixBase i) + 1 = radixBase n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, radixBase_succ]
    ring

/-- Product of the digit-radix bounds $\prod_{i=0}^{n-1} (2i + 2) = B_n$. -/
theorem prod_digitBound_eq_radixBase (n : ℕ) :
    (∏ i ∈ Finset.range n, (2 * i + 2)) = radixBase n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, radixBase_succ]
    ring

/-- Mixed-radix evaluation $\sum_{i=0}^{n-1} d_i B_i$ of a little-endian $B_n$-type digit tuple
`d : (i : Fin n) → Fin (2 * i.val + 2)`. -/
def radixEval {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) : ℕ :=
  ∑ i : Fin n, (d i).val * radixBase i.val

lemma radixEval_def {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    radixEval d = ∑ i : Fin n, (d i).val * radixBase i.val := rfl

@[simp]
lemma radixEval_zero {n : ℕ} :
    radixEval (0 : (i : Fin n) → Fin (2 * i.val + 2)) = 0 := by
  simp [radixEval_def]

@[simp]
lemma radixEval_fin_zero (d : (i : Fin 0) → Fin (2 * i.val + 2)) :
    radixEval d = 0 := by
  simp [radixEval_def]

/-- Step decomposition of `radixEval` on `Fin (n + 1)` into its `Fin n` prefix and top digit. -/
theorem radixEval_succ {n : ℕ} (d : (i : Fin (n + 1)) → Fin (2 * i.val + 2)) :
    radixEval d =
      radixEval (fun i : Fin n ↦ d i.castSucc) + (d (Fin.last n)).val * radixBase n := by
  rw [radixEval_def, Fin.sum_univ_castSucc, radixEval_def]
  rfl

/-- Every $B_n$-type digit tuple evaluates strictly below `radixBase n`. -/
theorem radixEval_lt_radixBase {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    radixEval d < radixBase n := by
  have hle : radixEval d ≤ ∑ i ∈ Finset.range n, (2 * i + 1) * radixBase i := by
    rw [radixEval_def, ← Fin.sum_univ_eq_sum_range (fun i ↦ (2 * i + 1) * radixBase i) n]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (d i).isLt)
  have hmax := sum_maxDigit_mul_radixBase n
  omega

/-- Every $B_n$-type digit tuple evaluates strictly below $2^n n!$. -/
theorem radixEval_lt {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    radixEval d < 2 ^ n * n.factorial := by
  rw [← radixBase_def]
  exact radixEval_lt_radixBase d

/-- Injectivity of $B_n$-type mixed-radix evaluation `radixEval` at fixed width `n`. -/
theorem radixEval_injective (n : ℕ) :
    Function.Injective (@radixEval n) := by
  induction n with
  | zero =>
    intro d₁ d₂ _
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro d₁ d₂ h
    rw [radixEval_succ, radixEval_succ] at h
    have hr₁ : radixEval (fun i : Fin n ↦ d₁ i.castSucc) < radixBase n :=
      radixEval_lt_radixBase _
    have hr₂ : radixEval (fun i : Fin n ↦ d₂ i.castSucc) < radixBase n :=
      radixEval_lt_radixBase _
    have hlast_val : (d₁ (Fin.last n)).val = (d₂ (Fin.last n)).val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((d₁ (Fin.last n)).val + 1) * radixBase n ≤
            (d₂ (Fin.last n)).val * radixBase n :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
        rw [add_mul, one_mul] at hle
        omega
      · have hle : ((d₂ (Fin.last n)).val + 1) * radixBase n ≤
            (d₁ (Fin.last n)).val * radixBase n :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
        rw [add_mul, one_mul] at hle
        omega
    have hmul_eq : (d₁ (Fin.last n)).val * radixBase n =
        (d₂ (Fin.last n)).val * radixBase n := by
      rw [hlast_val]
    have hinit : (fun i : Fin n ↦ d₁ i.castSucc) = (fun i : Fin n ↦ d₂ i.castSucc) :=
      ih (Nat.add_right_cancel (h.trans (by rw [hmul_eq])))
    exact funext fun i ↦ Fin.lastCases (Fin.ext hlast_val) (fun j ↦ congrFun hinit j) i

/-- Mixed-radix evaluation vanishes if and only if every digit is zero. -/
@[simp, grind =]
theorem radixEval_eq_zero_iff {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    radixEval d = 0 ↔ d = 0 :=
  ⟨fun h ↦ radixEval_injective n (h.trans radixEval_zero.symm), fun h ↦ h ▸ radixEval_zero⟩

/-- Iterative Euclidean quotient sequence for $B_n$-type radix extraction:
`radixQuotient x 0 = x` and `radixQuotient x (i + 1) = radixQuotient x i / (2 * (i + 1))`. -/
def radixQuotient (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => radixQuotient x i / (2 * (i + 1))

@[simp, grind =]
lemma radixQuotient_zero (x : ℕ) : radixQuotient x 0 = x := rfl

@[simp, grind =]
lemma radixQuotient_succ (x i : ℕ) :
    radixQuotient x (i + 1) = radixQuotient x i / (2 * (i + 1)) := rfl

@[simp, grind =]
lemma zero_radixQuotient (i : ℕ) : radixQuotient 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

/-- Closed form of the $i$-th iterative quotient: `radixQuotient x i = x / radixBase i`. -/
theorem radixQuotient_eq_div_radixBase (x i : ℕ) :
    radixQuotient x i = x / radixBase i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [radixQuotient_succ, ih, Nat.div_div_eq_div_mul, mul_comm (radixBase i), ← radixBase_succ]

/-- Single-step Euclidean division equation
`q_{i-1} = 2(i + 1) q_i + (q_{i-1} mod 2(i + 1))` for `radixQuotient`. -/
theorem radixQuotient_step (x i : ℕ) :
    radixQuotient x i =
      2 * (i + 1) * radixQuotient x (i + 1) + radixQuotient x i % (2 * (i + 1)) := by
  rw [radixQuotient_succ]
  exact (Nat.div_add_mod (radixQuotient x i) (2 * (i + 1))).symm

/-- The $i$-th quotient vanishes if and only if $x < B_i$. -/
@[simp, grind =]
theorem radixQuotient_eq_zero_iff (x i : ℕ) :
    radixQuotient x i = 0 ↔ x < radixBase i := by
  rw [radixQuotient_eq_div_radixBase, Nat.div_eq_zero_iff_lt (radixBase_pos i)]

/-- The fixed-width $n$-digit little-endian $B_n$-type representation of `x : ℕ`, with $i$-th
digit `radixQuotient x i % (2 * i + 2)` in `Fin (2 * i + 2)`. -/
def radixDigits (n x : ℕ) : (i : Fin n) → Fin (2 * i.val + 2) :=
  fun i ↦ ⟨radixQuotient x i.val % (2 * i.val + 2), Nat.mod_lt _ (by omega)⟩

lemma radixDigits_def (n x : ℕ) :
    radixDigits n x =
      fun i ↦ ⟨radixQuotient x i.val % (2 * i.val + 2), Nat.mod_lt _ (by omega)⟩ := rfl

@[simp, grind =]
lemma val_radixDigits (n x : ℕ) (i : Fin n) :
    (radixDigits n x i).val = radixQuotient x i.val % (2 * i.val + 2) := rfl

@[simp]
lemma radixDigits_zero_right (n : ℕ) : radixDigits n 0 = 0 := by
  ext i
  simp

@[simp]
lemma radixDigits_castSucc (n x : ℕ) (i : Fin n) :
    radixDigits (n + 1) x i.castSucc = radixDigits n x i := rfl

@[simp]
lemma val_radixDigits_last (n x : ℕ) :
    (radixDigits (n + 1) x (Fin.last n)).val = radixQuotient x n % (2 * n + 2) := rfl

/-- Exact Euclidean division-with-remainder identity at width `n` for all natural numbers `n, x`:
`x = radixBase n * radixQuotient x n + radixEval (radixDigits n x)`. -/
theorem eq_radixBase_mul_radixQuotient_add_radixEval (n x : ℕ) :
    x = radixBase n * radixQuotient x n + radixEval (radixDigits n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := radixQuotient_step x n
    have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
    conv_lhs => rw [ih]
    rw [hstep, radixEval_succ, radixBase_succ]
    simp only [radixDigits_castSucc, val_radixDigits_last, ← h2]
    ring

/-- Evaluating the first `n` radix digits of any `x : ℕ` yields `x % radixBase n`. -/
theorem radixEval_radixDigits_eq_mod (n x : ℕ) :
    radixEval (radixDigits n x) = x % radixBase n := by
  conv_rhs => rw [eq_radixBase_mul_radixQuotient_add_radixEval n x]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (radixEval_lt_radixBase (radixDigits n x))]

/-- For every `x < 2 ^ n * n!`, evaluating its $n$-digit $B_n$-type tuple recovers `x`. -/
theorem radixEval_radixDigits {n x : ℕ} (hx : x < 2 ^ n * n.factorial) :
    radixEval (radixDigits n x) = x := by
  have hq : radixQuotient x n = 0 := (radixQuotient_eq_zero_iff x n).mpr (by rwa [radixBase_def])
  have h := eq_radixBase_mul_radixQuotient_add_radixEval n x
  rw [hq, mul_zero, zero_add] at h
  exact h.symm

/-- Extracting $n$ radix digits from the evaluation of a $B_n$-type tuple `d` recovers `d`. -/
@[simp]
theorem radixDigits_radixEval {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    radixDigits n (radixEval d) = d :=
  radixEval_injective n (radixEval_radixDigits (radixEval_lt d))

/-- Two-sided mixed-radix bijection between $n$-digit $B_n$-type tuples and
`Fin (2 ^ n * n.factorial)`. -/
def radixEquiv (n : ℕ) :
    ((i : Fin n) → Fin (2 * i.val + 2)) ≃ Fin (2 ^ n * n.factorial) where
  toFun d := ⟨radixEval d, radixEval_lt d⟩
  invFun x := radixDigits n x.val
  left_inv d := radixDigits_radixEval d
  right_inv x := Fin.ext (radixEval_radixDigits x.isLt)

lemma radixEquiv_apply (n : ℕ) (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    radixEquiv n d = ⟨radixEval d, radixEval_lt d⟩ := rfl

@[simp, grind =]
lemma val_radixEquiv_apply (n : ℕ) (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    (radixEquiv n d).val = radixEval d := rfl

@[simp, grind =]
lemma radixEquiv_symm_apply (n : ℕ) (x : Fin (2 ^ n * n.factorial)) :
    (radixEquiv n).symm x = radixDigits n x.val := rfl

/-! ### Canonical positive-integer representation, worked examples, and loop-bound counterexample -/

/-- Every natural number `x` eventually reaches `radixQuotient x n = 0` (in particular at
`n = x`). -/
theorem exists_radixQuotient_eq_zero (x : ℕ) : ∃ n : ℕ, radixQuotient x n = 0 :=
  ⟨x, (radixQuotient_eq_zero_iff x x).mpr (lt_radixBase_self x)⟩

/-- Canonical $B_n$-type radix width of `x : ℕ`: the least `n : ℕ` with `radixQuotient x n = 0`. -/
def radixLength (x : ℕ) : ℕ :=
  Nat.find (exists_radixQuotient_eq_zero x)

lemma radixLength_def (x : ℕ) :
    radixLength x = Nat.find (exists_radixQuotient_eq_zero x) := rfl

/-- At `n = radixLength x`, the iterative quotient `radixQuotient x (radixLength x)` vanishes. -/
@[simp]
theorem radixQuotient_radixLength (x : ℕ) : radixQuotient x (radixLength x) = 0 :=
  Nat.find_spec (exists_radixQuotient_eq_zero x)

/-- Every index strictly below `radixLength x` has a nonzero iterative quotient. -/
theorem radixQuotient_ne_zero_of_lt_radixLength {x k : ℕ} (hk : k < radixLength x) :
    radixQuotient x k ≠ 0 :=
  Nat.find_min (exists_radixQuotient_eq_zero x) hk

/-- `radixLength x` is bounded above by any step index `n` where `radixQuotient x n = 0`. -/
theorem radixLength_le_of_radixQuotient_eq_zero {x n : ℕ} (h : radixQuotient x n = 0) :
    radixLength x ≤ n :=
  Nat.find_min' (exists_radixQuotient_eq_zero x) h

/-- Characterization of `radixLength x = n` as the first step where `radixQuotient x` vanishes. -/
theorem radixLength_eq_iff {x n : ℕ} :
    radixLength x = n ↔ radixQuotient x n = 0 ∧ ∀ k < n, radixQuotient x k ≠ 0 :=
  Nat.find_eq_iff (exists_radixQuotient_eq_zero x)

@[simp, grind =]
lemma radixLength_zero : radixLength 0 = 0 :=
  Nat.eq_zero_of_le_zero (radixLength_le_of_radixQuotient_eq_zero rfl)

/-- `radixLength x` is zero if and only if `x = 0`. -/
@[simp, grind =]
theorem radixLength_eq_zero_iff {x : ℕ} : radixLength x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ radixLength_zero⟩
  have hq := radixQuotient_radixLength x
  rwa [h, radixQuotient_zero] at hq

/-- Every positive integer has strictly positive canonical radix width. -/
theorem radixLength_pos {x : ℕ} (hx : 0 < x) : 0 < radixLength x :=
  Nat.pos_of_ne_zero fun h ↦ hx.ne' (radixLength_eq_zero_iff.mp h)

/-- Every natural number `x` is strictly bounded by `radixBase (radixLength x)`. -/
theorem lt_radixBase_radixLength (x : ℕ) : x < radixBase (radixLength x) :=
  (radixQuotient_eq_zero_iff x (radixLength x)).mp (radixQuotient_radixLength x)

/-- Two-sided radix-base characterization of `radixLength x = n` for positive width `n > 0`:
`radixLength x = n` holds if and only if `B_{n-1} ≤ x < B_n`. -/
theorem radixLength_eq_iff_bounds {x n : ℕ} (hn : 0 < n) :
    radixLength x = n ↔ radixBase (n - 1) ≤ x ∧ x < radixBase n := by
  rw [radixLength_eq_iff, radixQuotient_eq_zero_iff]
  refine ⟨fun ⟨hhi, hlo⟩ ↦ ⟨?_, hhi⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hhi, fun k hk ↦ ?_⟩⟩
  · have hne := hlo (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
    rw [Ne, radixQuotient_eq_zero_iff, not_lt] at hne
    exact hne
  · rw [Ne, radixQuotient_eq_zero_iff, not_lt]
    exact (radixBase_mono (Nat.le_sub_one_of_lt hk)).trans hlo

/-- Sufficient radix-base bounds `B_{n-1} ≤ x < B_n` determining `radixLength x = n` for `n > 0`. -/
theorem radixLength_eq_of_bounds {x n : ℕ} (hn : 0 < n)
    (hlo : radixBase (n - 1) ≤ x) (hhi : x < radixBase n) :
    radixLength x = n :=
  (radixLength_eq_iff_bounds hn).mpr ⟨hlo, hhi⟩

/-- For every positive integer `x > 0`, the leading digit at index `radixLength x - 1` of its
canonical `radixLength x`-digit representation is nonzero. -/
theorem val_radixDigits_radixLength_pred_ne_zero {x : ℕ} (hx : 0 < x) :
    (radixDigits (radixLength x) x
      ⟨radixLength x - 1, Nat.sub_lt (radixLength_pos hx) Nat.zero_lt_one⟩).val ≠ 0 := by
  set n := radixLength x
  have hn : 0 < n := radixLength_pos hx
  have hne : radixQuotient x (n - 1) ≠ 0 :=
    radixQuotient_ne_zero_of_lt_radixLength (Nat.sub_lt hn Nat.zero_lt_one)
  have hzero : radixQuotient x ((n - 1) + 1) = 0 := by
    rw [Nat.sub_add_cancel hn]
    exact radixQuotient_radixLength x
  rw [radixQuotient_succ] at hzero
  have hlt : radixQuotient x (n - 1) < 2 * ((n - 1) + 1) :=
    (Nat.div_eq_zero_iff_lt (by omega)).mp hzero
  rw [val_radixDigits, Nat.mod_eq_of_lt (by omega)]
  exact hne

/-- Evaluating the canonical `radixLength x`-digit tuple of any `x : ℕ` recovers `x`. -/
@[simp]
theorem radixEval_radixDigits_radixLength (x : ℕ) :
    radixEval (radixDigits (radixLength x) x) = x :=
  radixEval_radixDigits (by rw [← radixBase_def]; exact lt_radixBase_radixLength x)

/-- Canonical variable-width representation of positive integers in the $B_n$-type number system:
every positive integer `x > 0` admits a unique dependent pair
`rep : Σ n : ℕ, (i : Fin n) → Fin (2 * i.val + 2)` of positive width `0 < rep.1` with nonzero
leading digit `(rep.2 ⟨rep.1 - 1, _⟩).val ≠ 0` evaluating to `radixEval rep.2 = x`. -/
theorem existsUnique_pos_radixEval {x : ℕ} (hx : 0 < x) :
    ∃! rep : Σ n : ℕ, (i : Fin n) → Fin (2 * i.val + 2),
      ∃ hn : 0 < rep.1,
        (rep.2 ⟨rep.1 - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val ≠ 0 ∧
          radixEval rep.2 = x := by
  refine ⟨⟨radixLength x, radixDigits (radixLength x) x⟩,
    ⟨radixLength_pos hx, val_radixDigits_radixLength_pred_ne_zero hx,
      radixEval_radixDigits_radixLength x⟩, ?_⟩
  rintro ⟨m, d⟩ ⟨hm, hlead, heval⟩
  have hhi : x < radixBase m := heval ▸ radixEval_lt_radixBase d
  have hlo : radixBase (m - 1) ≤ x := by
    rw [← heval, radixEval_def]
    let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hterm : (d lastIdx).val * radixBase lastIdx.val ≤
        ∑ i : Fin m, (d i).val * radixBase i.val :=
      Finset.single_le_sum (f := fun i : Fin m ↦ (d i).val * radixBase i.val)
        (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx)
    have hd_pos : 1 ≤ (d lastIdx).val := Nat.pos_of_ne_zero hlead
    calc
      radixBase (m - 1) = 1 * radixBase lastIdx.val := (one_mul _).symm
      _ ≤ (d lastIdx).val * radixBase lastIdx.val := Nat.mul_le_mul_right _ hd_pos
      _ ≤ ∑ i : Fin m, (d i).val * radixBase i.val := hterm
  have hd_eq : d = radixDigits m x := by
    rw [← heval, radixDigits_radixEval]
  have hm_eq : m = radixLength x := (radixLength_eq_of_bounds hm hlo hhi).symm
  subst hm_eq
  subst hd_eq
  rfl

/-- Counterexample showing that over variable positive width `0 < rep.1`, positive-integer
representations in the $B_n$-type number system are not unique without the nonzero leading-digit
condition `(rep.2 ⟨rep.1 - 1, _⟩).val ≠ 0`: the width-`1` tuple `![1]` and the width-`2` tuple
`![1, 0]` are distinct dependent pairs that both evaluate to `1 > 0`. -/
theorem radixEval_pos_not_unique_without_leading_ne_zero :
    ∃ rep₁ rep₂ : Σ n : ℕ, (i : Fin n) → Fin (2 * i.val + 2),
      0 < rep₁.1 ∧ 0 < rep₂.1 ∧ rep₁ ≠ rep₂ ∧
        radixEval rep₁.2 = 1 ∧ radixEval rep₂.2 = 1 := by
  let rep₁ : Σ n : ℕ, (i : Fin n) → Fin (2 * i.val + 2) := ⟨1, fun _ ↦ ⟨1, by omega⟩⟩
  let rep₂ : Σ n : ℕ, (i : Fin n) → Fin (2 * i.val + 2) :=
    ⟨2, fun i ↦ if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩⟩
  refine ⟨rep₁, rep₂, Nat.zero_lt_one, Nat.zero_lt_two, ?_, by decide, by decide⟩
  intro h
  exact absurd (congrArg Sigma.fst h) (by decide)

/-- Converts a big-endian digit vector `v : Fin n → ℕ` representing
$(d_{n-1} : d_{n-2} : \dots : d_1 : d_0)$ (with `v j = d_{n - 1 - j}`) into a little-endian
$B_n$-type digit tuple `(i : Fin n) → Fin (2 * i.val + 2)`. -/
def radixFromBigEndian {n : ℕ} (v : Fin n → ℕ)
    (hv : ∀ j : Fin n, v j < 2 * (n - 1 - j.val) + 2) :
    (i : Fin n) → Fin (2 * i.val + 2) :=
  fun i ↦ ⟨v i.rev, by have h := hv i.rev; rw [Fin.val_rev] at h; omega⟩

lemma radixFromBigEndian_def {n : ℕ} (v : Fin n → ℕ)
    (hv : ∀ j : Fin n, v j < 2 * (n - 1 - j.val) + 2) :
    radixFromBigEndian v hv =
      fun i ↦ ⟨v i.rev, by have h := hv i.rev; rw [Fin.val_rev] at h; omega⟩ := rfl

@[simp, grind =]
lemma val_radixFromBigEndian {n : ℕ} (v : Fin n → ℕ)
    (hv : ∀ j : Fin n, v j < 2 * (n - 1 - j.val) + 2) (i : Fin n) :
    (radixFromBigEndian v hv i).val = v i.rev := rfl

/-- Reads a little-endian $B_n$-type digit tuple in big-endian order
$(d_{n-1} : d_{n-2} : \dots : d_1 : d_0)$ as a function `Fin n → ℕ`. -/
def radixToBigEndian {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) : Fin n → ℕ :=
  fun j ↦ (d j.rev).val

lemma radixToBigEndian_def {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) :
    radixToBigEndian d = fun j ↦ (d j.rev).val := rfl

@[simp, grind =]
lemma radixToBigEndian_apply {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) (j : Fin n) :
    radixToBigEndian d j = (d j.rev).val := rfl

@[simp]
theorem radixToBigEndian_radixFromBigEndian {n : ℕ} (v : Fin n → ℕ)
    (hv : ∀ j : Fin n, v j < 2 * (n - 1 - j.val) + 2) :
    radixToBigEndian (radixFromBigEndian v hv) = v := by
  ext j
  simp

/-- Every entry `radixToBigEndian d j` satisfies the big-endian $B_n$-type bound
`radixToBigEndian d j < 2 * (n - 1 - j.val) + 2`. -/
theorem radixToBigEndian_lt {n : ℕ} (d : (i : Fin n) → Fin (2 * i.val + 2)) (j : Fin n) :
    radixToBigEndian d j < 2 * (n - 1 - j.val) + 2 := by
  have h := (d j.rev).isLt
  have hrev := Fin.val_rev j
  rw [radixToBigEndian_apply]
  omega

@[simp]
theorem radixFromBigEndian_radixToBigEndian {n : ℕ}
    (d : (i : Fin n) → Fin (2 * i.val + 2))
    (hv : ∀ j : Fin n, radixToBigEndian d j < 2 * (n - 1 - j.val) + 2 :=
      radixToBigEndian_lt d) :
    radixFromBigEndian (radixToBigEndian d) hv = d := by
  ext i
  rw [val_radixFromBigEndian, radixToBigEndian_apply]
  exact congrArg (fun k : Fin n ↦ (d k).val) (Fin.rev_rev i)

/-- Digit-bound certificate for the big-endian $B_4$-type tuple `(3 : 2 : 1 : 1)`
(`![3, 2, 1, 1]`). -/
theorem example_163_bigEndian_bounds :
    ∀ j : Fin 4, (![3, 2, 1, 1] : Fin 4 → ℕ) j < 2 * (4 - 1 - j.val) + 2 := by
  intro j
  fin_cases j <;> simp

/-- In the $B_4$-type number system, the big-endian tuple `(3 : 2 : 1 : 1)` evaluates to `163`. -/
theorem radixEval_example_163 :
    radixEval (radixFromBigEndian ![3, 2, 1, 1] example_163_bigEndian_bounds) = 163 := by
  decide

/-- The positive integer `163` has canonical $B_n$-type radix width `4`. -/
theorem radixLength_163 : radixLength 163 = 4 :=
  radixLength_eq_of_bounds (by decide) (by decide) (by decide)

/-- Extracting the $B_4$-type digits of `163` recovers the big-endian tuple `(3 : 2 : 1 : 1)`. -/
theorem radixDigits_163 :
    radixDigits 4 163 = radixFromBigEndian ![3, 2, 1, 1] example_163_bigEndian_bounds := by
  rw [← radixEval_example_163, radixDigits_radixEval]

/-- Big-endian readout of `radixDigits 4 163` equals `![3, 2, 1, 1]`. -/
theorem radixToBigEndian_radixDigits_163 :
    radixToBigEndian (radixDigits 4 163) = ![3, 2, 1, 1] := by
  rw [radixDigits_163, radixToBigEndian_radixFromBigEndian]

/-- Digit-bound certificate for the big-endian $B_{10}$-type tuple
`(10 : 12 : 3 : 9 : 10 : 5 : 1 : 1 : 0 : 1)` (`![10, 12, 3, 9, 10, 5, 1, 1, 0, 1]`). -/
theorem example_1984199097_bigEndian_bounds :
    ∀ j : Fin 10,
      (![10, 12, 3, 9, 10, 5, 1, 1, 0, 1] : Fin 10 → ℕ) j < 2 * (10 - 1 - j.val) + 2 := by
  intro j
  fin_cases j <;> simp

/-- In the $B_{10}$-type number system, the big-endian tuple
`(10 : 12 : 3 : 9 : 10 : 5 : 1 : 1 : 0 : 1)` evaluates to `1984199097`. -/
theorem radixEval_example_1984199097 :
    radixEval
      (radixFromBigEndian ![10, 12, 3, 9, 10, 5, 1, 1, 0, 1]
        example_1984199097_bigEndian_bounds) = 1984199097 := by
  decide

/-- The positive integer `1984199097` has canonical $B_n$-type radix width `10`. -/
theorem radixLength_1984199097 : radixLength 1984199097 = 10 := by
  refine radixLength_eq_of_bounds (by decide) ?_ ?_
  · norm_num [radixBase_def, Nat.factorial]
  · norm_num [radixBase_def, Nat.factorial]

/-- Extracting the $B_{10}$-type digits of `1984199097` recovers the big-endian tuple
`(10 : 12 : 3 : 9 : 10 : 5 : 1 : 1 : 0 : 1)`. -/
theorem radixDigits_1984199097 :
    radixDigits 10 1984199097 =
      radixFromBigEndian ![10, 12, 3, 9, 10, 5, 1, 1, 0, 1]
        example_1984199097_bigEndian_bounds := by
  rw [← radixEval_example_1984199097, radixDigits_radixEval]

/-- Big-endian readout of `radixDigits 10 1984199097` equals
`![10, 12, 3, 9, 10, 5, 1, 1, 0, 1]`. -/
theorem radixToBigEndian_radixDigits_1984199097 :
    radixToBigEndian (radixDigits 10 1984199097) = ![10, 12, 3, 9, 10, 5, 1, 1, 0, 1] := by
  rw [radixDigits_1984199097, radixToBigEndian_radixFromBigEndian]

/-- Counterexample showing that `x - 1` iterations (corresponding to a `range(1, x)` loop header)
are insufficient for canonical $B_n$-type digit extraction at `x = 1` and `x = 2`:
- at `x = 1`, `radixLength 1 = 1 > 1 - 1`, and `0` iterations evaluate to `0 ≠ 1`;
- at `x = 2`, `radixLength 2 = 2 > 2 - 1`, and `1` iteration extracts only `d_0 = 0` while
  leaving nonzero quotient `radixQuotient 2 1 = 1 ≠ 0`, evaluating to `0 ≠ 2`. -/
theorem algorithm1_loop_bound_counterexample :
    (radixLength 1 = 1 ∧ 1 - 1 < radixLength 1 ∧
      radixEval (radixDigits (1 - 1) 1) = 0 ∧ radixEval (radixDigits (1 - 1) 1) ≠ 1) ∧
    (radixLength 2 = 2 ∧ 2 - 1 < radixLength 2 ∧
      (radixDigits 1 2 0).val = 0 ∧ radixQuotient 2 1 = 1 ∧
      radixEval (radixDigits (2 - 1) 2) = 0 ∧ radixEval (radixDigits (2 - 1) 2) ≠ 2) := by
  have hlen1 : radixLength 1 = 1 :=
    radixLength_eq_of_bounds (by decide) (by decide) (by decide)
  have hlen2 : radixLength 2 = 2 :=
    radixLength_eq_of_bounds (by decide) (by decide) (by decide)
  refine ⟨⟨hlen1, by omega, by decide, by decide⟩,
    ⟨hlen2, by omega, by decide, by decide, by decide, by decide⟩⟩

end Papers.arxiv_2307_05198
