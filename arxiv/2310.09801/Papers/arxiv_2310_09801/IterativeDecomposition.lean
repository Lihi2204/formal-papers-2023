module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Radical bound for Zaremba's
   conjecture", arXiv:2310.09801, https://arxiv.org/abs/2310.09801. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.Pell
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Iterative Squarefree-Square Decomposition and Radical Arithmetic

Complete, `sorry`-free, formalization (under standard Lean axioms) of the iterative squarefree-core
/ square-root-part
decomposition, radical divisibility bounds, case-analysis arithmetic reductions, and binary-carry
laws from Nikita Shulga, *Radical bound for Zaremba's conjecture*
(`main.tex`):

- The computable sequences `iterSquareRoot` ($q_{(i)}$) and `iterSquarefreeFactor`
  ($p_{(i+1)}$) satisfying $q_{(i)} = p_{(i+1)} q_{(i+1)}^2$, strict descent on values $\ge 2$,
  stabilization at $1$, and divisibility of every $p_{(i+1)}$ into $\mathrm{rad}(q)$.
- The computable termination step count `iterSquarefreeSteps` ($N$) and terminal squarefree
  value `terminalSquarefree` ($q_{(N)}$), uniqueness characterization
  $N = \text{steps}(q) \iff q_{(N)} > 1 \wedge q_{(N+1)} = 1$, and squarefree fixed-point laws.
- The three arithmetic case reductions for $q \ge 2$:
  1. $q_{(N)} \notin \{2, 3, 6\} \implies q_{(N)} \ge 5$ and $\varphi(q_{(N)}) \ge 4$;
  2. $q_{(N)} \in \{2, 3, 6\}$ with $q$ not of the form $2^n$, $3^n$, or $2^n 3^m$ ($n, m \ge 1$)
     implies $\mathrm{rad}(q) \ge 10$, with $N \ge 2$ whenever $q_{(N)} = 2$ and $p_{(N)} = 1$;
  3. $q = 2^n 3^m$ ($n, m \ge 1$) implies $\mathrm{rad}(q) = 6$, $q_{(N)} \in \{2, 3, 6\}$,
     $p_{(i+1)} \in \{1, 2, 3, 6\}$, and $N \ge 2$ whenever $q_{(N-1)} = 4$.
- The exact binary-expansion law for $q = \bigl(\prod_{p \in s} p^{e(p)}\bigr) d^{2^n}$ under the
  sharp no-carry bound $e(p) < 2^n$, its $s = \emptyset$ specialization $q = d^{2^n}$, and the
  counterexample $d = 22$, $q = 2^2 \cdot 22^{2^1} = 1936$ when binary carry occurs.

## Main declarations (in `namespace Papers.arxiv_2310_09801`)

- `iterSquareRoot`, `iterSquarefreeFactor`, `iterSquareRoot_eq_mul_sq`,
  `iterSquarefreeFactor_dvd_radical`, `iterSquarefreeFactor_le_radical`,
  `radical_iterSquareRoot_dvd_radical`
- `iterSquarefreeSteps`, `terminalSquarefree`, `two_le_terminalSquarefree`,
  `squarefree_terminalSquarefree`, `terminalSquarefree_dvd_radical`,
  `iterSquarefreeSteps_eq_zero_iff`, `iterSquarefreeSteps_eq_iff`,
  `radical_eq_self_of_squarefree`
- `five_le_of_squarefree_of_ne`, `four_le_totient_of_squarefree_of_ne`,
  `exists_primeFactors_five_le`, `ten_le_radical_of_terminalSquarefree_mem`,
  `two_le_iterSquarefreeSteps_of_terminalSquarefree_eq_two`,
  `radical_two_pow_mul_three_pow`, `terminalSquarefree_two_pow_mul_three_pow_mem`,
  `iterSquarefreeFactor_two_pow_mul_three_pow_mem`,
  `two_le_iterSquarefreeSteps_two_pow_mul_three_pow`
- `iterSquarefreeSteps_prod_pow_mul_pow_two_pow`,
  `terminalSquarefree_prod_pow_mul_pow_two_pow`,
  `iterSquarefreeFactor_prod_pow_mul_pow_two_pow`,
  `iterSquarefreeSteps_pow_two_pow`, `terminalSquarefree_pow_two_pow`,
  `iterSquarefreeFactor_pow_two_pow`, `remark_2_6_carry_counterexample`

## Source correspondence

Corresponds to `main.tex`:
- Equation `\eqref{iterative}` and termination analysis (`main.tex`, lines 537--552):
  `iterSquareRoot`, `iterSquarefreeFactor`, `iterSquareRoot_eq_mul_sq`,
  `iterSquarefreeFactor_dvd_radical`, `iterSquarefreeFactor_le_radical`,
  `radical_iterSquareRoot_dvd_radical`, `iterSquarefreeSteps`, `terminalSquarefree`,
  `two_le_terminalSquarefree`, `iterSquareRoot_iterSquarefreeSteps_succ`,
  `squarefree_terminalSquarefree`, `terminalSquarefree_dvd_radical`,
  `terminalSquarefree_le_radical`, `iterSquarefreeSteps_eq_zero_iff`,
  `iterSquarefreeSteps_eq_iff`, `five_le_of_squarefree_of_ne`,
  `four_le_totient_of_squarefree_of_ne`.
- Case 2 arithmetic reductions in the proof of `\label{thmradical}` (`main.tex`, lines 628--655):
  `exists_primeFactors_five_le`, `ten_le_radical_of_terminalSquarefree_mem`,
  `one_le_iterSquarefreeSteps_of_terminalSquarefree_eq_two`,
  `two_le_iterSquarefreeSteps_of_terminalSquarefree_eq_two`,
  `radical_two_pow_mul_three_pow`, `terminalSquarefree_two_pow_mul_three_pow_mem`,
  `iterSquarefreeFactor_two_pow_mul_three_pow_mem`,
  `two_le_iterSquarefreeSteps_of_iterSquareRoot_pred_eq_four`,
  `two_le_iterSquarefreeSteps_two_pow_mul_three_pow`.
- Remark 2.6 (`\label{shkredov:generalization}`, `main.tex`, lines 690--716):
  `two_le_prod_pow_mul_pow_two_pow`, `iterSquarefreeSteps_prod_pow_mul_pow_two_pow`,
  `terminalSquarefree_prod_pow_mul_pow_two_pow`,
  `iterSquarefreeFactor_prod_pow_mul_pow_two_pow`,
  `iterSquarefreeFactor_prod_pow_mul_pow_two_pow_dvd_prod`,
  `iterSquarefreeFactor_prod_pow_mul_pow_two_pow_dvd`,
  `iterSquarefreeFactor_prod_pow_mul_pow_two_pow_le_prod`,
  `iterSquarefreeSteps_pow_two_pow`, `terminalSquarefree_pow_two_pow`,
  `iterSquarefreeFactor_pow_two_pow`, `remark_2_6_carry_counterexample`.

See `README.md` (`## Formalization Notes`) for the discussion of the Remark 2.6 binary no-carry
condition $n_r < 2^n$ and the carry counterexample `remark_2_6_carry_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2310_09801

open Nat

/-! ### 1. Iterative Squarefree-Core and Square-Root-Part Sequences -/

section IterSequence

/-- The `i`-fold iterated square-root part of `q : ℕ`, defined recursively by
`iterSquareRoot q 0 = q` and `iterSquareRoot q (i + 1) = (iterSquareRoot q i).squareRootPart`. -/
def iterSquareRoot (q : ℕ) : ℕ → ℕ
  | 0 => q
  | i + 1 => (iterSquareRoot q i).squareRootPart

/-- The squarefree core extracted at step `i` of the iterative square-root decomposition of
`q : ℕ`, defined as `(iterSquareRoot q i).squarefreeCore`. -/
def iterSquarefreeFactor (q i : ℕ) : ℕ :=
  (iterSquareRoot q i).squarefreeCore

/-- Explicit pattern-matching characterization of `iterSquareRoot`. -/
theorem iterSquareRoot_def (q : ℕ) : ∀ i : ℕ, iterSquareRoot q i =
    match i with | 0 => q | j + 1 => (iterSquareRoot q j).squareRootPart
  | 0 => rfl
  | _ + 1 => rfl

/-- Zero-step evaluation of `iterSquareRoot`. -/
@[simp, grind =]
theorem iterSquareRoot_zero (q : ℕ) : iterSquareRoot q 0 = q := rfl

/-- Successor-step evaluation of `iterSquareRoot`. -/
@[simp, grind =]
theorem iterSquareRoot_succ (q i : ℕ) :
    iterSquareRoot q (i + 1) = (iterSquareRoot q i).squareRootPart := rfl

/-- Explicit definition of `iterSquarefreeFactor`. -/
theorem iterSquarefreeFactor_def (q i : ℕ) :
    iterSquarefreeFactor q i = (iterSquareRoot q i).squarefreeCore := rfl

/-- Initial squarefree factor `iterSquarefreeFactor q 0` equals `q.squarefreeCore`. -/
@[simp, grind =]
theorem iterSquarefreeFactor_zero (q : ℕ) : iterSquarefreeFactor q 0 = q.squarefreeCore := rfl

/-- Every iterated square-root part of `0` equals `0`. -/
@[simp, grind =]
theorem iterSquareRoot_zero_left (i : ℕ) : iterSquareRoot 0 i = 0 := by
  induction i with | zero => rfl | succ i ih => simp [ih]

/-- Every iterated square-root part of `1` equals `1`. -/
@[simp, grind =]
theorem iterSquareRoot_one_left (i : ℕ) : iterSquareRoot 1 i = 1 := by
  induction i with | zero => rfl | succ i ih => simp [ih]

/-- Every iterated squarefree factor of `0` equals `0`. -/
@[simp, grind =]
theorem iterSquarefreeFactor_zero_left (i : ℕ) : iterSquarefreeFactor 0 i = 0 := by
  simp [iterSquarefreeFactor_def]

/-- Every iterated squarefree factor of `1` equals `1`. -/
@[simp, grind =]
theorem iterSquarefreeFactor_one_left (i : ℕ) : iterSquarefreeFactor 1 i = 1 := by
  simp [iterSquarefreeFactor_def]

/-- Single-step squarefree-square identity: every iterate satisfies
`iterSquareRoot q i = iterSquarefreeFactor q i * (iterSquareRoot q (i + 1)) ^ 2`. -/
theorem iterSquareRoot_eq_mul_sq (q i : ℕ) :
    iterSquareRoot q i = iterSquarefreeFactor q i * (iterSquareRoot q (i + 1)) ^ 2 :=
  (squarefreeCore_mul_sq_squareRootPart (iterSquareRoot q i)).symm

/-- Addition law for iterated square-root parts:
`iterSquareRoot q (i + j) = iterSquareRoot (iterSquareRoot q i) j`. -/
theorem iterSquareRoot_add (q i j : ℕ) :
    iterSquareRoot q (i + j) = iterSquareRoot (iterSquareRoot q i) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ, iterSquareRoot_succ, iterSquareRoot_succ, ih]

/-- Addition law for iterated squarefree factors:
`iterSquarefreeFactor q (i + j) = iterSquarefreeFactor (iterSquareRoot q i) j`. -/
theorem iterSquarefreeFactor_add (q i j : ℕ) :
    iterSquarefreeFactor q (i + j) = iterSquarefreeFactor (iterSquareRoot q i) j := by
  rw [iterSquarefreeFactor_def, iterSquarefreeFactor_def, iterSquareRoot_add]

/-- Head-step shift identity for `iterSquareRoot`:
`iterSquareRoot q (i + 1) = iterSquareRoot q.squareRootPart i`. -/
theorem iterSquareRoot_succ_left (q i : ℕ) :
    iterSquareRoot q (i + 1) = iterSquareRoot q.squareRootPart i := by
  rw [Nat.add_comm, iterSquareRoot_add, iterSquareRoot_succ, iterSquareRoot_zero]

/-- Head-step shift identity for `iterSquarefreeFactor`:
`iterSquarefreeFactor q (i + 1) = iterSquarefreeFactor q.squareRootPart i`. -/
theorem iterSquarefreeFactor_succ_left (q i : ℕ) :
    iterSquarefreeFactor q (i + 1) = iterSquarefreeFactor q.squareRootPart i := by
  rw [iterSquarefreeFactor_def, iterSquarefreeFactor_def, iterSquareRoot_succ_left]

/-- For `0 < q`, every iterated square-root part `iterSquareRoot q i` is strictly positive. -/
theorem iterSquareRoot_pos {q : ℕ} (hq : 0 < q) (i : ℕ) : 0 < iterSquareRoot q i := by
  induction i with | zero => exact hq | succ _ ih => exact squareRootPart_pos ih

/-- For `0 < q`, every `iterSquarefreeFactor q i` is strictly positive. -/
theorem iterSquarefreeFactor_pos {q : ℕ} (hq : 0 < q) (i : ℕ) : 0 < iterSquarefreeFactor q i :=
  squarefreeCore_pos (iterSquareRoot_pos hq i)

/-- For `0 < q`, every iterated squarefree factor `iterSquarefreeFactor q i` is squarefree. -/
theorem squarefree_iterSquarefreeFactor {q : ℕ} (hq : 0 < q) (i : ℕ) :
    Squarefree (iterSquarefreeFactor q i) :=
  squarefree_squarefreeCore (iterSquareRoot_pos hq i).ne'

/-- For every `q ≥ 2`, `q.squareRootPart < q`. -/
theorem squareRootPart_lt_self {q : ℕ} (hq : 2 ≤ q) : q.squareRootPart < q := by
  have hc : 1 ≤ q.squarefreeCore := squarefreeCore_pos (by omega)
  have hb : 1 ≤ q.squareRootPart := squareRootPart_pos (by omega)
  have hid := squarefreeCore_mul_sq_squareRootPart q
  rcases eq_or_lt_of_le hb with h1 | h2
  · omega
  · have hsq : q.squareRootPart < q.squareRootPart ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (by omega) h2
    have hle : q.squareRootPart ^ 2 ≤ q.squarefreeCore * q.squareRootPart ^ 2 :=
      Nat.le_mul_of_pos_left _ hc
    omega

/-- Strict descent of `iterSquareRoot`: whenever `2 ≤ iterSquareRoot q i`,
`iterSquareRoot q (i + 1) < iterSquareRoot q i`. -/
theorem iterSquareRoot_succ_lt {q i : ℕ} (h : 2 ≤ iterSquareRoot q i) :
    iterSquareRoot q (i + 1) < iterSquareRoot q i :=
  squareRootPart_lt_self h

/-- Once `iterSquareRoot q i = 1`, all subsequent iterates `iterSquareRoot q (i + j)` equal `1`. -/
theorem iterSquareRoot_add_eq_one_of_eq_one {q i : ℕ} (h : iterSquareRoot q i = 1) (j : ℕ) :
    iterSquareRoot q (i + j) = 1 := by
  rw [iterSquareRoot_add, h, iterSquareRoot_one_left]

/-- Once `iterSquareRoot q i = 1`, all subsequent squarefree factors
`iterSquarefreeFactor q (i + j)` equal `1`. -/
theorem iterSquarefreeFactor_add_eq_one_of_eq_one {q i : ℕ}
    (h : iterSquareRoot q i = 1) (j : ℕ) :
    iterSquarefreeFactor q (i + j) = 1 := by
  rw [iterSquarefreeFactor_add, h, iterSquarefreeFactor_one_left]

/-- Every iterated square-root part `iterSquareRoot q i` divides `q`. -/
theorem iterSquareRoot_dvd (q i : ℕ) : iterSquareRoot q i ∣ q := by
  induction i with | zero => exact dvd_rfl | succ i ih => exact (squareRootPart_dvd _).trans ih

/-- Every iterated squarefree factor `iterSquarefreeFactor q i` divides `q`. -/
theorem iterSquarefreeFactor_dvd (q i : ℕ) : iterSquarefreeFactor q i ∣ q :=
  (squarefreeCore_dvd _).trans (iterSquareRoot_dvd q i)

/-- Every prime factor of `iterSquareRoot q i` is a prime factor of `q`. -/
theorem primeFactors_iterSquareRoot_subset (q i : ℕ) :
    (iterSquareRoot q i).primeFactors ⊆ q.primeFactors := by
  rcases eq_or_ne q 0 with rfl | hq; · simp
  exact primeFactors_mono (iterSquareRoot_dvd q i) hq

/-- Every prime factor of `iterSquarefreeFactor q i` is a prime factor of `q`. -/
theorem primeFactors_iterSquarefreeFactor_subset (q i : ℕ) :
    (iterSquarefreeFactor q i).primeFactors ⊆ q.primeFactors := by
  rcases eq_or_ne q 0 with rfl | hq; · simp
  exact primeFactors_mono (iterSquarefreeFactor_dvd q i) hq

/-- For every `q : ℕ`, if `hq : Squarefree q`, then `UniqueFactorizationMonoid.radical q = q`. -/
theorem radical_eq_self_of_squarefree {q : ℕ} (hq : Squarefree q) :
    UniqueFactorizationMonoid.radical q = q := by
  rw [radical_eq_prod_primeFactors, prod_primeFactors_of_squarefree hq]

/-- For `0 < q`, every iterated squarefree factor `iterSquarefreeFactor q i` divides
`UniqueFactorizationMonoid.radical q`. -/
theorem iterSquarefreeFactor_dvd_radical {q : ℕ} (hq : 0 < q) (i : ℕ) :
    iterSquarefreeFactor q i ∣ UniqueFactorizationMonoid.radical q := by
  rw [← radical_eq_self_of_squarefree (squarefree_iterSquarefreeFactor hq i),
    radical_dvd_iff (radical_pos q).ne', primeFactors_radical]
  exact primeFactors_iterSquarefreeFactor_subset q i

/-- For `0 < q`, every iterated squarefree factor satisfies
`iterSquarefreeFactor q i ≤ UniqueFactorizationMonoid.radical q`. -/
theorem iterSquarefreeFactor_le_radical {q : ℕ} (hq : 0 < q) (i : ℕ) :
    iterSquarefreeFactor q i ≤ UniqueFactorizationMonoid.radical q :=
  le_of_dvd (radical_pos q) (iterSquarefreeFactor_dvd_radical hq i)

/-- For `0 < q`, the radical of every iterate `iterSquareRoot q i` divides
`UniqueFactorizationMonoid.radical q`. -/
theorem radical_iterSquareRoot_dvd_radical {q : ℕ} (hq : 0 < q) (i : ℕ) :
    UniqueFactorizationMonoid.radical (iterSquareRoot q i) ∣
      UniqueFactorizationMonoid.radical q := by
  rw [radical_dvd_iff (radical_pos q).ne', primeFactors_radical]
  exact primeFactors_mono (iterSquareRoot_dvd q i) hq.ne'

end IterSequence

/-! ### 2. Termination Step Count and Terminal Squarefree Value -/

section Termination

/-- Computable number of iterative square-root steps $N$ needed to reach the terminal squarefree
value of `q : ℕ`: `0` if `q.squareRootPart ≤ 1`, and `1 + iterSquarefreeSteps q.squareRootPart`
otherwise. -/
def iterSquarefreeSteps (q : ℕ) : ℕ :=
  if q.squareRootPart ≤ 1 then 0 else 1 + iterSquarefreeSteps q.squareRootPart
termination_by q
decreasing_by
  have hq : 2 ≤ q := by
    by_contra hlt
    have hle : q ≤ 1 := by omega
    rcases le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> simp_all
  exact squareRootPart_lt_self hq

/-- Explicit recursive unfolding equation for `iterSquarefreeSteps`. -/
theorem iterSquarefreeSteps_def (q : ℕ) :
    iterSquarefreeSteps q =
      if q.squareRootPart ≤ 1 then 0 else 1 + iterSquarefreeSteps q.squareRootPart := by
  rw [iterSquarefreeSteps]

/-- The iterative square-root step count of `0` is `0`. -/
@[simp, grind =]
theorem iterSquarefreeSteps_zero : iterSquarefreeSteps 0 = 0 := by
  rw [iterSquarefreeSteps_def]; simp

/-- The iterative square-root step count of `1` is `0`. -/
@[simp, grind =]
theorem iterSquarefreeSteps_one : iterSquarefreeSteps 1 = 0 := by
  rw [iterSquarefreeSteps_def]; simp

/-- When `q.squareRootPart ≤ 1`, `iterSquarefreeSteps q = 0`. -/
theorem iterSquarefreeSteps_of_squareRootPart_le_one {q : ℕ} (h : q.squareRootPart ≤ 1) :
    iterSquarefreeSteps q = 0 := by
  rw [iterSquarefreeSteps_def, ite_eq_left h]

/-- When `1 < q.squareRootPart`,
`iterSquarefreeSteps q = 1 + iterSquarefreeSteps q.squareRootPart`. -/
theorem iterSquarefreeSteps_of_one_lt_squareRootPart {q : ℕ} (h : 1 < q.squareRootPart) :
    iterSquarefreeSteps q = 1 + iterSquarefreeSteps q.squareRootPart := by
  rw [iterSquarefreeSteps_def, ite_eq_right (not_le.mpr h)]

/-- Terminal value $q_{(N)}$ of the iterative square-root sequence starting at `q : ℕ`, defined as
`iterSquareRoot q (iterSquarefreeSteps q)`. -/
def terminalSquarefree (q : ℕ) : ℕ :=
  iterSquareRoot q (iterSquarefreeSteps q)

/-- Explicit definition of `terminalSquarefree`. -/
theorem terminalSquarefree_def (q : ℕ) :
    terminalSquarefree q = iterSquareRoot q (iterSquarefreeSteps q) := rfl

/-- The terminal squarefree value of `0` is `0`. -/
@[simp, grind =]
theorem terminalSquarefree_zero : terminalSquarefree 0 = 0 := by
  simp [terminalSquarefree_def]

/-- The terminal squarefree value of `1` is `1`. -/
@[simp, grind =]
theorem terminalSquarefree_one : terminalSquarefree 1 = 1 := by
  simp [terminalSquarefree_def]

/-- When `1 < q.squareRootPart`, the terminal squarefree value of `q` agrees with that of
`q.squareRootPart`. -/
theorem terminalSquarefree_eq_of_one_lt_squareRootPart {q : ℕ} (h : 1 < q.squareRootPart) :
    terminalSquarefree q = terminalSquarefree q.squareRootPart := by
  rw [terminalSquarefree_def, iterSquarefreeSteps_of_one_lt_squareRootPart h, Nat.add_comm,
    iterSquareRoot_succ_left, ← terminalSquarefree_def]

/-- For every `q ≥ 2`, `2 ≤ terminalSquarefree q`. -/
theorem two_le_terminalSquarefree {q : ℕ} (hq : 2 ≤ q) : 2 ≤ terminalSquarefree q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hb : q.squareRootPart ≤ 1
    · rw [terminalSquarefree_def, iterSquarefreeSteps_of_squareRootPart_le_one hb,
        iterSquareRoot_zero]
      exact hq
    · have hb1 : 1 < q.squareRootPart := not_le.mp hb
      rw [terminalSquarefree_eq_of_one_lt_squareRootPart hb1]
      exact ih q.squareRootPart (squareRootPart_lt_self hq) hb1

/-- For every `q ≥ 2`, the iterate immediately following `iterSquarefreeSteps q` equals `1`. -/
theorem iterSquareRoot_iterSquarefreeSteps_succ {q : ℕ} (hq : 2 ≤ q) :
    iterSquareRoot q (iterSquarefreeSteps q + 1) = 1 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hb : q.squareRootPart ≤ 1
    · have hbpos : 0 < q.squareRootPart := squareRootPart_pos (by omega)
      rw [iterSquarefreeSteps_of_squareRootPart_le_one hb, zero_add, iterSquareRoot_succ,
        iterSquareRoot_zero]
      omega
    · have hb1 : 1 < q.squareRootPart := not_le.mp hb
      rw [iterSquarefreeSteps_of_one_lt_squareRootPart hb1,
        show 1 + iterSquarefreeSteps q.squareRootPart + 1 =
          (iterSquarefreeSteps q.squareRootPart + 1) + 1 by omega,
        iterSquareRoot_succ_left]
      exact ih q.squareRootPart (squareRootPart_lt_self hq) hb1

/-- For every `q ≥ 2`, `terminalSquarefree q` is squarefree. -/
theorem squarefree_terminalSquarefree {q : ℕ} (hq : 2 ≤ q) :
    Squarefree (terminalSquarefree q) := by
  have h1 : iterSquareRoot q (iterSquarefreeSteps q + 1) = 1 :=
    iterSquareRoot_iterSquarefreeSteps_succ hq
  have heq : terminalSquarefree q = iterSquarefreeFactor q (iterSquarefreeSteps q) := by
    rw [terminalSquarefree_def, iterSquareRoot_eq_mul_sq, h1, one_pow, mul_one]
  rw [heq]
  exact squarefree_iterSquarefreeFactor (by omega) (iterSquarefreeSteps q)

/-- For every `q ≥ 2`, the squarefree factor at step `iterSquarefreeSteps q` equals
`terminalSquarefree q`. -/
theorem iterSquarefreeFactor_iterSquarefreeSteps {q : ℕ} (hq : 2 ≤ q) :
    iterSquarefreeFactor q (iterSquarefreeSteps q) = terminalSquarefree q := by
  rw [iterSquarefreeFactor_def, ← terminalSquarefree_def]
  exact squarefreeCore_eq_self_of_squarefree (squarefree_terminalSquarefree hq)

/-- For every `q ≥ 2`, `terminalSquarefree q` divides `UniqueFactorizationMonoid.radical q`. -/
theorem terminalSquarefree_dvd_radical {q : ℕ} (hq : 2 ≤ q) :
    terminalSquarefree q ∣ UniqueFactorizationMonoid.radical q := by
  rw [← iterSquarefreeFactor_iterSquarefreeSteps hq]
  exact iterSquarefreeFactor_dvd_radical (by omega) (iterSquarefreeSteps q)

/-- For every `q ≥ 2`, `terminalSquarefree q ≤ UniqueFactorizationMonoid.radical q`. -/
theorem terminalSquarefree_le_radical {q : ℕ} (hq : 2 ≤ q) :
    terminalSquarefree q ≤ UniqueFactorizationMonoid.radical q :=
  le_of_dvd (radical_pos q) (terminalSquarefree_dvd_radical hq)

/-- If `q` is squarefree, then `iterSquarefreeSteps q = 0`. -/
theorem iterSquarefreeSteps_eq_zero_of_squarefree {q : ℕ} (hq : Squarefree q) :
    iterSquarefreeSteps q = 0 :=
  iterSquarefreeSteps_of_squareRootPart_le_one (by rw [squareRootPart_eq_one_of_squarefree hq])

/-- If `q` is squarefree, then `terminalSquarefree q = q`. -/
theorem terminalSquarefree_eq_self_of_squarefree {q : ℕ} (hq : Squarefree q) :
    terminalSquarefree q = q := by
  rw [terminalSquarefree_def, iterSquarefreeSteps_eq_zero_of_squarefree hq, iterSquareRoot_zero]

/-- For `q ≥ 2`, `iterSquarefreeSteps q = 0` if and only if `q` is squarefree. -/
theorem iterSquarefreeSteps_eq_zero_iff {q : ℕ} (hq : 2 ≤ q) :
    iterSquarefreeSteps q = 0 ↔ Squarefree q := by
  refine ⟨fun h0 ↦ ?_, iterSquarefreeSteps_eq_zero_of_squarefree⟩
  have hterm : terminalSquarefree q = q := by
    rw [terminalSquarefree_def, h0, iterSquareRoot_zero]
  exact hterm ▸ squarefree_terminalSquarefree hq

/-- Uniqueness characterization of `iterSquarefreeSteps`: for `q ≥ 2`, `N` equals
`iterSquarefreeSteps q` if and only if `1 < iterSquareRoot q N` and
`iterSquareRoot q (N + 1) = 1`. -/
theorem iterSquarefreeSteps_eq_iff {q : ℕ} (hq : 2 ≤ q) {N : ℕ} :
    iterSquarefreeSteps q = N ↔ 1 < iterSquareRoot q N ∧ iterSquareRoot q (N + 1) = 1 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨two_le_terminalSquarefree hq, iterSquareRoot_iterSquarefreeSteps_succ hq⟩
  · rintro ⟨hN_gt, hN_succ⟩
    have hM_gt : 1 < iterSquareRoot q (iterSquarefreeSteps q) := two_le_terminalSquarefree hq
    have hM_succ : iterSquareRoot q (iterSquarefreeSteps q + 1) = 1 :=
      iterSquareRoot_iterSquarefreeSteps_succ hq
    rcases lt_trichotomy (iterSquarefreeSteps q) N with hlt | rfl | hgt
    · have heq : N = (iterSquarefreeSteps q + 1) + (N - (iterSquarefreeSteps q + 1)) := by omega
      rw [heq, iterSquareRoot_add_eq_one_of_eq_one hM_succ] at hN_gt
      omega
    · rfl
    · have heq : iterSquarefreeSteps q = (N + 1) + (iterSquarefreeSteps q - (N + 1)) := by omega
      rw [heq, iterSquareRoot_add_eq_one_of_eq_one hN_succ] at hM_gt
      omega

/-- Step-count recurrence when `1 ≤ iterSquarefreeSteps q`:
`iterSquarefreeSteps q.squareRootPart = iterSquarefreeSteps q - 1`. -/
theorem iterSquarefreeSteps_squareRootPart {q : ℕ} (h : 1 ≤ iterSquarefreeSteps q) :
    iterSquarefreeSteps q.squareRootPart = iterSquarefreeSteps q - 1 := by
  have hb : 1 < q.squareRootPart := by
    by_contra hle
    rw [iterSquarefreeSteps_of_squareRootPart_le_one (not_lt.mp hle)] at h
    omega
  rw [iterSquarefreeSteps_of_one_lt_squareRootPart hb]
  omega

/-- Terminal-value invariance when `1 ≤ iterSquarefreeSteps q`:
`terminalSquarefree q.squareRootPart = terminalSquarefree q`. -/
theorem terminalSquarefree_squareRootPart {q : ℕ} (h : 1 ≤ iterSquarefreeSteps q) :
    terminalSquarefree q.squareRootPart = terminalSquarefree q := by
  have hb : 1 < q.squareRootPart := by
    by_contra hle
    rw [iterSquarefreeSteps_of_squareRootPart_le_one (not_lt.mp hle)] at h
    omega
  exact (terminalSquarefree_eq_of_one_lt_squareRootPart hb).symm

end Termination

/-! ### 3. Case-Analysis Arithmetic Lemmas -/

section CaseAnalysis

private lemma eq_two_or_three_of_prime_lt_five {p : ℕ} (hp : p.Prime) (hlt : p < 5) :
    p = 2 ∨ p = 3 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  omega

private lemma subset_two_three_of_primeFactors_lt_five {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, p < 5) :
    n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
  intro p hp
  rcases eq_two_or_three_of_prime_lt_five (prime_of_mem_primeFactors hp) (h p hp) with rfl | rfl <;>
    simp

/-- Every squarefree integer `d ≥ 2` distinct from `2` and `3` satisfies `5 ≤ d`. -/
theorem five_le_of_squarefree_of_ne {d : ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d)
    (hne2 : d ≠ 2) (hne3 : d ≠ 3) : 5 ≤ d := by
  have hne4 : d ≠ 4 := by
    rintro rfl
    exact absurd hsq (by decide)
  omega

/-- Every squarefree integer `d ≥ 2` distinct from `2`, `3`, and `6` satisfies `4 ≤ d.totient`. -/
theorem four_le_totient_of_squarefree_of_ne {d : ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d)
    (hne2 : d ≠ 2) (hne3 : d ≠ 3) (hne6 : d ≠ 6) : 4 ≤ d.totient := by
  by_cases hp5 : ∃ p ∈ d.primeFactors, 5 ≤ p
  · rcases hp5 with ⟨p, hp, hp5⟩
    have hprime : p.Prime := prime_of_mem_primeFactors hp
    have hdvd : p ∣ d := dvd_of_mem_primeFactors hp
    have htot_dvd : p.totient ∣ d.totient := totient_dvd_of_dvd hdvd
    have htot_pos : 0 < d.totient := totient_pos.mpr (by omega)
    have hle : p - 1 ≤ d.totient := by
      rw [← totient_prime hprime]
      exact le_of_dvd htot_pos htot_dvd
    omega
  · push Not at hp5
    have hsub : d.primeFactors ⊆ ({2, 3} : Finset ℕ) :=
      subset_two_three_of_primeFactors_lt_five hp5
    have hd_prod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_of_squarefree hsq
    by_cases h2 : 2 ∈ d.primeFactors <;> by_cases h3 : 3 ∈ d.primeFactors
    · have heq : d.primeFactors = {2, 3} := Finset.ext fun x ↦ by
        have hx := @hsub x; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind
      rw [heq, show (∏ p ∈ ({2, 3} : Finset ℕ), p) = 6 by decide] at hd_prod
      exact absurd hd_prod.symm hne6
    · have heq : d.primeFactors = {2} := Finset.ext fun x ↦ by
        have hx := @hsub x; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind
      rw [heq, Finset.prod_singleton] at hd_prod
      exact absurd hd_prod.symm hne2
    · have heq : d.primeFactors = {3} := Finset.ext fun x ↦ by
        have hx := @hsub x; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind
      rw [heq, Finset.prod_singleton] at hd_prod
      exact absurd hd_prod.symm hne3
    · have heq : d.primeFactors = ∅ := Finset.ext fun x ↦ by
        have hx := @hsub x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx ⊢; grind
      rw [heq, Finset.prod_empty] at hd_prod
      omega

/-- For `q ≥ 2` with `terminalSquarefree q ∉ {2, 3, 6}`, both `5 ≤ terminalSquarefree q` and
`4 ≤ (terminalSquarefree q).totient` hold. -/
theorem five_le_and_four_le_totient_terminalSquarefree {q : ℕ} (hq : 2 ≤ q)
    (hnot : terminalSquarefree q ∉ ({2, 3, 6} : Finset ℕ)) :
    5 ≤ terminalSquarefree q ∧ 4 ≤ (terminalSquarefree q).totient := by
  have hd2 : 2 ≤ terminalSquarefree q := two_le_terminalSquarefree hq
  have hsq : Squarefree (terminalSquarefree q) := squarefree_terminalSquarefree hq
  have hne2 : terminalSquarefree q ≠ 2 := fun h ↦ hnot (by simp [h])
  have hne3 : terminalSquarefree q ≠ 3 := fun h ↦ hnot (by simp [h])
  have hne6 : terminalSquarefree q ≠ 6 := fun h ↦ hnot (by simp [h])
  exact ⟨five_le_of_squarefree_of_ne hd2 hsq hne2 hne3,
    four_le_totient_of_squarefree_of_ne hd2 hsq hne2 hne3 hne6⟩

/-- If `q ≥ 2` is not of the form `2 ^ n`, `3 ^ n`, or `2 ^ n * 3 ^ m` (`1 ≤ n`, `1 ≤ m`), then `q`
has a prime factor `p ≥ 5`. -/
theorem exists_primeFactors_five_le {q : ℕ} (hq : 2 ≤ q)
    (hpow2 : ∀ n, q ≠ 2 ^ n) (hpow3 : ∀ n, q ≠ 3 ^ n)
    (hmul : ∀ n m, 1 ≤ n → 1 ≤ m → q ≠ 2 ^ n * 3 ^ m) :
    ∃ p ∈ q.primeFactors, 5 ≤ p := by
  by_contra hno
  push Not at hno
  have hsub : q.primeFactors ⊆ ({2, 3} : Finset ℕ) :=
    subset_two_three_of_primeFactors_lt_five hno
  have hq0 : q ≠ 0 := by omega
  have hfac : q = 2 ^ q.factorization 2 * 3 ^ q.factorization 3 := by
    conv_lhs => rw [← prod_factorization_pow_eq_self hq0]
    rw [Finsupp.prod, support_factorization]
    have hprod : (∏ p ∈ q.primeFactors, p ^ q.factorization p) =
        ∏ p ∈ ({2, 3} : Finset ℕ), p ^ q.factorization p := by
      refine Finset.prod_subset hsub fun p _ hpnot ↦ ?_
      rw [← support_factorization, Finsupp.notMem_support_iff] at hpnot
      rw [hpnot, pow_zero]
    rw [hprod, Finset.prod_pair (by decide)]
  rcases Nat.eq_zero_or_pos (q.factorization 2) with h20 | h2pos
  · rw [h20, pow_zero, one_mul] at hfac
    exact hpow3 (q.factorization 3) hfac
  · rcases Nat.eq_zero_or_pos (q.factorization 3) with h30 | h3pos
    · rw [h30, pow_zero, mul_one] at hfac
      exact hpow2 (q.factorization 2) hfac
    · exact hmul (q.factorization 2) (q.factorization 3) h2pos h3pos hfac

/-- If `q ≥ 2` is not of the form `2 ^ n`, `3 ^ n`, or `2 ^ n * 3 ^ m` (`1 ≤ n`, `1 ≤ m`) and
`terminalSquarefree q ∈ {2, 3, 6}`, then `10 ≤ UniqueFactorizationMonoid.radical q`. -/
theorem ten_le_radical_of_terminalSquarefree_mem {q : ℕ} (hq : 2 ≤ q)
    (hpow2 : ∀ n, q ≠ 2 ^ n) (hpow3 : ∀ n, q ≠ 3 ^ n)
    (hmul : ∀ n m, 1 ≤ n → 1 ≤ m → q ≠ 2 ^ n * 3 ^ m)
    (hterm : terminalSquarefree q ∈ ({2, 3, 6} : Finset ℕ)) :
    10 ≤ UniqueFactorizationMonoid.radical q := by
  obtain ⟨p, hp, hp5⟩ := exists_primeFactors_five_le hq hpow2 hpow3 hmul
  have hprime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ UniqueFactorizationMonoid.radical q := by
    rw [← primeFactors_radical] at hp
    exact dvd_of_mem_primeFactors hp
  have hd_dvd : terminalSquarefree q ∣ UniqueFactorizationMonoid.radical q :=
    terminalSquarefree_dvd_radical hq
  have hd_le : terminalSquarefree q ≤ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hterm
    omega
  have hd_ge : 2 ≤ terminalSquarefree q := two_le_terminalSquarefree hq
  have hnot_dvd : ¬ p ∣ terminalSquarefree q := by
    intro hpd
    rcases le_or_gt p 5 with hp_eq5 | hp_gt5
    · have hp5_eq : p = 5 := by omega
      rw [hp5_eq] at hpd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hterm
      rcases hterm with h2 | h3 | h6 <;> omega
    · have hp6 : p ≠ 6 := fun h6 ↦ absurd (h6 ▸ hprime) (by decide)
      have := le_of_dvd (by omega) hpd
      omega
  have hcop : (terminalSquarefree q).Coprime p :=
    (hprime.coprime_iff_not_dvd.mpr hnot_dvd).symm
  have hmul_dvd : terminalSquarefree q * p ∣ UniqueFactorizationMonoid.radical q :=
    hcop.mul_dvd_of_dvd_of_dvd hd_dvd hp_dvd
  have hle : terminalSquarefree q * p ≤ UniqueFactorizationMonoid.radical q :=
    le_of_dvd (radical_pos q) hmul_dvd
  nlinarith

/-- If `q` is not a power of `2` and `terminalSquarefree q = 2`, then
`1 ≤ iterSquarefreeSteps q`. -/
theorem one_le_iterSquarefreeSteps_of_terminalSquarefree_eq_two {q : ℕ}
    (hpow2 : ∀ n, q ≠ 2 ^ n) (hterm : terminalSquarefree q = 2) :
    1 ≤ iterSquarefreeSteps q := by
  by_contra hlt
  have h0 : iterSquarefreeSteps q = 0 := by omega
  rw [terminalSquarefree_def, h0, iterSquareRoot_zero] at hterm
  exact hpow2 1 (hterm.trans (pow_one 2).symm)

/-- If `q` is not a power of `2`, `terminalSquarefree q = 2`, and
`iterSquarefreeFactor q (iterSquarefreeSteps q - 1) = 1`, then `2 ≤ iterSquarefreeSteps q`. -/
theorem two_le_iterSquarefreeSteps_of_terminalSquarefree_eq_two {q : ℕ}
    (hpow2 : ∀ n, q ≠ 2 ^ n) (hterm : terminalSquarefree q = 2)
    (hfac : iterSquarefreeFactor q (iterSquarefreeSteps q - 1) = 1) :
    2 ≤ iterSquarefreeSteps q := by
  have h1 : 1 ≤ iterSquarefreeSteps q :=
    one_le_iterSquarefreeSteps_of_terminalSquarefree_eq_two hpow2 hterm
  by_contra hlt
  have heq1 : iterSquarefreeSteps q = 1 := by omega
  rw [heq1] at hfac
  rw [terminalSquarefree_def, heq1] at hterm
  have hq : q = 2 ^ 2 := by
    have hstep := iterSquareRoot_eq_mul_sq q 0
    rw [iterSquareRoot_zero, hfac, hterm, one_mul] at hstep
    exact hstep
  exact hpow2 2 hq

/-- For all `1 ≤ n` and `1 ≤ m`, `UniqueFactorizationMonoid.radical (2 ^ n * 3 ^ m) = 6`. -/
theorem radical_two_pow_mul_three_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    UniqueFactorizationMonoid.radical (2 ^ n * 3 ^ m) = 6 := by
  have hpf : (2 ^ n * 3 ^ m).primeFactors = ({2, 3} : Finset ℕ) := by
    rw [primeFactors_mul (pow_ne_zero n (by decide)) (pow_ne_zero m (by decide)),
      primeFactors_prime_pow (by omega) prime_two,
      primeFactors_prime_pow (by omega) prime_three]
    rfl
  rw [radical_eq_prod_primeFactors, hpf]
  decide

private lemma radical_two_pow_mul_three_pow_dvd_six (n m : ℕ) :
    UniqueFactorizationMonoid.radical (2 ^ n * 3 ^ m) ∣ 6 := by
  rw [radical_dvd_iff (by decide)]
  have h6 : (6 : ℕ).primeFactors = ({2, 3} : Finset ℕ) := by
    change (2 * 3 : ℕ).primeFactors = {2, 3}
    rw [primeFactors_mul (by decide) (by decide), prime_two.primeFactors, prime_three.primeFactors]
    rfl
  rw [h6, primeFactors_mul (pow_ne_zero n (by decide)) (pow_ne_zero m (by decide))]
  refine Finset.union_subset ?_ ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [primeFactors_prime_pow hn prime_two]
      decide
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [primeFactors_prime_pow hm prime_three]
      decide

/-- For all `n, m, i : ℕ`, `iterSquarefreeFactor (2 ^ n * 3 ^ m) i ∈ {1, 2, 3, 6}`. -/
theorem iterSquarefreeFactor_two_pow_mul_three_pow_mem (n m i : ℕ) :
    iterSquarefreeFactor (2 ^ n * 3 ^ m) i ∈ ({1, 2, 3, 6} : Finset ℕ) := by
  have hpos : 0 < 2 ^ n * 3 ^ m := mul_pos (pow_pos (by decide) n) (pow_pos (by decide) m)
  have hdvd : iterSquarefreeFactor (2 ^ n * 3 ^ m) i ∣ 6 :=
    (iterSquarefreeFactor_dvd_radical hpos i).trans (radical_two_pow_mul_three_pow_dvd_six n m)
  have hle : iterSquarefreeFactor (2 ^ n * 3 ^ m) i ≤ 6 := le_of_dvd (by decide) hdvd
  have hfpos : 0 < iterSquarefreeFactor (2 ^ n * 3 ^ m) i := iterSquarefreeFactor_pos hpos i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hnot
  have h45 : iterSquarefreeFactor (2 ^ n * 3 ^ m) i = 4 ∨
      iterSquarefreeFactor (2 ^ n * 3 ^ m) i = 5 := by omega
  rcases h45 with h4 | h5
  · rw [h4] at hdvd; exact absurd hdvd (by decide)
  · rw [h5] at hdvd; exact absurd hdvd (by decide)

/-- Whenever `1 ≤ n + m`, `terminalSquarefree (2 ^ n * 3 ^ m) ∈ {2, 3, 6}`. -/
theorem terminalSquarefree_two_pow_mul_three_pow_mem {n m : ℕ} (h : 1 ≤ n + m) :
    terminalSquarefree (2 ^ n * 3 ^ m) ∈ ({2, 3, 6} : Finset ℕ) := by
  have hq2 : 2 ≤ 2 ^ n * 3 ^ m := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hm : 1 ≤ m := by omega
      calc
        2 ≤ 3 ^ 1 := by decide
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
        _ = 2 ^ 0 * 3 ^ m := by simp
    · calc
        2 = 2 ^ 1 * 1 := by simp
        _ ≤ 2 ^ n * 3 ^ m :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn) (one_le_pow m 3 (by decide))
  have h2 : 2 ≤ terminalSquarefree (2 ^ n * 3 ^ m) := two_le_terminalSquarefree hq2
  have hmem : terminalSquarefree (2 ^ n * 3 ^ m) ∈ ({1, 2, 3, 6} : Finset ℕ) := by
    rw [← iterSquarefreeFactor_iterSquarefreeSteps hq2]
    exact iterSquarefreeFactor_two_pow_mul_three_pow_mem n m _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  omega

/-- For any `q ≠ 4`, if `iterSquareRoot q (iterSquarefreeSteps q - 1) = 4`, then
`2 ≤ iterSquarefreeSteps q`. -/
theorem two_le_iterSquarefreeSteps_of_iterSquareRoot_pred_eq_four {q : ℕ}
    (hq : q ≠ 4) (hroot : iterSquareRoot q (iterSquarefreeSteps q - 1) = 4) :
    2 ≤ iterSquarefreeSteps q := by
  by_contra hlt
  have hsub : iterSquarefreeSteps q - 1 = 0 := by omega
  rw [hsub, iterSquareRoot_zero] at hroot
  exact hq hroot

/-- For `1 ≤ m` and any `n : ℕ`, if
`iterSquareRoot (2 ^ n * 3 ^ m) (iterSquarefreeSteps (2 ^ n * 3 ^ m) - 1) = 4`, then
`2 ≤ iterSquarefreeSteps (2 ^ n * 3 ^ m)`. -/
theorem two_le_iterSquarefreeSteps_two_pow_mul_three_pow {n m : ℕ} (hm : 1 ≤ m)
    (hroot : iterSquareRoot (2 ^ n * 3 ^ m) (iterSquarefreeSteps (2 ^ n * 3 ^ m) - 1) = 4) :
    2 ≤ iterSquarefreeSteps (2 ^ n * 3 ^ m) := by
  refine two_le_iterSquarefreeSteps_of_iterSquareRoot_pred_eq_four ?_ hroot
  intro h4
  have hdvd3 : 3 ∣ 2 ^ n * 3 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) (2 ^ n)
  rw [h4] at hdvd3
  exact absurd hdvd3 (by decide)

end CaseAnalysis

/-! ### 4. Binary-Carry Law and Carry Counterexample -/

section BinaryCarry

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ coprime_iff_isRelPrime.mp <| (coprime_primes (hs _ hp) (hs _ hq)).mpr hpq)
    fun _ hp ↦ (hs _ hp).prime.squarefree

private lemma testBit_zero_eq_decide_mod_two (k : ℕ) :
    k.testBit 0 = decide (k % 2 = 1) := by
  rcases mod_two_eq_zero_or_one k with h | h <;>
    simp [Nat.testBit, Nat.one_and_eq_mod_two, h]

private lemma prod_filter_testBit_zero_mul_sq_div_two {s : Finset ℕ} (e : ℕ → ℕ) :
    (∏ p ∈ s.filter (fun p ↦ (e p).testBit 0), p) *
        (∏ p ∈ s, p ^ (e p / 2)) ^ 2 =
      ∏ p ∈ s, p ^ e p := by
  have hfilt : (∏ p ∈ s.filter (fun p ↦ (e p).testBit 0), p) =
      ∏ p ∈ s, p ^ (e p % 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun p ↦ (e p).testBit 0)
      (fun p ↦ p ^ (e p % 2))]
    have hfalse : (∏ p ∈ s.filter (fun p ↦ ¬ (e p).testBit 0), p ^ (e p % 2)) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hbit : ¬ (e p).testBit 0 = true := (Finset.mem_filter.mp hp).2
      rw [testBit_zero_eq_decide_mod_two, decide_eq_true_eq] at hbit
      have hmod : e p % 2 = 0 := by omega
      simp [hmod]
    rw [hfalse, mul_one]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hbit : (e p).testBit 0 = true := (Finset.mem_filter.mp hp).2
    rw [testBit_zero_eq_decide_mod_two, decide_eq_true_eq] at hbit
    rw [hbit, pow_one]
  rw [hfilt, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← pow_mul, ← pow_add, mul_comm _ 2, Nat.mod_add_div]

/-- For `d ≥ 2`, `s ⊆ d.primeFactors`, and any `e : ℕ → ℕ` and `n : ℕ`, the product
`(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` is at least `2`. -/
theorem two_le_prod_pow_mul_pow_two_pow {d : ℕ} (hd2 : 2 ≤ d) {s : Finset ℕ}
    (hs : s ⊆ d.primeFactors) (e : ℕ → ℕ) (n : ℕ) :
    2 ≤ (∏ p ∈ s, p ^ e p) * d ^ (2 ^ n) := by
  have hprod_pos : 1 ≤ ∏ p ∈ s, p ^ e p :=
    Finset.prod_pos fun _ hp ↦ pow_pos (pos_of_mem_primeFactors (hs hp)) _
  have hd_ge : 2 ≤ d ^ (2 ^ n) :=
    le_trans hd2 (Nat.le_self_pow (Nat.pow_pos (by decide)).ne' d)
  exact le_trans hd_ge (Nat.le_mul_of_pos_left _ hprod_pos)

private lemma binaryCarry_core {d n : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hd2 : 2 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors)
    (he : ∀ p ∈ s, e p < 2 ^ n) :
    iterSquarefreeSteps ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) = n ∧
      terminalSquarefree ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) = d ∧
      ∀ i < n, iterSquarefreeFactor ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) i =
        ∏ p ∈ s.filter (fun p ↦ (e p).testBit i), p := by
  induction n generalizing e with
  | zero =>
    have hprod1 : (∏ p ∈ s, p ^ e p) = 1 := Finset.prod_eq_one fun p hp ↦ by
      have h0 : e p = 0 := by have := he p hp; omega
      simp [h0]
    rw [hprod1, pow_zero, pow_one, one_mul]
    exact ⟨iterSquarefreeSteps_eq_zero_of_squarefree hsq,
      terminalSquarefree_eq_self_of_squarefree hsq, fun _ hi ↦ by omega⟩
  | succ n ih =>
    have he_div : ∀ p ∈ s, e p / 2 < 2 ^ n := fun p hp ↦ by
      have hlt := he p hp; rw [pow_succ'] at hlt; omega
    obtain ⟨hq1_steps, hq1_term, hq1_fac⟩ := ih he_div
    set b0 : ℕ := ∏ p ∈ s.filter (fun p ↦ (e p).testBit 0), p
    set q1 : ℕ := (∏ p ∈ s, p ^ (e p / 2)) * d ^ (2 ^ n)
    set q : ℕ := (∏ p ∈ s, p ^ e p) * d ^ (2 ^ (n + 1))
    have hq1_ge : 2 ≤ q1 := two_le_prod_pow_mul_pow_two_pow hd2 hs _ n
    have hq_ge : 2 ≤ q := two_le_prod_pow_mul_pow_two_pow hd2 hs e (n + 1)
    have hb0_sq : Squarefree b0 := squarefree_prod_primes fun p hp ↦
      prime_of_mem_primeFactors (hs (Finset.mem_of_mem_filter p hp))
    have hmul_eq : b0 * q1 ^ 2 = q := calc
      b0 * q1 ^ 2 = (b0 * (∏ p ∈ s, p ^ (e p / 2)) ^ 2) * (d ^ (2 ^ n)) ^ 2 := by ring
      _ = (∏ p ∈ s, p ^ e p) * d ^ (2 ^ (n + 1)) := by
        rw [prod_filter_testBit_zero_mul_sq_div_two, ← pow_mul, ← pow_succ]
    have hcp := eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq
      (by omega : q ≠ 0) hb0_sq (by omega : 0 < q1) hmul_eq
    have hpart : q.squareRootPart = q1 := hcp.2.symm
    have hb1 : 1 < q.squareRootPart := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [iterSquarefreeSteps_of_one_lt_squareRootPart hb1, hpart, hq1_steps, Nat.add_comm]
    · rw [terminalSquarefree_eq_of_one_lt_squareRootPart hb1, hpart, hq1_term]
    · intro i hi
      rcases i with _ | i
      · rw [iterSquarefreeFactor_zero, hcp.1.symm]
      · rw [iterSquarefreeFactor_succ_left, hpart, hq1_fac i (by omega)]
        refine congrArg (fun t ↦ ∏ p ∈ t, p) (Finset.filter_congr fun p _ ↦ ?_)
        rw [Nat.testBit_div_two]

/-- Exact step count under the sharp no-carry bound: for squarefree `d ≥ 2`, `s ⊆ d.primeFactors`,
and `∀ p ∈ s, e p < 2 ^ n`, `iterSquarefreeSteps ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) = n`. -/
theorem iterSquarefreeSteps_prod_pow_mul_pow_two_pow {d n : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hd2 : 2 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors)
    (he : ∀ p ∈ s, e p < 2 ^ n) :
    iterSquarefreeSteps ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) = n :=
  (binaryCarry_core hd2 hsq hs he).1

/-- Exact terminal squarefree value under the sharp no-carry bound: for squarefree `d ≥ 2`,
`s ⊆ d.primeFactors`, and `∀ p ∈ s, e p < 2 ^ n`,
`terminalSquarefree ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) = d`. -/
theorem terminalSquarefree_prod_pow_mul_pow_two_pow {d n : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hd2 : 2 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors)
    (he : ∀ p ∈ s, e p < 2 ^ n) :
    terminalSquarefree ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) = d :=
  (binaryCarry_core hd2 hsq hs he).2.1

/-- Exact `i`-th squarefree factor (`i < n`) under the sharp no-carry bound: for squarefree
`d ≥ 2`, `s ⊆ d.primeFactors`, and `∀ p ∈ s, e p < 2 ^ n`, the `i`-th squarefree factor of
`(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` is the product of those primes `p ∈ s` whose exponent `e p`
has `i`-th binary bit `1`. -/
theorem iterSquarefreeFactor_prod_pow_mul_pow_two_pow {d n : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hd2 : 2 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors)
    (he : ∀ p ∈ s, e p < 2 ^ n) {i : ℕ} (hi : i < n) :
    iterSquarefreeFactor ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) i =
      ∏ p ∈ s.filter (fun p ↦ (e p).testBit i), p :=
  (binaryCarry_core hd2 hsq hs he).2.2 i hi

/-- Under the sharp no-carry bound `∀ p ∈ s, e p < 2 ^ n`, every pre-terminal squarefree factor
(`i < n`) of `(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` divides `∏ p ∈ s, p`. -/
theorem iterSquarefreeFactor_prod_pow_mul_pow_two_pow_dvd_prod {d n : ℕ} {s : Finset ℕ}
    {e : ℕ → ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors)
    (he : ∀ p ∈ s, e p < 2 ^ n) {i : ℕ} (hi : i < n) :
    iterSquarefreeFactor ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) i ∣ ∏ p ∈ s, p := by
  rw [iterSquarefreeFactor_prod_pow_mul_pow_two_pow hd2 hsq hs he hi]
  exact ⟨∏ p ∈ s.filter (fun p ↦ ¬ (e p).testBit i), p,
    (Finset.prod_filter_mul_prod_filter_not s (fun p ↦ (e p).testBit i) id).symm⟩

/-- Under the sharp no-carry bound `∀ p ∈ s, e p < 2 ^ n`, every pre-terminal squarefree factor
(`i < n`) of `(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` divides `d`. -/
theorem iterSquarefreeFactor_prod_pow_mul_pow_two_pow_dvd {d n : ℕ} {s : Finset ℕ}
    {e : ℕ → ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors)
    (he : ∀ p ∈ s, e p < 2 ^ n) {i : ℕ} (hi : i < n) :
    iterSquarefreeFactor ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) i ∣ d := by
  refine (iterSquarefreeFactor_prod_pow_mul_pow_two_pow_dvd_prod hd2 hsq hs he hi).trans ?_
  conv_rhs => rw [← prod_primeFactors_of_squarefree hsq]
  exact Finset.prod_dvd_prod_of_subset s d.primeFactors id hs

/-- Under the sharp no-carry bound `∀ p ∈ s, e p < 2 ^ n`, every pre-terminal squarefree factor
(`i < n`) of `(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` is bounded above by `∏ p ∈ s, p`. -/
theorem iterSquarefreeFactor_prod_pow_mul_pow_two_pow_le_prod {d n : ℕ} {s : Finset ℕ}
    {e : ℕ → ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors)
    (he : ∀ p ∈ s, e p < 2 ^ n) {i : ℕ} (hi : i < n) :
    iterSquarefreeFactor ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) i ≤ ∏ p ∈ s, p :=
  le_of_dvd (Finset.prod_pos fun _ hp ↦ pos_of_mem_primeFactors (hs hp))
    (iterSquarefreeFactor_prod_pow_mul_pow_two_pow_dvd_prod hd2 hsq hs he hi)

/-- Pure dyadic power step count (`s = ∅`): for squarefree `d ≥ 2` and any `n : ℕ`,
`iterSquarefreeSteps (d ^ (2 ^ n)) = n`. -/
theorem iterSquarefreeSteps_pow_two_pow {d : ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d) (n : ℕ) :
    iterSquarefreeSteps (d ^ (2 ^ n)) = n := by
  simpa using iterSquarefreeSteps_prod_pow_mul_pow_two_pow hd2 hsq (Finset.empty_subset _)
    (e := fun _ ↦ 0) (n := n) (by simp)

/-- Pure dyadic power terminal value (`s = ∅`): for squarefree `d ≥ 2` and any `n : ℕ`,
`terminalSquarefree (d ^ (2 ^ n)) = d`. -/
theorem terminalSquarefree_pow_two_pow {d : ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d) (n : ℕ) :
    terminalSquarefree (d ^ (2 ^ n)) = d := by
  simpa using terminalSquarefree_prod_pow_mul_pow_two_pow hd2 hsq (Finset.empty_subset _)
    (e := fun _ ↦ 0) (n := n) (by simp)

/-- Pure dyadic power intermediate factors (`s = ∅`): for squarefree `d ≥ 2` and `i < n`,
`iterSquarefreeFactor (d ^ (2 ^ n)) i = 1`. -/
theorem iterSquarefreeFactor_pow_two_pow {d : ℕ} (hd2 : 2 ≤ d) (hsq : Squarefree d)
    {n i : ℕ} (hi : i < n) :
    iterSquarefreeFactor (d ^ (2 ^ n)) i = 1 := by
  simpa using iterSquarefreeFactor_prod_pow_mul_pow_two_pow hd2 hsq (Finset.empty_subset _)
    (e := fun _ ↦ 0) (n := n) (by simp) hi

private lemma iterSquarefree_of_two_step {q d₀ c d₁ d₂ : ℕ}
    (hd₀ : Squarefree d₀) (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂) (hd₂2 : 2 ≤ d₂)
    (h1 : d₀ * c ^ 2 = q) (h2 : d₁ * d₂ ^ 2 = c) :
    iterSquarefreeSteps q = 2 ∧ terminalSquarefree q = d₂ ∧
      iterSquareRoot q 1 = c ∧ iterSquarefreeFactor q 0 = d₀ ∧
      iterSquarefreeFactor q 1 = d₁ := by
  have hc2 : 2 ≤ c := by
    have : 4 ≤ d₂ ^ 2 := by nlinarith
    have := Nat.le_mul_of_pos_left (d₂ ^ 2) hd₁.ne_zero.bot_lt
    omega
  have hq0 : q ≠ 0 := by
    have : 4 ≤ c ^ 2 := by nlinarith
    have := Nat.le_mul_of_pos_left (c ^ 2) hd₀.ne_zero.bot_lt
    omega
  have hp1 := eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hq0 hd₀ (by omega) h1
  have hp2 := eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq (by omega) hd₁ (by omega) h2
  have hsr_q : q.squareRootPart = c := hp1.2.symm
  have hsr_c : c.squareRootPart = d₂ := hp2.2.symm
  have hsteps_d₂ : iterSquarefreeSteps d₂ = 0 := iterSquarefreeSteps_eq_zero_of_squarefree hd₂
  have hsteps_c : iterSquarefreeSteps c = 1 := by
    rw [iterSquarefreeSteps_of_one_lt_squareRootPart (by omega), hsr_c, hsteps_d₂]
  have hsteps_q : iterSquarefreeSteps q = 2 := by
    rw [iterSquarefreeSteps_of_one_lt_squareRootPart (by omega), hsr_q, hsteps_c]
  refine ⟨hsteps_q, ?_, ?_, hp1.1.symm, ?_⟩
  · rw [terminalSquarefree_def, hsteps_q, iterSquareRoot_succ, iterSquareRoot_succ,
      iterSquareRoot_zero, hsr_q, hsr_c]
  · rw [iterSquareRoot_succ, iterSquareRoot_zero, hsr_q]
  · rw [iterSquarefreeFactor_def, iterSquareRoot_succ, iterSquareRoot_zero, hsr_q, hp2.1.symm]

/-- Binary-carry counterexample at `d = 22`, `B = 2`, `p = 2`, `n = 1`, `n₁ = 2`, and
`q = 2 ^ 2 * 22 ^ (2 ^ 1) = 1936`: although `22` is squarefree and `2` is a prime factor of `22`
with `2 ≤ 2`, the carry `2 ^ 2 * 2 ^ 2 = 2 ^ 4` shifts the termination step count to `2`, changes
the terminal squarefree value to `2 ≠ 22`, and introduces the large prime factor `11 > 2` as
`iterSquarefreeFactor 1936 1`. -/
theorem remark_2_6_carry_counterexample :
    Squarefree 22 ∧
      2 ∈ (22 : ℕ).primeFactors ∧
      2 ≤ 2 ∧
      iterSquarefreeSteps (2 ^ 2 * 22 ^ (2 ^ 1)) = 2 ∧
      terminalSquarefree (2 ^ 2 * 22 ^ (2 ^ 1)) = 2 ∧
      terminalSquarefree (2 ^ 2 * 22 ^ (2 ^ 1)) ≠ 22 ∧
      iterSquarefreeFactor (2 ^ 2 * 22 ^ (2 ^ 1)) 1 = 11 ∧
      ¬ iterSquarefreeFactor (2 ^ 2 * 22 ^ (2 ^ 1)) 1 ≤ 2 := by
  have hsq11 : Squarefree (11 : ℕ) := (by decide : Nat.Prime 11).squarefree
  have hsq22 : Squarefree (22 : ℕ) :=
    show Squarefree (2 * 11) from squarefree_mul_iff.mpr ⟨by decide, prime_two.squarefree, hsq11⟩
  have hmem22 : 2 ∈ (22 : ℕ).primeFactors :=
    mem_primeFactors.mpr ⟨prime_two, by decide, by decide⟩
  obtain ⟨hs, ht, -, -, hf1⟩ := iterSquarefree_of_two_step (q := 2 ^ 2 * 22 ^ (2 ^ 1))
    _root_.squarefree_one hsq11 prime_two.squarefree le_rfl (c := 44) (by norm_num) (by norm_num)
  exact ⟨hsq22, hmem22, le_rfl, hs, ht, by omega, hf1, by omega⟩

end BinaryCarry

/-! ### 5. Concrete Non-Vacuity Arithmetic Witnesses -/

section ConcreteWitnesses

/-- Concrete witness at `q = 54 = 2 * 3 ^ 3`: `54 = 6 * 3 ^ 2` terminates in `1` step with
`terminalSquarefree 54 = 3` and initial squarefree factor `iterSquarefreeFactor 54 0 = 6`. -/
theorem iterSquarefree_fifty_four :
    iterSquarefreeSteps 54 = 1 ∧
      terminalSquarefree 54 = 3 ∧
      iterSquarefreeFactor 54 0 = 6 := by
  have hsq6 : Squarefree (6 : ℕ) :=
    show Squarefree (2 * 3) from
      squarefree_mul_iff.mpr ⟨by decide, prime_two.squarefree, prime_three.squarefree⟩
  have hp54 := eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq (n := 54) (d := 6) (c := 3)
    (by decide) hsq6 (by decide) (by norm_num)
  have hsr54 : (54 : ℕ).squareRootPart = 3 := hp54.2.symm
  have hsteps54 : iterSquarefreeSteps 54 = 1 := by
    rw [iterSquarefreeSteps_of_one_lt_squareRootPart (by rw [hsr54]; decide), hsr54,
      iterSquarefreeSteps_eq_zero_of_squarefree prime_three.squarefree]
  refine ⟨hsteps54, ?_, hp54.1.symm⟩
  rw [terminalSquarefree_def, hsteps54, iterSquareRoot_succ, iterSquareRoot_zero, hsr54]

/-- Concrete two-step witness at `q = 48 = 3 * 2 ^ 4`: `48 = 3 * 4 ^ 2` and `4 = 1 * 2 ^ 2`
terminate in `2` steps with `terminalSquarefree 48 = 2`, `iterSquareRoot 48 1 = 4`,
`iterSquarefreeFactor 48 0 = 3`, and `iterSquarefreeFactor 48 1 = 1`. -/
theorem iterSquarefree_forty_eight :
    iterSquarefreeSteps 48 = 2 ∧
      terminalSquarefree 48 = 2 ∧
      iterSquareRoot 48 1 = 4 ∧
      iterSquarefreeFactor 48 0 = 3 ∧
      iterSquarefreeFactor 48 1 = 1 :=
  iterSquarefree_of_two_step prime_three.squarefree _root_.squarefree_one prime_two.squarefree
    le_rfl (by norm_num) (by norm_num)

end ConcreteWitnesses

end Papers.arxiv_2310_09801
