module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matan Eliashar, Nati Linial, "A note on
   Fermat's Last Theorem for $n=4$", arXiv:2302.02378 (v1), https://arxiv.org/abs/2302.02378v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.FLT.Four

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recurrence Sequences of Near-Solutions to $x^4 + y^4 = z^2$

This module defines the three integer recurrence sequences $(x_n, y_n, z_n)_{n \ge 0}$ of
Eliashar and Linial (`arXiv:2302.02378v1`), verifies the initial table entries for
$n \in \{0, 1, 2, 3\}$, proves that $x_n, y_n, z_n$ are strictly increasing sequences of
positive integers, records Fermat's classical impossibility result for $x^4 + y^4 = z^2$ in
nonzero integers, and embeds the sequences into `LinearRecurrence.orderTwo` solution spaces over
$\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2302_02378.seqX`, `seqY`, `seqZ`: the integer sequences defined by initial
  values $(22, 23, 717)$ at $n = 0$ and $(1058, 1103, 1653213)$ at $n = 1$ together with the
  recurrences $x_n = 48 x_{n-1} + x_{n-2}$, $y_n = 48 y_{n-1} + y_{n-2}$, and
  $z_n = 2306 z_{n-1} - z_{n-2} + (-1)^n \cdot 192$.
- `Papers.arxiv_2302_02378.seqX_pos`, `seqY_pos`, `seqZ_pos`: positivity of every term.
- `Papers.arxiv_2302_02378.seqX_strictMono`, `seqY_strictMono`, `seqZ_strictMono`: strict
  monotonicity of the three sequences.
- `Papers.arxiv_2302_02378.no_pos_solution_fourth_pow_add_eq_sq`: Fermat's theorem that
  $x^4 + y^4 = z^2$ has no solutions in positive integers.
- `Papers.arxiv_2302_02378.isSolution_orderTwo_seqX_real`, `isSolution_orderTwo_seqY_real`,
  `isSolution_orderTwo_seqZ_shifted_real`: characterization of the real-cast sequences (with
  the alternating term subtracted for $z_n$) as solutions to second-order linear recurrences.

## Source correspondence

- `main.tex` (lines 62–63): Fermat's theorem on $x^4 + y^4 = z^2$
  (`no_pos_solution_fourth_pow_add_eq_sq`).
- `main.tex` (lines 67–77): initial table for $n = 0, 1, 2, 3$ (`table_entry_two`,
  `table_entry_three`, together with `seqX_zero`, `seqX_one`, `seqY_zero`, `seqY_one`,
  `seqZ_zero`, `seqZ_one`).
- `main.tex` `\label{eqn:xy}` (lines 87–89): recurrences for $x_n, y_n$ (`seqX`, `seqY`,
  `seqX_rec`, `seqY_rec`).
- `main.tex` `\label{eqn:z}` (lines 91–93): recurrence for $z_n$ (`seqZ`, `seqZ_rec`).
- `main.tex` (lines 94–95): positivity of $x_n, y_n, z_n$ (`seqX_pos`, `seqY_pos`, `seqZ_pos`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02378

/-- Fermat's theorem for exponent $n = 4$: `a ^ 4 + b ^ 4 ≠ c ^ 4` for all positive integers
`a, b, c`. -/
theorem fermat_last_theorem_four : FermatLastTheoremFor 4 :=
  fermatLastTheoremFour

/-- Fermat's stronger descent theorem: the equation $x^4 + y^4 = z^2$ has no solutions in
positive integers $x, y, z$. -/
theorem no_pos_solution_fourth_pow_add_eq_sq {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 4 + y ^ 4 ≠ z ^ 2 :=
  not_fermat_42 hx.ne' hy.ne'

/-- The integer sequence $x_n$ defined by $x_0 = 22$, $x_1 = 1058$, and
$x_n = 48 x_{n-1} + x_{n-2}$ for $n \ge 2$. -/
def seqX : ℕ → ℤ
  | 0 => 22
  | 1 => 1058
  | n + 2 => 48 * seqX (n + 1) + seqX n

/-- The integer sequence $y_n$ defined by $y_0 = 23$, $y_1 = 1103$, and
$y_n = 48 y_{n-1} + y_{n-2}$ for $n \ge 2$. -/
def seqY : ℕ → ℤ
  | 0 => 23
  | 1 => 1103
  | n + 2 => 48 * seqY (n + 1) + seqY n

/-- The integer sequence $z_n$ defined by $z_0 = 717$, $z_1 = 1653213$, and
$z_n = 2306 z_{n-1} - z_{n-2} + (-1)^n \cdot 192$ for $n \ge 2$. -/
def seqZ : ℕ → ℤ
  | 0 => 717
  | 1 => 1653213
  | n + 2 => 2306 * seqZ (n + 1) - seqZ n + (-1 : ℤ) ^ (n + 2) * 192

@[simp]
theorem seqX_zero : seqX 0 = 22 := by unfold seqX; rfl

@[simp]
theorem seqX_one : seqX 1 = 1058 := by unfold seqX; rfl

@[simp]
theorem seqX_add_two (n : ℕ) : seqX (n + 2) = 48 * seqX (n + 1) + seqX n := by
  conv_lhs => unfold seqX

/-- Three-term recurrence $x_n = 48 x_{n-1} + x_{n-2}$ written in backward-index form for
$n \ge 2$. -/
theorem seqX_rec {n : ℕ} (hn : 2 ≤ n) : seqX n = 48 * seqX (n - 1) + seqX (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  exact seqX_add_two k

@[simp]
theorem seqY_zero : seqY 0 = 23 := by unfold seqY; rfl

@[simp]
theorem seqY_one : seqY 1 = 1103 := by unfold seqY; rfl

@[simp]
theorem seqY_add_two (n : ℕ) : seqY (n + 2) = 48 * seqY (n + 1) + seqY n := by
  conv_lhs => unfold seqY

/-- Three-term recurrence $y_n = 48 y_{n-1} + y_{n-2}$ written in backward-index form for
$n \ge 2$. -/
theorem seqY_rec {n : ℕ} (hn : 2 ≤ n) : seqY n = 48 * seqY (n - 1) + seqY (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  exact seqY_add_two k

@[simp]
theorem seqZ_zero : seqZ 0 = 717 := by unfold seqZ; rfl

@[simp]
theorem seqZ_one : seqZ 1 = 1653213 := by unfold seqZ; rfl

@[simp]
theorem seqZ_add_two (n : ℕ) :
    seqZ (n + 2) = 2306 * seqZ (n + 1) - seqZ n + (-1 : ℤ) ^ (n + 2) * 192 := by
  conv_lhs => unfold seqZ

/-- Three-term inhomogeneous recurrence $z_n = 2306 z_{n-1} - z_{n-2} + (-1)^n \cdot 192$ written
in backward-index form for $n \ge 2$. -/
theorem seqZ_rec {n : ℕ} (hn : 2 ≤ n) :
    seqZ n = 2306 * seqZ (n - 1) - seqZ (n - 2) + (-1 : ℤ) ^ n * 192 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  exact seqZ_add_two k

/-- Evaluation of $x_2$, $y_2$, and $z_2$ matching the $n = 2$ column of the initial table. -/
theorem table_entry_two : seqX 2 = 50806 ∧ seqY 2 = 52967 ∧ seqZ 2 = 3812308653 := by
  simp only [seqX_add_two, seqY_add_two, seqZ_add_two, seqX_zero, seqY_zero, seqZ_zero]
  simp only [Nat.reduceAdd, seqX_one, seqY_one, seqZ_one]
  norm_num

/-- Evaluation of $x_3$, $y_3$, and $z_3$ matching the $n = 3$ column of the initial table. -/
theorem table_entry_three :
    seqX 3 = 2439746 ∧ seqY 3 = 2543519 ∧ seqZ 3 = 8791182100413 := by
  have h2 := table_entry_two
  have hx1 := seqX_one
  have hy1 := seqY_one
  have hz1 := seqZ_one
  have hx3 : seqX 3 = 48 * seqX 2 + seqX 1 := seqX_add_two 1
  have hy3 : seqY 3 = 48 * seqY 2 + seqY 1 := seqY_add_two 1
  have hz3 : seqZ 3 = 2306 * seqZ 2 - seqZ 1 + (-1 : ℤ) ^ 3 * 192 := seqZ_add_two 1
  omega

/-- Adjacent growth bound $0 < x_n < x_{n+1}$ for every $n \in \mathbb{N}$. -/
theorem seqX_pos_and_lt_succ (n : ℕ) : 0 < seqX n ∧ seqX n < seqX (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hk0, hk1⟩
    refine ⟨hk0.trans hk1, ?_⟩
    rw [seqX_add_two]
    linarith

/-- Adjacent growth bound $0 < y_n < y_{n+1}$ for every $n \in \mathbb{N}$. -/
theorem seqY_pos_and_lt_succ (n : ℕ) : 0 < seqY n ∧ seqY n < seqY (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hk0, hk1⟩
    refine ⟨hk0.trans hk1, ?_⟩
    rw [seqY_add_two]
    linarith

/-- Adjacent growth bound $0 < z_n < z_{n+1}$ for every $n \in \mathbb{N}$. -/
theorem seqZ_pos_and_lt_succ (n : ℕ) : 0 < seqZ n ∧ seqZ n < seqZ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hk0, hk1⟩
    refine ⟨hk0.trans hk1, ?_⟩
    rw [seqZ_add_two]
    have hpow : (-1 : ℤ) ^ (k + 2) * 192 ≥ -192 := by
      rcases neg_one_pow_eq_or ℤ (k + 2) with h | h <;> simp [h]
    linarith

/-- Every term $x_n$ is a positive integer. -/
theorem seqX_pos (n : ℕ) : 0 < seqX n :=
  (seqX_pos_and_lt_succ n).1

/-- Every term $y_n$ is a positive integer. -/
theorem seqY_pos (n : ℕ) : 0 < seqY n :=
  (seqY_pos_and_lt_succ n).1

/-- Every term $z_n$ is a positive integer. -/
theorem seqZ_pos (n : ℕ) : 0 < seqZ n :=
  (seqZ_pos_and_lt_succ n).1

/-- The sequence $(x_n)_{n \ge 0}$ is strictly increasing. -/
theorem seqX_strictMono : StrictMono seqX :=
  strictMono_nat_of_lt_succ fun n ↦ (seqX_pos_and_lt_succ n).2

/-- The sequence $(y_n)_{n \ge 0}$ is strictly increasing. -/
theorem seqY_strictMono : StrictMono seqY :=
  strictMono_nat_of_lt_succ fun n ↦ (seqY_pos_and_lt_succ n).2

/-- The sequence $(z_n)_{n \ge 0}$ is strictly increasing. -/
theorem seqZ_strictMono : StrictMono seqZ :=
  strictMono_nat_of_lt_succ fun n ↦ (seqZ_pos_and_lt_succ n).2

/-- The real-cast sequence $(x_n)_{n \ge 0}$ satisfies the second-order linear recurrence with
coefficients $p = 48$ and $q = -1$ ($x_{n+2} = 48 x_{n+1} + x_n$). -/
theorem isSolution_orderTwo_seqX_real :
    (LinearRecurrence.orderTwo (48 : ℝ) (-1)).IsSolution (fun n ↦ (seqX n : ℝ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  exact_mod_cast (by
    rw [seqX_add_two]
    ring : (seqX (n + 2) : ℤ) = 48 * seqX (n + 1) - (-1) * seqX n)

/-- The real-cast sequence $(y_n)_{n \ge 0}$ satisfies the second-order linear recurrence with
coefficients $p = 48$ and $q = -1$ ($y_{n+2} = 48 y_{n+1} + y_n$). -/
theorem isSolution_orderTwo_seqY_real :
    (LinearRecurrence.orderTwo (48 : ℝ) (-1)).IsSolution (fun n ↦ (seqY n : ℝ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  exact_mod_cast (by
    rw [seqY_add_two]
    ring : (seqY (n + 2) : ℤ) = 48 * seqY (n + 1) - (-1) * seqY n)

/-- Subtracting the particular alternating solution $(-1)^n \cdot \frac{48}{577}$ from $z_n$
yields a homogeneous solution to the second-order linear recurrence with coefficients $p = 2306$
and $q = 1$ ($u_{n+2} = 2306 u_{n+1} - u_n$). -/
theorem isSolution_orderTwo_seqZ_shifted_real :
    (LinearRecurrence.orderTwo (2306 : ℝ) 1).IsSolution
      (fun n ↦ (seqZ n : ℝ) - (-1 : ℝ) ^ n * (48 / 577)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  have hz : (seqZ (n + 2) : ℝ) =
      2306 * (seqZ (n + 1) : ℝ) - (seqZ n : ℝ) + (-1 : ℝ) ^ (n + 2) * 192 := by
    exact_mod_cast seqZ_add_two n
  have hp1 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by ring
  have hp2 : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by ring
  rw [hz, hp1, hp2]
  ring

end Papers.arxiv_2302_02378
