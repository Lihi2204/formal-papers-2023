module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, Mohammad Farrokhi Derakhshandeh
   Ghouchan, "Explicit formulas for matrices associated to ladder, circular ladder, and Mobius
   ladder graphs", arXiv:2306.10497, https://arxiv.org/abs/2306.10497v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Algebra.LinearRecurrence.Horadam

/-!
# Recursive Sequences `a_n` and `s_n` for Ladder, Circular Ladder, and Mobius Ladder Graphs

This module formalizes Section 2 (`Preliminaries`) of Azimi and Farrokhi Derakhshandeh Ghouchan,
*Explicit formulas for matrices associated to ladder, circular ladder, and Mobius ladder graphs*
(`arXiv:2306.10497`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are built directly on the canonical linear-recurrence carriers
`LinearRecurrence.orderTwo`, `LinearRecurrence.lucasU`, `LinearRecurrence.lucasV`, and
`LinearRecurrence.horadam`.

## Main declarations

* `Papers.arxiv_2306_10497.IsPQSequence`: `(p, q)`-linear recurrence predicate over any
  commutative ring `R`, identified with `(LinearRecurrence.orderTwo p q).IsSolution`.
* `Papers.arxiv_2306_10497.seqA`, `Papers.arxiv_2306_10497.seqS`: the integer `(4, 1)`-sequences
  `a_n = horadam 1 1 4 (-1) n` (`a_0 = 1, a_1 = 1`) and `s_n = lucasU 4 1 n` (`s_0 = 0, s_1 = 1`).
* `Papers.arxiv_2306_10497.seqS_eq_sum_seqA`,
  `Papers.arxiv_2306_10497.two_mul_seqS_eq_sub`,
  `Papers.arxiv_2306_10497.seqA_succ_sub_eq`,
  `Papers.arxiv_2306_10497.seqS_eq_mul_add_mul`,
  `Papers.arxiv_2306_10497.seqA_add_sq_eq`,
  `Papers.arxiv_2306_10497.sum_seqA_mul_eq_real`: all six identities of Lemma `sequences`
  together with cleared-denominator integer forms, telescoping sum helpers, positivity bounds, and
  nonzero denominator lemmas.
* `Papers.arxiv_2306_10497.lambdaSeq`, `Papers.arxiv_2306_10497.seqA_binet_real`,
  `Papers.arxiv_2306_10497.seqS_binet_real`: real hyperbolic Binet formulas via
  `LinearRecurrence.horadam_real_hyperbolic`.
* `Papers.arxiv_2306_10497.seqA_add_sub_two_div_sub_odd`,
  `Papers.arxiv_2306_10497.seqA_add_sub_two_div_sub_even`: odd/even circular-ladder spanning
  tree ratio identities.

## Source correspondence

* `main.tex` (Section 2, `Preliminaries`, `arXiv:2306.10497`):
  * Definition (`main.tex:74-80`): `IsPQSequence`, `seqA`, `seqS`.
  * Lemma `\label{sequences}` (`main.tex:84-107`, all six identities):
    `seqS_eq_sum_seqA`, `two_mul_seqS_eq_sub`, `seqA_succ_sub_eq`, `seqS_eq_mul_add_mul`,
    `seqA_add_sq_eq`, `six_mul_sum_seqA_mul`, `three_mul_sum_seqA_mul`, `sum_seqA_mul_eq_real`,
    `sum_seqA_mul_eq_real'`.
  * Binet formulas (`main.tex:109-110`): `lambdaSeq`, `seqA_binet_real`, `seqS_binet_real`.
  * Circular ladder spanning-tree ratio identities (`main.tex:572-573`):
    `seqA_add_sub_two_div_sub_odd`, `seqA_add_sub_two_div_sub_even`.

## Formalization Notes

None for the statements formalized in this module. (In the prose proof of `Lemma \label{sequences}`,
`main.tex:110` prints `\beta_b` for `\beta_a`, and `main.tex:102` writes `\sum_{i+j=n+1}^n` for
`\sum_{i=1}^n a_i a_{n+1-i}` as clarified in `main.tex:111`; `main.tex:573` writes
`s_{k+1} - s_k` for the even denominator `s_{k+1} - s_{k-1}` stated in the preceding corollary.)
-/

public section

namespace Papers.arxiv_2306_10497

open LinearRecurrence

/-! ### `(p, q)`-sequences and definitions of `a_n` and `s_n` -/

/-- A sequence `x : ℕ → R` over a commutative ring `R` is a `(p, q)`-sequence if it solves the
homogeneous second-order linear recurrence `orderTwo p q`. -/
def IsPQSequence {R : Type*} [CommRing R] (p q : R) (x : ℕ → R) : Prop :=
  (orderTwo p q).IsSolution x

/-- Definitional characterization of `IsPQSequence`. -/
theorem isPQSequence_def {R : Type*} [CommRing R] (p q : R) (x : ℕ → R) :
    IsPQSequence p q x ↔ (orderTwo p q).IsSolution x :=
  Iff.rfl

/-- A sequence `x : ℕ → R` is a `(p, q)`-sequence if and only if
`x (n + 2) = p * x (n + 1) - q * x n` for all `n : ℕ`. -/
@[simp]
theorem isPQSequence_iff {R : Type*} [CommRing R] (p q : R) (x : ℕ → R) :
    IsPQSequence p q x ↔ ∀ n, x (n + 2) = p * x (n + 1) - q * x n := by
  rw [isPQSequence_def, isSolution_orderTwo_iff]

/-- The `(4, 1)`-sequence `a_n` (`a_0 = 1`, `a_1 = 1`, `a_{n + 2} = 4 * a_{n + 1} - a_n`). -/
def seqA (n : ℕ) : ℤ :=
  horadam 1 1 4 (-1) n

/-- Definitional formula for `seqA`. -/
theorem seqA_def (n : ℕ) : seqA n = horadam 1 1 4 (-1) n := (rfl)

/-- The `(4, 1)`-sequence `s_n` (`s_0 = 0`, `s_1 = 1`, `s_{n + 2} = 4 * s_{n + 1} - s_n`). -/
def seqS (n : ℕ) : ℤ :=
  lucasU 4 1 n

/-- Definitional formula for `seqS`. -/
theorem seqS_def (n : ℕ) : seqS n = lucasU 4 1 n := (rfl)

/-- Base value `a_0 = 1`. -/
@[simp]
theorem seqA_zero : seqA 0 = 1 := (rfl)

/-- Base value `a_1 = 1`. -/
@[simp]
theorem seqA_one : seqA 1 = 1 := (rfl)

/-- Recurrence relation `a_{n + 2} = 4 * a_{n + 1} - a_n`. -/
theorem seqA_add_two (n : ℕ) : seqA (n + 2) = 4 * seqA (n + 1) - seqA n := by
  rw [seqA_def, seqA_def, seqA_def, horadam_add_two]
  ring

/-- Small value `a_2 = 3`. -/
theorem seqA_two : seqA 2 = 3 := by
  simpa using seqA_add_two 0

/-- Small value `a_3 = 11`. -/
theorem seqA_three : seqA 3 = 11 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, seqA_add_two, seqA_two, seqA_one]
  norm_num

/-- `seqA` is a `(4, 1)`-sequence. -/
theorem isPQSequence_seqA : IsPQSequence (4 : ℤ) 1 seqA :=
  (isPQSequence_iff 4 1 seqA).mpr fun n ↦ by rw [seqA_add_two, one_mul]

/-- Base value `s_0 = 0`. -/
@[simp]
theorem seqS_zero : seqS 0 = 0 := (rfl)

/-- Base value `s_1 = 1`. -/
@[simp]
theorem seqS_one : seqS 1 = 1 := (rfl)

/-- Recurrence relation `s_{n + 2} = 4 * s_{n + 1} - s_n`. -/
theorem seqS_add_two (n : ℕ) : seqS (n + 2) = 4 * seqS (n + 1) - seqS n := by
  rw [seqS_def, seqS_def, seqS_def, lucasU_add_two, one_mul]

/-- Small value `s_2 = 4`. -/
theorem seqS_two : seqS 2 = 4 := by
  simpa using seqS_add_two 0

/-- Small value `s_3 = 15`. -/
theorem seqS_three : seqS 3 = 15 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, seqS_add_two, seqS_two, seqS_one]
  norm_num

/-- `seqS` is a `(4, 1)`-sequence. -/
theorem isPQSequence_seqS : IsPQSequence (4 : ℤ) 1 seqS :=
  (isPQSequence_iff 4 1 seqS).mpr fun n ↦ by rw [seqS_add_two, one_mul]

/-- Real cast of `seqA n` as `LinearRecurrence.horadam 1 1 4 (-1) n`. -/
theorem seqA_cast_real (n : ℕ) : (seqA n : ℝ) = horadam (1 : ℝ) 1 4 (-1) n := by
  rw [seqA_def]
  simpa using horadam_map (Int.castRingHom ℝ) 1 1 4 (-1) n

/-- Real cast of `seqS n` as `LinearRecurrence.lucasU 4 1 n`. -/
theorem seqS_cast_real (n : ℕ) : (seqS n : ℝ) = lucasU (4 : ℝ) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [seqS_add_two, lucasU_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-! ### Identities for `a_n` and `s_n` -/

/-- Step identity `s_{n + 1} = s_n + a_{n + 1}`. -/
theorem seqS_succ (n : ℕ) : seqS (n + 1) = seqS n + seqA (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 by rfl, seqS_two, seqS_one, seqA_two]
    norm_num
  | more n ih0 ih1 =>
    have hS1 := seqS_add_two (n + 1)
    have hS0 := seqS_add_two n
    have hA1 := seqA_add_two (n + 1)
    linarith

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]

/-- Range-sum form of the partial sum identity: `s_n = ∑_{i = 0}^{n - 1} a_{i + 1}`. -/
theorem seqS_eq_sum_range (n : ℕ) : seqS n = ∑ i ∈ Finset.range n, seqA (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, seqS_succ]

/-- Partial sum identity: `s_n = ∑_{i = 1}^n a_i`. -/
theorem seqS_eq_sum_seqA (n : ℕ) : seqS n = ∑ i ∈ Finset.Icc 1 n, seqA i := by
  rw [sum_Icc_one_eq_sum_range, seqS_eq_sum_range]

/-- Shifted partial sum of `seqA` from `0`: `∑_{i = 0}^n a_i = s_n + 1`. -/
theorem sum_range_succ_seqA (n : ℕ) : ∑ i ∈ Finset.range (n + 1), seqA i = seqS n + 1 := by
  rw [Finset.sum_range_succ', seqA_zero, ← seqS_eq_sum_range]

/-- Difference identity: `2 * s_n = a_{n + 1} - a_n`. -/
theorem two_mul_seqS_eq_sub (n : ℕ) : 2 * seqS n = seqA (n + 1) - seqA n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [seqS_one, seqA_two, seqA_one]
    norm_num
  | more n ih0 ih1 =>
    have hS0 := seqS_add_two n
    have hA1 := seqA_add_two (n + 1)
    have hA0 := seqA_add_two n
    linarith

/-- Auxiliary relation `2 * a_{t + 1} - a_t = s_{t + 1} + s_t`. -/
theorem two_mul_seqA_succ_sub (t : ℕ) : 2 * seqA (t + 1) - seqA t = seqS (t + 1) + seqS t := by
  have h1 := seqS_succ t
  have h2 := two_mul_seqS_eq_sub t
  linarith

/-- Telescoping interval sum of `seqS`: for `a ≤ b`, `2 * ∑_{k = a}^{b - 1} s_k = a_b - a_a`. -/
theorem two_mul_sum_Ico_seqS {a b : ℕ} (hab : a ≤ b) :
    2 * ∑ k ∈ Finset.Ico a b, seqS k = seqA b - seqA a := by
  induction hab with
  | refl => simp
  | @step m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, mul_add, ih, two_mul_seqS_eq_sub]
    ring

/-- Range-sum telescoping identity: `2 * ∑_{i = 0}^{n - 1} s_i = a_n - 1`. -/
theorem two_mul_sum_range_seqS (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, seqS i = seqA n - 1 := by
  rw [← Nat.Ico_zero_eq_range]
  simpa using two_mul_sum_Ico_seqS (Nat.zero_le n)

/-- Partial-sum telescoping identity: `2 * ∑_{i = 1}^n s_i = a_{n + 1} - 1`. -/
theorem two_mul_sum_Icc_seqS (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, seqS i = seqA (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih, two_mul_seqS_eq_sub]
    ring

/-- Bilinear difference identity (symmetric index form):
`a_{m + n + 1} - a_{m + n} = a_{m + 1} * a_{n + 1} - a_m * a_n`. -/
theorem seqA_add_succ_sub_eq (m n : ℕ) :
    seqA (m + n + 1) - seqA (m + n) = seqA (m + 1) * seqA (n + 1) - seqA m * seqA n := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [one_add_one_eq_two, seqA_two, seqA_one]
    rw [show 1 + n + 1 = n + 2 by omega, show 1 + n = n + 1 by omega, seqA_add_two n]
    ring
  | more m ih0 ih1 =>
    rw [show m + 1 + n = m + n + 1 by omega, show m + n + 1 + 1 = m + n + 2 by omega,
      show m + 1 + 1 = m + 2 by omega] at ih1
    have hA1 := seqA_add_two (m + n + 1)
    have hA0 := seqA_add_two (m + n)
    have hAm1 := seqA_add_two (m + 1)
    have hAm0 := seqA_add_two m
    rw [show m + n + 1 + 1 = m + n + 2 by omega] at hA1
    rw [show m + 1 + 1 = m + 2 by omega] at hAm1
    rw [show m + 2 + n = m + n + 2 by omega, show m + n + 2 + 1 = m + n + 1 + 2 by omega,
      show m + 2 + 1 = m + 1 + 2 by omega, hA1, hAm1]
    rw [hA0, hAm0] at ih1 ⊢
    linear_combination 4 * ih1 - ih0

/-- Bilinear difference identity: for `k ≤ n`,
`a_{n + 1} - a_n = a_{k + 1} * a_{n - k + 1} - a_k * a_{n - k}`. -/
theorem seqA_succ_sub_eq {n k : ℕ} (hk : k ≤ n) :
    seqA (n + 1) - seqA n = seqA (k + 1) * seqA (n - k + 1) - seqA k * seqA (n - k) := by
  have h := seqA_add_succ_sub_eq k (n - k)
  rwa [Nat.add_sub_cancel' hk] at h

/-- Addition formula for `seqS` (unbounded index form):
`s_{m + n} = a_m * s_n + a_{n + 1} * s_m`. -/
theorem seqS_add_eq (m n : ℕ) :
    seqS (m + n) = seqA m * seqS n + seqA (n + 1) * seqS m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa [Nat.add_comm 1 n] using seqS_succ n
  | more m ih0 ih1 =>
    rw [show m + 1 + n = m + n + 1 by omega] at ih1
    rw [show m + 2 + n = m + n + 2 by omega, seqS_add_two (m + n), seqA_add_two m,
      seqS_add_two m]
    linear_combination 4 * ih1 - ih0

/-- Addition formula for `seqS`: for `k ≤ n`,
`s_n = a_k * s_{n - k} + a_{n - k + 1} * s_k`. -/
theorem seqS_eq_mul_add_mul {n k : ℕ} (hk : k ≤ n) :
    seqS n = seqA k * seqS (n - k) + seqA (n - k + 1) * seqS k := by
  have h := seqS_add_eq k (n - k)
  rwa [Nat.add_sub_cancel' hk] at h

/-- Identification of `a_{n + 1} + a_n` with the companion Lucas sequence `lucasV 4 1 n`. -/
theorem seqA_add_eq_lucasV (n : ℕ) : seqA (n + 1) + seqA n = lucasV 4 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [seqA_two, seqA_one, lucasV_one]
    norm_num
  | more n ih0 ih1 =>
    have hA1 := seqA_add_two (n + 1)
    have hA0 := seqA_add_two n
    have hV0 := lucasV_add_two (4 : ℤ) 1 n
    linarith

/-- Pell-type quadratic identity: `(a_{n + 1} + a_n) ^ 2 = 3 * (a_{n + 1} - a_n) ^ 2 + 4`. -/
theorem seqA_add_sq_eq (n : ℕ) :
    (seqA (n + 1) + seqA n) ^ 2 = 3 * (seqA (n + 1) - seqA n) ^ 2 + 4 := by
  have hdisc := lucasV_sq_sub_discriminant_mul_lucasU_sq (4 : ℤ) 1 n
  rw [← seqA_add_eq_lucasV, ← seqS_def] at hdisc
  have hsub := two_mul_seqS_eq_sub n
  linear_combination hdisc + 3 * (seqA (n + 1) - seqA n + 2 * seqS n) * hsub

private lemma sum_seqA_mul_range_step (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), seqA (i + 1) * seqA (n + 2 - i) -
        ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i) =
      (n + 2 : ℤ) * seqA (n + 2) - (n : ℤ) * seqA (n + 1) := by
  have hmid :
      ∑ i ∈ Finset.range n, seqA (i + 1 + 1) * seqA (n + 2 - (i + 1)) -
          ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i) =
        ∑ _i ∈ Finset.range n, (seqA (n + 2) - seqA (n + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hsub : n + 2 - (i + 1) = n - i + 1 := by omega
    have hidx : i + 1 + (n - i) = n + 1 := by omega
    rw [hsub, ← seqA_add_succ_sub_eq (i + 1) (n - i), hidx]
  calc
    ∑ i ∈ Finset.range (n + 2), seqA (i + 1) * seqA (n + 2 - i) -
        ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i)
      = (∑ i ∈ Finset.range n, seqA (i + 1 + 1) * seqA (n + 2 - (i + 1)) -
          ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i)) + 2 * seqA (n + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero, seqA_one, one_mul,
          show n + 2 - (n + 1) = 1 by omega, show n + 1 + 1 = n + 2 by omega, seqA_one,
          mul_one]
        ring
    _ = (n + 2 : ℤ) * seqA (n + 2) - (n : ℤ) * seqA (n + 1) := by
        rw [hmid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma three_mul_sum_range_seqA_mul (n : ℕ) :
    3 * ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i) =
      ((n : ℤ) + 1) * seqS n + (n : ℤ) * seqA n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 _ =>
    have hsub : ((n : ℤ) + 4) * (2 * seqS n) = ((n : ℤ) + 4) * (seqA (n + 1) - seqA n) := by
      rw [two_mul_seqS_eq_sub]
    calc
      3 * ∑ i ∈ Finset.range (n + 2), seqA (i + 1) * seqA (n + 2 - i)
        = 3 * ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i) +
            3 * (∑ i ∈ Finset.range (n + 2), seqA (i + 1) * seqA (n + 2 - i) -
              ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i)) := by ring
      _ = ((n : ℤ) + 1) * seqS n + (n : ℤ) * seqA n +
            3 * (((n : ℤ) + 2) * seqA (n + 2) - (n : ℤ) * seqA (n + 1)) := by
          rw [ih0, sum_seqA_mul_range_step n]
      _ = ((n : ℤ) + 3) * (4 * (seqS n + seqA (n + 1)) - seqS n) +
            ((n : ℤ) + 2) * seqA (n + 2) - ((n : ℤ) + 4) * (2 * seqS n) +
            ((n : ℤ) + 4) * (seqA (n + 1) - seqA n) +
            (2 * (n : ℤ) + 4) * (seqA (n + 2) - (4 * seqA (n + 1) - seqA n)) := by ring
      _ = (((n + 2 : ℕ) : ℤ) + 1) * seqS (n + 2) + ((n + 2 : ℕ) : ℤ) * seqA (n + 2) := by
          rw [hsub, ← seqS_succ, ← seqS_add_two, ← seqA_add_two]
          push_cast
          ring

/-- Cleared-denominator (`3 * b_n`) convolution identity:
`3 * ∑_{i = 1}^n a_i * a_{n + 1 - i} = (n + 1) * s_n + n * a_n`. -/
theorem three_mul_sum_seqA_mul (n : ℕ) :
    3 * ∑ i ∈ Finset.Icc 1 n, seqA i * seqA (n + 1 - i) =
      ((n : ℤ) + 1) * seqS n + (n : ℤ) * seqA n := by
  have hsum :
      ∑ i ∈ Finset.Icc 1 n, seqA i * seqA (n + 1 - i) =
        ∑ i ∈ Finset.range n, seqA (i + 1) * seqA (n - i) := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n + 1 - (i + 1) = n - i by omega]
  rw [hsum, three_mul_sum_range_seqA_mul]

/-- Cleared-denominator (`6 * b_n`) convolution identity:
`6 * ∑_{i = 1}^n a_i * a_{n + 1 - i} = n * (a_{n + 1} + a_n) + (a_{n + 1} - a_n)`. -/
theorem six_mul_sum_seqA_mul (n : ℕ) :
    6 * ∑ i ∈ Finset.Icc 1 n, seqA i * seqA (n + 1 - i) =
      (n : ℤ) * (seqA (n + 1) + seqA n) + (seqA (n + 1) - seqA n) := by
  have h3 := three_mul_sum_seqA_mul n
  have h2S := two_mul_seqS_eq_sub n
  linear_combination 2 * h3 + ((n : ℤ) + 1) * h2S

/-- Convolution identity over `ℝ`:
`∑_{i = 1}^n a_i * a_{n + 1 - i} = (n * (a_{n + 1} + a_n) + (a_{n + 1} - a_n)) / 6`. -/
theorem sum_seqA_mul_eq_real (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (seqA i : ℝ) * (seqA (n + 1 - i) : ℝ) =
      ((n : ℝ) * ((seqA (n + 1) : ℝ) + seqA n) + ((seqA (n + 1) : ℝ) - seqA n)) / 6 := by
  have h6 :
      (6 : ℝ) * ∑ i ∈ Finset.Icc 1 n, (seqA i : ℝ) * (seqA (n + 1 - i) : ℝ) =
        (n : ℝ) * ((seqA (n + 1) : ℝ) + seqA n) + ((seqA (n + 1) : ℝ) - seqA n) := by
    exact_mod_cast six_mul_sum_seqA_mul n
  linarith

/-- Alternative convolution identity over `ℝ`:
`∑_{i = 1}^n a_i * a_{n + 1 - i} = ((n + 1) * s_n + n * a_n) / 3`. -/
theorem sum_seqA_mul_eq_real' (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (seqA i : ℝ) * (seqA (n + 1 - i) : ℝ) =
      (((n : ℝ) + 1) * seqS n + (n : ℝ) * seqA n) / 3 := by
  have h3 :
      (3 : ℝ) * ∑ i ∈ Finset.Icc 1 n, (seqA i : ℝ) * (seqA (n + 1 - i) : ℝ) =
        ((n : ℝ) + 1) * seqS n + (n : ℝ) * seqA n := by
    exact_mod_cast three_mul_sum_seqA_mul n
  linarith

/-- Paired `a_i * s_{n + 1 - i}` and `a_i * a_{n + 1 - i}` convolution relation used for circular
ladder spoke-contraction spanning tree counts:
`2 * ∑_{i = 1}^n a_i * s_{n + 1 - i} - ∑_{i = 1}^n a_i * a_{n + 1 - i} = n * s_n`. -/
theorem two_mul_sum_seqA_mul_seqS_sub (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, seqA i * seqS (n + 1 - i) -
        ∑ i ∈ Finset.Icc 1 n, seqA i * seqA (n + 1 - i) =
      (n : ℤ) * seqS n := by
  cases n with
  | zero => simp
  | succ m =>
    have hy_eq :
        ∑ i ∈ Finset.Icc 1 (m + 1), seqA i * seqS (m + 2 - i) =
          ∑ i ∈ Finset.range (m + 1), seqA (i + 1) * seqS (m + 1 - i) := by
      rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show m + 1 + 1 - (i + 1) = m + 1 - i by omega]
    have hx_eq :
        ∑ i ∈ Finset.Icc 1 (m + 1), seqA i * seqA (m + 2 - i) =
          ∑ i ∈ Finset.range (m + 1), seqA (i + 1) * seqA (m + 1 - i) := by
      rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show m + 1 + 1 - (i + 1) = m + 1 - i by omega]
    set y1 : ℤ := ∑ i ∈ Finset.range (m + 1), seqA (i + 1) * seqS (m + 1 - i)
    set y0 : ℤ := ∑ i ∈ Finset.range (m + 1), seqA (i + 1) * seqS (m - i)
    have hdiff : y1 - y0 = ∑ i ∈ Finset.range (m + 1), seqA (i + 1) * seqA (m + 1 - i) := by
      dsimp only [y1, y0]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub, seqS_succ]
      ring
    have hsum : y1 + y0 = ((m + 1 : ℕ) : ℤ) * seqS (m + 1) := by
      have hy1_rev :
          y1 = ∑ i ∈ Finset.range (m + 1), seqA (m + 1 - i) * seqS (i + 1) := by
        dsimp only [y1]
        rw [← Finset.sum_range_reflect (fun i ↦ seqA (i + 1) * seqS (m + 1 - i)) (m + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i < m + 1 := Finset.mem_range.mp hi
        rw [show m + 1 - 1 - i + 1 = m + 1 - i by omega,
          show m + 1 - (m + 1 - 1 - i) = i + 1 by omega]
      calc
        y1 + y0
          = ∑ i ∈ Finset.range (m + 1),
              (seqA (m + 1 - i) * seqS (i + 1) + seqA (i + 1) * seqS (m - i)) := by
            rw [hy1_rev]
            dsimp only [y0]
            rw [← Finset.sum_add_distrib]
        _ = ∑ _i ∈ Finset.range (m + 1), seqS (m + 1) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i < m + 1 := Finset.mem_range.mp hi
            have hmul := seqS_eq_mul_add_mul (n := m + 1) (k := i + 1) (by omega)
            rw [show m + 1 - (i + 1) = m - i by omega, show m - i + 1 = m + 1 - i by omega] at hmul
            linarith
        _ = ((m + 1 : ℕ) : ℤ) * seqS (m + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hy_eq, hx_eq]
    linear_combination hsum + hdiff

/-! ### Positivity, monotonicity, and nonzero denominators -/

private lemma seqS_nonneg_and_lt_succ (n : ℕ) : 0 ≤ seqS n ∧ seqS n < seqS (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2.le.trans' ih.1, ?_⟩
    rw [seqS_add_two]
    linarith

/-- Nonnegativity of `s_n`: `0 ≤ s_n` for all `n : ℕ`. -/
theorem seqS_nonneg (n : ℕ) : 0 ≤ seqS n :=
  (seqS_nonneg_and_lt_succ n).1

/-- Strict monotonicity of `s_n`: `s_n < s_{n + 1}` for all `n : ℕ`. -/
theorem seqS_lt_seqS_succ (n : ℕ) : seqS n < seqS (n + 1) :=
  (seqS_nonneg_and_lt_succ n).2

/-- Strict positivity of `s_n` for `n ≥ 1`. -/
theorem seqS_pos {n : ℕ} (hn : 1 ≤ n) : 0 < seqS n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (seqS_nonneg m).trans_lt (seqS_lt_seqS_succ m)

/-- Lower bound `1 ≤ a_n` for all `n : ℕ`. -/
theorem one_le_seqA (n : ℕ) : 1 ≤ seqA n := by
  cases n with
  | zero => simp
  | succ m =>
    have hlt := seqS_lt_seqS_succ m
    rw [seqS_succ] at hlt
    omega

/-- Strict positivity `0 < a_n` for all `n : ℕ`. -/
theorem seqA_pos (n : ℕ) : 0 < seqA n :=
  (one_le_seqA n).trans_lt' (by norm_num)

/-- Monotonicity `a_n ≤ a_{n + 1}` for all `n : ℕ`. -/
theorem seqA_le_seqA_succ (n : ℕ) : seqA n ≤ seqA (n + 1) := by
  have h1 := two_mul_seqS_eq_sub n
  have h2 := seqS_nonneg n
  linarith

/-- Strict monotonicity `a_n < a_{n + 1}` for `n ≥ 1`. -/
theorem seqA_lt_seqA_succ {n : ℕ} (hn : 1 ≤ n) : seqA n < seqA (n + 1) := by
  have h1 := two_mul_seqS_eq_sub n
  have h2 := seqS_pos hn
  linarith

/-- Strict lower bound `2 < a_{n + 1} + a_n` for `n ≥ 1`. -/
theorem two_lt_seqA_add {n : ℕ} (hn : 1 ≤ n) : 2 < seqA (n + 1) + seqA n := by
  have h1 := one_le_seqA n
  have h2 := seqA_lt_seqA_succ hn
  omega

/-- Nonzero circular-ladder denominator `a_{n + 1} + a_n - 2 ≠ 0` for `n ≥ 1`. -/
theorem seqA_add_sub_two_ne_zero {n : ℕ} (hn : 1 ≤ n) : seqA (n + 1) + seqA n - 2 ≠ 0 := by
  have h := two_lt_seqA_add hn
  omega

/-- Nonzero Mobius-ladder denominator `a_{n + 1} + a_n + 2 ≠ 0` for all `n : ℕ`. -/
theorem seqA_add_add_two_ne_zero (n : ℕ) : seqA (n + 1) + seqA n + 2 ≠ 0 := by
  have h1 := one_le_seqA n
  have h2 := one_le_seqA (n + 1)
  omega

/-- Nonzero difference `a_{n + 1} - a_n ≠ 0` for `n ≥ 1`. -/
theorem seqA_succ_sub_ne_zero {n : ℕ} (hn : 1 ≤ n) : seqA (n + 1) - seqA n ≠ 0 := by
  have h := seqA_lt_seqA_succ hn
  omega

/-! ### Binet formulas and circular-ladder parity ratios -/

/-- The dominant characteristic root `λ = 2 + √3` of the `(4, 1)`-recurrence. -/
noncomputable def lambdaSeq : ℝ :=
  2 + Real.sqrt 3

/-- Definitional formula for `lambdaSeq`. -/
theorem lambdaSeq_def : lambdaSeq = 2 + Real.sqrt 3 := (rfl)

/-- Positivity of `lambdaSeq`. -/
theorem lambdaSeq_pos : 0 < lambdaSeq := by
  rw [lambdaSeq_def]
  positivity

/-- Reciprocal identity `lambdaSeq⁻¹ = 2 - √3`. -/
theorem lambdaSeq_inv_eq : lambdaSeq⁻¹ = 2 - Real.sqrt 3 := by
  rw [lambdaSeq_def]
  refine inv_eq_of_mul_eq_one_right ?_
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma horadamRootPlus_four_neg_one : horadamRootPlus 4 (-1) = lambdaSeq := by
  rw [horadamRootPlus_def, lambdaSeq_def]
  have h12 : Real.sqrt (4 ^ 2 + 4 * (-1)) = 2 * Real.sqrt 3 := by
    rw [show (4 : ℝ) ^ 2 + 4 * (-1) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h12]
  ring

private lemma horadamRootMinus_four_neg_one : horadamRootMinus 4 (-1) = lambdaSeq⁻¹ := by
  rw [horadamRootMinus_def, lambdaSeq_inv_eq]
  have h12 : Real.sqrt (4 ^ 2 + 4 * (-1)) = 2 * Real.sqrt 3 := by
    rw [show (4 : ℝ) ^ 2 + 4 * (-1) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h12]
  ring

/-- **Binet formula for `a_n` over `ℝ`:**
`a_n = ((3 - √3) / 6) * λ ^ n + ((3 + √3) / 6) * λ⁻¹ ^ n`. -/
theorem seqA_binet_real (n : ℕ) :
    (seqA n : ℝ) =
      ((3 - Real.sqrt 3) / 6) * lambdaSeq ^ n + ((3 + Real.sqrt 3) / 6) * lambdaSeq⁻¹ ^ n := by
  rw [seqA_cast_real, horadam_real_hyperbolic 1 1 (by norm_num : (0 : ℝ) < 4 ^ 2 + 4 * (-1)) n,
    horadamRootPlus_four_neg_one, horadamRootMinus_four_neg_one, lambdaSeq_inv_eq, lambdaSeq_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt]
  ring_nf
  rw [hsq]
  ring

/-- **Binet formula for `s_n` over `ℝ`:**
`s_n = (√3 / 6) * (λ ^ n - λ⁻¹ ^ n)`. -/
theorem seqS_binet_real (n : ℕ) :
    (seqS n : ℝ) = (Real.sqrt 3 / 6) * (lambdaSeq ^ n - lambdaSeq⁻¹ ^ n) := by
  rw [seqS_cast_real, show (1 : ℝ) = -(-1 : ℝ) by norm_num, ← horadam_zero_one_eq_lucasU,
    horadam_real_hyperbolic_zero_one (by norm_num : (0 : ℝ) < 4 ^ 2 + 4 * (-1)) n,
    horadamRootPlus_four_neg_one, horadamRootMinus_four_neg_one, lambdaSeq_inv_eq, lambdaSeq_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt]
  ring_nf
  rw [hsq]
  ring

/-- Odd-index identity `a_{2k + 2} + a_{2k + 1} - 2 = 2 * (s_{k + 1} + s_k) ^ 2`. -/
theorem seqA_add_sub_two_odd (k : ℕ) :
    seqA (2 * k + 2) + seqA (2 * k + 1) - 2 = 2 * (seqS (k + 1) + seqS k) ^ 2 := by
  have hV := lucasV_succ_eq (4 : ℤ) 1 (2 * k)
  have hU2k1 := lucasU_add_one (4 : ℤ) 1 k k
  have hU2k := lucasU_two_mul (4 : ℤ) 1 k
  have hV2k := two_mul_lucasU_succ (4 : ℤ) 1 k
  have hcass := lucasU_sq_sub_mul (4 : ℤ) 1 k
  rw [lucasU_add_two, one_pow] at hcass
  simp only [← seqS_def] at hU2k1 hU2k hV2k hcass hV
  rw [seqA_add_eq_lucasV, show 2 * k + 1 = k + k + 1 by omega] at *
  linear_combination hV + 4 * hU2k1 - 2 * hU2k + 2 * seqS k * hV2k + 2 * hcass

/-- Odd-index identity `a_{2k + 2} - a_{2k + 1} = 2 * (s_{k + 1} - s_k) * (s_{k + 1} + s_k)`. -/
theorem seqA_succ_sub_odd (k : ℕ) :
    seqA (2 * k + 2) - seqA (2 * k + 1) =
      2 * (seqS (k + 1) - seqS k) * (seqS (k + 1) + seqS k) := by
  have h2S := two_mul_seqS_eq_sub (2 * k + 1)
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h2S
  have hU := lucasU_add_one (4 : ℤ) 1 k k
  rw [← seqS_def, ← seqS_def, ← seqS_def, show k + k + 1 = 2 * k + 1 by omega] at hU
  linear_combination -h2S + 2 * hU

/-- Cross-multiplied odd circular-ladder identity:
`(a_{2k + 2} + a_{2k + 1} - 2) * (s_{k + 1} - s_k) = (a_{2k + 2} - a_{2k + 1}) * (s_{k + 1} + s_k)`.
-/
theorem seqA_add_sub_two_mul_sub_odd (k : ℕ) :
    (seqA (2 * k + 2) + seqA (2 * k + 1) - 2) * (seqS (k + 1) - seqS k) =
      (seqA (2 * k + 2) - seqA (2 * k + 1)) * (seqS (k + 1) + seqS k) := by
  rw [seqA_add_sub_two_odd, seqA_succ_sub_odd]
  ring

/-- Odd circular-ladder spanning-tree ratio identity:
`(a_{2k + 2} + a_{2k + 1} - 2) / (a_{2k + 2} - a_{2k + 1}) = (s_{k + 1} + s_k) / (s_{k + 1} - s_k)`.
-/
theorem seqA_add_sub_two_div_sub_odd (k : ℕ) :
    ((seqA (2 * k + 2) + seqA (2 * k + 1) - 2 : ℤ) : ℝ) /
        ((seqA (2 * k + 2) - seqA (2 * k + 1) : ℤ) : ℝ) =
      ((seqS (k + 1) + seqS k : ℤ) : ℝ) / ((seqS (k + 1) - seqS k : ℤ) : ℝ) := by
  have hd1 : ((seqA (2 * k + 2) - seqA (2 * k + 1) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast seqA_succ_sub_ne_zero (by omega)
  have hd2 : ((seqS (k + 1) - seqS k : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (seqS_lt_seqS_succ k)).ne'
  rw [div_eq_div_iff hd1 hd2, mul_comm ((seqS (k + 1) + seqS k : ℤ) : ℝ)]
  exact_mod_cast seqA_add_sub_two_mul_sub_odd k

/-- Even-index identity `a_{2k + 1} + a_{2k} - 2 = 12 * s_k ^ 2`. -/
theorem seqA_add_sub_two_even (k : ℕ) :
    seqA (2 * k + 1) + seqA (2 * k) - 2 = 12 * seqS k ^ 2 := by
  have hV2 := lucasV_two_mul (4 : ℤ) 1 k
  have hsq := seqA_add_sq_eq k
  have h2S := two_mul_seqS_eq_sub k
  rw [← seqA_add_eq_lucasV, ← seqA_add_eq_lucasV, one_pow] at hV2
  linear_combination hV2 + hsq - 3 * (seqA (k + 1) - seqA k + 2 * seqS k) * h2S

/-- Even-index identity for `1 ≤ k`:
`a_{2k + 1} - a_{2k} = 2 * s_k * (s_{k + 1} - s_{k - 1})`. -/
theorem seqA_succ_sub_even {k : ℕ} (hk : 1 ≤ k) :
    seqA (2 * k + 1) - seqA (2 * k) = 2 * seqS k * (seqS (k + 1) - seqS (k - 1)) := by
  have h2S := two_mul_seqS_eq_sub (2 * k)
  have hU2 := lucasU_two_mul (4 : ℤ) 1 k
  rw [← seqS_def, ← seqS_def, ← seqA_add_eq_lucasV] at hU2
  have hs1 : seqS (k + 1) - seqS (k - 1) = seqA (k + 1) + seqA k := by
    have ha := seqS_succ k
    have hb := seqS_succ (k - 1)
    rw [show k - 1 + 1 = k by omega] at hb
    linarith
  rw [hs1]
  linear_combination -h2S + 2 * hU2

/-- Recurrence identity `s_{k + 1} + 2 * s_k + s_{k - 1} = 6 * s_k` for `1 ≤ k`. -/
theorem seqS_succ_add_two_mul_add_pred {k : ℕ} (hk : 1 ≤ k) :
    seqS (k + 1) + 2 * seqS k + seqS (k - 1) = 6 * seqS k := by
  have h := seqS_add_two (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h
  linarith

/-- Cross-multiplied even circular-ladder identity (`1 ≤ k`):
`(a_{2k + 1} + a_{2k} - 2) * (s_{k + 1} - s_{k - 1}) =
(a_{2k + 1} - a_{2k}) * (s_{k + 1} + 2 * s_k + s_{k - 1})`. -/
theorem seqA_add_sub_two_mul_sub_even {k : ℕ} (hk : 1 ≤ k) :
    (seqA (2 * k + 1) + seqA (2 * k) - 2) * (seqS (k + 1) - seqS (k - 1)) =
      (seqA (2 * k + 1) - seqA (2 * k)) * (seqS (k + 1) + 2 * seqS k + seqS (k - 1)) := by
  rw [seqA_add_sub_two_even, seqA_succ_sub_even hk, seqS_succ_add_two_mul_add_pred hk]
  ring

/-- Even circular-ladder spanning-tree ratio identity (`1 ≤ k`):
`(a_{2k + 1} + a_{2k} - 2) / (a_{2k + 1} - a_{2k}) =
(s_{k + 1} + 2 * s_k + s_{k - 1}) / (s_{k + 1} - s_{k - 1})`. -/
theorem seqA_add_sub_two_div_sub_even {k : ℕ} (hk : 1 ≤ k) :
    ((seqA (2 * k + 1) + seqA (2 * k) - 2 : ℤ) : ℝ) /
        ((seqA (2 * k + 1) - seqA (2 * k) : ℤ) : ℝ) =
      ((seqS (k + 1) + 2 * seqS k + seqS (k - 1) : ℤ) : ℝ) /
        ((seqS (k + 1) - seqS (k - 1) : ℤ) : ℝ) := by
  have hd1 : ((seqA (2 * k + 1) - seqA (2 * k) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast seqA_succ_sub_ne_zero (by omega)
  have hd2 : ((seqS (k + 1) - seqS (k - 1) : ℤ) : ℝ) ≠ 0 := by
    have hlt1 := seqS_lt_seqS_succ (k - 1)
    have hlt2 := seqS_lt_seqS_succ k
    rw [show k - 1 + 1 = k by omega] at hlt1
    exact_mod_cast (sub_pos.mpr (hlt1.trans hlt2)).ne'
  rw [div_eq_div_iff hd1 hd2, mul_comm ((seqS (k + 1) + 2 * seqS k + seqS (k - 1) : ℤ) : ℝ)]
  exact_mod_cast seqA_add_sub_two_mul_sub_even hk

end Papers.arxiv_2306_10497
