module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v2), https://arxiv.org/abs/2312.09427v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2312_09427.Stationary

/-!
# Polynomial Recurrence Sequences and Graph Matching Generating Sums for $\mathrm{DASEP}(n, 2, 2)$

This module formalizes the bivariate integer-polynomial recurrence sequences $(a_k)_{k \ge 0}$ and
$(b_k)_{k \ge -1}$ in $\mathbb{Z}[u, t]$, their boundary/interior evaluations and OEIS
specializations at $(u, t) = (1, 1)$, and their combinatorial interpretation as weighted matching
sums on odd cycle graphs $C_{2k+1}$ and odd path graphs $L_{2k+1}$ from
`dasep.tex` (`arXiv:2312.09427v2`). All results in this module are
proved under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2312_09427`)

* `dasepSeqA`, `dasepSeqA_zero`, `dasepSeqA_one`, `dasepSeqA_add_two`, `dasepSeqA_rec`,
  `dasepSeqB`, `dasepSeqB_zero`, `dasepSeqB_one`, `dasepSeqB_add_two`, `dasepSeqB_rec`,
  `dasepSeqBInt`, `dasepSeqBInt_def`, `dasepSeqBInt_neg_one`, `dasepSeqBInt_natCast`,
  `dasepSeqBInt_rec`, `dasepSeqA_succ_eq_dasepSeqB`, `dasepSeqA_eq_dasepSeqBInt`.
* `eval_dasepSeqA_zero_neg_one`, `eval_dasepSeqB_zero_neg_one`, `eval_dasepSeqA_zero_zero_pos`,
  `eval_dasepSeqB_zero_zero_pos`, `eval_dasepSeqA_one_one_pos`, `eval_dasepSeqB_one_one_pos`,
  `eval_dasepSeqA_one_one_add_two`, `eval_dasepSeqB_one_one_add_two`,
  `eval_dasepSeqA_one_one_values`, `eval_dasepSeqB_one_one_values`,
  `eval_dasepSeqA_basePt_pos`, `eval_dasepSeqB_basePt_pos`.
* `two_mul_card_le_of_mem_matchingFinsets`, `card_le_of_mem_matchingFinsets_odd`,
  `oddGraphMatchingWeightSum`, `oddGraphMatchingWeightSum_cycleGraph_one`,
  `oddGraphMatchingWeightSum_pathGraph_one`, `dasepSeqA_eq_cycleGraph_matchingSum`,
  `dasepSeqB_eq_pathGraph_matchingSum`, `eval_dasepSeqA_one_one_eq_hosoyaIndex`,
  `eval_dasepSeqB_one_one_eq_hosoyaIndex`.

## Source correspondence

`dasep.tex` (`arXiv:2312.09427v2`):
* Section 1 (`dasep.tex:300–302`, OEIS A082762 and A084326 at $u = t = 1$):
  `eval_dasepSeqA_one_one_add_two`, `eval_dasepSeqB_one_one_add_two`,
  `eval_dasepSeqA_one_one_values`, `eval_dasepSeqB_one_one_values`,
  `eval_dasepSeqA_one_one_eq_hosoyaIndex`, `eval_dasepSeqB_one_one_eq_hosoyaIndex`.
* Section 4 (, , `dasep.tex:535–542`):
  `dasepSeqA`, `dasepSeqA_rec`, `dasepSeqB`, `dasepSeqB_rec`, `dasepSeqBInt`, `dasepSeqBInt_rec`.
* Section 4, Figures 4 and 5 (, , `dasep.tex:601–613`):
  `oddGraphMatchingWeightSum_cycleGraph_one`, `oddGraphMatchingWeightSum_pathGraph_one`.
* Section 4, Remark 4.2 (, , `dasep.tex:615–634`):
  `two_mul_card_le_of_mem_matchingFinsets`, `card_le_of_mem_matchingFinsets_odd`,
  `oddGraphMatchingWeightSum`, `oddGraphMatchingWeightSum_pathGraph_add_two`,
  `oddGraphMatchingWeightSum_cycleGraph_succ`, `oddGraphMatchingWeightSum_cycleGraph_add_two`,
  `dasepSeqA_eq_cycleGraph_matchingSum`, `dasepSeqB_eq_pathGraph_matchingSum`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Sym2
open Finset

namespace Papers.arxiv_2312_09427

/-! ### 1. Polynomial recurrence sequences $(a_k)_{k \ge 0}$ and $(b_k)_{k \ge -1}$ -/

section RecurrenceSequences

@[simp, grind =] lemma eval_dasepUℤ (x : Fin 2 → ℤ) : MvPolynomial.eval x dasepUℤ = x 0 := by
  rw [dasepUℤ_def, MvPolynomial.eval_X]

@[simp, grind =] lemma eval_dasepTℤ (x : Fin 2 → ℤ) : MvPolynomial.eval x dasepTℤ = x 1 := by
  rw [dasepTℤ_def, MvPolynomial.eval_X]

@[grind =] lemma map_real_dasepUℤ : dasepUℤ.map (algebraMap ℤ ℝ) = MvPolynomial.X 0 := by
  rw [dasepUℤ_def, MvPolynomial.map_X]

@[grind =] lemma map_real_dasepTℤ : dasepTℤ.map (algebraMap ℤ ℝ) = MvPolynomial.X 1 := by
  rw [dasepTℤ_def, MvPolynomial.map_X]

@[simp, grind =]
lemma map_intCast_real_dasepUℤ : dasepUℤ.map (Int.castRingHom ℝ) = MvPolynomial.X 0 := by
  rw [dasepUℤ_def, MvPolynomial.map_X]

@[simp, grind =]
lemma map_intCast_real_dasepTℤ : dasepTℤ.map (Int.castRingHom ℝ) = MvPolynomial.X 1 := by
  rw [dasepTℤ_def, MvPolynomial.map_X]

/-- Polynomial sequence $(a_k)_{k \ge 0}$ in $\mathbb{Z}[u, t]$ with $a_0 = 1$,
$a_1 = u + 3t + 4$, and $a_{k+2} = (u + 2t + 3) a_{k+1} - (t + 1)^2 a_k$. -/
noncomputable def dasepSeqA : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 1
  | 1 => dasepUℤ + 3 * dasepTℤ + 4
  | k + 2 => (dasepUℤ + 2 * dasepTℤ + 3) * dasepSeqA (k + 1) - (dasepTℤ + 1) ^ 2 * dasepSeqA k

@[simp, grind =] lemma dasepSeqA_zero : dasepSeqA 0 = 1 := by rw [dasepSeqA]

@[simp, grind =]
lemma dasepSeqA_one : dasepSeqA 1 = dasepUℤ + 3 * dasepTℤ + 4 := by rw [dasepSeqA]

@[simp, grind =]
lemma dasepSeqA_add_two (k : ℕ) :
    dasepSeqA (k + 2) =
      (dasepUℤ + 2 * dasepTℤ + 3) * dasepSeqA (k + 1) - (dasepTℤ + 1) ^ 2 * dasepSeqA k := by
  rw [dasepSeqA]

/-- Second-order homogeneous recurrence $a_k = (u + 2t + 3) a_{k-1} - (t + 1)^2 a_{k-2}$ for all
$k \ge 2$. -/
theorem dasepSeqA_rec {k : ℕ} (hk : 2 ≤ k) :
    dasepSeqA k =
      (dasepUℤ + 2 * dasepTℤ + 3) * dasepSeqA (k - 1) -
        (dasepTℤ + 1) ^ 2 * dasepSeqA (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact dasepSeqA_add_two m

/-- Polynomial sequence $(b_k)_{k \ge 0}$ in $\mathbb{Z}[u, t]$ with $b_0 = 1$,
$b_1 = u + 2t + 3$, and $b_{k+2} = (u + 2t + 3) b_{k+1} - (t + 1)^2 b_k$. -/
noncomputable def dasepSeqB : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 1
  | 1 => dasepUℤ + 2 * dasepTℤ + 3
  | k + 2 => (dasepUℤ + 2 * dasepTℤ + 3) * dasepSeqB (k + 1) - (dasepTℤ + 1) ^ 2 * dasepSeqB k

@[simp, grind =] lemma dasepSeqB_zero : dasepSeqB 0 = 1 := by rw [dasepSeqB]

@[simp, grind =]
lemma dasepSeqB_one : dasepSeqB 1 = dasepUℤ + 2 * dasepTℤ + 3 := by rw [dasepSeqB]

@[simp, grind =]
lemma dasepSeqB_add_two (k : ℕ) :
    dasepSeqB (k + 2) =
      (dasepUℤ + 2 * dasepTℤ + 3) * dasepSeqB (k + 1) - (dasepTℤ + 1) ^ 2 * dasepSeqB k := by
  rw [dasepSeqB]

/-- Second-order homogeneous recurrence $b_k = (u + 2t + 3) b_{k-1} - (t + 1)^2 b_{k-2}$ for all
$k \ge 2$. -/
theorem dasepSeqB_rec {k : ℕ} (hk : 2 ≤ k) :
    dasepSeqB k =
      (dasepUℤ + 2 * dasepTℤ + 3) * dasepSeqB (k - 1) -
        (dasepTℤ + 1) ^ 2 * dasepSeqB (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact dasepSeqB_add_two m

/-- Integer-indexed polynomial sequence $(b_k)_{k \in \mathbb{Z}}$ extending `dasepSeqB` by
$b_k = 0$ for $k < 0$ (in particular $b_{-1} = 0$). -/
noncomputable def dasepSeqBInt (k : ℤ) : MvPolynomial (Fin 2) ℤ :=
  if k < 0 then 0 else dasepSeqB k.toNat

lemma dasepSeqBInt_def (k : ℤ) : dasepSeqBInt k = if k < 0 then 0 else dasepSeqB k.toNat := by
  rw [dasepSeqBInt]

lemma dasepSeqBInt_of_lt_zero {k : ℤ} (hk : k < 0) : dasepSeqBInt k = 0 := by
  simp [dasepSeqBInt_def, hk]

@[simp, grind =] lemma dasepSeqBInt_neg_one : dasepSeqBInt (-1) = 0 := by simp [dasepSeqBInt_def]
@[simp, grind =] lemma dasepSeqBInt_zero : dasepSeqBInt 0 = 1 := by simp [dasepSeqBInt_def]

@[simp, grind =]
lemma dasepSeqBInt_one : dasepSeqBInt 1 = dasepUℤ + 2 * dasepTℤ + 3 := by simp [dasepSeqBInt_def]

@[simp, grind =]
lemma dasepSeqBInt_natCast (k : ℕ) : dasepSeqBInt (k : ℤ) = dasepSeqB k := by
  simp [dasepSeqBInt_def]

/-- Integer-indexed recurrence $b_k = (u + 2t + 3) b_{k-1} - (t + 1)^2 b_{k-2}$ valid for all
$k \ge 1$, including $k = 1$ via $b_{-1} = 0$ and $b_0 = 1$. -/
theorem dasepSeqBInt_rec {k : ℤ} (hk : 1 ≤ k) :
    dasepSeqBInt k =
      (dasepUℤ + 2 * dasepTℤ + 3) * dasepSeqBInt (k - 1) -
        (dasepTℤ + 1) ^ 2 * dasepSeqBInt (k - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 2)
    rw [hm_eq, show k - 1 = ((m + 1 : ℕ) : ℤ) by omega, show k = ((m + 2 : ℕ) : ℤ) by omega,
      dasepSeqBInt_natCast, dasepSeqBInt_natCast, dasepSeqBInt_natCast, dasepSeqB_add_two]

/-- Linear relation $a_{k+1} = b_{k+1} + (t + 1) b_k$ between `dasepSeqA` and `dasepSeqB` for all
$k \ge 0$. -/
theorem dasepSeqA_succ_eq_dasepSeqB (k : ℕ) :
    dasepSeqA (k + 1) = dasepSeqB (k + 1) + (dasepTℤ + 1) * dasepSeqB k := by
  induction k using Nat.twoStepInduction with
  | zero => simp; ring
  | one => rw [dasepSeqA_add_two 0, dasepSeqB_add_two 0]; simp; ring
  | more m ih0 ih1 =>
    rw [show m + 1 + 1 + 1 = (m + 1) + 2 from rfl, dasepSeqA_add_two (m + 1),
      show (m + 1) + 1 = m + 1 + 1 from rfl, ih1, ih0, dasepSeqB_add_two (m + 1),
      dasepSeqB_add_two m]; ring

/-- Unified relation $a_k = b_k + (t + 1) b_{k-1}$ for all $k \ge 0$ using `dasepSeqBInt`. -/
theorem dasepSeqA_eq_dasepSeqBInt (k : ℕ) :
    dasepSeqA k = dasepSeqB k + (dasepTℤ + 1) * dasepSeqBInt ((k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, dasepSeqBInt_natCast,
      dasepSeqA_succ_eq_dasepSeqB]

end RecurrenceSequences

/-! ### 2. Evaluations, positivity, and OEIS specializations -/

section Evaluations

/-- Evaluating $b_k(u, t)$ at $(u, t) = (0, -1)$ gives $1$ for all $k \ge 0$. -/
theorem eval_dasepSeqB_zero_neg_one (k : ℕ) : MvPolynomial.eval ![0, -1] (dasepSeqB k) = 1 := by
  induction k using Nat.twoStepInduction with
  | zero | one => simp
  | more m ih0 ih1 =>
    simp only [dasepSeqB_add_two, map_sub, map_mul, map_pow, map_add, map_ofNat, map_one,
      eval_dasepUℤ, eval_dasepTℤ, Matrix.cons_val_zero, Matrix.cons_val_one, ih0, ih1]; norm_num

/-- Evaluating $a_k(u, t)$ at $(u, t) = (0, -1)$ gives $1$ for all $k \ge 0$. -/
theorem eval_dasepSeqA_zero_neg_one (k : ℕ) : MvPolynomial.eval ![0, -1] (dasepSeqA k) = 1 := by
  cases k <;> simp [dasepSeqA_succ_eq_dasepSeqB, eval_dasepSeqB_zero_neg_one]

private lemma rec_seq_pos {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {u t : R} (hu : 0 ≤ u + 1) (ht : 0 < t + 1) {seq : ℕ → R}
    (h0 : seq 0 = 1) (h1 : 0 ≤ seq 1 - (t + 1) * seq 0)
    (hrec : ∀ k, seq (k + 2) = (u + 2 * t + 3) * seq (k + 1) - (t + 1) ^ 2 * seq k) :
    ∀ k : ℕ, 0 < seq k ∧ 0 ≤ seq (k + 1) - (t + 1) * seq k
  | 0 => ⟨by rw [h0]; exact zero_lt_one, h1⟩
  | k + 1 => by
    obtain ⟨hk_pos, hk_diff⟩ := rec_seq_pos hu ht h0 h1 hrec k
    have hk1_pos : 0 < seq (k + 1) := by have := mul_pos ht hk_pos; linarith
    have hstep : seq (k + 2) - (t + 1) * seq (k + 1) =
        (u + 1) * seq (k + 1) + (t + 1) * (seq (k + 1) - (t + 1) * seq k) := by rw [hrec k]; ring
    exact ⟨hk1_pos, hstep ▸ add_nonneg (mul_nonneg hu hk1_pos.le) (mul_nonneg ht.le hk_diff)⟩

private lemma eval_dasepSeqB_int_pos {x : Fin 2 → ℤ} (hu : 0 ≤ x 0 + 1) (ht : 0 < x 1 + 1)
    (k : ℕ) : 0 < MvPolynomial.eval x (dasepSeqB k) := by
  refine (rec_seq_pos (seq := fun n ↦ MvPolynomial.eval x (dasepSeqB n)) hu ht (by simp) ?_
    (fun n ↦ ?_) k).1
  · simp only [dasepSeqB_one, dasepSeqB_zero, map_add, map_mul, map_ofNat, map_one,
      eval_dasepUℤ, eval_dasepTℤ]; linarith
  · simp only [dasepSeqB_add_two, map_sub, map_mul, map_pow, map_add, map_ofNat, map_one,
      eval_dasepUℤ, eval_dasepTℤ]

private lemma eval_dasepSeqA_int_pos {x : Fin 2 → ℤ} (hu : 0 ≤ x 0 + 1) (ht : 0 < x 1 + 1)
    (k : ℕ) : 0 < MvPolynomial.eval x (dasepSeqA k) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [dasepSeqA_succ_eq_dasepSeqB, map_add, map_mul, map_add, map_one, eval_dasepTℤ]
    exact add_pos (eval_dasepSeqB_int_pos hu ht (m + 1))
      (mul_pos ht (eval_dasepSeqB_int_pos hu ht m))

/-- Evaluating $a_k(u, t)$ at $(u, t) = (0, 0)$ is strictly positive for all $k \ge 0$. -/
theorem eval_dasepSeqA_zero_zero_pos (k : ℕ) : 0 < MvPolynomial.eval ![0, 0] (dasepSeqA k) :=
  eval_dasepSeqA_int_pos (by norm_num) (by norm_num) k

/-- Evaluating $b_k(u, t)$ at $(u, t) = (0, 0)$ is strictly positive for all $k \ge 0$. -/
theorem eval_dasepSeqB_zero_zero_pos (k : ℕ) : 0 < MvPolynomial.eval ![0, 0] (dasepSeqB k) :=
  eval_dasepSeqB_int_pos (by norm_num) (by norm_num) k

/-- Evaluating $a_k(u, t)$ at $(u, t) = (1, 1)$ is strictly positive for all $k \ge 0$. -/
theorem eval_dasepSeqA_one_one_pos (k : ℕ) : 0 < MvPolynomial.eval ![1, 1] (dasepSeqA k) :=
  eval_dasepSeqA_int_pos (by norm_num) (by norm_num) k

/-- Evaluating $b_k(u, t)$ at $(u, t) = (1, 1)$ is strictly positive for all $k \ge 0$. -/
theorem eval_dasepSeqB_one_one_pos (k : ℕ) : 0 < MvPolynomial.eval ![1, 1] (dasepSeqB k) :=
  eval_dasepSeqB_int_pos (by norm_num) (by norm_num) k

/-- At $(u, t) = (1, 1)$, the sequence $a_k(1, 1)$ (OEIS A082762) satisfies the homogeneous
recurrence $a_{k+2}(1, 1) = 6 a_{k+1}(1, 1) - 4 a_k(1, 1)$. -/
theorem eval_dasepSeqA_one_one_add_two (k : ℕ) :
    MvPolynomial.eval ![1, 1] (dasepSeqA (k + 2)) =
      6 * MvPolynomial.eval ![1, 1] (dasepSeqA (k + 1)) -
        4 * MvPolynomial.eval ![1, 1] (dasepSeqA k) := by
  simp only [dasepSeqA_add_two, map_sub, map_mul, map_pow, map_add, map_ofNat, map_one,
    eval_dasepUℤ, eval_dasepTℤ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- At $(u, t) = (1, 1)$, the sequence $b_k(1, 1)$ (OEIS A084326) satisfies the homogeneous
recurrence $b_{k+2}(1, 1) = 6 b_{k+1}(1, 1) - 4 b_k(1, 1)$. -/
theorem eval_dasepSeqB_one_one_add_two (k : ℕ) :
    MvPolynomial.eval ![1, 1] (dasepSeqB (k + 2)) =
      6 * MvPolynomial.eval ![1, 1] (dasepSeqB (k + 1)) -
        4 * MvPolynomial.eval ![1, 1] (dasepSeqB k) := by
  simp only [dasepSeqB_add_two, map_sub, map_mul, map_pow, map_add, map_ofNat, map_one,
    eval_dasepUℤ, eval_dasepTℤ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Initial values $(1, 8, 44, 232)$ of $a_k(1, 1)$ (OEIS A082762) for $k = 0, 1, 2, 3$. -/
theorem eval_dasepSeqA_one_one_values :
    MvPolynomial.eval ![1, 1] (dasepSeqA 0) = 1 ∧
      MvPolynomial.eval ![1, 1] (dasepSeqA 1) = 8 ∧
      MvPolynomial.eval ![1, 1] (dasepSeqA 2) = 44 ∧
      MvPolynomial.eval ![1, 1] (dasepSeqA 3) = 232 := by
  have h0 : MvPolynomial.eval ![1, 1] (dasepSeqA 0) = 1 := by simp
  have h1 : MvPolynomial.eval ![1, 1] (dasepSeqA 1) = 8 := by simp
  have h2 : MvPolynomial.eval ![1, 1] (dasepSeqA 2) = 44 := by
    have := eval_dasepSeqA_one_one_add_two 0; linarith
  exact ⟨h0, h1, h2, by have := eval_dasepSeqA_one_one_add_two 1; linarith⟩

/-- Initial values $(1, 6, 32, 168)$ of $b_k(1, 1)$ (OEIS A084326) for $k = 0, 1, 2, 3$. -/
theorem eval_dasepSeqB_one_one_values :
    MvPolynomial.eval ![1, 1] (dasepSeqB 0) = 1 ∧
      MvPolynomial.eval ![1, 1] (dasepSeqB 1) = 6 ∧
      MvPolynomial.eval ![1, 1] (dasepSeqB 2) = 32 ∧
      MvPolynomial.eval ![1, 1] (dasepSeqB 3) = 168 := by
  have h0 : MvPolynomial.eval ![1, 1] (dasepSeqB 0) = 1 := by simp
  have h1 : MvPolynomial.eval ![1, 1] (dasepSeqB 1) = 6 := by simp
  have h2 : MvPolynomial.eval ![1, 1] (dasepSeqB 2) = 32 := by
    have := eval_dasepSeqB_one_one_add_two 0; linarith
  exact ⟨h0, h1, h2, by have := eval_dasepSeqB_one_one_add_two 1; linarith⟩

/-- Evaluating $b_k(u, t)$ over $\mathbb{R}$ at `dasepBasePt` $= (1/2, 1/2)$ is strictly positive
for all $k \ge 0$. -/
theorem eval_dasepSeqB_basePt_pos (k : ℕ) :
    0 < MvPolynomial.eval dasepBasePt ((dasepSeqB k).map (algebraMap ℤ ℝ)) := by
  refine (rec_seq_pos (u := dasepBasePt 0) (t := dasepBasePt 1)
    (seq := fun n ↦ MvPolynomial.eval dasepBasePt ((dasepSeqB n).map (algebraMap ℤ ℝ)))
    (by simp [dasepBasePt_apply]; norm_num) (by simp [dasepBasePt_apply]; norm_num)
    (by simp) ?_ (fun n ↦ ?_) k).1
  · simp only [dasepSeqB_one, dasepSeqB_zero, map_add, map_mul, map_ofNat, map_one,
      map_real_dasepUℤ, map_real_dasepTℤ, MvPolynomial.eval_X, dasepBasePt_apply]; norm_num
  · simp only [dasepSeqB_add_two, map_sub, map_mul, map_pow, map_add, map_ofNat, map_one,
      map_real_dasepUℤ, map_real_dasepTℤ, MvPolynomial.eval_X]

/-- Evaluating $a_k(u, t)$ over $\mathbb{R}$ at `dasepBasePt` $= (1/2, 1/2)$ is strictly positive
for all $k \ge 0$. -/
theorem eval_dasepSeqA_basePt_pos (k : ℕ) :
    0 < MvPolynomial.eval dasepBasePt ((dasepSeqA k).map (algebraMap ℤ ℝ)) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [dasepSeqA_succ_eq_dasepSeqB]
    simp only [map_add, map_mul, map_one, map_real_dasepTℤ, MvPolynomial.eval_X,
      dasepBasePt_apply]
    exact add_pos (eval_dasepSeqB_basePt_pos (m + 1))
      (mul_pos (by norm_num) (eval_dasepSeqB_basePt_pos m))

end Evaluations

/-! ### 3. Graph matchings on $C_{2k+1}$ and $L_{2k+1}$ -/

section GraphMatchings

open SimpleGraph

/-- Every matching $M$ in a finite simple graph $G$ on $V$ covers $2 |M|$ distinct vertices, so
$2 |M| \le |V|$. -/
theorem two_mul_card_le_of_mem_matchingFinsets {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : M ∈ G.matchingFinsets) :
    2 * M.card ≤ Fintype.card V := by
  classical
  rw [mem_matchingFinsets, isMatchingSet_iff] at hM
  let verts : Sym2 V → Finset V := fun e ↦ Finset.univ.filter (· ∈ e)
  have hcard : ∀ e ∈ M, (verts e).card = 2 := fun e he ↦ by
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hM.1 he)
    induction e with | h a b =>
    rw [show verts s(a, b) = {a, b} by ext v; simp [verts],
      Finset.card_pair fun h ↦ hnd (by subst h; simp)]
  have hpwd : (M : Set (Sym2 V)).PairwiseDisjoint verts := fun e₁ he₁ e₂ he₂ hne ↦ by
    change Disjoint (verts e₁) (verts e₂); rw [Finset.disjoint_left]; intro v hv₁ hv₂
    simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact Set.disjoint_left.mp (hM.2 he₁ he₂ hne) hv₁ hv₂
  calc
    2 * M.card = ∑ _e ∈ M, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ M, (verts e).card := Finset.sum_congr rfl fun e he ↦ (hcard e he).symm
    _ = (M.biUnion verts).card := (Finset.card_biUnion hpwd).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Every matching $M$ in a simple graph on $2k + 1$ vertices has cardinality $|M| \le k$,
preventing natural-number truncation in the exponent $k - |M|$. -/
theorem card_le_of_mem_matchingFinsets_odd {k : ℕ} {G : SimpleGraph (Fin (2 * k + 1))}
    {M : Finset (Sym2 (Fin (2 * k + 1)))} (hM : M ∈ G.matchingFinsets) :
    M.card ≤ k := by
  have h := two_mul_card_le_of_mem_matchingFinsets hM; rw [Fintype.card_fin] at h; omega

/-- Bivariate matching weight sum $\sum_{M} (t + 1)^{|M|} (u + 1)^{k - |M|}$ over all matchings
$M$ of a simple graph $G$ on $2k + 1$ vertices (where $|M| \le k$ holds for every $M$). -/
noncomputable def oddGraphMatchingWeightSum (k : ℕ) (G : SimpleGraph (Fin (2 * k + 1))) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ M ∈ G.matchingFinsets, (dasepTℤ + 1) ^ M.card * (dasepUℤ + 1) ^ (k - M.card)

lemma oddGraphMatchingWeightSum_def (k : ℕ) (G : SimpleGraph (Fin (2 * k + 1))) :
    oddGraphMatchingWeightSum k G =
      ∑ M ∈ G.matchingFinsets, (dasepTℤ + 1) ^ M.card * (dasepUℤ + 1) ^ (k - M.card) := by
  rw [oddGraphMatchingWeightSum]

private lemma matchingFinsets_of_card_le_one {V : Type*} [Fintype V] (hV : Fintype.card V ≤ 1)
    (G : SimpleGraph V) : G.matchingFinsets = {∅} := by
  ext M; simp only [Finset.mem_singleton]
  refine ⟨fun hM ↦ Finset.card_eq_zero.mp ?_, fun h ↦ h ▸ empty_mem_matchingFinsets G⟩
  have h2 := two_mul_card_le_of_mem_matchingFinsets hM; omega

@[simp, grind =]
lemma oddGraphMatchingWeightSum_zero (G : SimpleGraph (Fin 1)) :
    oddGraphMatchingWeightSum 0 G = 1 := by
  rw [oddGraphMatchingWeightSum_def, matchingFinsets_of_card_le_one (by simp)]; simp

private lemma disjoint_sym2Map_iff {V W : Type*} (ι : W ↪ V) (x y : Sym2 W) :
    Disjoint (ι.sym2Map x : Set V) (ι.sym2Map y : Set V) ↔ Disjoint (x : Set W) (y : Set W) := by
  induction x with | h a b =>
  induction y with | h c d =>
  simp [Function.Embedding.sym2Map_apply, Set.disjoint_left, or_imp, forall_and,
    ι.injective.eq_iff]

private lemma isMatchingSet_map_sym2_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ι : W ↪ V) (hrel : ∀ a b : W, G.Adj (ι a) (ι b) ↔ H.Adj a b) (N : Finset (Sym2 W)) :
    G.IsMatchingSet ((N.map ι.sym2Map : Finset (Sym2 V)) : Set (Sym2 V)) ↔
      H.IsMatchingSet (N : Set (Sym2 W)) := by
  simp only [isMatchingSet_iff, Finset.coe_map]
  refine and_congr ⟨fun hsub x hx ↦ ?_, ?_⟩ ⟨fun hp x hx y hy hne ↦ ?_, ?_⟩
  · induction x with | h a b =>
    simpa [hrel] using hsub (⟨s(a, b), hx, rfl⟩ : ι.sym2Map s(a, b) ∈ ι.sym2Map '' (N : Set _))
  · rintro hsub _ ⟨x, hx, rfl⟩; induction x with | h a b => simpa [hrel] using hsub hx
  · exact (disjoint_sym2Map_iff ι x y).mp
      (hp ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ fun h ↦ hne (ι.sym2Map.injective h))
  · rintro hp _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (disjoint_sym2Map_iff ι x y).mpr (hp hx hy fun h ↦ hne (congrArg ι.sym2Map h))

private lemma exists_finset_map_sym2 {V W : Type*} [Finite W] (ι : W ↪ V) {P : V → Prop}
    (hrange : ∀ v : V, P v ↔ ∃ w : W, ι w = v) {M : Finset (Sym2 V)}
    (hM : ∀ e ∈ M, ∀ v ∈ e, P v) : ∃ N : Finset (Sym2 W), N.map ι.sym2Map = M := by
  classical
  let _ := Fintype.ofFinite W
  refine ⟨Finset.univ.filter (fun x : Sym2 W ↦ ι.sym2Map x ∈ M), ?_⟩
  ext e; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun he ↦ ?_⟩
  induction e with | h a b =>
  obtain ⟨wa, hwa⟩ := (hrange a).mp (hM s(a, b) he a (by simp))
  obtain ⟨wb, hwb⟩ := (hrange b).mp (hM s(a, b) he b (by simp))
  exact ⟨s(wa, wb), by simpa [hwa, hwb] using he, by simp [hwa, hwb]⟩

private lemma sum_matchingFinsets_isolated {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {v₀ : V} (hiso : ∀ v : V, ¬ G.Adj v v₀)
    (ι : W ↪ V) (hrange : ∀ v : V, v ≠ v₀ ↔ ∃ w : W, ι w = v)
    (hrel : ∀ a b : W, G.Adj (ι a) (ι b) ↔ H.Adj a b)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ M ∈ G.matchingFinsets, f M.card = ∑ N ∈ H.matchingFinsets, f N.card := by
  symm
  refine Finset.sum_nbij (fun N : Finset (Sym2 W) ↦ N.map ι.sym2Map) ?_ ?_ ?_ fun N _ ↦ by
    rw [Finset.card_map]
  · intro N hN; rw [mem_matchingFinsets] at hN ⊢
    exact (isMatchingSet_map_sym2_iff ι hrel N).mpr hN
  · exact fun _ _ _ _ heq ↦ Finset.map_injective ι.sym2Map heq
  · intro M hM; rw [Set.mem_image]
    have hM' := (mem_matchingFinsets G M).mp hM
    have hP : ∀ e ∈ M, ∀ v ∈ e, v ≠ v₀ := fun e he v hv hvv₀ ↦ by
      subst hvv₀; induction e with | h a b =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hiso b (hM'.1 he).symm
      · exact hiso a (hM'.1 he)
    obtain ⟨N, rfl⟩ := exists_finset_map_sym2 ι hrange hP
    exact ⟨N, (mem_matchingFinsets H N).mpr ((isMatchingSet_map_sym2_iff ι hrel N).mp hM'), rfl⟩

private lemma sum_matchingFinsets_split_edge {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u₀ v₀ : V} (hadj : G.Adj u₀ v₀)
    (ι : W ↪ V) (hrange : ∀ v : V, v ≠ u₀ ∧ v ≠ v₀ ↔ ∃ w : W, ι w = v)
    (hrel : ∀ a b : W, G.Adj (ι a) (ι b) ↔ H.Adj a b)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ M ∈ G.matchingFinsets, f M.card =
      (∑ M ∈ (G.deleteEdges {s(u₀, v₀)}).matchingFinsets, f M.card) +
        ∑ N ∈ H.matchingFinsets, f (N.card + 1) := by
  classical
  let e₀ : Sym2 V := s(u₀, v₀)
  rw [← Finset.sum_filter_add_sum_filter_not G.matchingFinsets (fun M ↦ e₀ ∈ M), add_comm]
  congr 1
  · congr 1; ext M
    simp only [Finset.mem_filter, mem_matchingFinsets, isMatchingSet_iff, edgeSet_deleteEdges,
      Set.subset_sdiff, Set.disjoint_singleton_right]; tauto
  · have hdisj_img : ∀ x : Sym2 W, Disjoint (e₀ : Set V) (ι.sym2Map x : Set V) := fun x ↦ by
      induction x with | h a b =>
      have ha := (hrange (ι a)).mpr ⟨a, rfl⟩; have hb := (hrange (ι b)).mpr ⟨b, rfl⟩
      simp [e₀, Function.Embedding.sym2Map_apply, Set.disjoint_left, or_imp, forall_and,
        ha.1.symm, ha.2.symm, hb.1.symm, hb.2.symm]
    have hnotMem : ∀ N : Finset (Sym2 W), e₀ ∉ N.map ι.sym2Map := by
      rintro N he₀; obtain ⟨x, _, hx⟩ := Finset.mem_map.mp he₀
      have hu1 : u₀ ∈ (e₀ : Set V) := by simp [e₀]
      exact Set.disjoint_left.mp (hdisj_img x) hu1 (by rw [hx]; exact hu1)
    symm
    refine Finset.sum_nbij (fun N : Finset (Sym2 W) ↦ insert e₀ (N.map ι.sym2Map)) ?_ ?_ ?_
      fun N _ ↦ by rw [Finset.card_insert_of_notMem (hnotMem N), Finset.card_map]
    · intro N hN; simp only [mem_matchingFinsets] at hN
      simp only [Finset.mem_filter, mem_matchingFinsets]
      refine ⟨?_, Finset.mem_insert_self e₀ _⟩
      have hN' := (isMatchingSet_map_sym2_iff ι hrel N).mpr hN
      rw [isMatchingSet_iff, Finset.coe_insert]
      refine ⟨Set.insert_subset hadj hN'.1, hN'.2.insert fun e he _ ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he; exact ⟨hdisj_img x, (hdisj_img x).symm⟩
    · intro N₁ _ N₂ _ heq
      have herase := congrArg (·.erase e₀) heq
      rw [Finset.erase_insert (hnotMem N₁), Finset.erase_insert (hnotMem N₂)] at herase
      exact Finset.map_injective ι.sym2Map herase
    · intro M hM; simp only [Finset.mem_coe, Finset.mem_filter, mem_matchingFinsets] at hM
      rw [Set.mem_image]
      let M' := M.erase e₀
      have hM'_match : G.IsMatchingSet (M' : Set (Sym2 V)) :=
        hM.1.mono (Finset.coe_subset.mpr (Finset.erase_subset e₀ M))
      have hP : ∀ e ∈ M', ∀ v ∈ e, v ≠ u₀ ∧ v ≠ v₀ := fun e he v hv ↦ by
        have hd := Set.disjoint_left.mp
          (hM.1.2 (Finset.mem_of_mem_erase he) hM.2 (Finset.ne_of_mem_erase he)) hv
        exact ⟨fun h ↦ hd (h ▸ by simp [e₀]), fun h ↦ hd (h ▸ by simp [e₀])⟩
      obtain ⟨N, hN_eq⟩ := exists_finset_map_sym2 ι hrange hP
      refine ⟨N, ?_, by rw [hN_eq, Finset.insert_erase hM.2]⟩
      simp only [Finset.mem_coe, mem_matchingFinsets]
      exact (isMatchingSet_map_sym2_iff ι hrel N).mp (hN_eq.symm ▸ hM'_match)

private lemma sum_matchingFinsets_pathGraph_add_two {R : Type*} [AddCommMonoid R] (m : ℕ)
    (f : ℕ → R) :
    ∑ M ∈ (pathGraph (m + 2)).matchingFinsets, f M.card =
      (∑ M ∈ (pathGraph (m + 1)).matchingFinsets, f M.card) +
        ∑ M ∈ (pathGraph m).matchingFinsets, f (M.card + 1) := by
  let u₀ : Fin (m + 2) := ⟨m, by omega⟩
  let v₀ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hadj : (pathGraph (m + 2)).Adj u₀ v₀ := by simp [pathGraph_adj, u₀, v₀]
  let ι₂ : Fin m ↪ Fin (m + 2) := Fin.castLEEmb (by omega)
  have hr₂ : ∀ v : Fin (m + 2), v ≠ u₀ ∧ v ≠ v₀ ↔ ∃ w : Fin m, ι₂ w = v := fun v ↦ by
    refine ⟨fun hv ↦ ⟨⟨v.val, ?_⟩, rfl⟩, ?_⟩
    · have := v.isLt; have : v.val ≠ m := fun h ↦ hv.1 (Fin.ext h)
      have : v.val ≠ m + 1 := fun h ↦ hv.2 (Fin.ext h); omega
    · rintro ⟨w, rfl⟩; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg Fin.val h; simp [ι₂, u₀] at this; omega
      · have := congrArg Fin.val h; simp [ι₂, v₀] at this; omega
  rw [sum_matchingFinsets_split_edge (H := pathGraph m) hadj ι₂ hr₂
    (fun a b ↦ by simp [pathGraph_adj, ι₂])]
  congr 1
  refine sum_matchingFinsets_isolated (v₀ := v₀) ?_ Fin.castSuccEmb ?_ ?_ f
  · intro v hv; rw [deleteEdges_adj, pathGraph_adj] at hv
    rcases hv with ⟨h1 | h2, hne⟩
    · exact hne (by simp [show v = u₀ from Fin.ext (by dsimp [u₀, v₀] at h1 ⊢; omega)])
    · dsimp [v₀] at h2; omega
  · intro v; refine ⟨fun hv ↦ ⟨⟨v.val, ?_⟩, rfl⟩, ?_⟩
    · have := v.isLt; have : v.val ≠ m + 1 := fun h ↦ hv (Fin.ext h); omega
    · rintro ⟨w, rfl⟩ h; have := congrArg Fin.val h; simp [v₀] at this; omega
  · intro a b; rw [deleteEdges_adj, pathGraph_adj, pathGraph_adj]
    simp only [Fin.coe_castSuccEmb, Fin.val_castSucc, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rintro (⟨_, h2⟩ | ⟨h2, _⟩) <;> { have := congrArg Fin.val h2; dsimp [v₀] at this; omega }

private lemma fin_sub_val_eq_one_iff {m : ℕ} (a b : Fin (m + 3)) :
    (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = m + 2) := by
  have := a.isLt; have := b.isLt
  by_cases h : b ≤ a
  · rw [Fin.sub_val_of_le h]; omega
  · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)]; omega

private lemma cycleGraph_delete_wrap_eq_pathGraph (m : ℕ) :
    (cycleGraph (m + 3)).deleteEdges {s(0, Fin.last (m + 2))} = pathGraph (m + 3) := by
  ext a b
  rw [deleteEdges_adj, cycleGraph_adj', pathGraph_adj, fin_sub_val_eq_one_iff,
    fin_sub_val_eq_one_iff]
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega

private lemma sum_matchingFinsets_cycleGraph_add_three {R : Type*} [AddCommMonoid R] (m : ℕ)
    (f : ℕ → R) :
    ∑ M ∈ (cycleGraph (m + 3)).matchingFinsets, f M.card =
      (∑ M ∈ (pathGraph (m + 3)).matchingFinsets, f M.card) +
        ∑ M ∈ (pathGraph (m + 1)).matchingFinsets, f (M.card + 1) := by
  have hadj : (cycleGraph (m + 3)).Adj 0 (Fin.last (m + 2)) := by simp [cycleGraph_adj]
  let ι : Fin (m + 1) ↪ Fin (m + 3) := Fin.castSuccEmb.trans (Fin.succEmb (m + 2))
  have hι : ∀ w : Fin (m + 1), (ι w).val = w.val + 1 := fun _ ↦ rfl
  rw [sum_matchingFinsets_split_edge (H := pathGraph (m + 1)) hadj ι ?_ ?_,
    cycleGraph_delete_wrap_eq_pathGraph]
  · intro v; refine ⟨fun hv ↦ ?_, ?_⟩
    · have := v.isLt; have : v.val ≠ 0 := fun h ↦ hv.1 (Fin.ext h)
      have : v.val ≠ m + 2 := fun h ↦ hv.2 (Fin.ext h)
      exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by rw [hι]; dsimp; omega)⟩
    · rintro ⟨w, rfl⟩; have := w.isLt
      refine ⟨fun h ↦ by have := congrArg Fin.val h; rw [hι, Fin.val_zero] at this; omega,
        fun h ↦ by have := congrArg Fin.val h; rw [hι, Fin.val_last] at this; omega⟩
  · intro a b
    rw [cycleGraph_adj', pathGraph_adj, fin_sub_val_eq_one_iff, fin_sub_val_eq_one_iff, hι, hι]
    have := a.isLt; have := b.isLt; omega

/-- Matching weight sum on the $3$-vertex path graph $L_3$:
$\sum_{M \in \mathcal{M}(L_3)} (t + 1)^{|M|} (u + 1)^{1 - |M|} = u + 2t + 3$. -/
theorem oddGraphMatchingWeightSum_pathGraph_one :
    oddGraphMatchingWeightSum 1 (SimpleGraph.pathGraph 3) = dasepUℤ + 2 * dasepTℤ + 3 := by
  rw [oddGraphMatchingWeightSum_def,
    sum_matchingFinsets_pathGraph_add_two 1 (fun c ↦ (dasepTℤ + 1) ^ c * (dasepUℤ + 1) ^ (1 - c)),
    sum_matchingFinsets_pathGraph_add_two 0 (fun c ↦ (dasepTℤ + 1) ^ c * (dasepUℤ + 1) ^ (1 - c)),
    matchingFinsets_of_card_le_one (by simp), matchingFinsets_of_card_le_one (by simp)]
  simp only [Finset.sum_singleton, Finset.card_empty]; ring

/-- Matching weight sum on the $3$-vertex cycle graph $C_3$:
$\sum_{M \in \mathcal{M}(C_3)} (t + 1)^{|M|} (u + 1)^{1 - |M|} = u + 3t + 4$. -/
theorem oddGraphMatchingWeightSum_cycleGraph_one :
    oddGraphMatchingWeightSum 1 (SimpleGraph.cycleGraph 3) = dasepUℤ + 3 * dasepTℤ + 4 := by
  have h1 := oddGraphMatchingWeightSum_pathGraph_one
  rw [oddGraphMatchingWeightSum_def] at h1 ⊢
  rw [sum_matchingFinsets_cycleGraph_add_three 0
      (fun c ↦ (dasepTℤ + 1) ^ c * (dasepUℤ + 1) ^ (1 - c)), h1,
    matchingFinsets_of_card_le_one (by simp)]
  simp only [Finset.sum_singleton, Finset.card_empty]; ring

/-- Second-order homogeneous recurrence for matching weight sums on odd path graphs $L_{2k+1}$. -/
theorem oddGraphMatchingWeightSum_pathGraph_add_two (k : ℕ) :
    oddGraphMatchingWeightSum (k + 2) (SimpleGraph.pathGraph (2 * (k + 2) + 1)) =
      (dasepUℤ + 2 * dasepTℤ + 3) *
          oddGraphMatchingWeightSum (k + 1) (SimpleGraph.pathGraph (2 * (k + 1) + 1)) -
        (dasepTℤ + 1) ^ 2 *
          oddGraphMatchingWeightSum k (SimpleGraph.pathGraph (2 * k + 1)) := by
  let wt (m c : ℕ) : MvPolynomial (Fin 2) ℤ := (dasepTℤ + 1) ^ c * (dasepUℤ + 1) ^ (m - c)
  have hwt_succ (m c : ℕ) : wt (m + 1) (c + 1) = (dasepTℤ + 1) * wt m c := by
    simp only [wt, Nat.succ_sub_succ_eq_sub, pow_succ']; ring
  have hwt_u {m c : ℕ} (hc : c ≤ m) : wt (m + 1) c = (dasepUℤ + 1) * wt m c := by
    simp only [wt, show m + 1 - c = m - c + 1 by omega, pow_succ']; ring
  have hstep1 : oddGraphMatchingWeightSum (k + 1) (pathGraph (2 * (k + 1) + 1)) =
      (∑ M ∈ (pathGraph (2 * k + 2)).matchingFinsets, wt (k + 1) M.card) +
        (dasepTℤ + 1) * oddGraphMatchingWeightSum k (pathGraph (2 * k + 1)) := by
    rw [oddGraphMatchingWeightSum_def, oddGraphMatchingWeightSum_def,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      sum_matchingFinsets_pathGraph_add_two (2 * k + 1) (wt (k + 1))]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ ↦ hwt_succ k M.card
  have hstep2 : ∑ M ∈ (pathGraph (2 * k + 4)).matchingFinsets, wt (k + 2) M.card =
      (dasepUℤ + 1) * oddGraphMatchingWeightSum (k + 1) (pathGraph (2 * (k + 1) + 1)) +
        (dasepTℤ + 1) * ∑ M ∈ (pathGraph (2 * k + 2)).matchingFinsets, wt (k + 1) M.card := by
    rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega,
      sum_matchingFinsets_pathGraph_add_two (2 * k + 2) (wt (k + 2)),
      show (2 * k + 2) + 1 = 2 * (k + 1) + 1 by omega, oddGraphMatchingWeightSum_def]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun M hM ↦ hwt_u (card_le_of_mem_matchingFinsets_odd hM)
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ ↦ hwt_succ (k + 1) M.card
  have hstep3 : oddGraphMatchingWeightSum (k + 2) (pathGraph (2 * (k + 2) + 1)) =
      (∑ M ∈ (pathGraph (2 * k + 4)).matchingFinsets, wt (k + 2) M.card) +
        (dasepTℤ + 1) * oddGraphMatchingWeightSum (k + 1) (pathGraph (2 * (k + 1) + 1)) := by
    rw [oddGraphMatchingWeightSum_def, oddGraphMatchingWeightSum_def,
      show 2 * (k + 2) + 1 = (2 * k + 3) + 2 by omega,
      sum_matchingFinsets_pathGraph_add_two (2 * k + 3) (wt (k + 2)),
      show (2 * k + 3) + 1 = 2 * k + 4 by omega, show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ ↦ hwt_succ (k + 1) M.card
  rw [hstep3, hstep2]; linear_combination -(dasepTℤ + 1) * hstep1

/-- Deleting the wrap-around edge of $C_{2(k+1)+1}$ decomposes its matching weight sum into the
matching weight sums of $L_{2(k+1)+1}$ and $L_{2k+1}$. -/
theorem oddGraphMatchingWeightSum_cycleGraph_succ (k : ℕ) :
    oddGraphMatchingWeightSum (k + 1) (SimpleGraph.cycleGraph (2 * (k + 1) + 1)) =
      oddGraphMatchingWeightSum (k + 1) (SimpleGraph.pathGraph (2 * (k + 1) + 1)) +
        (dasepTℤ + 1) * oddGraphMatchingWeightSum k (SimpleGraph.pathGraph (2 * k + 1)) := by
  rw [oddGraphMatchingWeightSum_def, oddGraphMatchingWeightSum_def, oddGraphMatchingWeightSum_def,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
    sum_matchingFinsets_cycleGraph_add_three (2 * k)
      (fun c ↦ (dasepTℤ + 1) ^ c * (dasepUℤ + 1) ^ (k + 1 - c))]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_; rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring

/-- Combinatorial identity $b_k = \sum_{M} (t + 1)^{|M|} (u + 1)^{k - |M|}$ equating `dasepSeqB k`
with the matching weight sum on the odd path graph $L_{2k+1}$. -/
theorem dasepSeqB_eq_pathGraph_matchingSum (k : ℕ) :
    dasepSeqB k =
      ∑ M ∈ (SimpleGraph.pathGraph (2 * k + 1)).matchingFinsets,
        (dasepTℤ + 1) ^ M.card * (dasepUℤ + 1) ^ (k - M.card) := by
  rw [← oddGraphMatchingWeightSum_def]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [dasepSeqB_one, oddGraphMatchingWeightSum_pathGraph_one]
  | more m ih0 ih1 =>
    rw [dasepSeqB_add_two, ih0, ih1, oddGraphMatchingWeightSum_pathGraph_add_two]

/-- Combinatorial identity $a_k = \sum_{M} (t + 1)^{|M|} (u + 1)^{k - |M|}$ equating `dasepSeqA k`
with the matching weight sum on the odd cycle graph $C_{2k+1}$. -/
theorem dasepSeqA_eq_cycleGraph_matchingSum (k : ℕ) :
    dasepSeqA k =
      ∑ M ∈ (SimpleGraph.cycleGraph (2 * k + 1)).matchingFinsets,
        (dasepTℤ + 1) ^ M.card * (dasepUℤ + 1) ^ (k - M.card) := by
  rw [← oddGraphMatchingWeightSum_def]
  cases k with
  | zero => simp
  | succ m =>
    rw [dasepSeqA_succ_eq_dasepSeqB, oddGraphMatchingWeightSum_cycleGraph_succ,
      dasepSeqB_eq_pathGraph_matchingSum, dasepSeqB_eq_pathGraph_matchingSum,
      oddGraphMatchingWeightSum_def, oddGraphMatchingWeightSum_def]

/-- Second-order homogeneous recurrence for matching weight sums on odd cycle graphs. -/
theorem oddGraphMatchingWeightSum_cycleGraph_add_two (k : ℕ) :
    oddGraphMatchingWeightSum (k + 2) (SimpleGraph.cycleGraph (2 * (k + 2) + 1)) =
      (dasepUℤ + 2 * dasepTℤ + 3) *
          oddGraphMatchingWeightSum (k + 1) (SimpleGraph.cycleGraph (2 * (k + 1) + 1)) -
        (dasepTℤ + 1) ^ 2 *
          oddGraphMatchingWeightSum k (SimpleGraph.cycleGraph (2 * k + 1)) := by
  simp only [oddGraphMatchingWeightSum_def, ← dasepSeqA_eq_cycleGraph_matchingSum,
    dasepSeqA_add_two]

private lemma eval_one_one_oddGraphMatchingWeightSum {k : ℕ} (G : SimpleGraph (Fin (2 * k + 1))) :
    MvPolynomial.eval ![1, 1] (oddGraphMatchingWeightSum k G) = 2 ^ k * (G.hosoyaIndex : ℤ) := by
  rw [oddGraphMatchingWeightSum_def, hosoyaIndex_def, map_sum]
  have hterm : ∀ M ∈ G.matchingFinsets,
      MvPolynomial.eval ![1, 1] ((dasepTℤ + 1) ^ M.card * (dasepUℤ + 1) ^ (k - M.card)) =
        (2 : ℤ) ^ k := fun M hM ↦ by
    have hle := card_le_of_mem_matchingFinsets_odd hM
    simp only [map_mul, map_pow, map_add, map_one, eval_dasepTℤ, eval_dasepUℤ,
      Matrix.cons_val_zero, Matrix.cons_val_one, show (1 + 1 : ℤ) = 2 by norm_num, ← pow_add,
      Nat.add_sub_of_le hle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Specialization of $a_k(1, 1)$ (OEIS A082762) as $2^k$ times the Hosoya index of $C_{2k+1}$. -/
theorem eval_dasepSeqA_one_one_eq_hosoyaIndex (k : ℕ) :
    MvPolynomial.eval ![1, 1] (dasepSeqA k) =
      2 ^ k * ((SimpleGraph.cycleGraph (2 * k + 1)).hosoyaIndex : ℤ) := by
  rw [dasepSeqA_eq_cycleGraph_matchingSum, ← oddGraphMatchingWeightSum_def,
    eval_one_one_oddGraphMatchingWeightSum]

/-- Specialization of $b_k(1, 1)$ (OEIS A084326) as $2^k$ times the Hosoya index of $L_{2k+1}$. -/
theorem eval_dasepSeqB_one_one_eq_hosoyaIndex (k : ℕ) :
    MvPolynomial.eval ![1, 1] (dasepSeqB k) =
      2 ^ k * ((SimpleGraph.pathGraph (2 * k + 1)).hosoyaIndex : ℤ) := by
  rw [dasepSeqB_eq_pathGraph_matchingSum, ← oddGraphMatchingWeightSum_def,
    eval_one_one_oddGraphMatchingWeightSum]

end GraphMatchings

end Papers.arxiv_2312_09427
