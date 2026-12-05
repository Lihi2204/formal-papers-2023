module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuuho Tanaka, "On the average hitting times
   of Cay($Z_N,\{+1,+2\}$)", arXiv:2304.02526v2, https://arxiv.org/abs/2304.02526v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2304_02526.MainTheorem

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Checks (`arXiv:2304.02526`)

Compiling counterexamples on genuine canonical carriers for the four discrepancies documented in
`Papers/arxiv-2304.02526/README.md` (`## Formalization Notes`), together with concrete sanity and
joint standing-hypothesis non-vacuity checks on the main theorems.

## Main declarations

* `Papers.«arxiv-2304.02526».paperAltSum`, `lemma_lj3_counterexample_one`,
  `lemma_lj3_counterexample_two`, `lemma_lj3_counterexample_three`, `lemma_lj3_ne_paper_all_pos`:
  disproofs of `main.tex` line 176 (`\label{lj3}`) for all $n \ge 1$.
* `Papers.«arxiv-2304.02526».paperCayley12Time`, `theorem_3_2_counterexample_N3_l1`,
  `theorem_3_2_counterexample_N4_l1`, `theorem_3_2_ne_paper_all`,
  `theorem_3_2_agrees_at_N_sub_one`: disproofs of `main.tex` lines 414-420 for all $N \ge 3$ and
  $1 \le l \le N - 2$, and verification of agreement at $l = N - 1$.
* `Papers.«arxiv-2304.02526».cayley12LeftDist`, `isProbDist_cayley12LeftDist`,
  `cayley12LeftNegIso`, `cayley12LeftKernel`, `cayley12LeftKernel_apply_singleton`,
  `lintegral_cayley12LeftKernel`, `cayley12LeftKernel_meanHittingTime_eq`,
  `cayley12LeftKernel_counterexample_N4_l1`: discrepancy between the `g = s + h` definition in
  `main.tex` line 111 and the forward `+1, +2` walk used in Section 3, realized via
  `Digraph.randomWalkKernel` on `cayley12LeftDigraph`.
* `Papers.«arxiv-2304.02526».paperLiteralLaplacian`, `paperLiteralH2`,
  `paperLiteralH2_mul_SMat_ne_one`: failure of `H_2 S_2 = I_1` under the literal
  `deg(i)` diagonal in `main.tex` lines 214-218 due to the self-loop at $N = 2$.
* `Papers.«arxiv-2304.02526».doi_undirCayley12_sanity_N5_l2`, `cayley12Kernel_sanity_N4`,
  `HMat_SMat_sanity_N4`, `standing_hypotheses_nonempty`: concrete intended-domain non-vacuity and
  joint standing-hypothesis checks.

## Source correspondence

* `main.tex` (`arXiv:2304.02526`):
  * Line 111 vs. lines 225-227: `cayley12LeftDist`, `cayley12LeftNegIso`, `cayley12LeftKernel`,
    `cayley12LeftKernel_meanHittingTime_eq`, `cayley12LeftKernel_counterexample_N4_l1`.
  * Theorem 1.1, `\label{main}` (lines 134-140): `doi_undirCayley12_sanity_N5_l2`.
  * Lemma 2.1, eq. `\label{lj3}` (line 176): `paperAltSum`, `lemma_lj3_counterexample_one`,
    `lemma_lj3_counterexample_two`, `lemma_lj3_counterexample_three`, `lemma_lj3_ne_paper_all_pos`.
  * Lines 214-218 & Theorem 3.1 (lines 242-252): `paperLiteralLaplacian`, `paperLiteralH2`,
    `paperLiteralH2_mul_SMat_ne_one`, `HMat_SMat_sanity_N4`.
  * Theorem 3.2 (lines 414-420): `paperCayley12Time`, `theorem_3_2_counterexample_N3_l1`,
    `theorem_3_2_counterexample_N4_l1`, `theorem_3_2_ne_paper_all`,
    `theorem_3_2_agrees_at_N_sub_one`, `cayley12Kernel_sanity_N4`.

## Formalization Notes

* Formalizes compiling counterexamples on genuine canonical carriers for the four statement
  discrepancies documented in `Papers/arxiv-2304.02526/README.md` (`## Formalization Notes`;
  `main.tex` lines 111, 176, 214-218, and 414-420).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_02526

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators ENNReal

/-! ### Helper monotonicity and evaluation bounds on Jacobsthal numbers -/

private lemma jacobsthal_four : jacobsthal 4 = 5 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, jacobsthal_add_two, jacobsthal_three, jacobsthal_two]

private lemma jacobsthal_mono_succ (n : ℕ) : jacobsthal n ≤ jacobsthal (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [jacobsthal_add_two]
    omega

private lemma jacobsthal_le_of_le {m n : ℕ} (h : m ≤ n) : jacobsthal m ≤ jacobsthal n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (jacobsthal_mono_succ k)

private lemma jacobsthal_five_le {n : ℕ} (hn : 4 ≤ n) : 5 ≤ jacobsthal n := by
  rw [← jacobsthal_four]
  exact jacobsthal_le_of_le hn

private lemma neg_one_pow_int_cases (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  induction k with
  | zero => left; rfl
  | succ k ih => rcases ih with hk | hk <;> simp [pow_succ, hk]

/-! ### Erratum 1: Lemma 2.1 alternating sum (`main.tex` line 176) -/

/-- The printed alternating sum expression $\frac{1}{3}(n J_{n-1} - (n - 2) J_n)$
over a field $K$. -/
def paperAltSum (K : Type*) [Field K] (n : ℕ) : K :=
  ((n : K) * (jacobsthal (n - 1) : K) - ((n : K) - 2) * (jacobsthal n : K)) / 3

/-- Definitional unfolding of `paperAltSum`. -/
lemma paperAltSum_def (K : Type*) [Field K] (n : ℕ) :
    paperAltSum K n =
      ((n : K) * (jacobsthal (n - 1) : K) - ((n : K) - 2) * (jacobsthal n : K)) / 3 := by rfl

/-- Counterexample at $n = 1$: the alternating sum equals $1$, whereas the printed formula gives
$1 / 3$. -/
theorem lemma_lj3_counterexample_one :
    ∑ j ∈ Finset.Icc 1 1, (-1 : ℝ) ^ (1 + j) * (jacobsthal j : ℝ) = 1 ∧
      paperAltSum ℝ 1 = (1 / 3 : ℝ) ∧
      ∑ j ∈ Finset.Icc 1 1, (-1 : ℝ) ^ (1 + j) * (jacobsthal j : ℝ) ≠ paperAltSum ℝ 1 := by
  rw [paperAltSum_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, jacobsthal_zero, jacobsthal_one]
  norm_num

/-- Counterexample at $n = 2$: the alternating sum equals $0$, whereas the printed formula gives
$2 / 3$. -/
theorem lemma_lj3_counterexample_two :
    ∑ j ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 + j) * (jacobsthal j : ℝ) = 0 ∧
      paperAltSum ℝ 2 = (2 / 3 : ℝ) ∧
      ∑ j ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 + j) * (jacobsthal j : ℝ) ≠ paperAltSum ℝ 2 := by
  have hsum :
      ∑ j ∈ Finset.Icc 1 2, (-1 : ℝ) ^ (2 + j) * (jacobsthal j : ℝ) = 0 := by
    rw [sum_neg_one_pow_mul_jacobsthal]
    norm_num [jacobsthal_two, jacobsthal_one]
  have hpaper : paperAltSum ℝ 2 = (2 / 3 : ℝ) := by
    rw [paperAltSum_def]
    norm_num [jacobsthal_two, jacobsthal_one]
  refine ⟨hsum, hpaper, ?_⟩
  rw [hsum, hpaper]
  norm_num

/-- Counterexample at $n = 3$: the alternating sum equals $3$, whereas the printed formula gives
$0$. -/
theorem lemma_lj3_counterexample_three :
    ∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (3 + j) * (jacobsthal j : ℝ) = 3 ∧
      paperAltSum ℝ 3 = 0 ∧
      ∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (3 + j) * (jacobsthal j : ℝ) ≠ paperAltSum ℝ 3 := by
  have hsum :
      ∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (3 + j) * (jacobsthal j : ℝ) = 3 := by
    rw [sum_neg_one_pow_mul_jacobsthal]
    norm_num [jacobsthal_three, jacobsthal_two]
  have hpaper : paperAltSum ℝ 3 = 0 := by
    rw [paperAltSum_def]
    norm_num [jacobsthal_three, jacobsthal_two]
  refine ⟨hsum, hpaper, ?_⟩
  rw [hsum, hpaper]
  norm_num

/-- Universal disproof: for every $n \ge 1$, the printed alternating sum formula disagrees with the
actual sum $\sum_{j=1}^n (-1)^{n+j} J_j$. -/
theorem lemma_lj3_ne_paper_all_pos {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n + j) * (jacobsthal j : ℝ) ≠ paperAltSum ℝ n := by
  rw [sum_neg_one_pow_mul_jacobsthal, paperAltSum_def]
  intro h
  have h1 : (n : ℝ) * (2 * (jacobsthal n : ℝ) - 3 * (jacobsthal (n - 1) : ℝ)) = 0 := by
    linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : 2 * (jacobsthal n : ℝ) = 3 * (jacobsthal (n - 1) : ℝ) := by
    have hsub := (mul_eq_zero.mp h1).resolve_left hn0
    linarith
  have hz : 2 * (jacobsthal n : ℤ) = 3 * (jacobsthal (n - 1) : ℤ) := by
    exact_mod_cast h2
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp at hz
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    have hJn := three_mul_jacobsthal_eq (R := ℤ) (m + 2)
    have hJn1 := three_mul_jacobsthal_eq (R := ℤ) (m + 1)
    rw [show m + 2 - 1 = m + 1 by omega] at hz
    have h2p : (2 : ℤ) ^ (m + 2) = 2 * (2 : ℤ) ^ (m + 1) := by rw [pow_succ']
    have hsgn : (-1 : ℤ) ^ (m + 2) = -(-1 : ℤ) ^ (m + 1) := by
      rw [pow_succ]
      ring
    have heq : (2 : ℤ) ^ (m + 1) = 5 * (-1 : ℤ) ^ (m + 2) := by
      linarith
    have hpow_even : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
    rcases neg_one_pow_int_cases (m + 2) with hp | hm <;> omega

/-! ### Erratum 2: Average hitting time formula (`main.tex` lines 414-420) -/

/-- The printed closed-form hitting-time expression for $\mathrm{Cay}(\mathbb{Z}_N, \{+1, +2\})$. -/
noncomputable def paperCayley12Time (N l : ℕ) : ℝ :=
  (2 * (jacobsthal (l - 1) : ℝ) *
      (3 * (l : ℝ) * (jacobsthal (N - l - 1) : ℝ) +
        2 * (l : ℝ) * (jacobsthal (N - l) : ℝ)) +
    (jacobsthal l : ℝ) *
      (((N : ℝ) + (l : ℝ) + 3) * (jacobsthal (N - l - 1) : ℝ) +
        ((N : ℝ) + 3 * (l : ℝ) + 1) * (jacobsthal (N - l) : ℝ))) /
    (3 * (jacobsthal N : ℝ))

/-- Definitional unfolding of `paperCayley12Time`. -/
lemma paperCayley12Time_def (N l : ℕ) :
    paperCayley12Time N l =
      (2 * (jacobsthal (l - 1) : ℝ) *
          (3 * (l : ℝ) * (jacobsthal (N - l - 1) : ℝ) +
            2 * (l : ℝ) * (jacobsthal (N - l) : ℝ)) +
        (jacobsthal l : ℝ) *
          (((N : ℝ) + (l : ℝ) + 3) * (jacobsthal (N - l - 1) : ℝ) +
            ((N : ℝ) + 3 * (l : ℝ) + 1) * (jacobsthal (N - l) : ℝ))) /
        (3 * (jacobsthal N : ℝ)) := by rfl

/-- Counterexample at $N = 3, l = 1$: the true mean hitting time on `cayley12Kernel 3` is $2$,
whereas the printed formula yields $14 / 9$. -/
theorem theorem_3_2_counterexample_N3_l1 :
    ((cayley12Kernel 3).meanHittingTime 0 (1 : ZMod 3)).toReal = 2 ∧
      paperCayley12Time 3 1 = (14 / 9 : ℝ) ∧
      ((cayley12Kernel 3).meanHittingTime 0 (1 : ZMod 3)).toReal ≠
        paperCayley12Time 3 1 := by
  have htrue : ((cayley12Kernel 3).meanHittingTime 0 (1 : ZMod 3)).toReal = 2 := by
    have h := cayley12Kernel_meanHittingTime_simplified_toReal (N := 3) (l := 1)
      (by omega) (by omega) (by omega)
    rw [jacobsthal_one, jacobsthal_three] at h
    simpa using h.trans (by norm_num)
  have hpaper : paperCayley12Time 3 1 = (14 / 9 : ℝ) := by
    rw [paperCayley12Time_def]
    norm_num [jacobsthal_zero, jacobsthal_one, jacobsthal_two, jacobsthal_three]
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

/-- Counterexample at $N = 4, l = 1$: the true mean hitting time on `cayley12Kernel 4` is
$14 / 5$, whereas the printed formula yields $32 / 15$. -/
theorem theorem_3_2_counterexample_N4_l1 :
    ((cayley12Kernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal = (14 / 5 : ℝ) ∧
      paperCayley12Time 4 1 = (32 / 15 : ℝ) ∧
      ((cayley12Kernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal ≠
        paperCayley12Time 4 1 := by
  have htrue : ((cayley12Kernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal = (14 / 5 : ℝ) := by
    have h := cayley12Kernel_meanHittingTime_simplified_toReal (N := 4) (l := 1)
      (by omega) (by omega) (by omega)
    rw [jacobsthal_four, jacobsthal_one] at h
    simpa using h.trans (by norm_num)
  have hpaper : paperCayley12Time 4 1 = (32 / 15 : ℝ) := by
    rw [paperCayley12Time_def, jacobsthal_four]
    norm_num [jacobsthal_zero, jacobsthal_one, jacobsthal_two, jacobsthal_three]
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

/-- Universal interior disproof: for all $N \ge 3$ and $1 \le l \le N - 2$, the printed formula
disagrees with the actual mean hitting time of `cayley12Kernel N`. -/
theorem theorem_3_2_ne_paper_all {N l : ℕ} [NeZero N] (hN : 3 ≤ N)
    (hl1 : 1 ≤ l) (hlN : l ≤ N - 2) :
    ((cayley12Kernel N).meanHittingTime 0 (l : ZMod N)).toReal ≠ paperCayley12Time N l := by
  rw [cayley12Kernel_meanHittingTime_toReal (by omega) hl1 (by omega), paperCayley12Time_def]
  intro h
  have hJN : (jacobsthal N : ℝ) ≠ 0 := by
    exact_mod_cast (jacobsthal_pos (by omega : 1 ≤ N)).ne'
  have hnum :
      4 * (l : ℝ) * (jacobsthal (l - 1) : ℝ) * (jacobsthal (N - l) : ℝ) +
          2 * (jacobsthal l : ℝ) *
            (((N : ℝ) + 2 * (l : ℝ)) * (jacobsthal (N - l - 1) : ℝ) +
              ((N : ℝ) + (l : ℝ)) * (jacobsthal (N - l) : ℝ)) =
        2 * (jacobsthal (l - 1) : ℝ) *
            (3 * (l : ℝ) * (jacobsthal (N - l - 1) : ℝ) +
              2 * (l : ℝ) * (jacobsthal (N - l) : ℝ)) +
          (jacobsthal l : ℝ) *
            (((N : ℝ) + (l : ℝ) + 3) * (jacobsthal (N - l - 1) : ℝ) +
              ((N : ℝ) + 3 * (l : ℝ) + 1) * (jacobsthal (N - l) : ℝ)) := by
    have hmul := congrArg (· * (3 * (jacobsthal N : ℝ))) h
    field_simp [hJN] at hmul
    linear_combination hmul
  have hnumZ :
      4 * (l : ℤ) * (jacobsthal (l - 1) : ℤ) * (jacobsthal (N - l) : ℤ) +
          2 * (jacobsthal l : ℤ) *
            (((N : ℤ) + 2 * (l : ℤ)) * (jacobsthal (N - l - 1) : ℤ) +
              ((N : ℤ) + (l : ℤ)) * (jacobsthal (N - l) : ℤ)) =
        2 * (jacobsthal (l - 1) : ℤ) *
            (3 * (l : ℤ) * (jacobsthal (N - l - 1) : ℤ) +
              2 * (l : ℤ) * (jacobsthal (N - l) : ℤ)) +
          (jacobsthal l : ℤ) *
            (((N : ℤ) + (l : ℤ) + 3) * (jacobsthal (N - l - 1) : ℤ) +
              ((N : ℤ) + 3 * (l : ℤ) + 1) * (jacobsthal (N - l) : ℤ)) := by
    exact_mod_cast hnum
  have hJsub := jacobsthal_add_one_sub_two_mul (R := ℤ) (l - 1)
  rw [show l - 1 + 1 = l by omega] at hJsub
  have hident :
      (((N : ℤ) - 3) * (jacobsthal l : ℤ) + 3 * (l : ℤ) * (-1 : ℤ) ^ (l - 1)) *
            (jacobsthal (N - l - 1) : ℤ) +
          ((N : ℤ) - (l : ℤ) - 1) * (jacobsthal l : ℤ) * (jacobsthal (N - l) : ℤ) = 0 := by
    linear_combination hnumZ - 3 * (l : ℤ) * (jacobsthal (N - l - 1) : ℤ) * hJsub
  have hpos1 : (1 : ℤ) ≤ (jacobsthal (N - l - 1) : ℤ) := by
    exact_mod_cast jacobsthal_pos (by omega : 1 ≤ N - l - 1)
  have hpos2 : (1 : ℤ) ≤ (jacobsthal (N - l) : ℤ) := by
    exact_mod_cast jacobsthal_pos (by omega : 1 ≤ N - l)
  have hpm := neg_one_pow_int_cases (l - 1)
  rcases eq_or_lt_of_le hl1 with rfl | hl2_lt
  · simp only [Nat.sub_self, pow_zero, mul_one, jacobsthal_one, Nat.cast_one] at hident
    nlinarith
  · have hl2 : 2 ≤ l := hl2_lt
    rcases eq_or_lt_of_le hl2 with rfl | hl3_lt
    · rw [show (2 - 1 : ℕ) = 1 by omega, pow_one, jacobsthal_two, Nat.cast_one] at hident
      have hN4 : 4 ≤ N := by omega
      rcases eq_or_lt_of_le hN4 with rfl | hN5_lt
      · simp at hident
      · have hN5 : 5 ≤ N := hN5_lt
        rcases eq_or_lt_of_le hN5 with rfl | hN6_lt
        · simp at hident
        · have hN6 : 6 ≤ N := hN6_lt
          rcases eq_or_lt_of_le hN6 with rfl | hN7_lt
          · simp at hident
          · have hmono : (jacobsthal (N - 3) : ℤ) ≤ (jacobsthal (N - 2) : ℤ) := by
              exact_mod_cast jacobsthal_le_of_le (by omega : N - 3 ≤ N - 2)
            rw [show N - 2 - 1 = N - 3 by omega] at hident hpos1
            push_cast at hident
            have h1 : (0 : ℤ) ≤
                ((N : ℤ) - 3) * ((jacobsthal (N - 2) : ℤ) - (jacobsthal (N - 3) : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            have h2 : (0 : ℤ) < (2 * (N : ℤ) - 12) * (jacobsthal (N - 3) : ℤ) :=
              mul_pos (by omega) hpos1
            linarith
    · have hl3 : 3 ≤ l := hl3_lt
      rcases eq_or_lt_of_le hl3 with rfl | hl4_lt
      · rw [show (3 - 1 : ℕ) = 2 by omega, jacobsthal_three] at hident
        norm_num at hident
        have hN5Z : (5 : ℤ) ≤ (N : ℤ) := by omega
        nlinarith
      · have hl4 : 4 ≤ l := hl4_lt
        have hl4Z : (4 : ℤ) ≤ (l : ℤ) := by omega
        have hJl5 : (5 : ℤ) ≤ (jacobsthal l : ℤ) := by
          exact_mod_cast jacobsthal_five_le hl4
        rcases eq_or_lt_of_le hlN with hNeq | hNlt
        · have hsub1 : N - l - 1 = 1 := by omega
          have hsub2 : N - l = 2 := by omega
          have hNval : (N : ℤ) = (l : ℤ) + 2 := by omega
          rw [hsub1, hsub2, hNval, jacobsthal_one, jacobsthal_two, Nat.cast_one] at hident
          have hposl : (0 : ℤ) < (l : ℤ) * ((jacobsthal l : ℤ) - 3) :=
            mul_pos (by omega) (by omega)
          rcases hpm with hp | hm
          · have hposp : (0 : ℤ) < (l : ℤ) * ((jacobsthal l : ℤ) + 3) :=
              mul_pos (by omega) (by omega)
            rw [hp] at hident
            linarith
          · rw [hm] at hident
            linarith
        · have hN3Z : (l : ℤ) + 3 ≤ (N : ℤ) := by omega
          have h5l : 5 * (l : ℤ) ≤ ((N : ℤ) - 3) * (jacobsthal l : ℤ) := by nlinarith
          have hA : (0 : ℤ) <
              ((N : ℤ) - 3) * (jacobsthal l : ℤ) + 3 * (l : ℤ) * (-1 : ℤ) ^ (l - 1) := by
            rcases hpm with hp | hm
            · rw [hp]; linarith
            · rw [hm]; linarith
          have hB : (0 : ℤ) <
              (((N : ℤ) - 3) * (jacobsthal l : ℤ) + 3 * (l : ℤ) * (-1 : ℤ) ^ (l - 1)) *
                (jacobsthal (N - l - 1) : ℤ) := mul_pos hA hpos1
          have hC : (0 : ℤ) <
              ((N : ℤ) - (l : ℤ) - 1) * (jacobsthal l : ℤ) * (jacobsthal (N - l) : ℤ) :=
            mul_pos (mul_pos (by omega) (by omega)) hpos2
          linarith

/-- At the boundary $l = N - 1$ (for $N \ge 2$), the printed formula agrees with the true mean
hitting time of `cayley12Kernel N`. -/
theorem theorem_3_2_agrees_at_N_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ((cayley12Kernel N).meanHittingTime 0 ((N - 1 : ℕ) : ZMod N)).toReal =
      paperCayley12Time N (N - 1) := by
  rw [cayley12Kernel_meanHittingTime_toReal hN (by omega) le_rfl, paperCayley12Time_def]
  have hJN : (jacobsthal N : ℝ) ≠ 0 := by
    exact_mod_cast (jacobsthal_pos (by omega : 1 ≤ N)).ne'
  rw [show N - (N - 1) - 1 = 0 by omega, show N - (N - 1) = 1 by omega,
    jacobsthal_zero, jacobsthal_one, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  push_cast
  field_simp [hJN]
  ring

/-! ### Erratum 3: Cayley graph orientation (`main.tex` line 111) -/

/-- One-step uniform weights for the reversed `g = s + h` (`h = g - s`) Cayley orientation on
`ZMod N`. -/
noncomputable def cayley12LeftDist (N : ℕ) (x y : ZMod N) : ℝ :=
  (if y = x - 1 then (1 / 2 : ℝ) else 0) + (if y = x - 2 then (1 / 2 : ℝ) else 0)

/-- Definitional unfolding of `cayley12LeftDist`. -/
lemma cayley12LeftDist_def (N : ℕ) (x y : ZMod N) :
    cayley12LeftDist N x y =
      (if y = x - 1 then (1 / 2 : ℝ) else 0) + (if y = x - 2 then (1 / 2 : ℝ) else 0) := by rfl

/-- For every `N ≥ 1` and `x : ZMod N`, `cayley12LeftDist N x` is a probability distribution via
`ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_cayley12LeftDist (N : ℕ) [NeZero N] (x : ZMod N) :
    IsProbDist (cayley12LeftDist N x) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [cayley12LeftDist_def]
    split_ifs <;> norm_num
  · simp only [cayley12LeftDist_def, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    norm_num

/-- Adjacency characterization for `cayley12LeftDigraph`. -/
theorem cayley12LeftDigraph_adj (N : ℕ) (x y : ZMod N) :
    (cayley12LeftDigraph N).Adj x y ↔ y = x - 1 ∨ y = x - 2 := by
  change (cayley12Digraph N).Adj y x ↔ _
  rw [cayley12Digraph_adj]
  constructor <;> rintro (h | h)
  · left; linear_combination -h
  · right; linear_combination -h
  · left; linear_combination -h
  · right; linear_combination -h

/-- Negation $z \mapsto -z$ as a digraph isomorphism from `cayley12LeftDigraph N` to
`cayley12Digraph N`. -/
def cayley12LeftNegIso (N : ℕ) : (cayley12LeftDigraph N).Iso (cayley12Digraph N) where
  toFun z := -z
  invFun z := -z
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' {x y} := by
    change (cayley12Digraph N).Adj (-x) (-y) ↔ (cayley12Digraph N).Adj y x
    rw [cayley12Digraph_adj, cayley12Digraph_adj]
    constructor <;> rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
    · left; linear_combination h
    · right; linear_combination h

/-- Evaluation of `cayley12LeftNegIso`. -/
@[simp]
theorem cayley12LeftNegIso_apply (N : ℕ) (z : ZMod N) :
    cayley12LeftNegIso N z = -z := by rfl

/-- For $N \ge 2$, every vertex in `cayley12LeftDigraph N` has out-degree $2$. -/
theorem cayley12LeftDigraph_outDegree {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : ZMod N) :
    (cayley12LeftDigraph N).outDegree x = 2 := by
  rw [← (cayley12LeftNegIso N).outDegree_eq x, cayley12LeftNegIso_apply]
  exact cayley12Digraph_outDegree hN (-x)

/-- Markov transition kernel for the reversed `g = s + h` (`h = g - s`) Cayley orientation on
`ZMod N`, realized via `Digraph.randomWalkKernel` on `cayley12LeftDigraph N`. -/
noncomputable abbrev cayley12LeftKernel (N : ℕ) [NeZero N] : Kernel (ZMod N) (ZMod N) :=
  (cayley12LeftDigraph N).randomWalkKernel

/-- Definitional unfolding of `cayley12LeftKernel`. -/
lemma cayley12LeftKernel_def (N : ℕ) [NeZero N] :
    cayley12LeftKernel N = (cayley12LeftDigraph N).randomWalkKernel := rfl

/-- Singleton transition probability for `cayley12LeftKernel N`. -/
theorem cayley12LeftKernel_apply_singleton (N : ℕ) [NeZero N] (x y : ZMod N) :
    cayley12LeftKernel N x {y} = ENNReal.ofReal (cayley12LeftDist N x y) := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rcases eq_or_lt_of_le hN1 with rfl | hN2
  · have hsub : ∀ a b : ZMod 1, a = b := fun a b ↦ Subsingleton.elim a b
    have huniv : ({y} : Set (ZMod 1)) = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ hsub z y
    rw [huniv, measure_univ, cayley12LeftDist_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (hsub y (x - 1)) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hsub y (x - 2)) h]
    norm_num
  · classical
    have hdeg : (cayley12LeftDigraph N).outDegree x = 2 :=
      cayley12LeftDigraph_outDegree hN2 x
    have hne12 : x - 1 ≠ x - 2 := fun h ↦ zmod_one_ne_zero hN2 (by linear_combination h)
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [cayley12LeftKernel_def, Digraph.randomWalkKernel_apply_singleton, hdeg,
      cayley12LeftDigraph_adj, cayley12LeftDist_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    by_cases h1 : y = x - 1
    · simp only [h1, hne12, true_or, ↓reduceIte, add_zero, hhalf]
    · by_cases h2 : y = x - 2
      · simp only [h2, hne12.symm, or_true, ↓reduceIte, zero_add, hhalf]
      · simp only [h1, h2, or_self, ↓reduceIte, add_zero, ENNReal.ofReal_zero]

/-- One-step Lebesgue expectation against `cayley12LeftKernel N x`. -/
theorem lintegral_cayley12LeftKernel (N : ℕ) [NeZero N] (x : ZMod N) (f : ZMod N → ℝ≥0∞) :
    ∫⁻ y, f y ∂(cayley12LeftKernel N x) = (2⁻¹ : ℝ≥0∞) * f (x - 1) + (2⁻¹ : ℝ≥0∞) * f (x - 2) := by
  rw [lintegral_fintype]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hterm : ∀ y : ZMod N,
      f y * cayley12LeftKernel N x {y} =
        (if y = x - 1 then (2⁻¹ : ℝ≥0∞) * f y else 0) +
          (if y = x - 2 then (2⁻¹ : ℝ≥0∞) * f y else 0) := fun y ↦ by
    rw [cayley12LeftKernel_apply_singleton, cayley12LeftDist_def,
      ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    by_cases h1 : y = x - 1 <;> by_cases h2 : y = x - 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        hhalf, mul_add, mul_comm (f y)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        hhalf, ENNReal.ofReal_zero, add_zero, add_zero, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        hhalf, ENNReal.ofReal_zero, zero_add, zero_add, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ENNReal.ofReal_zero, add_zero, mul_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Reversal identity equating mean hitting times under `cayley12LeftKernel N` (`g = s + h`) to
negated mean hitting times under `cayley12Kernel N` (`h = g + s`), proved directly via the
negation digraph isomorphism `cayley12LeftNegIso`. -/
theorem cayley12LeftKernel_meanHittingTime_eq (N : ℕ) [NeZero N] (x y : ZMod N) :
    (cayley12LeftKernel N).meanHittingTime x y =
      (cayley12Kernel N).meanHittingTime (-x) (-y) :=
  ((cayley12LeftNegIso N).meanHittingTime_randomWalkKernel x y).symm

/-- Counterexample at $N = 4, l = 1$: the reversed `g = s + h` orientation gives mean hitting
time $18 / 5$ from $0$ to $1$, differing from $14 / 5$ for the forward `+1, +2` walk
`cayley12Kernel 4`. -/
theorem cayley12LeftKernel_counterexample_N4_l1 :
    ((cayley12LeftKernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal = (18 / 5 : ℝ) ∧
      ((cayley12Kernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal = (14 / 5 : ℝ) ∧
      ((cayley12LeftKernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal ≠
        ((cayley12Kernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal := by
  have hleft : ((cayley12LeftKernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal = (18 / 5 : ℝ) := by
    rw [cayley12LeftKernel_meanHittingTime_eq 4 0 1, neg_zero]
    have hneg : -(1 : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
    rw [hneg]
    have h := cayley12Kernel_meanHittingTime_simplified_toReal (N := 4) (l := 3)
      (by omega) (by omega) (by omega)
    rw [jacobsthal_four, jacobsthal_three] at h
    simpa using h.trans (by norm_num)
  have hright := theorem_3_2_counterexample_N4_l1.1
  refine ⟨hleft, hright, ?_⟩
  rw [hleft, hright]
  norm_num

/-! ### Erratum 4: Laplacian diagonal at $N = 2$ (`main.tex` lines 214-218) -/

/-- Piecewise out-Laplacian with diagonal entry $\deg(i) = |\{i + 1, i + 2\}|$ and off-diagonal
entries $-1$ along forward arcs $j = i + 1 \lor j = i + 2$. -/
noncomputable def paperLiteralLaplacian (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ((cayley12Digraph N).outDegree i : ℝ)
    else if j = i + 1 ∨ j = i + 2 then -1 else 0

/-- The $1 \times 1$ matrix $H_2 = {}^t L'$ formed from `paperLiteralLaplacian 2`. -/
noncomputable def paperLiteralH2 : Matrix (Fin 1) (Fin 1) ℝ :=
  ((paperLiteralLaplacian 2).submatrix (submatrixIdx 2) (submatrixIdx 2))ᵀ

/-- At $N = 2$, the self-loop $1 + 2 = 1$ in $\mathbb{Z}_2$ makes `paperLiteralH2 0 0 = 2`,
so `paperLiteralH2 * SMat 2 ≠ 1`, whereas `Digraph.outLaplacianMatrix` gives
`HMat 2 * SMat 2 = 1`. -/
theorem paperLiteralH2_mul_SMat_ne_one :
    paperLiteralH2 0 0 = 2 ∧
      (paperLiteralH2 * SMat 2) 0 0 = 2 ∧
      paperLiteralH2 * SMat 2 ≠ 1 ∧
      HMat 2 * SMat 2 = 1 := by
  have hdeg : (cayley12Digraph 2).outDegree (1 : ZMod 2) = 2 :=
    cayley12Digraph_outDegree (N := 2) (by omega) 1
  have hH2 : paperLiteralH2 0 0 = 2 := by
    change paperLiteralLaplacian 2 (submatrixIdx 2 0) (submatrixIdx 2 0) = 2
    simp only [paperLiteralLaplacian, Matrix.of_apply, submatrixIdx_apply, Fin.val_zero, zero_add,
      Nat.cast_one, ↓reduceIte, hdeg, Nat.cast_ofNat]
  have hS2 : SMat 2 0 0 = 1 := by
    rw [SMat_apply]
    simp
  have hprod : (paperLiteralH2 * SMat 2) 0 0 = 2 := by
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hH2, hS2]
    norm_num
  have hne : paperLiteralH2 * SMat 2 ≠ 1 := by
    intro h
    have he := congrArg (fun M ↦ M 0 0) h
    rw [hprod, Matrix.one_apply_eq] at he
    norm_num at he
  exact ⟨hH2, hprod, hne, HMat_mul_SMat_of_two_le (by omega)⟩

/-! ### Joint non-vacuity and sanity checks -/

/-- Intended-domain check for `doi_undirCayley12_meanHittingTime`: at $N = 5$ and $l = 2$, the
undirected simple random walk on $\mathrm{Cay}(\mathbb{Z}_5, \{\pm 1, \pm 2\})$ has mean hitting
time $4$ from $0$ to $2$. -/
theorem doi_undirCayley12_sanity_N5_l2 :
    ((undirCayley12 5).randomWalkKernel.meanHittingTime 0 (2 : ZMod 5)).toReal = 4 ∧
      (undirCayley12 5).randomWalkKernel.meanHittingTime 0 (2 : ZMod 5) = ENNReal.ofReal 4 := by
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  have hreal :
      ((undirCayley12 5).randomWalkKernel.meanHittingTime 0 (2 : ZMod 5)).toReal = 4 := by
    have h := doi_undirCayley12_meanHittingTime_toReal (N := 5) (l := 2) (by omega) (by omega)
    rw [show 5 - 2 = 3 by omega, hf2, hf3, hf5] at h
    exact h.trans (by norm_num)
  refine ⟨hreal, ?_⟩
  have he := doi_undirCayley12_meanHittingTime (N := 5) (l := 2) (by omega) (by omega)
  have hdoi : doiTime 5 2 = 4 := by
    rw [doiTime_def, show 5 - 2 = 3 by omega, hf2, hf3, hf5]
    norm_num
  rwa [hdoi] at he

/-- Intended-domain check at $N = 4$: exact directed mean hitting times from $0$ to $1, 2, 3$ on
$\mathrm{Cay}(\mathbb{Z}_4, \{+1, +2\})$ equal $14 / 5, 12 / 5, 18 / 5$. -/
theorem cayley12Kernel_sanity_N4 :
    ((cayley12Kernel 4).meanHittingTime 0 (1 : ZMod 4)).toReal = (14 / 5 : ℝ) ∧
      ((cayley12Kernel 4).meanHittingTime 0 (2 : ZMod 4)).toReal = (12 / 5 : ℝ) ∧
      ((cayley12Kernel 4).meanHittingTime 0 (3 : ZMod 4)).toReal = (18 / 5 : ℝ) := by
  have h1 := theorem_3_2_counterexample_N4_l1.1
  have h2 : ((cayley12Kernel 4).meanHittingTime 0 (2 : ZMod 4)).toReal = (12 / 5 : ℝ) := by
    have h := cayley12Kernel_meanHittingTime_simplified_toReal (N := 4) (l := 2)
      (by omega) (by omega) (by omega)
    rw [jacobsthal_four, jacobsthal_two] at h
    simpa using h.trans (by norm_num)
  have h3 : ((cayley12Kernel 4).meanHittingTime 0 (3 : ZMod 4)).toReal = (18 / 5 : ℝ) := by
    have h := cayley12Kernel_meanHittingTime_simplified_toReal (N := 4) (l := 3)
      (by omega) (by omega) (by omega)
    rw [jacobsthal_four, jacobsthal_three] at h
    simpa using h.trans (by norm_num)
  exact ⟨h1, h2, h3⟩

/-- Concrete matrix-inversion and Poisson-system witness at $N = 4$: $H_4 S_4 = I_3$,
$S_4 H_4 = I_3$, and $H_4 \vec{h} = 2 \vec{1}$. -/
theorem HMat_SMat_sanity_N4 :
    HMat 4 * SMat 4 = 1 ∧ SMat 4 * HMat 4 = 1 ∧ HMat 4 *ᵥ hVec 4 = fun _ ↦ 2 :=
  ⟨HMat_mul_SMat (by omega), SMat_mul_HMat (by omega), HMat_mulVec_hVec (by omega)⟩

private def undirCayley12AddIso (N : ℕ) (d : ZMod N) :
    (undirCayley12 N) ≃g (undirCayley12 N) where
  toFun z := z + d
  invFun z := z - d
  left_inv z := add_sub_cancel_right z d
  right_inv z := sub_add_cancel z d
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, undirCayley12_def, SimpleGraph.addCayley_adj, ne_eq, add_left_inj]
    have h1 : -(x + d) + (y + d) = -x + y := by ring
    have h2 : -(y + d) + (x + d) = -y + x := by ring
    rw [h1, h2]

/-- Joint intended-domain non-vacuity witness: there exist $N \ge 5$ and $1 \le l \le N - 1$
(instantiated at $N = 5$, $l = 2$) simultaneously satisfying all standing hypotheses of the paper:
`cayley12Digraph N` is loopless, $2$-regular, and vertex-transitive; `undirCayley12 N` is
$4$-regular and vertex-transitive; and $H_N S_N = I$, $S_N H_N = I$, and $H_N \vec{h} =
  2 \vec{1}$. -/
theorem standing_hypotheses_nonempty :
    ∃ (N l : ℕ) (_ : NeZero N),
      5 ≤ N ∧ 1 ≤ l ∧ l ≤ N - 1 ∧
      (cayley12Digraph N).IsLoopless ∧
      (cayley12Digraph N).IsRegularOfDegree 2 ∧
      (cayley12Digraph N).IsVertexTransitive ∧
      (∀ v : ZMod N, ((undirCayley12 N).neighborSet v).ncard = 4) ∧
      (∀ u v : ZMod N, ∃ φ : (undirCayley12 N) ≃g (undirCayley12 N), φ u = v) ∧
      HMat N * SMat N = 1 ∧
      SMat N * HMat N = 1 ∧
      HMat N *ᵥ hVec N = fun _ ↦ 2 := by
  refine ⟨5, 2, inferInstance, by omega, by omega, by omega,
    cayley12Digraph_isLoopless (by omega),
    Digraph.isRegularOfDegree_twoArcCirculant_of_lt (by omega) (by omega),
    Digraph.isVertexTransitive_twoArcCirculant 5 1 2,
    ?_, ?_, HMat_mul_SMat (by omega), SMat_mul_HMat (by omega), HMat_mulVec_hVec (by omega)⟩
  · intro v
    have hset : (undirCayley12 5).neighborSet v = Set.univ \ {v} := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, undirCayley12_def, SimpleGraph.addCayley_adj,
        Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_insert_iff]
      constructor
      · exact fun h ↦ h.1.symm
      · intro hy
        refine ⟨Ne.symm hy, Or.inl ?_⟩
        have hne : -v + y ≠ 0 := fun h ↦ hy (by linear_combination h)
        generalize -v + y = d at hne ⊢
        revert d
        decide
    rw [hset, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ, Nat.card_zmod]
  · intro u v
    exact ⟨undirCayley12AddIso 5 (v - u), add_sub_cancel u v⟩

end Papers.arxiv_2304_02526
