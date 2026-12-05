module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Masetti, "A new conjecture
   equivalent to Collatz conjecture", arXiv:2305.10117 (v1), https://arxiv.org/abs/2305.10117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2305_10117.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verification for $k = 5$ and Finite Functional Approximations

This module formalizes Section 5 of Masetti
(`arXiv:2305.10117v1`):

1. **The 16 coefficient equations for $k = 5$ and algebraic elimination**:
   - Specialization of the weighted arrival recurrence (Eq. 6) to $n = 1, \dots, 16$ at $k = 5$
     (`coeff_equations_five`).
   - General cycle elimination `(1 - wb ^ 2 * wf) * a 1 = wb ^ 3 * a 8` whenever
     $k \notin \{1, 2, 4\}$ (`weightedArrival_cycle_elimination`), and the $k = 5$ reduction
     `a 8 = wb * wf * a 5 + wb ^ 2 * a 32` (`weightedArrival_five_eight_eq`).
   - Non-vanishing `a 1 ≠ 0` for any nonnegative real solution under $0 < w_b$, $0 < w_f$, and
     $w_b^2 w_f \ne 1$ (`weightedArrival_five_one_ne_zero_of_nonneg`), together with the exact
     canonical evaluation `weightedArrival wb wf 5 1 = wb ^ 4 * wf / (1 - wb ^ 2 * wf)` and
     `(1 - wb ^ 2 * wf) * weightedArrival wb wf 5 1 = wb ^ 4 * wf` for `‖wb‖ + ‖wf‖ < 1`.
2. **Iterative functional operator and finite polynomial approximations**:
   - The functional iteration operator `functionalStep` (Eq. 11 `\label{eq:functional}`) and
     finite approximations `iterateApprox` (Eq. 12 `\label{eq:iterate}`).
   - Exact closed-form expansion
     `iterateApprox wb wf k i z = ∑ m ∈ Finset.range (i + 1), orbitWeight wb wf k m * z ^ d_{k,m}`
     (`iterateApprox_eq_sum`), real-valuedness for real parameters (`iterateApprox_im_eq_zero`),
     and the derivative formula at the origin (`deriv_iterateApprox_zero`).
   - Exact verification at $k = 5$: `deriv (iterateApprox wb wf 5 i) 0 = 0` for all $i \le 4$,
     whereas `deriv (iterateApprox wb wf 5 5) 0 = wf * wb ^ 4` (in particular `(9 / 20 : ℂ) ^ 5 ≠ 0`
     at the Figure 2 parameter setting $w_b = w_f = 0.45$).

## Main declarations

- `Papers.arxiv_2305_10117.coeff_equations_five`: the 16 linear equations for $k = 5$ and
  $n = 1, \dots, 16$.
- `Papers.arxiv_2305_10117.weightedArrival_cycle_elimination`,
  `Papers.arxiv_2305_10117.weightedArrival_five_eight_eq`,
  `Papers.arxiv_2305_10117.weightedArrival_five_one_ne_zero_of_nonneg`,
  `Papers.arxiv_2305_10117.weightedArrival_five_one_eq`:
  verification of $a_{5,1} \ne 0$ under Eq. (10) ($w_b^2 w_f \ne 1$) and exact canonical value.
- `Papers.arxiv_2305_10117.functionalStep`, `Papers.arxiv_2305_10117.iterateApprox`,
  `Papers.arxiv_2305_10117.iterateApprox_eq_sum`,
  `Papers.arxiv_2305_10117.deriv_iterateApprox_zero`:
  finite functional iterates $A_{k,i}(z)$ and their derivative at $0$.
- `Papers.arxiv_2305_10117.deriv_iterateApprox_five_zero_of_le_four`,
  `Papers.arxiv_2305_10117.deriv_iterateApprox_five_five_zero`,
  `Papers.arxiv_2305_10117.deriv_iterateApprox_five_five_zero_fig2`:
  exact threshold $i \le 4$ vs $i = 5$ for $k = 5$.

## Source correspondence

In `main.tex` (`arXiv:2305.10117v1`):

- Section 5, display equations on lines 324–328:
  `coeff_equations_five`.
- Line 329 and Eq. (10):
  `weightedArrival_cycle_elimination`, `weightedArrival_five_eight_eq`,
  `weightedArrival_five_one_ne_zero_of_nonneg`, `weightedArrival_five_one_eq`.
- Eq. (11) and Eq. (12):
  `functionalStep`, `iterateApprox`, `iterateApprox_eq_sum`, `deriv_iterateApprox_zero`.
- Figure 2 and lines 380–387:
  `deriv_iterateApprox_five_zero_of_le_four`, `deriv_iterateApprox_five_five_zero`,
  `deriv_iterateApprox_five_five_zero_fig2`.

## Formalization Notes

- In `main.tex` line 325, the eighth equation writes $a_8 = w_b a_{5,16}$ (omitting the first
  subscript $5$ on $a_{5,8}$), and line 329 writes $a_1$ instead of $a_{5,1}$.
- In `main.tex` lines 325 and 327, the printed equations for $a_{5,7}$ and $a_{5,13}$ include extra
  terms $w_f a_{5,2}$ and $w_f a_{5,4}$; under the recurrence Eq. (6), $(7 - 1) / 3 = 2$ and
  $(13 - 1) / 3 = 4$ are both even, so the odd-preimage indicator vanishes and
  $a_{5,7} = w_b a_{5,14}$, $a_{5,13} = w_b a_{5,26}$.
- In `main.tex` lines 381 and 387, the prose states that $A'_{5,i}(0) = 0$ for $i \le 5$ and
  $A'_{5,i}(0) \ne 0$ for $i \ge 6$; under the paper's own 0-indexed definition Eq. (12)
  ($A_{k,0}(x) = x^k$), the transition occurs from $i = 4$ ($A'_{5,4}(0) = 0$) to $i = 5$
  ($A'_{5,5}(0) = w_f w_b^4$), matching Figure 2(a)–(b) and the caption statement
  "$A'_{5,5}(0) \ne 0$".
- Because the Collatz cycle $1 \to 4 \to 2 \to 1$ repeats infinitely often along the trajectory
  from $5$ ($d_{5,5+3m} = 1$ for all $m \ge 0$), the canonical weighted arrival sum
  $a_{5,1}(w_b, w_f)$ equals $\sum_{m=0}^{\infty} w_b^4 w_f (w_b^2 w_f)^m =
  w_b^4 w_f / (1 - w_b^2 w_f)$ rather than the single-visit monomial $w_b^4 w_f$.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2305_10117

/-! ### 1. Coefficient Equations for $k = 5$ and Algebraic Elimination -/

private lemma rec_at_of_no_pred {wb wf : ℂ} {k n : ℕ+} {a : ℕ+ → ℂ}
    (hrec : ∀ m : ℕ+, a m = (if m = k then 1 else 0) + wb * a (2 * m) +
      if HasOddThirdPred m then wf * a (oddThirdPred m) else 0)
    (hnk : n ≠ k) (hpred : ¬ HasOddThirdPred n) :
    a n = wb * a (2 * n) := by
  have h := hrec n
  rw [ite_eq_right hnk, ite_eq_right hpred, zero_add, add_zero] at h
  exact h

private lemma rec_at_of_pred {wb wf : ℂ} {k n : ℕ+} {a : ℕ+ → ℂ}
    (hrec : ∀ m : ℕ+, a m = (if m = k then 1 else 0) + wb * a (2 * m) +
      if HasOddThirdPred m then wf * a (oddThirdPred m) else 0)
    (hnk : n ≠ k) (hpred : HasOddThirdPred n) :
    a n = wb * a (2 * n) + wf * a (oddThirdPred n) := by
  have h := hrec n
  rw [ite_eq_right hnk, ite_eq_left hpred, zero_add] at h
  exact h

/-- The 16 linear coefficient equations at $k = 5$ for $n = 1, \dots, 16$ (Section 5,
lines 324–328 of `main.tex`). -/
theorem coeff_equations_five (wb wf : ℂ) (a : ℕ+ → ℂ)
    (hrec : ∀ n : ℕ+, a n = (if n = 5 then 1 else 0) + wb * a (2 * n) +
      if HasOddThirdPred n then wf * a (oddThirdPred n) else 0) :
    a 1 = wb * a 2 ∧
    a 2 = wb * a 4 ∧
    a 3 = wb * a 6 ∧
    a 4 = wb * a 8 + wf * a 1 ∧
    a 5 = wb * a 10 + 1 ∧
    a 6 = wb * a 12 ∧
    a 7 = wb * a 14 ∧
    a 8 = wb * a 16 ∧
    a 9 = wb * a 18 ∧
    a 10 = wf * a 3 + wb * a 20 ∧
    a 11 = wb * a 22 ∧
    a 12 = wb * a 24 ∧
    a 13 = wb * a 26 ∧
    a 14 = wb * a 28 ∧
    a 15 = wb * a 30 ∧
    a 16 = wf * a 5 + wb * a 32 := by
  have h1 : a 1 = wb * a 2 := by
    have h := rec_at_of_no_pred hrec (n := 1) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 1 = 2 by decide] at h
  have h2 : a 2 = wb * a 4 := by
    have h := rec_at_of_no_pred hrec (n := 2) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 2 = 4 by decide] at h
  have h3 : a 3 = wb * a 6 := by
    have h := rec_at_of_no_pred hrec (n := 3) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 3 = 6 by decide] at h
  have h4 : a 4 = wb * a 8 + wf * a 1 := by
    have h := rec_at_of_pred hrec (n := 4) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 4 = 8 by decide, show oddThirdPred 4 = 1 by decide] at h
  have h5 : a 5 = wb * a 10 + 1 := by
    have h := hrec 5
    rw [ite_eq_left rfl, ite_eq_right (by decide : ¬ HasOddThirdPred 5),
      show (2 : ℕ+) * 5 = 10 by decide] at h
    linear_combination h
  have h6 : a 6 = wb * a 12 := by
    have h := rec_at_of_no_pred hrec (n := 6) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 6 = 12 by decide] at h
  have h7 : a 7 = wb * a 14 := by
    have h := rec_at_of_no_pred hrec (n := 7) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 7 = 14 by decide] at h
  have h8 : a 8 = wb * a 16 := by
    have h := rec_at_of_no_pred hrec (n := 8) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 8 = 16 by decide] at h
  have h9 : a 9 = wb * a 18 := by
    have h := rec_at_of_no_pred hrec (n := 9) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 9 = 18 by decide] at h
  have h10 : a 10 = wf * a 3 + wb * a 20 := by
    have h := rec_at_of_pred hrec (n := 10) (by decide) (by decide)
    rw [show (2 : ℕ+) * 10 = 20 by decide, show oddThirdPred 10 = 3 by decide] at h
    linear_combination h
  have h11 : a 11 = wb * a 22 := by
    have h := rec_at_of_no_pred hrec (n := 11) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 11 = 22 by decide] at h
  have h12 : a 12 = wb * a 24 := by
    have h := rec_at_of_no_pred hrec (n := 12) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 12 = 24 by decide] at h
  have h13 : a 13 = wb * a 26 := by
    have h := rec_at_of_no_pred hrec (n := 13) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 13 = 26 by decide] at h
  have h14 : a 14 = wb * a 28 := by
    have h := rec_at_of_no_pred hrec (n := 14) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 14 = 28 by decide] at h
  have h15 : a 15 = wb * a 30 := by
    have h := rec_at_of_no_pred hrec (n := 15) (by decide) (by decide)
    rwa [show (2 : ℕ+) * 15 = 30 by decide] at h
  have h16 : a 16 = wf * a 5 + wb * a 32 := by
    have h := rec_at_of_pred hrec (n := 16) (by decide) (by decide)
    rw [show (2 : ℕ+) * 16 = 32 by decide, show oddThirdPred 16 = 5 by decide] at h
    linear_combination h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- General algebraic elimination along the $1 \to 2 \to 4 \to 8$ branch of the weighted arrival
recurrence: whenever $k \notin \{1, 2, 4\}$, any solution `a` satisfies
$(1 - w_b^2 w_f) a_1 = w_b^3 a_8$. -/
theorem weightedArrival_cycle_elimination (wb wf : ℂ) {k : ℕ+}
    (hk1 : k ≠ 1) (hk2 : k ≠ 2) (hk4 : k ≠ 4) (a : ℕ+ → ℂ)
    (hrec : ∀ n : ℕ+, a n = (if n = k then 1 else 0) + wb * a (2 * n) +
      if HasOddThirdPred n then wf * a (oddThirdPred n) else 0) :
    (1 - wb ^ 2 * wf) * a 1 = wb ^ 3 * a 8 := by
  have h1 : a 1 = wb * a 2 := by
    have h := rec_at_of_no_pred hrec hk1.symm (by decide)
    rwa [show (2 : ℕ+) * 1 = 2 by decide] at h
  have h2 : a 2 = wb * a 4 := by
    have h := rec_at_of_no_pred hrec hk2.symm (by decide)
    rwa [show (2 : ℕ+) * 2 = 4 by decide] at h
  have h4 : a 4 = wb * a 8 + wf * a 1 := by
    have h := rec_at_of_pred hrec hk4.symm (by decide)
    rwa [show (2 : ℕ+) * 4 = 8 by decide, show oddThirdPred 4 = 1 by decide] at h
  linear_combination h1 + wb * h2 + wb ^ 2 * h4

/-- Reduction of $a_8$ at $k = 5$: $a_8 = w_b w_f a_5 + w_b^2 a_{32}$. -/
theorem weightedArrival_five_eight_eq (wb wf : ℂ) (a : ℕ+ → ℂ)
    (hrec : ∀ n : ℕ+, a n = (if n = 5 then 1 else 0) + wb * a (2 * n) +
      if HasOddThirdPred n then wf * a (oddThirdPred n) else 0) :
    a 8 = wb * wf * a 5 + wb ^ 2 * a 32 := by
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -, -, -, -, h16⟩ :=
    coeff_equations_five wb wf a hrec
  linear_combination h8 + wb * h16

/-- Verification of Conjecture 3 / Eq. (10) at $k = 5$: for any nonnegative real solution `a`
of the weighted recurrence at $k = 5$ with $w_b > 0$, $w_f > 0$, and $w_b^2 w_f \ne 1$, we have
$a_1 \ne 0$. -/
theorem weightedArrival_five_one_ne_zero_of_nonneg {wb wf : ℝ} (hwb : 0 < wb) (hwf : 0 < wf)
    (hw : wb ^ 2 * wf ≠ 1) (a : ℕ+ → ℝ) (hnonneg : ∀ n : ℕ+, 0 ≤ a n)
    (hrec : ∀ n : ℕ+, a n = (if n = 5 then 1 else 0) + wb * a (2 * n) +
      if HasOddThirdPred n then wf * a (oddThirdPred n) else 0) :
    a 1 ≠ 0 := by
  let ac : ℕ+ → ℂ := fun n ↦ (a n : ℂ)
  have hrecc : ∀ n : ℕ+, ac n = (if n = 5 then 1 else 0) + (wb : ℂ) * ac (2 * n) +
      if HasOddThirdPred n then (wf : ℂ) * ac (oddThirdPred n) else 0 := by
    intro n
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (hrec n)
    dsimp only [ac]
    split_ifs at h ⊢ <;> simpa using h
  have helim_c := weightedArrival_cycle_elimination (wb : ℂ) (wf : ℂ)
    (by decide) (by decide) (by decide) ac hrecc
  have he8_c := weightedArrival_five_eight_eq (wb : ℂ) (wf : ℂ) ac hrecc
  obtain ⟨-, -, -, -, he5_c, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    coeff_equations_five (wb : ℂ) (wf : ℂ) ac hrecc
  have helim : (1 - wb ^ 2 * wf) * a 1 = wb ^ 3 * a 8 :=
    Complex.ofReal_inj.mp (by simpa [ac] using helim_c)
  have he8 : a 8 = wb * wf * a 5 + wb ^ 2 * a 32 :=
    Complex.ofReal_inj.mp (by simpa [ac] using he8_c)
  have he5 : a 5 = wb * a 10 + 1 :=
    Complex.ofReal_inj.mp (by simpa [ac] using he5_c)
  have ha5_pos : 0 < a 5 := by nlinarith [hnonneg 10]
  have ha8_pos : 0 < a 8 := by nlinarith [hnonneg 32, mul_pos (mul_pos hwb hwf) ha5_pos]
  have hrhs_pos : 0 < wb ^ 3 * a 8 := mul_pos (pow_pos hwb 3) ha8_pos
  have h1w : 1 - wb ^ 2 * wf ≠ 0 := sub_ne_zero.mpr hw.symm
  have ha1_eq : a 1 = (wb ^ 3 * a 8) / (1 - wb ^ 2 * wf) :=
    eq_div_of_mul_eq h1w (by linarith)
  rw [ha1_eq]
  exact div_ne_zero hrhs_pos.ne' h1w

private lemma departureSeq_five_succ_ne {n : ℕ+} (hn16 : n ≠ 16)
    (hn8 : n ≠ 8) (hn4 : n ≠ 4) (hn2 : n ≠ 2) (hn1 : n ≠ 1) (j : ℕ) :
    departureSeq 5 (j + 1) ≠ n := by
  match j with
  | 0 => exact hn16.symm
  | 1 => exact hn8.symm
  | 2 => exact hn4.symm
  | 3 => exact hn2.symm
  | m + 4 =>
    have hshift : departureSeq 5 (m + 5) = departureSeq 1 m := by
      rw [departureSeq_add, departureSeq_five_five]
    rw [show m + 4 + 1 = m + 5 by omega, hshift]
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hper : ∀ q : ℕ, (PNat.collatzStep^[3])^[q] 1 = 1 := fun q ↦
      Function.iterate_fixed PNat.collatzStep_iterate_three_one q
    rcases hmod with h0 | h1m | h2m
    · have horb : departureSeq 1 m = 1 := by
        rw [departureSeq_def, hdiv, h0, add_zero, Function.iterate_mul, hper]
      rw [horb]; exact hn1.symm
    · have horb : departureSeq 1 m = 4 := by
        rw [departureSeq_def, hdiv, h1m, add_comm _ 1, Function.iterate_add_apply,
          Function.iterate_mul, hper]
        decide
      rw [horb]; exact hn4.symm
    · have horb : departureSeq 1 m = 2 := by
        rw [departureSeq_def, hdiv, h2m, add_comm _ 2, Function.iterate_add_apply,
          Function.iterate_mul, hper]
        decide
      rw [horb]; exact hn2.symm

/-- Exact canonical weighted arrival values at $k = 5$ for `‖wb‖ + ‖wf‖ < 1`:
$(1 - w_b^2 w_f) a_{5,1}(w_b, w_f) = w_b^4 w_f$ and
$a_{5,1}(w_b, w_f) = w_b^4 w_f / (1 - w_b^2 w_f)$. -/
theorem weightedArrival_five_one_eq {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) :
    (1 - wb ^ 2 * wf) * weightedArrival wb wf 5 1 = wb ^ 4 * wf ∧
      weightedArrival wb wf 5 1 = (wb ^ 4 * wf) / (1 - wb ^ 2 * wf) := by
  have ha32 : weightedArrival wb wf 5 32 = 0 := by
    rw [weightedArrival_def]
    have hzero : (fun i : ℕ ↦ if departureSeq 5 i = 32 then orbitWeight wb wf 5 i else 0) =
        fun _ ↦ 0 := by
      ext i
      cases i with
      | zero => rw [ite_eq_right (by decide : departureSeq 5 0 ≠ 32)]
      | succ j =>
        rw [ite_eq_right (departureSeq_five_succ_ne (by decide) (by decide) (by decide)
          (by decide) (by decide) j)]
    rw [hzero, tsum_zero]
  have ha5 : weightedArrival wb wf 5 5 = 1 := by
    rw [weightedArrival_def, tsum_eq_single 0]
    · simp
    · intro i hi
      have hne : departureSeq 5 i ≠ 5 := by
        cases i with
        | zero => exact False.elim (hi rfl)
        | succ j =>
          exact departureSeq_five_succ_ne (by decide) (by decide) (by decide)
            (by decide) (by decide) j
      rw [ite_eq_right hne]
  have helim := weightedArrival_cycle_elimination wb wf (by decide) (by decide) (by decide)
    (weightedArrival wb wf 5) (weightedArrival_eq_recurrence hw 5)
  have he8 := weightedArrival_five_eight_eq wb wf
    (weightedArrival wb wf 5) (weightedArrival_eq_recurrence hw 5)
  rw [ha5, ha32, mul_one, mul_zero, add_zero] at he8
  rw [he8] at helim
  have hrel : (1 - wb ^ 2 * wf) * weightedArrival wb wf 5 1 = wb ^ 4 * wf := by
    linear_combination helim
  have hnorm_lt : ‖wb ^ 2 * wf‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hwb_le : ‖wb‖ ≤ ‖wb‖ + ‖wf‖ := le_add_of_nonneg_right (norm_nonneg wf)
    have hwf_le : ‖wf‖ ≤ ‖wb‖ + ‖wf‖ := le_add_of_nonneg_left (norm_nonneg wb)
    have hwb1 : ‖wb‖ < 1 := hwb_le.trans_lt hw
    have hwf1 : ‖wf‖ < 1 := hwf_le.trans_lt hw
    nlinarith [norm_nonneg wb, norm_nonneg wf, sq_nonneg ‖wb‖]
  have hden : 1 - wb ^ 2 * wf ≠ 0 := by
    intro h0
    have heq1 : (1 : ℂ) = wb ^ 2 * wf := sub_eq_zero.mp h0
    have h1 := congrArg norm heq1
    rw [norm_one] at h1
    linarith
  exact ⟨hrel, eq_div_of_mul_eq hden (by linear_combination hrel)⟩

/-! ### 2. Iterative Functional Operator and Finite Polynomial Approximations -/

/-- One step of the iterative functional operator $F(y, z)$ (Eq. 11 `\label{eq:functional}`):
$$F(y, z) = \frac{w_b}{2}\big(y(\sqrt{z}) + y(-\sqrt{z})\big) +
  \frac{w_f}{2} z \big(y(z^3) - y(-z^3)\big) + z^k.$$ -/
noncomputable def functionalStep (wb wf : ℂ) (k : ℕ+) (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  wb / 2 * (y (Complex.sqrt z) + y (-Complex.sqrt z)) +
    wf / 2 * z * (y (z ^ 3) - y (-z ^ 3)) + z ^ (k : ℕ)

/-- Definitional unfolding of `functionalStep`. -/
lemma functionalStep_def (wb wf : ℂ) (k : ℕ+) (y : ℂ → ℂ) (z : ℂ) :
    functionalStep wb wf k y z =
      wb / 2 * (y (Complex.sqrt z) + y (-Complex.sqrt z)) +
        wf / 2 * z * (y (z ^ 3) - y (-z ^ 3)) + z ^ (k : ℕ) := rfl

/-- The $i$-th polynomial approximation $A_{k,i}(z)$ defined recursively by $A_{k,0}(z) = z^k$
and $A_{k,i+1}(z) = F(A_{k,i}, z)$ (Eq. 12 `\label{eq:iterate}`). -/
noncomputable def iterateApprox (wb wf : ℂ) (k : ℕ+) : ℕ → ℂ → ℂ
  | 0, z => z ^ (k : ℕ)
  | i + 1, z => functionalStep wb wf k (iterateApprox wb wf k i) z

/-- Definitional unfolding of `iterateApprox`. -/
lemma iterateApprox_def (wb wf : ℂ) (k : ℕ+) :
    iterateApprox wb wf k = fun
      | 0, z => z ^ (k : ℕ)
      | i + 1, z => functionalStep wb wf k (iterateApprox wb wf k i) z := by
  funext i z
  cases i <;> rfl

@[simp]
theorem iterateApprox_zero (wb wf : ℂ) (k : ℕ+) (z : ℂ) :
    iterateApprox wb wf k 0 z = z ^ (k : ℕ) := rfl

@[simp]
theorem iterateApprox_succ (wb wf : ℂ) (k : ℕ+) (i : ℕ) (z : ℂ) :
    iterateApprox wb wf k (i + 1) z =
      functionalStep wb wf k (iterateApprox wb wf k i) z := rfl

private lemma functionalStep_monomial (wb wf : ℂ) (d : ℕ+) (z : ℂ) :
    wb / 2 * ((Complex.sqrt z) ^ (d : ℕ) + (-Complex.sqrt z) ^ (d : ℕ)) +
      wf / 2 * z * ((z ^ 3) ^ (d : ℕ) - (-z ^ 3) ^ (d : ℕ)) =
      (if Even (d : ℕ) then wb else wf) * z ^ (PNat.collatzStep d : ℕ) := by
  by_cases hev : Even (d : ℕ)
  · have hneg1 : (-Complex.sqrt z) ^ (d : ℕ) = (Complex.sqrt z) ^ (d : ℕ) :=
      hev.neg_pow (Complex.sqrt z)
    have hneg2 : (-z ^ 3) ^ (d : ℕ) = (z ^ 3) ^ (d : ℕ) :=
      hev.neg_pow (z ^ 3)
    obtain ⟨q, hq⟩ := hev
    have hq2 : (d : ℕ) = 2 * q := by omega
    have hsq : (Complex.sqrt z) ^ 2 = z := by simp [Complex.sqrt]
    have hsqrt_pow : (Complex.sqrt z) ^ (d : ℕ) = z ^ q := by
      rw [hq2, pow_mul, hsq]
    have hstep : ((PNat.collatzStep d : ℕ+) : ℕ) = q := by
      rw [PNat.collatzStep_of_even ⟨q, hq⟩, hq2]
      omega
    rw [hneg1, hneg2, sub_self, mul_zero, add_zero, hsqrt_pow, ite_eq_left ⟨q, hq⟩, hstep]
    ring
  · have hodd : Odd (d : ℕ) := Nat.not_even_iff_odd.mp hev
    have hneg1 : (-Complex.sqrt z) ^ (d : ℕ) = -((Complex.sqrt z) ^ (d : ℕ)) :=
      hodd.neg_pow (Complex.sqrt z)
    have hneg2 : (-z ^ 3) ^ (d : ℕ) = -((z ^ 3) ^ (d : ℕ)) :=
      hodd.neg_pow (z ^ 3)
    have hstep : ((PNat.collatzStep d : ℕ+) : ℕ) = 3 * (d : ℕ) + 1 :=
      PNat.collatzStep_of_odd hev
    rw [hneg1, add_neg_cancel, mul_zero, zero_add, hneg2, sub_neg_eq_add, ite_eq_right hev, hstep,
      ← pow_mul, mul_comm 3 (d : ℕ), pow_succ']
    ring

/-- Exact polynomial expansion of the $i$-th functional iterate $A_{k,i}(z)$ in terms of the
departure sequence and orbit weights:
$$A_{k,i}(z) = \sum_{m=0}^{i} W_{k,m}(w_b, w_f) \, z^{d_{k,m}}.$$ -/
theorem iterateApprox_eq_sum (wb wf : ℂ) (k : ℕ+) (i : ℕ) (z : ℂ) :
    iterateApprox wb wf k i z =
      ∑ m ∈ Finset.range (i + 1), orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ) := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [iterateApprox_succ, functionalStep_def]
    simp only [ih]
    have h1 : wb / 2 * (∑ m ∈ Finset.range (i + 1),
          orbitWeight wb wf k m * (Complex.sqrt z) ^ (departureSeq k m : ℕ) +
        ∑ m ∈ Finset.range (i + 1),
          orbitWeight wb wf k m * (-Complex.sqrt z) ^ (departureSeq k m : ℕ)) =
        ∑ m ∈ Finset.range (i + 1), orbitWeight wb wf k m *
          (wb / 2 * ((Complex.sqrt z) ^ (departureSeq k m : ℕ) +
            (-Complex.sqrt z) ^ (departureSeq k m : ℕ))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have h2 : wf / 2 * z * (∑ m ∈ Finset.range (i + 1),
          orbitWeight wb wf k m * (z ^ 3) ^ (departureSeq k m : ℕ) -
        ∑ m ∈ Finset.range (i + 1),
          orbitWeight wb wf k m * (-z ^ 3) ^ (departureSeq k m : ℕ)) =
        ∑ m ∈ Finset.range (i + 1), orbitWeight wb wf k m *
          (wf / 2 * z * ((z ^ 3) ^ (departureSeq k m : ℕ) -
            (-z ^ 3) ^ (departureSeq k m : ℕ))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hterm : ∑ m ∈ Finset.range (i + 1),
        (orbitWeight wb wf k m *
          (wb / 2 * ((Complex.sqrt z) ^ (departureSeq k m : ℕ) +
            (-Complex.sqrt z) ^ (departureSeq k m : ℕ))) +
        orbitWeight wb wf k m *
          (wf / 2 * z * ((z ^ 3) ^ (departureSeq k m : ℕ) -
            (-z ^ 3) ^ (departureSeq k m : ℕ)))) =
        ∑ m ∈ Finset.range (i + 1),
          orbitWeight wb wf k (m + 1) * z ^ (departureSeq k (m + 1) : ℕ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := functionalStep_monomial wb wf (departureSeq k m) z
      calc orbitWeight wb wf k m *
            (wb / 2 * ((Complex.sqrt z) ^ (departureSeq k m : ℕ) +
              (-Complex.sqrt z) ^ (departureSeq k m : ℕ))) +
          orbitWeight wb wf k m *
            (wf / 2 * z * ((z ^ 3) ^ (departureSeq k m : ℕ) -
              (-z ^ 3) ^ (departureSeq k m : ℕ)))
          = orbitWeight wb wf k m *
              (wb / 2 * ((Complex.sqrt z) ^ (departureSeq k m : ℕ) +
                (-Complex.sqrt z) ^ (departureSeq k m : ℕ)) +
              wf / 2 * z * ((z ^ 3) ^ (departureSeq k m : ℕ) -
                (-z ^ 3) ^ (departureSeq k m : ℕ))) := by ring
        _ = orbitWeight wb wf k m *
              ((if Even ((departureSeq k m : ℕ+) : ℕ) then wb else wf) *
                z ^ (PNat.collatzStep (departureSeq k m) : ℕ)) := by rw [hm]
        _ = orbitWeight wb wf k (m + 1) * z ^ (departureSeq k (m + 1) : ℕ) := by
              rw [orbitWeight_succ, departureSeq_succ]; ring
    rw [hterm, Finset.sum_range_succ'
      (fun m ↦ orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ)) (i + 1)]
    simp [add_comm]

/-- For real parameters `wb, wf : ℝ` and real argument `x : ℝ`, every polynomial iterate
`iterateApprox (wb : ℂ) (wf : ℂ) k i (x : ℂ)` is real-valued (zero imaginary part). -/
theorem iterateApprox_im_eq_zero (wb wf : ℝ) (k : ℕ+) (i : ℕ) (x : ℝ) :
    (iterateApprox (wb : ℂ) (wf : ℂ) k i (x : ℂ)).im = 0 := by
  have horbit : ∀ m : ℕ, (orbitWeight (wb : ℂ) (wf : ℂ) k m).im = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [orbitWeight_succ]
      split_ifs <;> simp [Complex.mul_im, ih]
  rw [iterateApprox_eq_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hpow : ((x : ℂ) ^ (departureSeq k m : ℕ)).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  simp [Complex.mul_im, horbit m, hpow]

private lemma deriv_pow_pnat_zero (d : ℕ+) :
    deriv (fun z : ℂ ↦ z ^ (d : ℕ)) 0 = if d = 1 then 1 else 0 := by
  by_cases hd : d = 1
  · subst hd
    simp
  · have hd2 : 2 ≤ (d : ℕ) := by
      have hne : (d : ℕ) ≠ 1 := fun h ↦ hd (PNat.eq h)
      have hpos : 1 ≤ (d : ℕ) := d.pos
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hd2
    have hfun : (fun z : ℂ ↦ z ^ (d : ℕ)) = fun z : ℂ ↦ z ^ (n + 2) := by
      ext z; rw [hn]; ring_nf
    rw [hfun, ite_eq_right hd]
    have hderiv : HasDerivAt (fun z : ℂ ↦ z ^ (n + 2))
        (((n + 2 : ℕ) : ℂ) * (0 : ℂ) ^ (n + 1)) 0 := by
      simpa using hasDerivAt_pow (n + 2) (0 : ℂ)
    rw [hderiv.deriv]
    simp

/-- Exact derivative of the $i$-th functional iterate $A_{k,i}$ at the origin:
$$A'_{k,i}(0) = \sum_{\substack{0 \le m \le i \\ d_{k,m} = 1}} W_{k,m}(w_b, w_f).$$ -/
theorem deriv_iterateApprox_zero (wb wf : ℂ) (k : ℕ+) (i : ℕ) :
    deriv (iterateApprox wb wf k i) 0 =
      ∑ m ∈ Finset.range (i + 1),
        if departureSeq k m = 1 then orbitWeight wb wf k m else 0 := by
  have hfun : iterateApprox wb wf k i = fun z : ℂ ↦
      ∑ m ∈ Finset.range (i + 1), orbitWeight wb wf k m * z ^ (departureSeq k m : ℕ) := by
    ext z; exact iterateApprox_eq_sum wb wf k i z
  rw [hfun, deriv_fun_sum (fun m _ ↦ (differentiable_pow _).differentiableAt.const_mul _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [deriv_const_mul _ (differentiable_pow _).differentiableAt, deriv_pow_pnat_zero]
  split_ifs <;> ring

/-- Exact $k = 5$ vanishing below the hitting time $5$: for all $i \le 4$,
$A'_{5,i}(0) = 0$. -/
theorem deriv_iterateApprox_five_zero_of_le_four (wb wf : ℂ) {i : ℕ} (hi : i ≤ 4) :
    deriv (iterateApprox wb wf 5 i) 0 = 0 := by
  rw [deriv_iterateApprox_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm4 : m ≤ 4 := by
    have := Finset.mem_range.mp hm
    omega
  have hne : ∀ j ∈ Finset.range 5, departureSeq 5 j ≠ 1 := by decide
  rw [ite_eq_right (hne m (Finset.mem_range.mpr (by omega)))]

/-- Exact $k = 5$ emergence at step $i = 5$: $A'_{5,5}(0) = w_f w_b^4$. -/
theorem deriv_iterateApprox_five_five_zero (wb wf : ℂ) :
    deriv (iterateApprox wb wf 5 5) 0 = wf * wb ^ 4 := by
  rw [deriv_iterateApprox_zero]
  have hsplit : ∑ m ∈ Finset.range 6,
      (if departureSeq 5 m = 1 then orbitWeight wb wf 5 m else 0) =
      (∑ m ∈ Finset.range 5,
        if departureSeq 5 m = 1 then orbitWeight wb wf 5 m else 0) +
      (if departureSeq 5 5 = 1 then orbitWeight wb wf 5 5 else 0) :=
    Finset.sum_range_succ _ 5
  have hprev : ∑ m ∈ Finset.range 5,
      (if departureSeq 5 m = 1 then orbitWeight wb wf 5 m else 0) = 0 := by
    simpa [deriv_iterateApprox_zero] using deriv_iterateApprox_five_zero_of_le_four wb wf le_rfl
  rw [hsplit, hprev, zero_add, ite_eq_left departureSeq_five_five]
  have hd0 : Even ((departureSeq 5 0 : ℕ+) : ℕ) ↔ False := by decide
  have hd1 : Even ((departureSeq 5 1 : ℕ+) : ℕ) ↔ True := by decide
  have hd2 : Even ((departureSeq 5 2 : ℕ+) : ℕ) ↔ True := by decide
  have hd3 : Even ((departureSeq 5 3 : ℕ+) : ℕ) ↔ True := by decide
  have hd4 : Even ((departureSeq 5 4 : ℕ+) : ℕ) ↔ True := by decide
  simp only [orbitWeight_succ, orbitWeight_zero, hd0, hd1, hd2, hd3, hd4, ↓reduceIte]
  ring

/-- Non-vanishing of $A'_{5,5}(0)$ whenever $w_b \ne 0$ and $w_f \ne 0$. -/
theorem deriv_iterateApprox_five_five_zero_ne_zero {wb wf : ℂ} (hwb : wb ≠ 0) (hwf : wf ≠ 0) :
    deriv (iterateApprox wb wf 5 5) 0 ≠ 0 := by
  rw [deriv_iterateApprox_five_five_zero]
  exact mul_ne_zero hwf (pow_ne_zero 4 hwb)

/-- Numerical check at the Figure 2 parameter setting $w_b = w_f = 0.45 = 9 / 20$:
$A'_{5,5}(0) = (9 / 20)^5 \ne 0$. -/
theorem deriv_iterateApprox_five_five_zero_fig2 :
    deriv (iterateApprox (9 / 20 : ℂ) (9 / 20 : ℂ) 5 5) 0 = (9 / 20 : ℂ) ^ 5 ∧
      deriv (iterateApprox (9 / 20 : ℂ) (9 / 20 : ℂ) 5 5) 0 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [deriv_iterateApprox_five_five_zero]
    ring
  · exact deriv_iterateApprox_five_five_zero_ne_zero (by norm_num) (by norm_num)

end Papers.arxiv_2305_10117
