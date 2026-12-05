module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.RecurrencePolys

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Explicit `${}_4F_3(1)` and `${}_2F_1` Representations of Associated Meixner Polynomials

This module formalizes under standard Lean axioms the explicit terminating `${}_4F_3(1)` and
`${}_2F_1` hypergeometric representations of the associated Meixner polynomials
`assocMeixnerPoly`, the associated Meixner–Pollaczek polynomials `assocMeixnerPollaczekPoly`, and
the classical Meixner polynomials `meixnerPoly`, together with the $\gamma + \beta = 1$ reduction
to shifted classical Meixner polynomials.

## Main declarations

* `Papers.«arxiv-2306.05371».ampTerm`, `Papers.«arxiv-2306.05371».ampTerm_def`,
  `Papers.«arxiv-2306.05371».ampTerm_of_le`, `Papers.«arxiv-2306.05371».ampTerm_of_gt`,
  `Papers.«arxiv-2306.05371».ampTerm_zero`: pole-free bivariate hypergeometric summand supported
  on $k + j \le n$.
* `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_eq_doubleSum_tilde`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_eq_doubleSum`: pole-free bivariate expansions
  of $\mathscr{M}_n(x; \beta, c, \gamma)$ in powers of $(1 - c) / c$ and $c - 1$.
* `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_eq_sum_generalized_tilde`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_eq_sum_terminating4F3One`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_eq_sum_generalized`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_real_eq_sum_terminating4F3One`: terminating
  `${}_4F_3(1)` representations of $\mathscr{M}_n(x; \beta, c, \gamma)$ in powers of
  $\tilde{c} = (c - 1) / c$ and $1 - c$, plus the real positivity-regime specialization.
* `Papers.«arxiv-2306.05371».eval_assocMeixnerPollaczekPoly_eq_sum_terminating4F3One`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPollaczekPoly_eq_sum_generalized`: Luo–Raina
  `${}_4F_3(1)` representations of $\mathscr{P}_n^{(\nu)}(x; \varphi, \gamma)$.
* `Papers.«arxiv-2306.05371».eval_meixnerPoly_eq_sum_choose`,
  `Papers.«arxiv-2306.05371».eval_meixnerPoly_eq_terminatingGeneralized`,
  `Papers.«arxiv-2306.05371».eval_meixnerPoly_eq_ordinaryHypergeometric`: classical Meixner
  $\gamma = 0$ finite sum and `${}_2F_1` representations.
* `Papers.«arxiv-2306.05371».assocMeixnerPoly_one_sub_eq_meixnerPoly`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_one_sub_eq_meixnerPoly`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_one_sub_eq_sum`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_one_sub_eq_ordinaryHypergeometric`: reduction
  at $\gamma + \beta = 1$ to shifted classical Meixner polynomials and `${}_2F_1` series.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Subsection 2.1:
* `\eqref{AMPP_4F3}` (lines 107–117): `eval_assocMeixnerPollaczekPoly_eq_sum_terminating4F3One`,
  `eval_assocMeixnerPollaczekPoly_eq_sum_generalized`.
* Proposition 2.1, `\eqref{AMP_4F3}` (lines 130–144): `eval_assocMeixnerPoly_eq_doubleSum`,
  `eval_assocMeixnerPoly_eq_sum_terminating4F3One`, `eval_assocMeixnerPoly_eq_sum_generalized`,
  `eval_assocMeixnerPoly_real_eq_sum_terminating4F3One`.
* `\eqref{AMP_4F3_2}` (lines 145–157): `eval_assocMeixnerPoly_eq_doubleSum_tilde`,
  `eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde`,
  `eval_assocMeixnerPoly_eq_sum_generalized_tilde`.
* `\eqref{Meixner_poly}` (lines 157–165): `eval_meixnerPoly_eq_sum_choose`,
  `eval_meixnerPoly_eq_terminatingGeneralized`, `eval_meixnerPoly_eq_ordinaryHypergeometric`.
* `\eqref{MP_2}` and connection formula (lines 166–179):
  `assocMeixnerPoly_one_sub_eq_meixnerPoly`, `eval_assocMeixnerPoly_one_sub_eq_meixnerPoly`,
  `eval_assocMeixnerPoly_one_sub_eq_sum`, `eval_assocMeixnerPoly_one_sub_eq_ordinaryHypergeometric`.

-/

public section

namespace Papers.arxiv_2306_05371

open Finset

/-- Pole-free bivariate hypergeometric summand for the associated Meixner polynomial expansion in
powers of $(1 - c) / c$, supported on $k + j \le n$. -/
noncomputable def ampTerm (K : Type*) [Field K] (x β γ : K) (n k j : ℕ) : K :=
  if k + j ≤ n then
    (-1 : K) ^ j / (((n - k - j).factorial : K) * (j.factorial : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + β + (k : K) + (j : K)) *
      (ascPochhammer K k).eval (γ - x + (j : K)) *
      (ascPochhammer K j).eval (γ + β - 1) * (ascPochhammer K j).eval γ
  else 0

/-- Definitional unfolding of `ampTerm`. -/
theorem ampTerm_def (K : Type*) [Field K] (x β γ : K) (n k j : ℕ) :
    ampTerm K x β γ n k j = if k + j ≤ n then
      (-1 : K) ^ j / (((n - k - j).factorial : K) * (j.factorial : K)) *
        (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
        (ascPochhammer K (n - k - j)).eval (γ + β + (k : K) + (j : K)) *
        (ascPochhammer K k).eval (γ - x + (j : K)) *
        (ascPochhammer K j).eval (γ + β - 1) * (ascPochhammer K j).eval γ
      else 0 := by rfl

/-- Evaluation of `ampTerm` inside the triangular support $k + j \le n$. -/
theorem ampTerm_of_le (K : Type*) [Field K] (x β γ : K) {n k j : ℕ} (hkj : k + j ≤ n) :
    ampTerm K x β γ n k j = (-1 : K) ^ j / (((n - k - j).factorial : K) * (j.factorial : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
      (ascPochhammer K (n - k - j)).eval (γ + β + (k : K) + (j : K)) *
      (ascPochhammer K k).eval (γ - x + (j : K)) *
      (ascPochhammer K j).eval (γ + β - 1) * (ascPochhammer K j).eval γ := by
  rw [ampTerm_def, ite_eq_left hkj]

/-- Vanishing of `ampTerm` outside the triangular support $k + j \le n$. -/
@[simp]
theorem ampTerm_of_gt (K : Type*) [Field K] (x β γ : K) {n k j : ℕ} (hkj : n < k + j) :
    ampTerm K x β γ n k j = 0 := by rw [ampTerm_def, ite_eq_right (not_le.mpr hkj)]

/-- Initial value `ampTerm K x β γ 0 0 0 = 1`. -/
@[simp, grind =]
theorem ampTerm_zero (K : Type*) [Field K] (x β γ : K) : ampTerm K x β γ 0 0 0 = 1 := by
  simp [ampTerm_def]

private lemma ampTerm_recurrence_pos {K : Type*} [Field K] [CharZero K] (x β γ : K) (n l j : ℕ) :
    ampTerm K x β γ (n + 1) (l + 1) j - (-x + (n : K) + γ) * ampTerm K x β γ n l j -
      (2 * ((n : K) + γ) + β) * ampTerm K x β γ n (l + 1) j +
      (if n = 0 then 0 else ((n : K) + γ) * ((n : K) + γ + β - 1) *
        (ampTerm K x β γ (n - 1) (l + 1) j + ampTerm K x β γ (n - 1) l j)) = 0 := by
  by_cases hlt : n < l + j
  · rw [ampTerm_of_gt K x β γ (by omega), ampTerm_of_gt K x β γ hlt,
      ampTerm_of_gt K x β γ (by omega)]
    cases n with
    | zero => simp
    | succ m => rw [ampTerm_of_gt K x β γ (by omega), ampTerm_of_gt K x β γ (by omega)]; simp
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rw [ampTerm_of_le K x β γ (by omega), ampTerm_of_le K x β γ le_rfl,
        ampTerm_of_gt K x β γ (by omega), show (l + j) + 1 - (l + 1) - j = 0 by omega,
        show (l + j) - l - j = 0 by omega, ascPochhammer_succ_eval l (γ - x + (j : K)),
        show (if l + j = 0 then (0 : K) else (((l + j : ℕ) : K) + γ) *
            (((l + j : ℕ) : K) + γ + β - 1) *
            (ampTerm K x β γ (l + j - 1) (l + 1) j + ampTerm K x β γ (l + j - 1) l j)) = 0 by
          split_ifs with hz; · rfl
          · rw [ampTerm_of_gt K x β γ (by omega), ampTerm_of_gt K x β γ (by omega)]; ring]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ascPochhammer_zero,
        Polynomial.eval_one, mul_one]; push_cast; ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h_eq1 | h_ge2
      · rw [← h_eq1, ite_eq_right (by omega), ampTerm_of_le K x β γ (by omega),
          ampTerm_of_le K x β γ (by omega), ampTerm_of_le K x β γ (by omega),
          ampTerm_of_gt K x β γ (by omega), ampTerm_of_le K x β γ (by omega),
          show (l + j + 1) + 1 - (l + 1) - j = 1 by omega, show (l + j + 1) - l - j = 1 by omega,
          show (l + j + 1) - (l + 1) - j = 0 by omega, show (l + j + 1 - 1) - l - j = 0 by omega,
          ascPochhammer_succ_eval l (γ - x + (j : K))]
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
          ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X, mul_one,
          zero_add]; push_cast; ring
      · obtain ⟨r, rfl⟩ : ∃ r, n = (l + j + 2) + r := ⟨n - (l + j + 2), by omega⟩
        rw [ite_eq_right (by omega), ampTerm_of_le K x β γ (by omega),
          ampTerm_of_le K x β γ (by omega), ampTerm_of_le K x β γ (by omega),
          ampTerm_of_le K x β γ (by omega), ampTerm_of_le K x β γ (by omega),
          show ((l + j + 2) + r) + 1 - (l + 1) - j = r + 2 by omega,
          show ((l + j + 2) + r) - l - j = r + 2 by omega,
          show ((l + j + 2) + r) - (l + 1) - j = r + 1 by omega,
          show (((l + j + 2) + r) - 1) - (l + 1) - j = r by omega,
          show (((l + j + 2) + r) - 1) - l - j = r + 1 by omega]
        have hfac2 : ((r + 2).factorial : K) = ((r : K) + 2) * ((r + 1).factorial : K) := by
          rw [show r + 2 = (r + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
        have hfac1 : ((r + 1).factorial : K) = ((r : K) + 1) * (r.factorial : K) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hr2_ne : (r : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
        have hr1_ne : (r : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
        have hrf_ne : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
        have hjf_ne : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        have hp_step2 : ∀ u : K, (ascPochhammer K (r + 2)).eval u =
            (ascPochhammer K r).eval u * (u + (r : K)) * (u + (r : K) + 1) := fun u ↦ by
          rw [show r + 2 = (r + 1) + 1 from rfl, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
          push_cast; ring
        have hp_left2 : ∀ u : K, (ascPochhammer K (r + 2)).eval u =
            u * (ascPochhammer K r).eval (u + 1) * (u + 1 + (r : K)) := fun u ↦ by
          rw [show r + 2 = (r + 1) + 1 from rfl, Hypergeometric.ascPochhammer_eval_succ_left,
            ascPochhammer_succ_eval]; ring
        rw [show (-1 : K) ^ j / (((r + 1).factorial : K) * (j.factorial : K)) =
            ((-1 : K) ^ j / (((r + 2).factorial : K) * (j.factorial : K))) * ((r : K) + 2) by
              rw [hfac2]; field_simp [hr2_ne, hr1_ne, hrf_ne, hjf_ne],
          show (-1 : K) ^ j / ((r.factorial : K) * (j.factorial : K)) =
            ((-1 : K) ^ j / (((r + 2).factorial : K) * (j.factorial : K))) *
              (((r : K) + 2) * ((r : K) + 1)) by
              rw [hfac2, hfac1]; field_simp [hr2_ne, hr1_ne, hrf_ne, hjf_ne],
          hp_step2 (γ + 1 + ((l + 1 : ℕ) : K) + (j : K)),
          hp_step2 (γ + β + ((l + 1 : ℕ) : K) + (j : K)),
          hp_left2 (γ + 1 + (l : K) + (j : K)), hp_left2 (γ + β + (l : K) + (j : K)),
          ascPochhammer_succ_eval r (γ + 1 + ((l + 1 : ℕ) : K) + (j : K)),
          ascPochhammer_succ_eval r (γ + β + ((l + 1 : ℕ) : K) + (j : K)),
          Hypergeometric.ascPochhammer_eval_succ_left r (γ + 1 + (l : K) + (j : K)),
          Hypergeometric.ascPochhammer_eval_succ_left r (γ + β + (l : K) + (j : K)),
          ascPochhammer_succ_eval l (γ - x + (j : K)),
          show γ + 1 + (l : K) + (j : K) + 1 = γ + 1 + ((l + 1 : ℕ) : K) + (j : K) by
            push_cast; ring,
          show γ + β + (l : K) + (j : K) + 1 = γ + β + ((l + 1 : ℕ) : K) + (j : K) by
            push_cast; ring]
        push_cast; ring

private lemma ampTerm_recurrence_zero {K : Type*} [Field K] [CharZero K] (x β γ : K) {n j : ℕ}
    (hj : j ≤ n + 1) :
    ampTerm K x β γ (n + 1) 0 j - (2 * ((n : K) + γ) + β) * ampTerm K x β γ n 0 j +
      (if n = 0 then 0 else ((n : K) + γ) * ((n : K) + γ + β - 1) * ampTerm K x β γ (n - 1) 0 j) =
      (-1 : K) ^ j * (ascPochhammer K (n + 1)).eval γ *
        (ascPochhammer K (n + 1)).eval (γ + β - 1) /
        (((n + 1 - j).factorial : K) * (j.factorial : K)) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [ampTerm_of_le K x β γ (by omega), ampTerm_of_gt K x β γ (by omega),
      show (if n = 0 then (0 : K) else ((n : K) + γ) * ((n : K) + γ + β - 1) *
        ampTerm K x β γ (n - 1) 0 (n + 1)) = 0 by
        split_ifs with hz; · rfl
        · rw [ampTerm_of_gt K x β γ (by omega), mul_zero]]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
      ascPochhammer_zero, Polynomial.eval_one, mul_one, mul_zero, sub_zero, add_zero]; ring
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt2
    · cases j with
      | zero =>
        rw [ampTerm_of_le K x β γ (by omega), ampTerm_of_le K x β γ (by omega)]
        simp only [↓reduceIte, add_zero, Nat.sub_zero, Nat.factorial_one, Nat.factorial_zero,
          Nat.cast_one, mul_one, div_one, pow_zero, ascPochhammer_one, ascPochhammer_zero,
          Polynomial.eval_X, Polynomial.eval_one, Nat.cast_zero, zero_add]; ring
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), ampTerm_of_le K x β γ (by omega),
          ampTerm_of_le K x β γ (by omega), ampTerm_of_gt K x β γ (by omega),
          show (m + 1) + 1 - 0 - (m + 1) = 1 by omega, show (m + 1) - 0 - (m + 1) = 0 by omega,
          show (m + 1) + 1 - (m + 1) = 1 by omega, ascPochhammer_succ_eval (m + 1) γ,
          ascPochhammer_succ_eval (m + 1) (γ + β - 1)]
        simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, one_mul,
          ascPochhammer_one, ascPochhammer_zero, Polynomial.eval_X, Polynomial.eval_one, mul_one,
          mul_zero, add_zero]; push_cast; ring
    · obtain ⟨r, rfl⟩ : ∃ r, n = (j + 1) + r := ⟨n - (j + 1), by omega⟩
      rw [ite_eq_right (by omega), ampTerm_of_le K x β γ (by omega),
        ampTerm_of_le K x β γ (by omega), ampTerm_of_le K x β γ (by omega),
        show ((j + 1) + r) + 1 - 0 - j = r + 2 by omega,
        show ((j + 1) + r) - 0 - j = r + 1 by omega,
        show (((j + 1) + r) - 1) - 0 - j = r by omega,
        show ((j + 1) + r) + 1 - j = r + 2 by omega]
      have hfac2 : ((r + 2).factorial : K) = ((r : K) + 2) * ((r + 1).factorial : K) := by
        rw [show r + 2 = (r + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
      have hfac1 : ((r + 1).factorial : K) = ((r : K) + 1) * (r.factorial : K) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hr2_ne : (r : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
      have hr1_ne : (r : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hrf_ne : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hjf_ne : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hp_step2 : ∀ u : K, (ascPochhammer K (r + 2)).eval u =
          (ascPochhammer K r).eval u * (u + (r : K)) * (u + (r : K) + 1) := fun u ↦ by
        rw [show r + 2 = (r + 1) + 1 from rfl, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        push_cast; ring
      have hp_split : ∀ u : K, (ascPochhammer K (((j + 1) + r) + 1)).eval u =
          (ascPochhammer K j).eval u * (u + (j : K)) *
            (ascPochhammer K r).eval (u + (j : K) + 1) * (u + (j : K) + 1 + (r : K)) := fun u ↦ by
        rw [show ((j + 1) + r) + 1 = j + (r + 2) by omega,
          Hypergeometric.ascPochhammer_eval_add j (r + 2) u,
          show r + 2 = (r + 1) + 1 from rfl, Hypergeometric.ascPochhammer_eval_succ_left,
          ascPochhammer_succ_eval]; ring
      rw [show (-1 : K) ^ j / (((r + 1).factorial : K) * (j.factorial : K)) =
          ((-1 : K) ^ j / (((r + 2).factorial : K) * (j.factorial : K))) * ((r : K) + 2) by
            rw [hfac2]; field_simp [hr2_ne, hr1_ne, hrf_ne, hjf_ne],
        show (-1 : K) ^ j / ((r.factorial : K) * (j.factorial : K)) =
          ((-1 : K) ^ j / (((r + 2).factorial : K) * (j.factorial : K))) *
            (((r : K) + 2) * ((r : K) + 1)) by
            rw [hfac2, hfac1]; field_simp [hr2_ne, hr1_ne, hrf_ne, hjf_ne],
        ascPochhammer_zero, Polynomial.eval_one, hp_step2 (γ + 1 + (0 : ℕ) + (j : K)),
        hp_step2 (γ + β + (0 : ℕ) + (j : K)), ascPochhammer_succ_eval r (γ + 1 + (0 : ℕ) + (j : K)),
        ascPochhammer_succ_eval r (γ + β + (0 : ℕ) + (j : K)), hp_split γ, hp_split (γ + β - 1),
        show γ + (j : K) + 1 = γ + 1 + (0 : ℕ) + (j : K) by push_cast; ring,
        show γ + β - 1 + (j : K) + 1 = γ + β + (0 : ℕ) + (j : K) by push_cast; ring]
      push_cast; ring

private lemma sum_ampTerm_recurrence_zero {K : Type*} [Field K] [CharZero K] (x β γ : K) (n : ℕ) :
    (∑ j ∈ range (n + 2),
      (ampTerm K x β γ (n + 1) 0 j - (2 * ((n : K) + γ) + β) * ampTerm K x β γ n 0 j +
        (if n = 0 then 0 else ((n : K) + γ) * ((n : K) + γ + β - 1) *
          ampTerm K x β γ (n - 1) 0 j))) = 0 := by
  have hcongr : ∀ j ∈ range (n + 2),
      ampTerm K x β γ (n + 1) 0 j - (2 * ((n : K) + γ) + β) * ampTerm K x β γ n 0 j +
        (if n = 0 then 0 else ((n : K) + γ) * ((n : K) + γ + β - 1) *
          ampTerm K x β γ (n - 1) 0 j) =
        ((ascPochhammer K (n + 1)).eval γ * (ascPochhammer K (n + 1)).eval (γ + β - 1) /
          ((n + 1).factorial : K)) * ((-1 : K) ^ j * ((n + 1).choose j : K)) := by
    intro j hj; have hle : j ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [ampTerm_recurrence_zero x β γ hle]
    have hch : (((n + 1).choose j : K)) * (j.factorial : K) * (((n + 1 - j).factorial : K)) =
        ((n + 1).factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hnf : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hsf : (((n + 1 - j).factorial : K)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n + 1 - j).factorial_ne_zero
    have hcj : (((n + 1).choose j : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    rw [← hch]; field_simp [hnf, hjf, hsf, hcj]
  rw [sum_congr rfl hcongr, ← mul_sum]
  have hpow := add_pow (-1 : K) 1 (n + 1)
  rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero n)] at hpow
  rw [(sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]).symm.trans hpow.symm, mul_zero]

/-- Pole-free bivariate hypergeometric expansion of $\mathscr{M}_n(x; \beta, c, \gamma)$ in powers
of $(1 - c) / c$ over any characteristic-zero field `K` with $c \ne 0$. -/
theorem eval_assocMeixnerPoly_eq_doubleSum_tilde (K : Type*) [Field K] [CharZero K] (β : K)
    {c : K} (γ x : K) (n : ℕ) (hc : c ≠ 0) :
    (assocMeixnerPoly K β c γ n).eval x =
      ∑ k ∈ range (n + 1), ((1 - c) / c) ^ k * ∑ j ∈ range (n - k + 1), ampTerm K x β γ n k j := by
  let w : K := (1 - c) / c
  let D_ext : ℕ → ℕ → ℕ → K := fun m M k ↦ ∑ j ∈ range (M + 1), ampTerm K x β γ m k j
  have hD_eq : ∀ m M k : ℕ, m ≤ M →
      (∑ j ∈ range (m - k + 1), ampTerm K x β γ m k j) = D_ext m M k := fun m M k hmM ↦
    sum_subset (range_mono (by omega)) fun j _ hnot ↦ ampTerm_of_gt K x β γ
      (by have : ¬ j < m - k + 1 := fun h ↦ hnot (mem_range.mpr h); omega)
  have hD_gt : ∀ m M k : ℕ, m < k → D_ext m M k = 0 := fun m M k hmk ↦
    sum_eq_zero fun j _ ↦ ampTerm_of_gt K x β γ (by omega)
  let q : ℕ → K := fun m ↦
    ∑ k ∈ range (m + 1), w ^ k * ∑ j ∈ range (m - k + 1), ampTerm K x β γ m k j
  have hq_ext : ∀ m M : ℕ, m ≤ M → q m = ∑ k ∈ range (M + 1), w ^ k * D_ext m M k := by
    intro m M hmM
    refine (sum_congr rfl fun k _ ↦ by rw [hD_eq m M k hmM]).trans
      (sum_subset (range_mono (Nat.succ_le_succ hmM)) fun k _ hnot ↦ ?_)
    rw [hD_gt m M k (by have : ¬ k < m + 1 := fun h ↦ hnot (mem_range.mpr h); omega), mul_zero]
  change (assocMeixnerPoly K β c γ n).eval x = q n; rw [assocMeixnerPoly_def]; symm
  refine eq_eval_threeTermPoly_of_recurrence (q := q) (by simp [q]) (fun _ _ ↦ hc) fun m _ ↦ ?_
  have hw_mul : ∀ f : ℕ → K, f (m + 1) = 0 →
      w * (∑ k ∈ range (m + 2), w ^ k * f k) = ∑ l ∈ range (m + 1), w ^ (l + 1) * f l := by
    intro f hf0; rw [sum_range_succ _ (m + 1), hf0, mul_zero, add_zero, mul_sum]
    exact sum_congr rfl fun l _ ↦ by rw [← mul_assoc, ← pow_succ']
  have hq_succ := hq_ext (m + 1) (m + 1) le_rfl; have hq_curr := hq_ext m (m + 1) (Nat.le_succ m)
  have hq_prev : (if m = 0 then 0 else q (m - 1)) =
      ∑ k ∈ range (m + 2), w ^ k * (if m = 0 then 0 else D_ext (m - 1) (m + 1) k) := by
    split_ifs with hm0; · simp
    · exact hq_ext (m - 1) (m + 1) (by omega)
  suffices hdiff : q (m + 1) - (2 * ((m : K) + γ) + β) * q m +
      ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1)) -
      w * ((-x + (m : K) + γ) * q m -
        ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1))) = 0 by
    have hcw : c * w = 1 - c := mul_div_cancel₀ (1 - c) hc
    have hc_rel : c * (q (m + 1) - (2 * ((m : K) + γ) + β) * q m +
        ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1)) -
        w * ((-x + (m : K) + γ) * q m -
          ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1)))) =
        c * q (m + 1) - (((c - 1) * x + ((c + 1) * ((m : K) + γ) + β * c)) * q m -
          ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1))) := by
      linear_combination ((-x + (m : K) + γ) * q m -
        ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1))) * (-hcw)
    rw [hdiff, mul_zero] at hc_rel; exact sub_eq_zero.mp hc_rel.symm
  have hw_q : w * ((-x + (m : K) + γ) * q m -
      ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1))) =
      ∑ l ∈ range (m + 1), w ^ (l + 1) * ((-x + (m : K) + γ) * D_ext m (m + 1) l -
        ((m : K) + γ) * ((m : K) + γ + β - 1) *
          (if m = 0 then 0 else D_ext (m - 1) (m + 1) l)) := by
    rw [hq_curr, hq_prev, mul_sum, mul_sum, ← sum_sub_distrib,
      (sum_congr rfl fun k _ ↦ by ring : _ = ∑ k ∈ range (m + 2), w ^ k *
        ((-x + (m : K) + γ) * D_ext m (m + 1) k - ((m : K) + γ) * ((m : K) + γ + β - 1) *
          (if m = 0 then 0 else D_ext (m - 1) (m + 1) k)))]
    refine hw_mul _ ?_
    rw [hD_gt m (m + 1) (m + 1) (Nat.lt_succ_self m)]
    split_ifs with hm0; · ring
    · rw [hD_gt (m - 1) (m + 1) (m + 1) (by omega)]; ring
  have hmain : q (m + 1) - (2 * ((m : K) + γ) + β) * q m +
      ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else q (m - 1)) =
      (D_ext (m + 1) (m + 1) 0 - (2 * ((m : K) + γ) + β) * D_ext m (m + 1) 0 +
        ((m : K) + γ) * ((m : K) + γ + β - 1) * (if m = 0 then 0 else D_ext (m - 1) (m + 1) 0)) +
      ∑ l ∈ range (m + 1), w ^ (l + 1) *
        (D_ext (m + 1) (m + 1) (l + 1) - (2 * ((m : K) + γ) + β) * D_ext m (m + 1) (l + 1) +
          ((m : K) + γ) * ((m : K) + γ + β - 1) *
            (if m = 0 then 0 else D_ext (m - 1) (m + 1) (l + 1))) := by
    rw [hq_succ, hq_curr, hq_prev, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
      sum_range_succ' _ (m + 1)]
    simp only [pow_zero, one_mul]; rw [add_comm]; congr 1; exact sum_congr rfl fun l _ ↦ by ring
  rw [hmain, hw_q, add_sub_assoc, ← sum_sub_distrib]
  have hzero0 : D_ext (m + 1) (m + 1) 0 - (2 * ((m : K) + γ) + β) * D_ext m (m + 1) 0 +
      ((m : K) + γ) * ((m : K) + γ + β - 1) *
        (if m = 0 then 0 else D_ext (m - 1) (m + 1) 0) = 0 := by
    cases m with
    | zero =>
      simp only [↓reduceIte, mul_zero, add_zero]; dsimp only [D_ext]
      rw [← sum_ampTerm_recurrence_zero x β γ 0]
      simp only [↓reduceIte, add_zero, mul_sum, ← sum_sub_distrib]
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      dsimp only [D_ext]; rw [← sum_ampTerm_recurrence_zero x β γ (r + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [hzero0, zero_add]
  refine sum_eq_zero fun l _ ↦ ?_
  rw [← mul_sub]
  suffices hinner : D_ext (m + 1) (m + 1) (l + 1) -
      (2 * ((m : K) + γ) + β) * D_ext m (m + 1) (l + 1) +
      ((m : K) + γ) * ((m : K) + γ + β - 1) *
        (if m = 0 then 0 else D_ext (m - 1) (m + 1) (l + 1)) -
      ((-x + (m : K) + γ) * D_ext m (m + 1) l - ((m : K) + γ) * ((m : K) + γ + β - 1) *
        (if m = 0 then 0 else D_ext (m - 1) (m + 1) l)) = 0 by rw [hinner, mul_zero]
  cases m with
  | zero =>
    simp only [↓reduceIte, mul_zero, add_zero, sub_zero]; dsimp only [D_ext]
    rw [← sum_eq_zero (s := range 2) fun j _ ↦ ampTerm_recurrence_pos x β γ 0 l j]
    simp only [↓reduceIte, add_zero, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    dsimp only [D_ext]
    rw [← sum_eq_zero (s := range (r + 3)) fun j _ ↦ ampTerm_recurrence_pos x β γ (r + 1) l j]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring

/-- Pole-free bivariate hypergeometric expansion of $\mathscr{M}_n(x; \beta, c, \gamma)$ in powers
of $c - 1$ over any characteristic-zero field `K` with $c \ne 0$. -/
theorem eval_assocMeixnerPoly_eq_doubleSum (K : Type*) [Field K] [CharZero K] (β : K) {c : K}
    (γ x : K) (n : ℕ) (hc : c ≠ 0) :
    (assocMeixnerPoly K β c γ n).eval x =
      c⁻¹ ^ n * ∑ k ∈ range (n + 1),
        (c - 1) ^ k * ∑ j ∈ range (n - k + 1), ampTerm K (-β - x) β γ n k j := by
  rw [eval_assocMeixnerPoly_reflect K β γ x n hc,
    eval_assocMeixnerPoly_eq_doubleSum_tilde K β γ (-β - x) n (inv_ne_zero hc),
    show (1 - c⁻¹) / c⁻¹ = c - 1 by field_simp [hc]]

private lemma ascPochhammer_eval_neg_natCast_eq_div {K : Type*} [Field K] [CharZero K] {k m : ℕ}
    (hkm : k ≤ m) :
    (ascPochhammer K k).eval (-(m : K)) =
      (-1 : K) ^ k * (m.factorial : K) / (((m - k).factorial : K)) := by
  have h1 := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) m k
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsf : (((m - k).factorial : K)) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
  have hch : (m.choose k : K) * (k.factorial : K) * (((m - k).factorial : K)) =
      (m.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  rw [div_eq_iff hkf] at h1; rw [h1, ← hch]; field_simp [hsf]

/-- Second explicit representation of $\mathscr{M}_n(x; \beta, c, \gamma)$ in powers of
$\tilde{c} = (c - 1) / c$ via `Hypergeometric.terminating4F3One`. -/
theorem eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde (K : Type*) [Field K] [CharZero K]
    (β : K) {c : K} (γ x : K) {n : ℕ} (hc : c ≠ 0)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγβ : (ascPochhammer K n).eval (γ + β) ≠ 0)
    (hγx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocMeixnerPoly K β c γ n).eval x =
      (ascPochhammer K n).eval (γ + 1) * (ascPochhammer K n).eval (γ + β) / (n.factorial : K) *
        ∑ k ∈ range (n + 1), ((c - 1) / c) ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ + β)) *
          Hypergeometric.terminating4F3One (n - k) (γ - x + (k : K)) (γ + β - 1) γ
            (γ - x) (γ + β + (k : K)) (γ + 1 + (k : K)) := by
  rw [eval_assocMeixnerPoly_eq_doubleSum_tilde K β γ x n hc, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.terminating4F3One_def, Hypergeometric.terminatingGeneralized_def]
  simp_rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [ampTerm_of_le K x β γ (by omega), Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  have hp_γ1 : (ascPochhammer K n).eval (γ + 1) =
      (ascPochhammer K k).eval (γ + 1) * (ascPochhammer K j).eval (γ + 1 + (k : K)) *
        (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) := by
    conv_lhs => rw [show n = k + j + (n - k - j) by omega]
    rw [Hypergeometric.ascPochhammer_eval_add (k + j) (n - k - j) (γ + 1),
      Hypergeometric.ascPochhammer_eval_add k j (γ + 1),
      show γ + 1 + ((k + j : ℕ) : K) = γ + 1 + (k : K) + (j : K) by push_cast; ring]
  have hp_γβ : (ascPochhammer K n).eval (γ + β) =
      (ascPochhammer K k).eval (γ + β) * (ascPochhammer K j).eval (γ + β + (k : K)) *
        (ascPochhammer K (n - k - j)).eval (γ + β + (k : K) + (j : K)) := by
    conv_lhs => rw [show n = k + j + (n - k - j) by omega]
    rw [Hypergeometric.ascPochhammer_eval_add (k + j) (n - k - j) (γ + β),
      Hypergeometric.ascPochhammer_eval_add k j (γ + β),
      show γ + β + ((k + j : ℕ) : K) = γ + β + (k : K) + (j : K) by push_cast; ring]
  have hp_γx : (ascPochhammer K k).eval (γ - x) * (ascPochhammer K j).eval (γ - x + (k : K)) =
      (ascPochhammer K j).eval (γ - x) * (ascPochhammer K k).eval (γ - x + (j : K)) := by
    rw [← Hypergeometric.ascPochhammer_eval_add k j (γ - x), Nat.add_comm k j,
      Hypergeometric.ascPochhammer_eval_add j k (γ - x)]
  have hγ1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hγ1
  have hγ1_j := left_ne_zero_of_mul
    (right_ne_zero_of_mul (by rw [mul_assoc] at hp_γ1; exact hp_γ1 ▸ hγ1))
  have hγβ_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hγβ
  have hγβ_j := left_ne_zero_of_mul
    (right_ne_zero_of_mul (by rw [mul_assoc] at hp_γβ; exact hp_γβ ▸ hγβ))
  have hγx_j := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (m := j) (by omega) hγx
  have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnkf : (((n - k).factorial : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hnkjf : (((n - k - j).factorial : K)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n - k - j).factorial_ne_zero
  have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hw_eq : ((1 - c) / c) ^ k = ((c - 1) / c) ^ k * (-1 : K) ^ k := by
    rw [← mul_pow]; congr 1; ring
  generalize ((c - 1) / c) ^ k = wc at hw_eq ⊢
  rw [hw_eq, ascPochhammer_eval_neg_natCast_eq_div hkn, ascPochhammer_eval_neg_natCast_eq_div hj_le,
    hp_γ1, hp_γβ]
  field_simp [hγ1_k, hγ1_j, hγβ_k, hγβ_j, hγx_j, hnf, hnkf, hnkjf, hjf]
  linear_combination wc * (ascPochhammer K (n - k - j)).eval (γ + 1 + (k : K) + (j : K)) *
    (ascPochhammer K (n - k - j)).eval (γ + β + (k : K) + (j : K)) *
    (ascPochhammer K j).eval (γ + β - 1) * (ascPochhammer K j).eval γ * hp_γx.symm

/-- Topological-field `Hypergeometric.generalized` form of
`eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde`. -/
theorem eval_assocMeixnerPoly_eq_sum_generalized_tilde (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] (β : K) {c : K} (γ x : K) {n : ℕ} (hc : c ≠ 0)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγβ : (ascPochhammer K n).eval (γ + β) ≠ 0)
    (hγx : (ascPochhammer K n).eval (γ - x) ≠ 0) :
    (assocMeixnerPoly K β c γ n).eval x =
      (ascPochhammer K n).eval (γ + 1) * (ascPochhammer K n).eval (γ + β) / (n.factorial : K) *
        ∑ k ∈ range (n + 1), ((c - 1) / c) ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ - x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ + β)) *
          Hypergeometric.generalized ![(k : K) - (n : K), γ - x + (k : K), γ + β - 1, γ]
            ![γ - x, γ + β + (k : K), γ + 1 + (k : K)] 1 := by
  rw [eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde K β γ x hc hγ1 hγβ hγx]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : K) = (k : K) - (n : K) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring]

/-- Explicit terminating `${}_4F_3(1)` representation of $\mathscr{M}_n(x; \beta, c, \gamma)$ in
powers of $1 - c$. -/
theorem eval_assocMeixnerPoly_eq_sum_terminating4F3One (K : Type*) [Field K] [CharZero K]
    (β : K) {c : K} (γ x : K) {n : ℕ} (hc : c ≠ 0)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγβ : (ascPochhammer K n).eval (γ + β) ≠ 0)
    (hγβx : (ascPochhammer K n).eval (γ + β + x) ≠ 0) :
    (assocMeixnerPoly K β c γ n).eval x =
      c⁻¹ ^ n *
        ((ascPochhammer K n).eval (γ + 1) * (ascPochhammer K n).eval (γ + β) / (n.factorial : K)) *
        ∑ k ∈ range (n + 1), (1 - c) ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ + β + x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ + β)) *
          Hypergeometric.terminating4F3One (n - k) (γ + β + x + (k : K)) (γ + β - 1) γ
            (γ + β + x) (γ + β + (k : K)) (γ + 1 + (k : K)) := by
  have harg : γ - (-β - x) = γ + β + x := by ring
  rw [eval_assocMeixnerPoly_reflect K β γ x n hc,
    eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde K β γ (-β - x) (inv_ne_zero hc) hγ1 hγβ
      (harg.symm ▸ hγβx),
    harg, show (c⁻¹ - 1) / c⁻¹ = 1 - c by field_simp [hc], mul_assoc]

/-- Topological-field `Hypergeometric.generalized` form of
`eval_assocMeixnerPoly_eq_sum_terminating4F3One`. -/
theorem eval_assocMeixnerPoly_eq_sum_generalized (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] (β : K) {c : K} (γ x : K) {n : ℕ} (hc : c ≠ 0)
    (hγ1 : (ascPochhammer K n).eval (γ + 1) ≠ 0)
    (hγβ : (ascPochhammer K n).eval (γ + β) ≠ 0)
    (hγβx : (ascPochhammer K n).eval (γ + β + x) ≠ 0) :
    (assocMeixnerPoly K β c γ n).eval x =
      c⁻¹ ^ n *
        ((ascPochhammer K n).eval (γ + 1) * (ascPochhammer K n).eval (γ + β) / (n.factorial : K)) *
        ∑ k ∈ range (n + 1), (1 - c) ^ k *
          ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (γ + β + x)) /
          ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (γ + β)) *
          Hypergeometric.generalized ![(k : K) - (n : K), γ + β + x + (k : K), γ + β - 1, γ]
            ![γ + β + x, γ + β + (k : K), γ + 1 + (k : K)] 1 := by
  rw [eval_assocMeixnerPoly_eq_sum_terminating4F3One K β γ x hc hγ1 hγβ hγβx]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : K) = (k : K) - (n : K) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring]

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval a = ∏ j ∈ range n, (a + (j : R)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- Real positivity-regime specialization of `eval_assocMeixnerPoly_eq_sum_terminating4F3One`. -/
theorem eval_assocMeixnerPoly_real_eq_sum_terminating4F3One {β c γ x : ℝ} {n : ℕ} (hc : 0 < c)
    (hγ : 0 ≤ γ) (hγβ : 0 < γ + β) (hx : ∀ j < n, γ + β + x + (j : ℝ) ≠ 0) :
    (assocMeixnerPoly ℝ β c γ n).eval x =
      c⁻¹ ^ n *
        ((ascPochhammer ℝ n).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + β) / (n.factorial : ℝ)) *
        ∑ k ∈ range (n + 1), (1 - c) ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ + β + x)) /
          ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ + β)) *
          Hypergeometric.terminating4F3One (n - k) (γ + β + x + (k : ℝ)) (γ + β - 1) γ
            (γ + β + x) (γ + β + (k : ℝ)) (γ + 1 + (k : ℝ)) := by
  refine eval_assocMeixnerPoly_eq_sum_terminating4F3One ℝ β γ x (n := n) hc.ne' ?_ ?_ ?_
  · rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  · rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  · rw [ascPochhammer_eval_eq_prod]
    exact prod_ne_zero_iff.mpr fun j hj ↦ hx j (mem_range.mp hj)

/-- Luo–Raina explicit `${}_4F_3(1)` representation of
$\mathscr{P}_n^{(\nu)}(x; \varphi, \gamma)$. -/
theorem eval_assocMeixnerPollaczekPoly_eq_sum_terminating4F3One (ν ϕ γ x : ℂ) {n : ℕ}
    (hγ1 : (ascPochhammer ℂ n).eval (γ + 1) ≠ 0)
    (hγν : (ascPochhammer ℂ n).eval (γ + 2 * ν) ≠ 0)
    (hγx : (ascPochhammer ℂ n).eval (γ + ν + Complex.I * x) ≠ 0) :
    (assocMeixnerPollaczekPoly ν ϕ γ n).eval x =
      (ascPochhammer ℂ n).eval (2 * ν + γ) / (n.factorial : ℂ) *
        ∑ k ∈ range (n + 1),
          Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * ϕ) *
            (Complex.exp (Complex.I * ϕ) - Complex.exp (-Complex.I * ϕ)) ^ k *
            ((ascPochhammer ℂ k).eval (-(n : ℂ)) *
              (ascPochhammer ℂ k).eval (γ + ν + Complex.I * x)) /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + 2 * ν)) *
            Hypergeometric.terminating4F3One (n - k) (γ + ν + Complex.I * x + (k : ℂ))
              (γ + 2 * ν - 1) γ (γ + ν + Complex.I * x) (γ + 2 * ν + (k : ℂ))
              (γ + 1 + (k : ℂ)) := by
  have harg : γ + 2 * ν + (Complex.I * x - ν) = γ + ν + Complex.I * x := by ring
  rw [eval_assocMeixnerPollaczekPoly_eq_assocMeixnerPoly ν ϕ γ x hγ1,
    eval_assocMeixnerPoly_eq_sum_terminating4F3One ℂ (2 * ν) γ (Complex.I * x - ν)
      (Complex.exp_ne_zero _) hγ1 hγν (harg.symm ▸ hγx),
    harg, show 2 * ν + γ = γ + 2 * ν by ring]
  have hexp_inv : (Complex.exp (-2 * Complex.I * ϕ))⁻¹ ^ n =
      Complex.exp (2 * Complex.I * (n : ℂ) * ϕ) := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
  have hexp_top : Complex.exp (-Complex.I * (n : ℂ) * ϕ) *
      Complex.exp (2 * Complex.I * (n : ℂ) * ϕ) = Complex.exp (Complex.I * (n : ℂ) * ϕ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hexp_inv, ← mul_assoc, show Complex.exp (-Complex.I * (n : ℂ) * ϕ) /
      (ascPochhammer ℂ n).eval (γ + 1) * (Complex.exp (2 * Complex.I * (n : ℂ) * ϕ) *
        ((ascPochhammer ℂ n).eval (γ + 1) * (ascPochhammer ℂ n).eval (γ + 2 * ν) /
          (n.factorial : ℂ))) = ((ascPochhammer ℂ n).eval (γ + 2 * ν) / (n.factorial : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * ϕ) by rw [← hexp_top]; field_simp [hγ1, hnf],
    mul_assoc, mul_sum (range (n + 1))]
  congr 1; refine sum_congr rfl fun k _ ↦ ?_
  have hexp_k : Complex.exp (Complex.I * (n : ℂ) * ϕ) *
      (1 - Complex.exp (-2 * Complex.I * ϕ)) ^ k =
      Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * ϕ) *
        (Complex.exp (Complex.I * ϕ) - Complex.exp (-Complex.I * ϕ)) ^ k := by
    rw [show 1 - Complex.exp (-2 * Complex.I * ϕ) =
        Complex.exp (-Complex.I * ϕ) *
          (Complex.exp (Complex.I * ϕ) - Complex.exp (-Complex.I * ϕ)) by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
        show -Complex.I * ϕ + Complex.I * ϕ = 0 by ring,
        show -Complex.I * ϕ + -Complex.I * ϕ = -2 * Complex.I * ϕ by ring, Complex.exp_zero],
      mul_pow, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2; ring
  linear_combination (((ascPochhammer ℂ k).eval (-(n : ℂ)) *
    (ascPochhammer ℂ k).eval (γ + ν + Complex.I * x)) /
    ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + 2 * ν)) *
    Hypergeometric.terminating4F3One (n - k) (γ + ν + Complex.I * x + (k : ℂ)) (γ + 2 * ν - 1) γ
      (γ + ν + Complex.I * x) (γ + 2 * ν + (k : ℂ)) (γ + 1 + (k : ℂ))) * hexp_k

/-- Explicit `Hypergeometric.generalized` `${}_4F_3(1)` representation of
$\mathscr{P}_n^{(\nu)}(x; \varphi, \gamma)$. -/
theorem eval_assocMeixnerPollaczekPoly_eq_sum_generalized (ν ϕ γ x : ℂ) {n : ℕ}
    (hγ1 : (ascPochhammer ℂ n).eval (γ + 1) ≠ 0)
    (hγν : (ascPochhammer ℂ n).eval (γ + 2 * ν) ≠ 0)
    (hγx : (ascPochhammer ℂ n).eval (γ + ν + Complex.I * x) ≠ 0) :
    (assocMeixnerPollaczekPoly ν ϕ γ n).eval x =
      (ascPochhammer ℂ n).eval (2 * ν + γ) / (n.factorial : ℂ) *
        ∑ k ∈ range (n + 1),
          Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * ϕ) *
            (Complex.exp (Complex.I * ϕ) - Complex.exp (-Complex.I * ϕ)) ^ k *
            ((ascPochhammer ℂ k).eval (-(n : ℂ)) *
              (ascPochhammer ℂ k).eval (γ + ν + Complex.I * x)) /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + 2 * ν)) *
            Hypergeometric.generalized
              ![(k : ℂ) - (n : ℂ), γ + ν + Complex.I * x + (k : ℂ), γ + 2 * ν - 1, γ]
              ![γ + ν + Complex.I * x, γ + 2 * ν + (k : ℂ), γ + 1 + (k : ℂ)] 1 := by
  rw [eval_assocMeixnerPollaczekPoly_eq_sum_terminating4F3One ν ϕ γ x hγ1 hγν hγx]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  rw [Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : ℂ) = (k : ℂ) - (n : ℂ) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring]

/-- Pole-free finite binomial-Pochhammer formula for the classical Meixner polynomial. -/
theorem eval_meixnerPoly_eq_sum_choose (K : Type*) [Field K] [CharZero K] (β : K) {c : K} (x : K)
    (n : ℕ) (hc : c ≠ 0) :
    (meixnerPoly K β c n).eval x = ∑ k ∈ range (n + 1),
      (n.choose k : K) * (ascPochhammer K (n - k)).eval (β + (k : K)) *
        (ascPochhammer K k).eval (-x) * ((1 - c) / c) ^ k := by
  rw [meixnerPoly_def, eval_assocMeixnerPoly_eq_doubleSum_tilde K β 0 x n hc]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [sum_eq_single 0]
  · rw [ampTerm_of_le K x β 0 (by omega)]
    simp only [Nat.cast_zero, add_zero, zero_add, zero_sub, Nat.sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, ascPochhammer_zero, Polynomial.eval_one]
    have hpoch_one : ∀ m : ℕ, (ascPochhammer K m).eval 1 = (m.factorial : K) := fun m ↦ by
      induction m with
      | zero => simp
      | succ r ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
    have hsplit := Hypergeometric.ascPochhammer_eval_add k (n - k) (1 : K)
    rw [Nat.add_sub_of_le hkn, hpoch_one n, hpoch_one k] at hsplit
    have hch : (n.choose k : K) * (k.factorial : K) * (((n - k).factorial : K)) =
        (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnkf : (((n - k).factorial : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have h1k : (ascPochhammer K (n - k)).eval (1 + (k : K)) / (((n - k).factorial : K)) =
        (n.choose k : K) := by
      rw [div_eq_iff hnkf]; exact mul_left_cancel₀ hkf (by rw [← hsplit, ← hch]; ring)
    rw [show ((1 - c) / c) ^ k *
        (1 / (((n - k).factorial : K)) * (ascPochhammer K (n - k)).eval (1 + (k : K)) *
          (ascPochhammer K (n - k)).eval (β + (k : K)) * (ascPochhammer K k).eval (-x)) =
      ((ascPochhammer K (n - k)).eval (1 + (k : K)) / (((n - k).factorial : K))) *
        (ascPochhammer K (n - k)).eval (β + (k : K)) *
        (ascPochhammer K k).eval (-x) * ((1 - c) / c) ^ k by ring, h1k]
  · intro j _ hj0
    by_cases hle : k + j ≤ n
    · rw [ampTerm_of_le K x β 0 hle, ascPochhammer_ne_zero_eval_zero K hj0, mul_zero]
    · rw [ampTerm_of_gt K x β 0 (not_le.mp hle)]
  · simp

/-- Terminating `${}_2F_1` representation $M_n(x; \beta, c) =
(\beta)_n \, {}_2F_1(-n, -x; \beta \mid 1 - c^{-1})$. -/
theorem eval_meixnerPoly_eq_terminatingGeneralized (K : Type*) [Field K] [CharZero K] {β c : K}
    (x : K) {n : ℕ} (hc : c ≠ 0) (hβ : (ascPochhammer K n).eval β ≠ 0) :
    (meixnerPoly K β c n).eval x = (ascPochhammer K n).eval β *
      Hypergeometric.terminatingGeneralized n ![-(n : K), -x] ![β] (1 - 1 / c) := by
  rw [eval_meixnerPoly_eq_sum_choose K β x n hc, Hypergeometric.terminatingGeneralized_def,
    mul_sum (range (n + 1))]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsplit := Hypergeometric.ascPochhammer_eval_add k (n - k) β
  rw [Nat.add_sub_of_le hkn] at hsplit
  have hβk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hβ
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hneg := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k
  rw [div_eq_iff hkf] at hneg
  rw [hsplit, hneg, show ((1 - c) / c) ^ k = (-1 : K) ^ k * (1 - 1 / c) ^ k by
    rw [← mul_pow]; congr 1; field_simp [hc]; ring]
  field_simp [hβk, hkf]

/-- Gauss `${}_2F_1` (`ordinaryHypergeometric`) representation of $M_n(x; \beta, c)$. -/
theorem eval_meixnerPoly_eq_ordinaryHypergeometric (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] {β c : K} (x : K) {n : ℕ} (hc : c ≠ 0)
    (hβ : (ascPochhammer K n).eval β ≠ 0) :
    (meixnerPoly K β c n).eval x =
      (ascPochhammer K n).eval β * ordinaryHypergeometric (-(n : K)) (-x) β (1 - 1 / c) := by
  rw [eval_meixnerPoly_eq_terminatingGeneralized K x hc hβ,
    Hypergeometric.terminatingGeneralized_eq_generalized ![β] (1 - 1 / c) (i₀ := 0) rfl,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]

/-- Special-case reduction $\mathscr{M}_n(X; \beta, c, 1 - \beta) =
M_n(X + \beta - 1; 2 - \beta, c)$ at $\gamma + \beta = 1$. -/
theorem assocMeixnerPoly_one_sub_eq_meixnerPoly (K : Type*) [Field K] (β c : K) (n : ℕ) :
    assocMeixnerPoly K β c (1 - β) n =
      (meixnerPoly K (2 - β) c n).comp (Polynomial.X + Polynomial.C (β - 1)) := by
  have hlin : ∀ m : ℕ,
      Polynomial.C (c - 1) * Polynomial.X + Polynomial.C ((c + 1) * ((m : K) + (1 - β)) + β * c) =
        Polynomial.C (c - 1) * (Polynomial.X + Polynomial.C (β - 1)) +
          Polynomial.C ((c + 1) * ((m : K) + 0) + (2 - β) * c) := fun m ↦ by
    symm; rw [mul_add, add_assoc, ← Polynomial.C_mul, ← Polynomial.C_add]; congr 2; ring
  have hd : ∀ m : ℕ, ((m : K) + (1 - β)) * ((m : K) + (1 - β) + β - 1) =
      ((m : K) + 0) * ((m : K) + 0 + (2 - β) - 1) := fun m ↦ by ring
  rw [meixnerPoly_def, assocMeixnerPoly_def, assocMeixnerPoly_def]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [threeTermPoly_one, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
      Polynomial.X_comp]; rw [← hlin 0]
  | more m ih0 ih1 =>
    simp only [threeTermPoly_add_two, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [ih0, ih1, ← hlin (m + 1), hd (m + 1)]

/-- Pointwise evaluation form of the $\gamma + \beta = 1$ reduction. -/
theorem eval_assocMeixnerPoly_one_sub_eq_meixnerPoly (K : Type*) [Field K] (β c x : K) (n : ℕ) :
    (assocMeixnerPoly K β c (1 - β) n).eval x = (meixnerPoly K (2 - β) c n).eval (x + β - 1) := by
  rw [assocMeixnerPoly_one_sub_eq_meixnerPoly K β c n]; simp [add_sub_assoc]

/-- Explicit finite-sum representation of $\mathscr{M}_n(x; \beta, c, 1 - \beta)$ in powers of
$\tilde{c} = (c - 1) / c$. -/
theorem eval_assocMeixnerPoly_one_sub_eq_sum (K : Type*) [Field K] [CharZero K] {β c : K} (x : K)
    {n : ℕ} (hc : c ≠ 0) (hβ : (ascPochhammer K n).eval (2 - β) ≠ 0) :
    (assocMeixnerPoly K β c (1 - β) n).eval x =
      (ascPochhammer K n).eval (2 - β) *
        ∑ k ∈ range (n + 1),
          (ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (1 - β - x) /
            (ascPochhammer K k).eval (2 - β) * (((c - 1) / c) ^ k / (k.factorial : K)) := by
  rw [eval_assocMeixnerPoly_one_sub_eq_meixnerPoly K β c x n,
    eval_meixnerPoly_eq_terminatingGeneralized K (x + β - 1) hc hβ,
    show -(x + β - 1) = 1 - β - x by ring, show 1 - 1 / c = (c - 1) / c by field_simp [hc],
    Hypergeometric.terminatingGeneralized_def]
  congr 1; refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Gauss `${}_2F_1` (`ordinaryHypergeometric`) representation of
$\mathscr{M}_n(x; \beta, c, 1 - \beta)$ when $c \ne 0$ and $(2 - \beta)_n \ne 0$. -/
theorem eval_assocMeixnerPoly_one_sub_eq_ordinaryHypergeometric (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] {β c : K} (x : K) {n : ℕ} (hc : c ≠ 0)
    (hβ : (ascPochhammer K n).eval (2 - β) ≠ 0) :
    (assocMeixnerPoly K β c (1 - β) n).eval x =
      (ascPochhammer K n).eval (2 - β) *
        ordinaryHypergeometric (-(n : K)) (1 - β - x) (2 - β) ((c - 1) / c) := by
  rw [eval_assocMeixnerPoly_one_sub_eq_meixnerPoly K β c x n,
    eval_meixnerPoly_eq_ordinaryHypergeometric K (x + β - 1) hc hβ,
    show -(x + β - 1) = 1 - β - x by ring, show 1 - 1 / c = (c - 1) / c by field_simp [hc]]

end Papers.arxiv_2306_05371
