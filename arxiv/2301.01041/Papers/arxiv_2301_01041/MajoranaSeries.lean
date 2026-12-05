module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01041.MajoranaSeparatrix
public import Mathlib.Analysis.Analytic.OfScalars

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Majorana Power Series Recursion, Convergent Expansion at $t = 1$, and Errata Disproof

This module formalizes the recursive Majorana power series around $t = 1$ for the global
unstable separatrix $v$ of the reduced Majorana equation, proves that its convergent Taylor
expansion and slope expansion at $t = 1$ satisfy the repaired recursive formula, and establishes a
formal counterexample at $i = 2$ to the printed denominator sign in the source recursion under
standard Lean axioms.

## Main declarations

- **Majorana power series recursion, convergent expansion, and errata disproof**:
  `Papers.arxiv_2301_01041.majoranaRecursionNum`,
  `Papers.arxiv_2301_01041.majoranaSeriesCoeff`,
  `Papers.arxiv_2301_01041.paperMajoranaCoeff`,
  `Papers.arxiv_2301_01041.majoranaSlopeSeriesCoeff`,
  `Papers.arxiv_2301_01041.majoranaShifted`,
  `Papers.arxiv_2301_01041.majoranaSeriesDenom_pos`,
  `Papers.arxiv_2301_01041.paperMajoranaDenom_pos`,
  `Papers.arxiv_2301_01041.iteratedDeriv_majoranaShifted_eq_majoranaSeriesCoeff`,
  `Papers.arxiv_2301_01041.hasFPowerSeriesAt_majoranaShifted`,
  `Papers.arxiv_2301_01041.hasFPowerSeriesAt_deriv_majoranaShifted`,
  `Papers.arxiv_2301_01041.paperMajoranaCoeff_two_ne_majoranaSeriesCoeff_two`,
  `Papers.arxiv_2301_01041.paperMajoranaCoeff_two_ne_taylorCoeff`.

## Source correspondence

- `main.tex` (`arXiv:2301.01041`), Section 4.1:
  power series expansion around $t = 1$ (`(eq:majseries)`, `(eq:slopeseries)`, lines 980–999).

## Formalization Notes

- In `arXiv:2301.01041`, Section 4.1, Equation (20) (`\label{eq:majseries}`, line 991), the
  prefactor denominator is printed as `2(i + 8) - (i - 1) a_1` for `i > 1`. Substituting
  `v(1 - s) = ∑_{i ≥ 0} a_i s^i` into `(1 - (1 - s)^2 v) dv/ds = 8(1 - (1 - s) v^2)` collects
  `(2 - a_1) i a_i - a_1 a_i = (2 i - (i + 1) a_1) a_i` on the left and `-16 a_i` on the right,
  giving total prefactor `2(i + 8) - (i + 1) a_1` rather than `2(i + 8) - (i - 1) a_1`. Already at
  `i = 2`, `paperMajoranaCoeff 2` differs strictly from the true second Taylor coefficient
  `iteratedDeriv 2 majoranaShifted 0 / 2!` (`paperMajoranaCoeff_two_ne_taylorCoeff`), whereas
  `majoranaSeriesCoeff` with denominator `2(i + 8) - (i + 1) a_1` matches every Taylor coefficient
  (`iteratedDeriv_majoranaShifted_eq_majoranaSeriesCoeff`, `hasFPowerSeriesAt_majoranaShifted`).
-/

public section

open Filter Function Metric Topology
open scoped BigOperators ContDiff Nat NNReal

namespace Papers.arxiv_2301_01041

/-- Numerator functional common to both the paper's printed recursion and the repaired Majorana
series recursion at index `i ≥ 2` given prior coefficients `a : ℕ → ℝ`. -/
def majoranaRecursionNum (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 6) * a 1 * a (i - 2) +
    (((i : ℝ) + 7) - 2 * ((i : ℝ) + 3) * a 1) * a (i - 1) +
    ∑ j ∈ Finset.Ico 1 (i - 1),
      ((((j : ℝ) + 1) * a (j + 1) - 2 * ((j : ℝ) + 4) * a j + ((j : ℝ) + 7) * a (j - 1)) *
        a (i - j))

theorem majoranaRecursionNum_def (a : ℕ → ℝ) (i : ℕ) :
    majoranaRecursionNum a i =
      ((i : ℝ) + 6) * a 1 * a (i - 2) +
        (((i : ℝ) + 7) - 2 * ((i : ℝ) + 3) * a 1) * a (i - 1) +
        ∑ j ∈ Finset.Ico 1 (i - 1),
          ((((j : ℝ) + 1) * a (j + 1) - 2 * ((j : ℝ) + 4) * a j + ((j : ℝ) + 7) * a (j - 1)) *
            a (i - j)) := by
  unfold majoranaRecursionNum; rfl

/-- Strong-recursion auxiliary builder producing `a_0 = 1`, `a_1 = majoranaA1`, and for `i ≥ 2`
`majoranaRecursionNum a i / denom i`. -/
private noncomputable def majoranaBuildSeq (denom : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => majoranaA1
  | m + 2 =>
    let i := m + 2
    (((i : ℝ) + 6) * majoranaA1 * majoranaBuildSeq denom m +
      (((i : ℝ) + 7) - 2 * ((i : ℝ) + 3) * majoranaA1) * majoranaBuildSeq denom (m + 1) +
      ∑ j ∈ (Finset.Ico 1 (m + 1)).attach,
        have hj_hi : j.1 < m + 1 := (Finset.mem_Ico.mp j.2).2
        have hj_lo : 1 ≤ j.1 := (Finset.mem_Ico.mp j.2).1
        have h1 : j.1 + 1 < m + 2 := Nat.add_lt_add_right hj_hi 1
        have h2 : j.1 < m + 2 := by omega
        have h3 : j.1 - 1 < m + 2 := by omega
        have h4 : m + 2 - j.1 < m + 2 := by omega
        ((((j.1 : ℝ) + 1) * majoranaBuildSeq denom (j.1 + 1) -
            2 * ((j.1 : ℝ) + 4) * majoranaBuildSeq denom j.1 +
            ((j.1 : ℝ) + 7) * majoranaBuildSeq denom (j.1 - 1)) *
          majoranaBuildSeq denom (m + 2 - j.1))) / denom i
termination_by k => k

private lemma majoranaBuildSeq_succ_succ (denom : ℕ → ℝ) (m : ℕ) :
    majoranaBuildSeq denom (m + 2) =
      majoranaRecursionNum (majoranaBuildSeq denom) (m + 2) / denom (m + 2) := by
  conv_lhs => unfold majoranaBuildSeq
  have ha1 : majoranaBuildSeq denom 1 = majoranaA1 := by unfold majoranaBuildSeq; rfl
  rw [majoranaRecursionNum, ha1]
  simp only [Nat.add_sub_cancel]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1]
  congr 2
  exact Finset.sum_attach (Finset.Ico 1 (m + 1)) fun j ↦
    (((j : ℝ) + 1) * majoranaBuildSeq denom (j + 1) -
      2 * ((j : ℝ) + 4) * majoranaBuildSeq denom j +
      ((j : ℝ) + 7) * majoranaBuildSeq denom (j - 1)) *
      majoranaBuildSeq denom (m + 2 - j)

/-- **Repaired Majorana power series coefficients `a_i`** (`v(t) = ∑_{i ≥ 0} a_i (1 - t) ^ i`),
with `a_0 = 1`, `a_1 = 9 - √73`, and prefactor denominator `2 * (i + 8) - (i + 1) * a_1` for
`i ≥ 2`. -/
noncomputable def majoranaSeriesCoeff : ℕ → ℝ :=
  majoranaBuildSeq (fun i ↦ 2 * ((i : ℝ) + 8) - ((i : ℝ) + 1) * majoranaA1)

/-- **Paper's verbatim Majorana power series coefficients** (`arXiv:2301.01041`), using the printed
prefactor denominator `2 * (i + 8) - (i - 1) * a_1` for `i ≥ 2`. -/
noncomputable def paperMajoranaCoeff : ℕ → ℝ :=
  majoranaBuildSeq (fun i ↦ 2 * ((i : ℝ) + 8) - ((i : ℝ) - 1) * majoranaA1)

/-- **Repaired slope series coefficients `- (i + 1) * a_{i + 1}`** for
`v'(t) = - ∑_{i ≥ 0} (i + 1) a_{i + 1} (1 - t) ^ i`. -/
noncomputable def majoranaSlopeSeriesCoeff (i : ℕ) : ℝ :=
  -(((i : ℝ) + 1) * majoranaSeriesCoeff (i + 1))

theorem majoranaSlopeSeriesCoeff_def (i : ℕ) :
    majoranaSlopeSeriesCoeff i = -(((i : ℝ) + 1) * majoranaSeriesCoeff (i + 1)) := by
  unfold majoranaSlopeSeriesCoeff; rfl

@[simp, grind =]
theorem majoranaSeriesCoeff_zero : majoranaSeriesCoeff 0 = 1 := by
  unfold majoranaSeriesCoeff majoranaBuildSeq; rfl

@[simp, grind =]
theorem majoranaSeriesCoeff_one : majoranaSeriesCoeff 1 = majoranaA1 := by
  unfold majoranaSeriesCoeff majoranaBuildSeq; rfl

theorem majoranaSeriesCoeff_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    majoranaSeriesCoeff i =
      majoranaRecursionNum majoranaSeriesCoeff i /
        (2 * ((i : ℝ) + 8) - ((i : ℝ) + 1) * majoranaA1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact majoranaBuildSeq_succ_succ _ m

@[simp, grind =]
theorem paperMajoranaCoeff_zero : paperMajoranaCoeff 0 = 1 := by
  unfold paperMajoranaCoeff majoranaBuildSeq; rfl

@[simp, grind =]
theorem paperMajoranaCoeff_one : paperMajoranaCoeff 1 = majoranaA1 := by
  unfold paperMajoranaCoeff majoranaBuildSeq; rfl

theorem paperMajoranaCoeff_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    paperMajoranaCoeff i =
      majoranaRecursionNum paperMajoranaCoeff i /
        (2 * ((i : ℝ) + 8) - ((i : ℝ) - 1) * majoranaA1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact majoranaBuildSeq_succ_succ _ m

/-- Every repaired recursion denominator `2 * (i + 8) - (i + 1) * majoranaA1` is strictly positive
for all `i : ℕ` (since `majoranaA1 < 1 / 2`). -/
theorem majoranaSeriesDenom_pos (i : ℕ) :
    0 < 2 * ((i : ℝ) + 8) - ((i : ℝ) + 1) * majoranaA1 := by
  have hb := majorana_eigenvalue_and_slope_bounds
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]

/-- Every printed recursion denominator `2 * (i + 8) - (i - 1) * majoranaA1` is also strictly
positive for all `i ≥ 1`. -/
theorem paperMajoranaDenom_pos {i : ℕ} (hi : 1 ≤ i) :
    0 < 2 * ((i : ℝ) + 8) - ((i : ℝ) - 1) * majoranaA1 := by
  have hb := majorana_eigenvalue_and_slope_bounds
  have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
  nlinarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]

/-- Shifted unstable separatrix `g(s) = majoranaUnstableSol (1 - s)` centered at `s = 0` (`t = 1`).
Its power series at `s = 0` is `∑_{i ≥ 0} a_i s ^ i`. -/
noncomputable def majoranaShifted (s : ℝ) : ℝ :=
  majoranaUnstableSol (1 - s)

theorem majoranaShifted_def (s : ℝ) : majoranaShifted s = majoranaUnstableSol (1 - s) := by
  unfold majoranaShifted; rfl

@[simp, grind =]
theorem majoranaShifted_zero : majoranaShifted 0 = 1 := by
  simp [majoranaShifted]

/-- `majoranaShifted` is real-analytic at `0`. -/
theorem analyticAt_majoranaShifted_zero : AnalyticAt ℝ majoranaShifted 0 := by
  have h1 : AnalyticAt ℝ (fun s : ℝ ↦ 1 - s) 0 := analyticAt_const.sub analyticAt_id
  have h2 : AnalyticAt ℝ majoranaUnstableSol (1 - 0) := by
    simpa using analyticAt_majoranaUnstableSol_one
  exact h2.comp h1

/-- Auxiliary formal-series lemma: for any function `g : ℝ → ℝ` analytic at `0`, the Taylor series
of `deriv g` at `0` satisfies
`coeff n (taylorSeries (deriv g) 0) = (n + 1) * coeff (n + 1) (taylorSeries g 0)`. -/
private lemma coeff_taylorSeries_deriv_zero {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (deriv g) 0) =
      ((n : ℝ) + 1) * PowerSeries.coeff (n + 1) (TauCeti.taylorSeries g 0) := by
  obtain ⟨p, hp⟩ := hg
  have ⟨r, hball⟩ := hp
  have hdf : HasFPowerSeriesOnBall (fderiv ℝ g) p.derivSeries 0 r := hball.fderiv
  let L : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hderiv_ball :
      HasFPowerSeriesOnBall (deriv g) (L.compFormalMultilinearSeries p.derivSeries) 0 r := by
    refine (L.comp_hasFPowerSeriesOnBall hdf).congr fun y _ ↦ ?_
    dsimp [L]
    exact fderiv_apply_one_eq_deriv
  have hd_at : HasFPowerSeriesAt (deriv g) (L.compFormalMultilinearSeries p.derivSeries) 0 :=
    ⟨r, hderiv_ball⟩
  rw [hd_at.coeff_taylorSeries, hp.coeff_taylorSeries]
  have hcoeff_L : (L.compFormalMultilinearSeries p.derivSeries).coeff n =
      p.derivSeries.coeff n 1 := rfl
  rw [hcoeff_L, p.derivSeries_coeff_one n, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Auxiliary lemma connecting `PowerSeries.coeff n (TauCeti.taylorSeries g 0)` with
`iteratedDeriv n g 0 / n!`. -/
private lemma coeff_taylorSeries_eq_iteratedDeriv_div_factorial {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries g 0) = iteratedDeriv n g 0 / (n ! : ℝ) := by
  induction n generalizing g with
  | zero =>
    obtain ⟨p, hp⟩ := hg
    rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff, hp.coeff_zero,
      iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  | succ n ih =>
    have h := coeff_taylorSeries_deriv_zero hg n
    rw [ih hg.deriv, ← iteratedDeriv_succ'] at h
    have hfac : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))), hfac, ← mul_assoc]
    have hmul := congrArg (· * (n ! : ℝ)) h
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hmul
    linarith

private lemma sum_Ico_reflect_sub (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Ico 2 (m + 1), f k = ∑ j ∈ Finset.Ico 1 m, f (m + 1 - j) := by
  refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_Ico] at hj
    exact ⟨m + 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro k hk; rw [Finset.mem_Ico] at hk; congr 1; omega

private lemma sum_range_split_head2_tail2 (F : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 3), F k =
      F 0 + F 1 + (∑ k ∈ Finset.Ico 2 (m + 1), F k) + F (m + 1) + F (m + 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1)]
  ring

private lemma sum_range_split_head1_tail1 (F : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), F k =
      F 0 + (∑ k ∈ Finset.Ico 1 (m + 1), F k) + F (m + 1) := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]

/-- Core polynomial identity equating the `i`-th Taylor coefficient of the shifted Majorana ODE
`(1 - (1 - s)^2 g(s)) g'(s) = 8 (1 - (1 - s) g(s)^2)` at `s = 0` to
`(2(i + 8) - (i + 1) a_1) a_i = majoranaRecursionNum a i` for every `i ≥ 2`. -/
private lemma majorana_ode_coeff_identity {a : ℕ → ℝ} (ha0 : a 0 = 1) {i : ℕ} (hi : 2 ≤ i)
    (hode_i :
      ∑ p ∈ Finset.antidiagonal i,
        ((if p.1 = 0 then (1 : ℝ) else 0) - a p.1 +
          (if 1 ≤ p.1 then 2 * a (p.1 - 1) else 0) -
          (if 2 ≤ p.1 then a (p.1 - 2) else 0)) *
        (((p.2 : ℝ) + 1) * a (p.2 + 1)) =
      8 * (-(∑ p ∈ Finset.antidiagonal i, a p.1 * a p.2) +
            ∑ p ∈ Finset.antidiagonal (i - 1), a p.1 * a p.2)) :
    (2 * ((i : ℝ) + 8) - ((i : ℝ) + 1) * a 1) * a i = majoranaRecursionNum a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1] at hode_i
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hode_i
  dsimp only at hode_i
  rcases m with _ | m'
  · simp [Finset.sum_range_succ, ha0, majoranaRecursionNum] at hode_i ⊢
    linear_combination hode_i
  · set M := m' + 1
    have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 m'
    have hLHS_eq :
        (∑ k ∈ Finset.range (M + 2).succ,
          ((if k = 0 then (1 : ℝ) else 0) - a k +
            (if 1 ≤ k then 2 * a (k - 1) else 0) -
            (if 2 ≤ k then a (k - 2) else 0)) *
          ((((M + 2 - k : ℕ) : ℝ) + 1) * a (M + 2 - k + 1))) =
        (2 - a 1) * (((M : ℝ) + 2) * a (M + 2)) +
        (-a (M + 1) + 2 * a M - a (M - 1)) * (2 * a 2) +
        (-a (M + 2) + 2 * a (M + 1) - a M) * a 1 +
        ∑ j ∈ Finset.Ico 1 M,
          (-a (M + 1 - j) + 2 * a (M - j) - a (M - 1 - j)) * (((j : ℝ) + 2) * a (j + 2)) := by
      let F : ℕ → ℝ := fun k ↦
        ((if k = 0 then (1 : ℝ) else 0) - a k +
          (if 1 ≤ k then 2 * a (k - 1) else 0) -
          (if 2 ≤ k then a (k - 2) else 0)) *
        ((((M + 2 - k : ℕ) : ℝ) + 1) * a (M + 2 - k + 1))
      change ∑ k ∈ Finset.range (M + 3), F k = _
      rw [sum_range_split_head2_tail2 F hM_ge1]
      have hF0 : F 0 = 0 := by simp [F, ha0]
      have hF1 : F 1 = (2 - a 1) * (((M : ℝ) + 2) * a (M + 2)) := by
        dsimp [F, M]
        simp only [ha0, mul_one, sub_zero]
        push_cast; ring
      have hFm1 : F (M + 1) =
          (-a (M + 1) + 2 * a M - a (M - 1)) * (2 * a 2) := by
        dsimp [F, M]
        rw [show m' + 1 + 1 - 2 = m' by omega,
          show m' + 1 + 2 - (m' + 1 + 1) = 1 by omega]
        norm_num
      have hFm2 : F (M + 2) =
          (-a (M + 2) + 2 * a (M + 1) - a M) * a 1 := by
        dsimp [F, M]
        rw [show m' + 1 + 2 - 2 = m' + 1 by omega, tsub_self]
        norm_num
      have hFmid : ∑ k ∈ Finset.Ico 2 (M + 1), F k =
          ∑ j ∈ Finset.Ico 1 M,
            (-a (M + 1 - j) + 2 * a (M - j) - a (M - 1 - j)) *
              (((j : ℝ) + 2) * a (j + 2)) := by
        rw [sum_Ico_reflect_sub F M]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        dsimp [F]
        have hk_ne0 : M + 1 - j ≠ 0 := by omega
        have hk_ge1 : 1 ≤ M + 1 - j := by omega
        have hk_ge2 : 2 ≤ M + 1 - j := by omega
        have hs1 : M + 1 - j - 1 = M - j := by omega
        have hs2 : M + 1 - j - 2 = M - 1 - j := by omega
        have hs3 : M + 2 - (M + 1 - j) = j + 1 := by omega
        rw [ite_eq_right hk_ne0, ite_eq_left hk_ge1, ite_eq_left hk_ge2, hs1, hs2, hs3]
        push_cast; ring
      rw [hF0, hF1, hFmid, hFm1, hFm2]
      ring
    have hRHS1 : ∑ k ∈ Finset.range (M + 2).succ, a k * a (M + 2 - k) =
        2 * a (M + 2) + 2 * a 1 * a (M + 1) +
          ∑ j ∈ Finset.Ico 1 M, a (j + 1) * a (M + 1 - j) := by
      let G1 : ℕ → ℝ := fun k ↦ a k * a (M + 2 - k)
      change ∑ k ∈ Finset.range (M + 3), G1 k = _
      rw [sum_range_split_head2_tail2 G1 hM_ge1]
      have h0 : G1 0 = a (M + 2) := by simp [G1, ha0]
      have h1 : G1 1 = a 1 * a (M + 1) := by dsimp [G1, M]
      have hm1 : G1 (M + 1) = a (M + 1) * a 1 := by
        dsimp [G1]; rw [show M + 2 - (M + 1) = 1 by omega]
      have hm2 : G1 (M + 2) = a (M + 2) := by
        dsimp [G1]; rw [tsub_self, ha0, mul_one]
      have hmid : ∑ k ∈ Finset.Ico 2 (M + 1), G1 k =
          ∑ j ∈ Finset.Ico 1 M, a (j + 1) * a (M + 1 - j) := by
        have hbij : ∑ k ∈ Finset.Ico 2 (M + 1), G1 k =
            ∑ j ∈ Finset.Ico 1 M, G1 (j + 1) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro k hk; rw [Finset.mem_Ico] at hk; congr 1; omega
        rw [hbij]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [G1]; rw [show M + 2 - (j + 1) = M + 1 - j by omega]
      rw [h0, h1, hmid, hm1, hm2]; ring
    have hRHS2 : ∑ k ∈ Finset.range (M + 1).succ, a k * a (M + 1 - k) =
        2 * a (M + 1) + ∑ j ∈ Finset.Ico 1 (M + 1), a j * a (M + 1 - j) := by
      let G2 : ℕ → ℝ := fun k ↦ a k * a (M + 1 - k)
      change ∑ k ∈ Finset.range (M + 2), G2 k = _
      rw [sum_range_split_head1_tail1 G2 M]
      have h0 : G2 0 = a (M + 1) := by simp [G2, ha0]
      have hm1 : G2 (M + 1) = a (M + 1) := by dsimp [G2]; rw [tsub_self, ha0, mul_one]
      rw [h0, hm1]; ring
    rw [hLHS_eq, hRHS1, hRHS2] at hode_i
    rw [majoranaRecursionNum]
    simp only [Nat.add_sub_cancel, show M + 2 - 1 = M + 1 by omega]
    have hsplitL :
        ∑ j ∈ Finset.Ico 1 M,
          (-a (M + 1 - j) + 2 * a (M - j) - a (M - 1 - j)) * (((j : ℝ) + 2) * a (j + 2)) =
        -(∑ j ∈ Finset.Ico 1 M, (((j : ℝ) + 2) * a (j + 2)) * a (M + 1 - j)) +
        2 * (∑ j ∈ Finset.Ico 1 M, (((j : ℝ) + 2) * a (j + 2)) * a (M - j)) -
        (∑ j ∈ Finset.Ico 1 M, (((j : ℝ) + 2) * a (j + 2)) * a (M - 1 - j)) := by
      simp_rw [show ∀ x y z w : ℝ, (-x + 2 * y - z) * w = -(w * x) + 2 * (w * y) - w * z
        by intros; ring]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    have hsplitR :
        ∑ j ∈ Finset.Ico 1 (M + 1),
          ((((j : ℝ) + 1) * a (j + 1) - 2 * ((j : ℝ) + 4) * a j + ((j : ℝ) + 7) * a (j - 1)) *
            a (M + 2 - j)) =
        (∑ j ∈ Finset.Ico 1 (M + 1), (((j : ℝ) + 1) * a (j + 1)) * a (M + 2 - j)) -
        2 * (∑ j ∈ Finset.Ico 1 (M + 1), (((j : ℝ) + 4) * a j) * a (M + 2 - j)) +
        (∑ j ∈ Finset.Ico 1 (M + 1), (((j : ℝ) + 7) * a (j - 1)) * a (M + 2 - j)) := by
      have hterm : ∀ j : ℕ,
          (((j : ℝ) + 1) * a (j + 1) - 2 * ((j : ℝ) + 4) * a j + ((j : ℝ) + 7) * a (j - 1)) *
            a (M + 2 - j) =
          (((j : ℝ) + 1) * a (j + 1)) * a (M + 2 - j) -
            2 * ((((j : ℝ) + 4) * a j) * a (M + 2 - j)) +
            (((j : ℝ) + 7) * a (j - 1)) * a (M + 2 - j) := fun _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSumA :
        ∑ j ∈ Finset.Ico 1 (M + 1), (((j : ℝ) + 1) * a (j + 1)) * a (M + 2 - j) =
          2 * a 2 * a (M + 1) +
            ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M + 1 - k) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < M + 1)]
      have h1 : (((1 : ℕ) : ℝ) + 1) * a (1 + 1) * a (M + 2 - 1) = 2 * a 2 * a (M + 1) := by
        rw [show M + 2 - 1 = M + 1 by omega]; norm_num
      have hbij : ∑ j ∈ Finset.Ico 2 (M + 1), (((j : ℝ) + 1) * a (j + 1)) * a (M + 2 - j) =
          ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M + 1 - k) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj
          have hj1 : ((j - 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega)]; ring
          rw [hj1, show j - 1 + 2 = j + 1 by omega, show M + 1 - (j - 1) = M + 2 - j by omega]
      rw [h1, hbij]
    have hSumB :
        ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - k) + 2 * a 2 * a M =
        (((M : ℝ) + 1) * a (M + 1)) * a 1 +
          ∑ j ∈ Finset.Ico 2 (M + 1), ((j : ℝ) * a j) * a (M + 2 - j) := by
      have hleft :
          2 * a 2 * a M + ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - k) =
            ∑ j ∈ Finset.Ico 2 (M + 2), ((j : ℝ) * a j) * a (M + 2 - j) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < M + 2)]
        have hhead : (((2 : ℕ) : ℝ) * a 2) * a (M + 2 - 2) = 2 * a 2 * a M := by
          rw [show M + 2 - 2 = M by omega]; norm_num
        have hbij : ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - k) =
            ∑ j ∈ Finset.Ico 3 (M + 2), ((j : ℝ) * a j) * a (M + 2 - j) := by
          refine Finset.sum_bij (fun k _ ↦ k + 2) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ _ k₂ _ heq; omega
          · intro j hj; rw [Finset.mem_Ico] at hj
            exact ⟨j - 2, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro k hk; rw [Finset.mem_Ico] at hk
            rw [show M + 2 - (k + 2) = M - k by omega]; push_cast; ring
        rw [hhead, hbij]
      have hright :
          ∑ j ∈ Finset.Ico 2 (M + 2), ((j : ℝ) * a j) * a (M + 2 - j) =
            (∑ j ∈ Finset.Ico 2 (M + 1), ((j : ℝ) * a j) * a (M + 2 - j)) +
              (((M : ℝ) + 1) * a (M + 1)) * a 1 := by
        rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ M + 1)]
        rw [show M + 2 - (M + 1) = 1 by omega]; push_cast; ring
      linarith
    have hSumB_target :
        ∑ j ∈ Finset.Ico 1 (M + 1), (((j : ℝ) + 4) * a j) * a (M + 2 - j) =
          5 * a 1 * a (M + 1) +
            (∑ j ∈ Finset.Ico 2 (M + 1), ((j : ℝ) * a j) * a (M + 2 - j)) +
            4 * (∑ j ∈ Finset.Ico 2 (M + 1), a j * a (M + 2 - j)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < M + 1)]
      have h1 : ((((1 : ℕ) : ℝ) + 4) * a 1) * a (M + 2 - 1) = 5 * a 1 * a (M + 1) := by
        rw [show M + 2 - 1 = M + 1 by omega]; norm_num
      have hlin : ∑ j ∈ Finset.Ico 2 (M + 1), (((j : ℝ) + 4) * a j) * a (M + 2 - j) =
          (∑ j ∈ Finset.Ico 2 (M + 1), ((j : ℝ) * a j) * a (M + 2 - j)) +
            4 * (∑ j ∈ Finset.Ico 2 (M + 1), a j * a (M + 2 - j)) := by
        simp_rw [show ∀ j : ℕ, (((j : ℝ) + 4) * a j) * a (M + 2 - j) =
          ((j : ℝ) * a j) * a (M + 2 - j) + 4 * (a j * a (M + 2 - j)) by intros; ring]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, hlin]; ring
    have hSumR1_shift :
        ∑ k ∈ Finset.Ico 1 M, a (k + 1) * a (M + 1 - k) =
          ∑ j ∈ Finset.Ico 2 (M + 1), a j * a (M + 2 - j) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [show M + 2 - (k + 1) = M + 1 - k by omega]
    have hSumC1 :
        ∑ j ∈ Finset.Ico 1 (M + 1), (((j : ℝ) + 7) * a (j - 1)) * a (M + 2 - j) =
          8 * a (M + 1) +
            (∑ u ∈ Finset.Ico 1 M, ((u : ℝ) * a u) * a (M + 1 - u)) +
            8 * (∑ u ∈ Finset.Ico 1 M, a u * a (M + 1 - u)) := by
      have hbij : ∑ j ∈ Finset.Ico 1 (M + 1), (((j : ℝ) + 7) * a (j - 1)) * a (M + 2 - j) =
          ∑ u ∈ Finset.Ico 0 M, (((u : ℝ) + 8) * a u) * a (M + 1 - u) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro u hu; rw [Finset.mem_Ico] at hu
          exact ⟨u + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj
          have hu1 : ((j - 1 : ℕ) : ℝ) + 8 = (j : ℝ) + 7 := by
            rw [Nat.cast_sub (by omega)]; ring
          rw [hu1, show M + 1 - (j - 1) = M + 2 - j by omega]
      rw [hbij, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M)]
      have h0 : ((((0 : ℕ) : ℝ) + 8) * a 0) * a (M + 1 - 0) = 8 * a (M + 1) := by simp [ha0]
      have hlin : ∑ u ∈ Finset.Ico 1 M, (((u : ℝ) + 8) * a u) * a (M + 1 - u) =
          (∑ u ∈ Finset.Ico 1 M, ((u : ℝ) * a u) * a (M + 1 - u)) +
            8 * (∑ u ∈ Finset.Ico 1 M, a u * a (M + 1 - u)) := by
        simp_rw [show ∀ u : ℕ, (((u : ℝ) + 8) * a u) * a (M + 1 - u) =
          ((u : ℝ) * a u) * a (M + 1 - u) + 8 * (a u * a (M + 1 - u)) by intros; ring]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h0, hlin]; ring
    have hSumR2_peel :
        ∑ j ∈ Finset.Ico 1 (M + 1), a j * a (M + 1 - j) =
          (∑ u ∈ Finset.Ico 1 M, a u * a (M + 1 - u)) + a M * a 1 := by
      rw [Finset.sum_Ico_succ_top hM_ge1, show M + 1 - M = 1 by omega]
    have hSumC2 :
        (∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - 1 - k)) +
          a 1 * a M + 2 * a 2 * a (M - 1) =
        (∑ u ∈ Finset.Ico 1 M, ((u : ℝ) * a u) * a (M + 1 - u)) +
          ((M : ℝ) * a M) * a 1 + (((M : ℝ) + 1) * a (M + 1)) := by
      rcases m' with _ | m''
      · dsimp [M]; simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one, ha0]; ring
      · have hl : a 1 * a M + (2 * a 2 * a (M - 1) +
            ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - 1 - k)) =
            ∑ u ∈ Finset.Ico 1 (M + 2), ((u : ℝ) * a u) * a (M + 1 - u) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by dsimp [M]; omega : 1 < M + 2),
            Finset.sum_eq_sum_Ico_succ_bot (by dsimp [M]; omega : 2 < M + 2)]
          have hu1 : (((1 : ℕ) : ℝ) * a 1) * a (M + 1 - 1) = a 1 * a M := by
            rw [show M + 1 - 1 = M by omega]; norm_num
          have hu2 : (((2 : ℕ) : ℝ) * a 2) * a (M + 1 - 2) = 2 * a 2 * a (M - 1) := by
            rw [show M + 1 - 2 = M - 1 by omega]; norm_num
          have hbij : ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - 1 - k) =
              ∑ u ∈ Finset.Ico 3 (M + 2), ((u : ℝ) * a u) * a (M + 1 - u) := by
            refine Finset.sum_bij (fun k _ ↦ k + 2) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
            · intro k₁ _ k₂ _ heq; omega
            · intro u hu; rw [Finset.mem_Ico] at hu
              exact ⟨u - 2, Finset.mem_Ico.mpr (by omega), by omega⟩
            · intro k hk; rw [Finset.mem_Ico] at hk
              rw [show M + 1 - (k + 2) = M - 1 - k by omega]; push_cast; ring
          rw [hu1, hu2, hbij, add_assoc]
        have hr : ∑ u ∈ Finset.Ico 1 (M + 2), ((u : ℝ) * a u) * a (M + 1 - u) =
            (∑ u ∈ Finset.Ico 1 M, ((u : ℝ) * a u) * a (M + 1 - u)) +
              ((M : ℝ) * a M) * a 1 + (((M : ℝ) + 1) * a (M + 1)) := by
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1),
            Finset.sum_Ico_succ_top (by omega : 1 ≤ M)]
          rw [show M + 1 - M = 1 by omega, tsub_self, ha0, mul_one]
          push_cast; ring
        linarith
    change (2 * (((M + 2 : ℕ) : ℝ) + 8) - (((M + 2 : ℕ) : ℝ) + 1) * a 1) * a (M + 2) = _
    rw [hsplitL] at hode_i
    rw [hsplitR, hSumA, hSumB_target, hSumC1]
    rw [hSumR1_shift, hSumR2_peel] at hode_i
    push_cast at hode_i ⊢
    -- Eliminate the three remaining `Finset.Ico` sums via `hSumB` and `hSumC2`, then close.
    set S1 := ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M + 1 - k)
    set S2 := ∑ j ∈ Finset.Ico 2 (M + 1), ((j : ℝ) * a j) * a (M + 2 - j)
    set S3 := ∑ j ∈ Finset.Ico 2 (M + 1), a j * a (M + 2 - j)
    set S4 := ∑ u ∈ Finset.Ico 1 M, ((u : ℝ) * a u) * a (M + 1 - u)
    set S5 := ∑ u ∈ Finset.Ico 1 M, a u * a (M + 1 - u)
    have hB_eq : ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - k) =
        (((M : ℝ) + 1) * a (M + 1)) * a 1 + S2 - 2 * a 2 * a M := by linarith [hSumB]
    have hC_eq : ∑ k ∈ Finset.Ico 1 M, (((k : ℝ) + 2) * a (k + 2)) * a (M - 1 - k) =
        S4 + ((M : ℝ) * a M) * a 1 + (((M : ℝ) + 1) * a (M + 1)) -
          a 1 * a M - 2 * a 2 * a (M - 1) := by linarith [hSumC2]
    rw [hB_eq, hC_eq] at hode_i
    linear_combination hode_i

private lemma hasDerivAt_majoranaShifted_of_hasDerivAt {s f' : ℝ}
    (hd : HasDerivAt majoranaUnstableSol f' (1 - s)) :
    HasDerivAt majoranaShifted (-f') s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  exact (hd.comp s hlin).congr_deriv (by ring)

/-- The shifted Majorana solution `majoranaShifted s = majoranaUnstableSol (1 - s)` satisfies the
autonomous-in-`s` polynomial ODE
`(1 - (1 - s)^2 * g(s)) * deriv g s = 8 * (1 - (1 - s) * g(s)^2)` on a neighborhood of `0`. -/
private lemma majoranaShifted_ode_nhds_zero :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      (1 - (1 - s) ^ 2 * majoranaShifted s) * deriv majoranaShifted s =
        8 * (1 - (1 - s) * majoranaShifted s ^ 2) := by
  obtain ⟨r, hr_pos, hana_ball⟩ := analyticAt_majoranaUnstableSol_one.exists_ball_analyticOnNhd
  let ρ := min (r / 2) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (by norm_num)
  have hL_ana : AnalyticOnNhd ℝ
      (fun s ↦ (1 - (1 - s) ^ 2 * majoranaShifted s) * deriv majoranaShifted s -
        8 * (1 - (1 - s) * majoranaShifted s ^ 2)) (ball 0 ρ) := by
    have hshift_ana : AnalyticOnNhd ℝ majoranaShifted (ball 0 ρ) := by
      intro s hs
      have h1 : AnalyticAt ℝ (fun x : ℝ ↦ 1 - x) s := analyticAt_const.sub analyticAt_id
      have hmem : 1 - s ∈ ball 1 r := by
        rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
        have hle : ρ ≤ r / 2 := min_le_left _ _
        rw [sub_zero] at hs
        rw [show 1 - s - 1 = -s by ring, abs_neg]
        linarith
      exact (hana_ball (1 - s) hmem).comp h1
    have hid_sub : AnalyticOnNhd ℝ (fun s : ℝ ↦ 1 - s) (ball 0 ρ) :=
      (analyticOnNhd_const (v := (1 : ℝ))).sub analyticOnNhd_id
    exact (((analyticOnNhd_const (v := (1 : ℝ))).sub
      ((hid_sub.pow 2).mul hshift_ana)).mul hshift_ana.deriv).sub
      ((analyticOnNhd_const (v := (8 : ℝ))).mul
        ((analyticOnNhd_const (v := (1 : ℝ))).sub (hid_sub.mul (hshift_ana.pow 2))))
  have hzero_pos : ∀ s ∈ Set.Ioo 0 ρ,
      (1 - (1 - s) ^ 2 * majoranaShifted s) * deriv majoranaShifted s -
        8 * (1 - (1 - s) * majoranaShifted s ^ 2) = 0 := by
    intro s hs
    have hle_half : ρ ≤ 1 / 2 := min_le_right _ _
    have ht_Ioo : 1 - s ∈ Set.Ioo 0 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hnhds : Set.Icc 0 1 ∈ 𝓝 (1 - s) := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
    have hode_t := majoranaUnstableSol_ode_on_Icc (Set.Ioo_subset_Icc_self ht_Ioo)
    have hd_v : HasDerivAt majoranaUnstableSol (deriv majoranaUnstableSol (1 - s)) (1 - s) :=
      (hode_t.1.hasDerivAt hnhds).differentiableAt.hasDerivAt
    have hd_s := hasDerivAt_majoranaShifted_of_hasDerivAt hd_v
    have heq_ode : majoranaG (1 - s, majoranaUnstableSol (1 - s)) *
        deriv majoranaUnstableSol (1 - s) =
        majoranaF (1 - s, majoranaUnstableSol (1 - s)) := by
      rw [← derivWithin_of_mem_nhds hnhds]; exact hode_t.2
    rw [hd_s.deriv, majoranaShifted_def]
    simp only [majoranaG_apply, majoranaF_apply] at heq_ode
    linarith
  have hev :
      (fun s ↦ (1 - (1 - s) ^ 2 * majoranaShifted s) * deriv majoranaShifted s -
        8 * (1 - (1 - s) * majoranaShifted s ^ 2)) =ᶠ[𝓝 (ρ / 2)] 0 := by
    filter_upwards [Ioo_mem_nhds (half_pos hρ_pos) (half_lt_self hρ_pos)] with s hs
    exact hzero_pos s hs
  have hmem_half : ρ / 2 ∈ ball (0 : ℝ) ρ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hρ_pos)]
    exact half_lt_self hρ_pos
  have hzero_ball := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hL_ana
    (convex_ball 0 ρ).isPreconnected hmem_half hev
  filter_upwards [ball_mem_nhds 0 hρ_pos] with s hs
  have h0 : (1 - (1 - s) ^ 2 * majoranaShifted s) * deriv majoranaShifted s -
      8 * (1 - (1 - s) * majoranaShifted s ^ 2) = 0 := hzero_ball hs
  linarith

/-- **Exact Taylor-coefficient theorem for the Majorana power series**: for every `i : ℕ`, the
`i`-th Taylor coefficient `iteratedDeriv i majoranaShifted 0 / i!` of
`s ↦ majoranaUnstableSol (1 - s)` at `s = 0` (`t = 1`) equals the repaired recursive coefficient
`majoranaSeriesCoeff i`. -/
theorem iteratedDeriv_majoranaShifted_eq_majoranaSeriesCoeff (i : ℕ) :
    iteratedDeriv i majoranaShifted 0 / (i ! : ℝ) = majoranaSeriesCoeff i := by
  let a : ℕ → ℝ := fun k ↦ PowerSeries.coeff k (TauCeti.taylorSeries majoranaShifted 0)
  have hana : AnalyticAt ℝ majoranaShifted 0 := analyticAt_majoranaShifted_zero
  rw [← coeff_taylorSeries_eq_iteratedDeriv_div_factorial hana i]
  change a i = majoranaSeriesCoeff i
  have ha0 : a 0 = 1 := by
    dsimp [a]
    rw [coeff_taylorSeries_eq_iteratedDeriv_div_factorial hana 0]
    simp
  have ha1 : a 1 = majoranaA1 := by
    dsimp [a]
    rw [coeff_taylorSeries_eq_iteratedDeriv_div_factorial hana 1, iteratedDeriv_one]
    have hd_v : HasDerivAt majoranaUnstableSol majoranaUnstableSlope (1 - 0) := by
      rw [sub_zero, ← deriv_majoranaUnstableSol_one]
      exact analyticAt_majoranaUnstableSol_one.differentiableAt.hasDerivAt
    have hd_s := hasDerivAt_majoranaShifted_of_hasDerivAt hd_v
    rw [hd_s.deriv, Nat.factorial_one, Nat.cast_one, div_one, majoranaA1_eq_neg_unstableSlope]
  have hts_eq :
      TauCeti.taylorSeries
        (fun s ↦ (1 - (1 - s) ^ 2 * majoranaShifted s) * deriv majoranaShifted s) 0 =
      TauCeti.taylorSeries
        (fun s ↦ 8 * (1 - (1 - s) * majoranaShifted s ^ 2)) 0 :=
    TauCeti.taylorSeries_congr majoranaShifted_ode_nhds_zero
  have hts_id : TauCeti.taylorSeries (fun s : ℝ ↦ s) 0 = PowerSeries.X := by
    simpa using (TauCeti.taylorSeries_sub_const (𝕜 := ℝ) (a := 0))
  have hana_1ms : AnalyticAt ℝ (fun s : ℝ ↦ 1 - s) 0 := analyticAt_const.sub analyticAt_id
  have hts_1ms : TauCeti.taylorSeries (fun s : ℝ ↦ 1 - s) 0 = 1 - PowerSeries.X := by
    let c1 : ℝ → ℝ := fun _ ↦ 1
    let cm1 : ℝ → ℝ := fun _ ↦ -1
    let idF : ℝ → ℝ := fun s ↦ s
    have heq : (fun s : ℝ ↦ 1 - s) = c1 + cm1 * idF := by
      ext s; dsimp [c1, cm1, idF]; ring
    have hc1 : AnalyticAt ℝ c1 0 := analyticAt_const
    have hcm1 : AnalyticAt ℝ cm1 0 := analyticAt_const
    have hidF : AnalyticAt ℝ idF 0 := analyticAt_id
    rw [heq, TauCeti.taylorSeries_add hc1 (hcm1.mul hidF),
      TauCeti.taylorSeries_mul hcm1 hidF,
      show TauCeti.taylorSeries c1 0 = 1 by simp [c1],
      show TauCeti.taylorSeries cm1 0 = -1 by simp [cm1],
      show TauCeti.taylorSeries idF 0 = PowerSeries.X from hts_id]
    ring
  let H_fun : ℝ → ℝ := fun s ↦ 1 - (1 - s) ^ 2 * majoranaShifted s
  have hH_ana : AnalyticAt ℝ H_fun 0 :=
    analyticAt_const.sub ((hana_1ms.pow 2).mul hana)
  have hcoeff_H : ∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries H_fun 0) =
      (if k = 0 then (1 : ℝ) else 0) - a k +
        (if 1 ≤ k then 2 * a (k - 1) else 0) -
        (if 2 ≤ k then a (k - 2) else 0) := by
    intro k
    let c1 : ℝ → ℝ := fun _ ↦ 1
    let cm1 : ℝ → ℝ := fun _ ↦ -1
    let sub1 : ℝ → ℝ := fun s ↦ 1 - s
    have hH_split : H_fun = c1 + cm1 * (sub1 ^ 2 * majoranaShifted) := by
      ext s; dsimp [H_fun, c1, cm1, sub1]; ring
    have hc1 : AnalyticAt ℝ c1 0 := analyticAt_const
    have hcm1 : AnalyticAt ℝ cm1 0 := analyticAt_const
    rw [hH_split,
      TauCeti.taylorSeries_add hc1 (hcm1.mul ((hana_1ms.pow 2).mul hana)),
      TauCeti.taylorSeries_mul hcm1 ((hana_1ms.pow 2).mul hana),
      TauCeti.taylorSeries_mul (hana_1ms.pow 2) hana,
      TauCeti.taylorSeries_pow hana_1ms 2,
      show TauCeti.taylorSeries c1 0 = 1 by simp [c1],
      show TauCeti.taylorSeries cm1 0 = -1 by simp [cm1],
      show TauCeti.taylorSeries sub1 0 = 1 - PowerSeries.X from hts_1ms]
    have hmul_expand : (1 : PowerSeries ℝ) + (-1) *
        ((1 - PowerSeries.X) ^ 2 * TauCeti.taylorSeries majoranaShifted 0) =
        1 - TauCeti.taylorSeries majoranaShifted 0 +
          PowerSeries.C 2 * (PowerSeries.X * TauCeti.taylorSeries majoranaShifted 0) -
          (PowerSeries.X ^ 2 * TauCeti.taylorSeries majoranaShifted 0) := by
      have h2 : PowerSeries.C (2 : ℝ) = 2 := map_ofNat PowerSeries.C 2
      rw [h2]; ring
    rw [hmul_expand]
    have hcX : ∀ m, PowerSeries.coeff m (PowerSeries.X * TauCeti.taylorSeries majoranaShifted 0) =
        if 1 ≤ m then a (m - 1) else 0 := fun m ↦ by
      rcases m with _ | m'
      · simp
      · simp [PowerSeries.coeff_succ_X_mul, a]
    have hcX2 : ∀ m,
        PowerSeries.coeff m (PowerSeries.X ^ 2 * TauCeti.taylorSeries majoranaShifted 0) =
        if 2 ≤ m then a (m - 2) else 0 := fun m ↦ by
      rcases m with _ | _ | m'
      · simp [pow_two, mul_assoc]
      · simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
      · simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, a]
    simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, hcX, hcX2]
    dsimp [a]; split_ifs <;> ring
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | m
    · rw [ha0, majoranaSeriesCoeff_zero]
    · rw [ha1, majoranaSeriesCoeff_one]
    · set idx := m + 2
      have hidx_ge2 : 2 ≤ idx := by omega
      have hc_idx := congrArg (PowerSeries.coeff idx) hts_eq
      have hLHS_ts :
          TauCeti.taylorSeries (H_fun * deriv majoranaShifted) 0 =
            TauCeti.taylorSeries H_fun 0 * TauCeti.taylorSeries (deriv majoranaShifted) 0 :=
        TauCeti.taylorSeries_mul hH_ana hana.deriv
      change PowerSeries.coeff idx
          (TauCeti.taylorSeries (H_fun * deriv majoranaShifted) 0) = _ at hc_idx
      rw [hLHS_ts, PowerSeries.coeff_mul] at hc_idx
      have hLHS_sum :
          (∑ p ∈ Finset.antidiagonal idx,
            PowerSeries.coeff p.1 (TauCeti.taylorSeries H_fun 0) *
              PowerSeries.coeff p.2 (TauCeti.taylorSeries (deriv majoranaShifted) 0)) =
          ∑ p ∈ Finset.antidiagonal idx,
            ((if p.1 = 0 then (1 : ℝ) else 0) - a p.1 +
              (if 1 ≤ p.1 then 2 * a (p.1 - 1) else 0) -
              (if 2 ≤ p.1 then a (p.1 - 2) else 0)) *
            (((p.2 : ℝ) + 1) * a (p.2 + 1)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hcoeff_H p.1, coeff_taylorSeries_deriv_zero hana p.2]
      let c8 : ℝ → ℝ := fun _ ↦ 8
      let c1 : ℝ → ℝ := fun _ ↦ 1
      let cm1 : ℝ → ℝ := fun _ ↦ -1
      let sub1 : ℝ → ℝ := fun s ↦ 1 - s
      have hRHS_fun : (fun s : ℝ ↦ 8 * (1 - (1 - s) * majoranaShifted s ^ 2)) =
          c8 * (c1 + cm1 * (sub1 * majoranaShifted ^ 2)) := by
        ext s; dsimp [c8, c1, cm1, sub1]; ring
      have hc8 : AnalyticAt ℝ c8 0 := analyticAt_const
      have hc1 : AnalyticAt ℝ c1 0 := analyticAt_const
      have hcm1 : AnalyticAt ℝ cm1 0 := analyticAt_const
      rw [hRHS_fun,
        TauCeti.taylorSeries_mul hc8 (hc1.add (hcm1.mul (hana_1ms.mul (hana.pow 2)))),
        TauCeti.taylorSeries_add hc1 (hcm1.mul (hana_1ms.mul (hana.pow 2))),
        TauCeti.taylorSeries_mul hcm1 (hana_1ms.mul (hana.pow 2)),
        TauCeti.taylorSeries_mul hana_1ms (hana.pow 2),
        TauCeti.taylorSeries_pow hana 2,
        show TauCeti.taylorSeries c8 0 = PowerSeries.C 8 by simp [c8],
        show TauCeti.taylorSeries c1 0 = 1 by simp [c1],
        show TauCeti.taylorSeries cm1 0 = -1 by simp [cm1],
        show TauCeti.taylorSeries sub1 0 = 1 - PowerSeries.X from hts_1ms] at hc_idx
      have hRHS_alg :
          PowerSeries.C (8 : ℝ) *
            (1 + (-1) * ((1 - PowerSeries.X) * TauCeti.taylorSeries majoranaShifted 0 ^ 2)) =
          PowerSeries.C (8 : ℝ) * 1 +
            PowerSeries.C (8 : ℝ) *
              (-(TauCeti.taylorSeries majoranaShifted 0 *
                  TauCeti.taylorSeries majoranaShifted 0) +
                PowerSeries.X *
                  (TauCeti.taylorSeries majoranaShifted 0 *
                    TauCeti.taylorSeries majoranaShifted 0)) := by ring
      rw [hRHS_alg] at hc_idx
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
        show idx ≠ 0 by omega, ↓reduceIte, mul_zero, zero_add, map_neg] at hc_idx
      have hcX_sq :
          PowerSeries.coeff idx
            (PowerSeries.X *
              (TauCeti.taylorSeries majoranaShifted 0 *
                TauCeti.taylorSeries majoranaShifted 0)) =
          PowerSeries.coeff (idx - 1)
            (TauCeti.taylorSeries majoranaShifted 0 *
              TauCeti.taylorSeries majoranaShifted 0) := by
        dsimp [idx]
        exact PowerSeries.coeff_succ_X_mul (m + 1) _
      rw [hcX_sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul, hLHS_sum] at hc_idx
      have hident := majorana_ode_coeff_identity ha0 hidx_ge2 hc_idx
      have hnum_eq : majoranaRecursionNum a idx = majoranaRecursionNum majoranaSeriesCoeff idx := by
        rw [majoranaRecursionNum, majoranaRecursionNum]
        rw [ih 1 (by omega), ih (idx - 2) (by omega), ih (idx - 1) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [ih (j + 1) (by omega), ih j (by omega), ih (j - 1) (by omega),
          ih (idx - j) (by omega)]
      rw [hnum_eq, ha1] at hident
      rw [majoranaSeriesCoeff_of_two_le hidx_ge2,
        eq_div_iff (majoranaSeriesDenom_pos idx).ne', mul_comm]
      linarith

private lemma eq_ofScalars_of_coeff_eq {p : FormalMultilinearSeries ℝ ℝ ℝ} {c : ℕ → ℝ}
    (hc : ∀ n, p.coeff n = c n) :
    p = FormalMultilinearSeries.ofScalars ℝ c := by
  ext n
  rw [← p.mkPiRing_coeff_eq n]
  simp [ContinuousMultilinearMap.mkPiRing_apply, FormalMultilinearSeries.ofScalars, hc n, mul_comm]

/-- **Convergent Majorana power series theorem**: the shifted unstable separatrix
`majoranaShifted s = majoranaUnstableSol (1 - s)` admits the convergent power series expansion
`∑_{i ≥ 0} majoranaSeriesCoeff i * s ^ i` around `s = 0` (`t = 1`). -/
theorem hasFPowerSeriesAt_majoranaShifted :
    HasFPowerSeriesAt majoranaShifted
      (FormalMultilinearSeries.ofScalars ℝ majoranaSeriesCoeff) 0 := by
  obtain ⟨p, hp⟩ := analyticAt_majoranaShifted_zero
  suffices hp_eq : p = FormalMultilinearSeries.ofScalars ℝ majoranaSeriesCoeff by
    rwa [← hp_eq]
  refine eq_ofScalars_of_coeff_eq fun n ↦ ?_
  rw [← hp.coeff_taylorSeries,
    coeff_taylorSeries_eq_iteratedDeriv_div_factorial analyticAt_majoranaShifted_zero,
    iteratedDeriv_majoranaShifted_eq_majoranaSeriesCoeff]

/-- **Convergent Majorana slope power series theorem**: `s ↦ deriv majoranaUnstableSol (1 - s)`
admits the convergent power series expansion `∑_{i ≥ 0} majoranaSlopeSeriesCoeff i * s ^ i`
around `s = 0` (`t = 1`). -/
theorem hasFPowerSeriesAt_deriv_majoranaShifted :
    HasFPowerSeriesAt (fun s ↦ deriv majoranaUnstableSol (1 - s))
      (FormalMultilinearSeries.ofScalars ℝ majoranaSlopeSeriesCoeff) 0 := by
  have hana_d : AnalyticAt ℝ (fun s ↦ deriv majoranaUnstableSol (1 - s)) 0 := by
    have h1 : AnalyticAt ℝ (fun s : ℝ ↦ 1 - s) 0 := analyticAt_const.sub analyticAt_id
    have h2 : AnalyticAt ℝ (deriv majoranaUnstableSol) (1 - 0) := by
      simpa using analyticAt_majoranaUnstableSol_one.deriv
    exact h2.comp h1
  obtain ⟨q, hq⟩ := hana_d
  have heq_nhds : (fun s ↦ deriv majoranaUnstableSol (1 - s)) =ᶠ[𝓝 0]
      (fun s ↦ -deriv majoranaShifted s) := by
    obtain ⟨r, hr, hball⟩ := analyticAt_majoranaUnstableSol_one.exists_ball_analyticOnNhd
    filter_upwards [ball_mem_nhds (0 : ℝ) hr] with s hs
    have hmem : 1 - s ∈ ball 1 r := by
      rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
      rw [sub_zero] at hs
      rwa [show 1 - s - 1 = -s by ring, abs_neg]
    have hd_v := (hball (1 - s) hmem).differentiableAt.hasDerivAt
    have hd_s := hasDerivAt_majoranaShifted_of_hasDerivAt hd_v
    rw [hd_s.deriv, neg_neg]
  suffices hq_eq : q = FormalMultilinearSeries.ofScalars ℝ majoranaSlopeSeriesCoeff by
    rwa [← hq_eq]
  refine eq_ofScalars_of_coeff_eq fun n ↦ ?_
  rw [← hq.coeff_taylorSeries, TauCeti.taylorSeries_congr heq_nhds]
  let cm1 : ℝ → ℝ := fun _ ↦ -1
  have hcm1 : AnalyticAt ℝ cm1 0 := analyticAt_const
  have hneg_ts : TauCeti.taylorSeries (fun s ↦ -deriv majoranaShifted s) 0 =
      -TauCeti.taylorSeries (deriv majoranaShifted) 0 := by
    have h1 : (fun s ↦ -deriv majoranaShifted s) = cm1 * deriv majoranaShifted := by
      ext s; simp [cm1]
    rw [h1, TauCeti.taylorSeries_mul hcm1 analyticAt_majoranaShifted_zero.deriv,
      show TauCeti.taylorSeries cm1 0 = -1 by simp [cm1]]
    ring
  rw [hneg_ts, map_neg, coeff_taylorSeries_deriv_zero analyticAt_majoranaShifted_zero,
    coeff_taylorSeries_eq_iteratedDeriv_div_factorial analyticAt_majoranaShifted_zero,
    iteratedDeriv_majoranaShifted_eq_majoranaSeriesCoeff, majoranaSlopeSeriesCoeff]

/-! ### Formal disproof of the printed denominator sign in Equation (20) -/

/-- Closed-form comparison at `i = 2`: the printed coefficient `paperMajoranaCoeff 2` and the
repaired coefficient `majoranaSeriesCoeff 2` share the same strictly positive numerator
`majoranaA1 * (17 - 10 * majoranaA1) > 0`, while their denominators `20 - majoranaA1` and
`20 - 3 * majoranaA1` differ by `2 * majoranaA1 > 0`, so
`paperMajoranaCoeff 2 < majoranaSeriesCoeff 2` (in particular they are unequal). -/
theorem paperMajoranaCoeff_two_ne_majoranaSeriesCoeff_two :
    paperMajoranaCoeff 2 < majoranaSeriesCoeff 2 ∧
      paperMajoranaCoeff 2 ≠ majoranaSeriesCoeff 2 := by
  have hb := majorana_eigenvalue_and_slope_bounds
  have ha1_pos : 0 < majoranaA1 := hb.2.2.2.2.1
  have ha1_lt : majoranaA1 < 1 / 2 := hb.2.2.2.2.2.1
  have hnum_rep : majoranaRecursionNum majoranaSeriesCoeff 2 =
      majoranaA1 * (17 - 10 * majoranaA1) := by
    rw [majoranaRecursionNum]
    simp only [Nat.sub_self, Finset.Ico_self, Finset.sum_empty, add_zero,
      majoranaSeriesCoeff_zero, majoranaSeriesCoeff_one, show 2 - 1 = 1 by rfl]
    norm_num; ring
  have hnum_pap : majoranaRecursionNum paperMajoranaCoeff 2 =
      majoranaA1 * (17 - 10 * majoranaA1) := by
    rw [majoranaRecursionNum]
    simp only [Nat.sub_self, Finset.Ico_self, Finset.sum_empty, add_zero,
      paperMajoranaCoeff_zero, paperMajoranaCoeff_one, show 2 - 1 = 1 by rfl]
    norm_num; ring
  have hnum_pos : 0 < majoranaA1 * (17 - 10 * majoranaA1) :=
    mul_pos ha1_pos (by linarith)
  have hd_rep_pos : 0 < 2 * ((2 : ℝ) + 8) - ((2 : ℝ) + 1) * majoranaA1 :=
    majoranaSeriesDenom_pos 2
  have hd_lt : 2 * ((2 : ℝ) + 8) - ((2 : ℝ) + 1) * majoranaA1 <
      2 * ((2 : ℝ) + 8) - ((2 : ℝ) - 1) * majoranaA1 := by linarith
  have hlt : paperMajoranaCoeff 2 < majoranaSeriesCoeff 2 := by
    rw [paperMajoranaCoeff_of_two_le le_rfl, majoranaSeriesCoeff_of_two_le le_rfl,
      hnum_pap, hnum_rep]
    exact div_lt_div_of_pos_left hnum_pos hd_rep_pos hd_lt
  exact ⟨hlt, hlt.ne⟩

/-- **Formal counterexample to the printed Majorana recursion denominator**:
already at degree `i = 2`, the printed recursive formula `paperMajoranaCoeff 2` (`arXiv:2301.01041`)
is strictly unequal to the second Taylor coefficient `iteratedDeriv 2 majoranaShifted 0 / 2!` of
the unstable Majorana separatrix `majoranaUnstableSol` at `t = 1`. -/
theorem paperMajoranaCoeff_two_ne_taylorCoeff :
    paperMajoranaCoeff 2 ≠ iteratedDeriv 2 majoranaShifted 0 / (2 ! : ℝ) := by
  rw [iteratedDeriv_majoranaShifted_eq_majoranaSeriesCoeff 2]
  exact paperMajoranaCoeff_two_ne_majoranaSeriesCoeff_two.2

end Papers.arxiv_2301_01041
