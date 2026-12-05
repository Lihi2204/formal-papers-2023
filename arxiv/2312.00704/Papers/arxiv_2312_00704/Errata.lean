module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Moments of the Poisson
   distribution of order $k$", arXiv:2312.00704, https://arxiv.org/abs/2312.00704. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonOrder.Basic
public import PaperLib.Probability.Moments.Central
public import Papers.arxiv_2312_00704.Defs
public import TauCeti.Probability.GeneratingFunction

import PaperLib.Probability.Moments.Cumulant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Errata Counterexamples for Mane (2023), Poisson Distribution of Order $k$

This module provides compiling, standard-Lean-axioms counterexamples on canonical Mathlib,
TauCeti, and PaperLib carriers for the mathematical typographical errors in
`main.tex` (`arXiv:2312.00704`), keeping all standing hypotheses
($1 \le k$, $1 \le n$, $0 < r$) intact.

## Main declarations

- `Papers.arxiv_2312_00704.erratum_eq1_poisson_rawmom` and
  `Papers.arxiv_2312_00704.erratum_eq1_poisson_rawmom_witness`: counterexamples to Eq. (1)
  (`eq:Poisson_rawmom`, line 161, and remark at line 344), where the upper summation limit is
  printed as $k$ instead of $n$.
- `Papers.arxiv_2312_00704.erratum_eq2e_poisson_moment_five` and
  `Papers.arxiv_2312_00704.erratum_eq2e_poisson_moment_five_two`: counterexamples to Eq. (2e)
  (line 175), where the leading term of $M_5$ is printed as $\lambda^6$ instead of $\lambda^5$.
- `Papers.arxiv_2312_00704.erratum_eq10c_third_deriv_mgf` and
  `Papers.arxiv_2312_00704.erratum_eq10c_third_deriv_mgf_of_pos`: counterexamples to Eq. (10c)
  (line 258), where $d^3 M / dt^3$ is printed with prefactor $e^{\lambda F_0}$ instead of
  $e^{\lambda S_0}$.
- `Papers.arxiv_2312_00704.erratum_line270_swapped_eval_points`: counterexample to the text
  at line 270 swapping the evaluation points $z = 0$ (for factorial moments) and $t = 1$ (for raw
  moments).
- `Papers.arxiv_2312_00704.erratum_eq13c_rawmom_partition_upper_limit`: counterexample to
  Eq. (13c) (`eq:rawmom_sol_me`, line 332) at $(k, n, r) = (1, 2, 1)$ and $(2, 3, 1)$, where the
  partition sum is truncated at $k$ instead of $n$.
- `Papers.arxiv_2312_00704.erratum_eq16_central_partition_upper_limit`: counterexample to
  Eq. (16) (`eq:centeredmom_sol_me`, line 364) at $(k, n, r) = (1, 2, 1)$ and $(2, 3, 1)$, where
  the partition sum is truncated at $k$ instead of $n$.

## Source correspondence

- `main.tex` (`arXiv:2312.00704`):
  - Line 161 (`eq:Poisson_rawmom`) and line 344: `erratum_eq1_poisson_rawmom`,
    `erratum_eq1_poisson_rawmom_witness`.
  - Line 175 (Eq. (2e)): `erratum_eq2e_poisson_moment_five`,
    `erratum_eq2e_poisson_moment_five_two`.
  - Line 258 (Eq. (10c)): `erratum_eq10c_third_deriv_mgf`,
    `erratum_eq10c_third_deriv_mgf_of_pos`.
  - Line 270: `erratum_line270_swapped_eval_points`.
  - Line 332 (`eq:rawmom_sol_me`, Eq. (13c)): `erratum_eq13c_rawmom_partition_upper_limit`.
  - Line 364 (`eq:centeredmom_sol_me`, Eq. (16)): `erratum_eq16_central_partition_upper_limit`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2312_00704

/-! ### Private moment and cumulant evaluation helpers -/

private lemma zero_mem_interior_integrableExpSet_poissonOrder (k : ℕ) (r : ℝ≥0) :
    (0 : ℝ) ∈ interior
      (integrableExpSet id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) := by
  rw [integrableExpSet_map_natCast_poissonOrderMeasure, interior_univ]
  trivial

private lemma cgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    cgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t =
      -(k : ℝ) * (r : ℝ) + (r : ℝ) * expPowerSum 0 k t := by
  rw [cgf, mgf_poissonOrderMeasure_eq_exp_expPowerSum, ← Real.exp_add, Real.log_exp]

private lemma iteratedDeriv_succ_cgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) (cgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) t =
      (r : ℝ) * expPowerSum (n + 1) k t := by
  induction n generalizing t with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    have hfun : cgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
        fun x ↦ -(k : ℝ) * (r : ℝ) + (r : ℝ) * expPowerSum 0 k x :=
      funext (cgf_poissonOrderMeasure k r)
    have hderiv : HasDerivAt (fun x ↦ -(k : ℝ) * (r : ℝ) + (r : ℝ) * expPowerSum 0 k x)
        ((r : ℝ) * expPowerSum 1 k t) t := by
      simpa only [zero_add] using
        ((hasDerivAt_expPowerSum 0 k t).const_mul (r : ℝ)).const_add (-(k : ℝ) * (r : ℝ))
    rw [hfun, hderiv.deriv]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (n + 1)
        (cgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) =
        fun x ↦ (r : ℝ) * expPowerSum (n + 1) k x :=
      funext (ih)
    have hderiv : HasDerivAt (fun x ↦ (r : ℝ) * expPowerSum (n + 1) k x)
        ((r : ℝ) * expPowerSum (n + 2) k t) t :=
      (hasDerivAt_expPowerSum (n + 1) k t).const_mul (r : ℝ)
    rw [hfun, hderiv.deriv]

private lemma cumulant_succ_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    cumulant id (n + 1) ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * powerSum (n + 1) k := by
  rw [cumulant_def, iteratedDeriv_succ_cgf_poissonOrderMeasure, expPowerSum_eval_zero]

/-! ### Counterexamples to the printed formulas -/

/-- Counterexample to the printed Touchard-polynomial raw-moment formula for the standard
Poisson distribution (`Po(ℝ, r)`), where the upper summation limit is printed as $k$ instead of
$n$. At $k = 1$ and $n = 2$, the equality fails for every positive rate $r > 0$. -/
theorem erratum_eq1_poisson_rawmom {r : ℝ≥0} (hr : 0 < r) :
    moment id 2 Po(ℝ, r) ≠
      ∑ j ∈ Finset.Icc 1 1, (Nat.stirlingSecond 2 j : ℝ) * (r : ℝ) ^ j := by
  rw [poissonMeasure_moment_two]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
  have hs : Nat.stirlingSecond 2 1 = 1 := by decide
  rw [hs, Nat.cast_one, one_mul]
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  nlinarith

/-- Concrete witness for the Touchard-polynomial upper-limit erratum at $k = 1$, $n = 2$, $r = 1$,
explicitly verifying all standing hypotheses $1 \le k$, $1 \le n$, and $0 < r$. -/
theorem erratum_eq1_poisson_rawmom_witness :
    ∃ (k n : ℕ) (r : ℝ≥0), 1 ≤ k ∧ 1 ≤ n ∧ 0 < r ∧
      moment id n Po(ℝ, r) ≠
        ∑ j ∈ Finset.Icc 1 k, (Nat.stirlingSecond n j : ℝ) * (r : ℝ) ^ j :=
  ⟨1, 2, 1, le_rfl, by decide, zero_lt_one, erratum_eq1_poisson_rawmom zero_lt_one⟩

/-- Counterexample to the printed fifth raw moment of the standard Poisson distribution
`Po(ℝ, r)`, which has leading term $r^6$ instead of $r^5$. The printed identity fails for every
positive rate $r \neq 1$. -/
theorem erratum_eq2e_poisson_moment_five {r : ℝ≥0} (hr : 0 < r) (hr1 : r ≠ 1) :
    moment id 5 Po(ℝ, r) ≠
      (r : ℝ) ^ 6 + 10 * (r : ℝ) ^ 4 + 25 * (r : ℝ) ^ 3 + 15 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [poissonMeasure_moment_five]
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 1 := fun h ↦ hr1 (NNReal.coe_injective h)
  intro heq
  have hpow : (r : ℝ) ^ 5 = (r : ℝ) ^ 6 := by linarith
  have hfac : (r : ℝ) ^ 5 * (1 - (r : ℝ)) = 0 := by
    calc
      (r : ℝ) ^ 5 * (1 - (r : ℝ)) = (r : ℝ) ^ 5 - (r : ℝ) ^ 6 := by ring
      _ = 0 := sub_eq_zero.mpr hpow
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact (pow_pos hr_pos 5).ne' h0
  · exact hr_ne (sub_eq_zero.mp h1).symm

/-- Specialized counterexample at $r = 2$ to the printed fifth raw moment of `Po(ℝ, r)`. -/
theorem erratum_eq2e_poisson_moment_five_two :
    (0 : ℝ≥0) < 2 ∧ (2 : ℝ≥0) ≠ 1 ∧
      moment id 5 Po(ℝ, 2) ≠
        (2 : ℝ) ^ 6 + 10 * (2 : ℝ) ^ 4 + 25 * (2 : ℝ) ^ 3 + 15 * (2 : ℝ) ^ 2 + (2 : ℝ) :=
  ⟨by norm_num, by norm_num, erratum_eq2e_poisson_moment_five (by norm_num) (by norm_num)⟩

/-- Counterexample to the printed third derivative of the moment-generating function evaluated at
$t = 0$ for every order $k \ge 1$ and positive rate $r > 0$, where $e^{r F_0}$ is printed instead
of $e^{r S_0}$. -/
theorem erratum_eq10c_third_deriv_mgf_of_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ≥0} (hr : 0 < r) :
    iteratedDeriv 3 (mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) 0 ≠
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k 0) *
        (expPowerSum 1 k 0 ^ 3 * (r : ℝ) ^ 3 +
          3 * expPowerSum 1 k 0 * expPowerSum 2 k 0 * (r : ℝ) ^ 2 +
          expPowerSum 3 k 0 * (r : ℝ)) := by
  rw [iteratedDeriv_three_mgf_poissonOrderMeasure]
  have hF0 : fallingFactorialPoly 0 k 0 = 0 := by
    rw [fallingFactorialPoly_zero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    exact zero_pow (by omega)
  have hS0 : expPowerSum 0 k 0 = (k : ℝ) := by
    rw [expPowerSum_eval_zero, powerSum_zero]
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hS1 : 0 < expPowerSum 1 k 0 := expPowerSum_pos hk 1 0
  have hS2 : 0 < expPowerSum 2 k 0 := expPowerSum_pos hk 2 0
  have hS3 : 0 < expPowerSum 3 k 0 := expPowerSum_pos hk 3 0
  have hpoly : 0 < expPowerSum 1 k 0 ^ 3 * (r : ℝ) ^ 3 +
      3 * expPowerSum 1 k 0 * expPowerSum 2 k 0 * (r : ℝ) ^ 2 + expPowerSum 3 k 0 * (r : ℝ) := by
    positivity
  have hexp_lt : Real.exp ((r : ℝ) * fallingFactorialPoly 0 k 0) <
      Real.exp ((r : ℝ) * expPowerSum 0 k 0) := by
    rw [hF0, hS0, mul_zero, Real.exp_zero]
    exact Real.one_lt_exp_iff.mpr (mul_pos hr_pos hk_pos)
  have hpre_pos : 0 < Real.exp (-(k : ℝ) * (r : ℝ)) := Real.exp_pos _
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_lt hpre_pos) hpoly).ne'

/-- Concrete counterexample at $k = 1$, $r = 1$, $t = 0$ to the printed third derivative of the
moment-generating function of `poissonOrderMeasure k r`. -/
theorem erratum_eq10c_third_deriv_mgf :
    iteratedDeriv 3 (mgf id ((poissonOrderMeasure 1 1).map (Nat.cast : ℕ → ℝ))) 0 ≠
      Real.exp (-(1 : ℝ) * (1 : ℝ)) * Real.exp ((1 : ℝ) * fallingFactorialPoly 0 1 0) *
        (expPowerSum 1 1 0 ^ 3 * (1 : ℝ) ^ 3 +
          3 * expPowerSum 1 1 0 * expPowerSum 2 1 0 * (1 : ℝ) ^ 2 +
          expPowerSum 3 1 0 * (1 : ℝ)) := by
  simpa using erratum_eq10c_third_deriv_mgf_of_pos (k := 1) (r := 1) le_rfl zero_lt_one

/-- Counterexample at $k = 1$, $r = 1$, $n = 1$ to the swapped evaluation points $z = 0$ (for the
factorial moment) and $t = 1$ (for the raw moment): the PGF derivative at $0$ is $e^{-1} \neq 1$
and the MGF derivative at $1$ is $e^e \neq 1$. -/
theorem erratum_line270_swapped_eval_points :
    deriv (TauCeti.Probability.pgf id (poissonOrderMeasure 1 1)) 0 ≠
        factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure 1 1) ∧
      deriv (mgf id ((poissonOrderMeasure 1 1).map (Nat.cast : ℕ → ℝ))) 1 ≠
        moment id 1 ((poissonOrderMeasure 1 1).map (Nat.cast : ℕ → ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hF0 : fallingFactorialPoly 0 1 0 = 0 := by
      simp [fallingFactorialPoly_zero]
    have hF1 : fallingFactorialPoly 1 1 0 = 1 := by
      simp [fallingFactorialPoly_of_pos le_rfl]
    rw [deriv_pgf_poissonOrderMeasure, hF0, hF1, factorialMoment_one, moment_one,
      integral_natCast_poissonOrderMeasure]
    norm_num
  · have hS0 : expPowerSum 0 1 1 = Real.exp 1 := by
      simp [expPowerSum_zero]
    have hS1 : expPowerSum 1 1 1 = Real.exp 1 := by
      simp [expPowerSum_def]
    rw [deriv_mgf_poissonOrderMeasure, hS0, hS1, poissonOrderMeasure_one,
      poissonMeasure_moment_one]
    simp only [NNReal.coe_one, Nat.cast_one]
    have h1 : Real.exp (-(1 : ℝ) * (1 : ℝ)) * Real.exp ((1 : ℝ) * Real.exp 1) *
        (Real.exp 1 * (1 : ℝ)) = Real.exp (Real.exp 1) := by
      calc
        Real.exp (-(1 : ℝ) * (1 : ℝ)) * Real.exp ((1 : ℝ) * Real.exp 1) *
            (Real.exp 1 * (1 : ℝ))
            = (Real.exp (-1) * Real.exp 1) * Real.exp (Real.exp 1) := by
              simp only [mul_one, one_mul]; ring
        _ = Real.exp (-1 + 1) * Real.exp (Real.exp 1) := by rw [← Real.exp_add]
        _ = Real.exp (Real.exp 1) := by norm_num
    rw [h1]
    exact (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).ne'

/-- Counterexample at $(k, n, r) = (1, 2, 1)$ and $(2, 3, 1)$ to the printed partition-sum formula
for raw moments whose upper index is truncated at $k$ instead of $n$: for $(1, 2, 1)$ the raw
moment is $2 \neq 1$, and for $(2, 3, 1)$ it is $81 \neq 72$. -/
theorem erratum_eq13c_rawmom_partition_upper_limit :
    (1 ≤ 1 ∧ 1 ≤ 2 ∧ (0 : ℝ≥0) < 1 ∧
      moment id 2 ((poissonOrderMeasure 1 1).map (Nat.cast : ℕ → ℝ)) ≠
        (2 ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset 1 2,
          ∏ j : Fin 1,
            ((1 : ℝ) ^ a j / ((a j)! : ℝ)) *
              (powerSum (j.1 + 1) 1 / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j) ∧
    (1 < 2 ∧ 1 ≤ 3 ∧ (0 : ℝ≥0) < 1 ∧
      moment id 3 ((poissonOrderMeasure 2 1).map (Nat.cast : ℕ → ℝ)) ≠
        (3 ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset 2 3,
          ∏ j : Fin 2,
            ((1 : ℝ) ^ a j / ((a j)! : ℝ)) *
              (powerSum (j.1 + 1) 2 / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j) := by
  refine ⟨⟨le_rfl, by decide, zero_lt_one, ?_⟩, ⟨by decide, by decide, zero_lt_one, ?_⟩⟩
  · have hlhs : moment id 2 ((poissonOrderMeasure 1 1).map (Nat.cast : ℕ → ℝ)) = 2 := by
      rw [← iteratedDeriv_mgf_zero_eq_moment
          (zero_mem_interior_integrableExpSet_poissonOrder 1 1) 2,
        iteratedDeriv_two_mgf_poissonOrderMeasure]
      norm_num [expPowerSum_eval_zero]
      rw [← Real.exp_add]
      norm_num
    have hpart : poissonOrderPartitionFinset 1 2 = {fun _ : Fin 1 ↦ 2} := by
      ext a
      simp only [Finset.mem_singleton, mem_poissonOrderPartitionFinset, Fin.sum_univ_one,
        Fin.val_zero, zero_add, one_mul]
      constructor
      · intro ha
        ext j
        fin_cases j
        exact ha
      · rintro rfl
        rfl
    have hrhs :
        (2 ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset 1 2,
          ∏ j : Fin 1,
            ((1 : ℝ) ^ a j / ((a j)! : ℝ)) *
              (powerSum (j.1 + 1) 1 / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j = 1 := by
      rw [hpart, Finset.sum_singleton, Fin.prod_univ_one]
      norm_num
    rw [hlhs, hrhs]
    norm_num
  · have hS0 : expPowerSum 0 2 0 = 2 := by
      rw [expPowerSum_eval_zero, powerSum_zero]
      norm_num
    have hS1 : expPowerSum 1 2 0 = 3 := by
      rw [expPowerSum_eval_zero, powerSum_one]
      norm_num
    have hS2 : expPowerSum 2 2 0 = 5 := by
      rw [expPowerSum_eval_zero, powerSum_two]
      norm_num
    have hS3 : expPowerSum 3 2 0 = 9 := by
      rw [expPowerSum_eval_zero, powerSum_def]
      norm_num [Finset.Icc_eq_cons_Ico, Finset.sum_Ico_succ_top]
    have hlhs : moment id 3 ((poissonOrderMeasure 2 1).map (Nat.cast : ℕ → ℝ)) = 81 := by
      rw [← iteratedDeriv_mgf_zero_eq_moment
          (zero_mem_interior_integrableExpSet_poissonOrder 2 1) 3,
        iteratedDeriv_three_mgf_poissonOrderMeasure, hS0, hS1, hS2, hS3]
      simp only [NNReal.coe_one, Nat.cast_ofNat]
      have hexp : Real.exp (-(2 : ℝ) * (1 : ℝ)) * Real.exp ((1 : ℝ) * 2) = 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [hexp]
      norm_num
    let u : Fin 2 → ℕ := fun j ↦ if j = 0 then 3 else 0
    let v : Fin 2 → ℕ := fun _ ↦ 1
    have huv : u ≠ v := fun h ↦ by
      have h0 : u 0 = v 0 := congrFun h 0
      simp [u, v] at h0
    have hpart : poissonOrderPartitionFinset 2 3 = {u, v} := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_poissonOrderPartitionFinset,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two, one_mul]
      constructor
      · intro ha
        have ha1 : a 1 = 0 ∨ a 1 = 1 := by omega
        rcases ha1 with h1 | h1
        · left
          ext j
          fin_cases j
          · change a 0 = 3; omega
          · change a 1 = 0; exact h1
        · right
          ext j
          fin_cases j
          · change a 0 = 1; omega
          · change a 1 = 1; exact h1
      · rintro (rfl | rfl) <;> simp [u, v]
    have hP1 : powerSum 1 2 = 3 := by
      rw [powerSum_one]
      norm_num
    have hP2 : powerSum 2 2 = 5 := by
      rw [powerSum_two]
      norm_num
    have hrhs :
        (3 ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset 2 3,
          ∏ j : Fin 2,
            ((1 : ℝ) ^ a j / ((a j)! : ℝ)) *
              (powerSum (j.1 + 1) 2 / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j = 72 := by
      rw [hpart, Finset.sum_insert (by simp [huv]), Finset.sum_singleton, Fin.prod_univ_two,
        Fin.prod_univ_two]
      simp [u, v, hP1, hP2]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Counterexample at $(k, n, r) = (1, 2, 1)$ and $(2, 3, 1)$ to the printed partition-sum formula
for central moments whose upper index is truncated at $k$ instead of $n$: both index filters over
$j \in \{2, \dots, k\}$ are empty (so the printed sum equals $0$), whereas the central moments
equal $1$ and $9$ respectively. -/
theorem erratum_eq16_central_partition_upper_limit :
    (1 ≤ 1 ∧ 1 ≤ 2 ∧ (0 : ℝ≥0) < 1 ∧
      centralMoment id 2 ((poissonOrderMeasure 1 1).map (Nat.cast : ℕ → ℝ)) ≠
        (2 ! : ℝ) *
          ∑ a ∈ (Fintype.piFinset fun _ : Finset.Icc 2 1 ↦ Finset.range (2 + 1)).filter
              (fun a ↦ ∑ j : Finset.Icc 2 1, j.1 * a j = 2),
            ∏ j : Finset.Icc 2 1,
              ((1 : ℝ) ^ a j / ((a j)! : ℝ)) *
                (powerSum j.1 1 / ((j.1 ! : ℕ) : ℝ)) ^ a j) ∧
    (1 < 2 ∧ 1 ≤ 3 ∧ (0 : ℝ≥0) < 1 ∧
      centralMoment id 3 ((poissonOrderMeasure 2 1).map (Nat.cast : ℕ → ℝ)) ≠
        (3 ! : ℝ) *
          ∑ a ∈ (Fintype.piFinset fun _ : Finset.Icc 2 2 ↦ Finset.range (3 + 1)).filter
              (fun a ↦ ∑ j : Finset.Icc 2 2, j.1 * a j = 3),
            ∏ j : Finset.Icc 2 2,
              ((1 : ℝ) ^ a j / ((a j)! : ℝ)) *
                (powerSum j.1 2 / ((j.1 ! : ℕ) : ℝ)) ^ a j) := by
  refine ⟨⟨le_rfl, by decide, zero_lt_one, ?_⟩, ⟨by decide, by decide, zero_lt_one, ?_⟩⟩
  · have hlhs : centralMoment id 2 ((poissonOrderMeasure 1 1).map (Nat.cast : ℕ → ℝ)) = 1 := by
      rw [← cumulant_two_eq_centralMoment (zero_mem_interior_integrableExpSet_poissonOrder 1 1),
        cumulant_succ_poissonOrderMeasure]
      norm_num
    have hfilt :
        (Fintype.piFinset fun _ : Finset.Icc 2 1 ↦ Finset.range (2 + 1)).filter
          (fun a ↦ ∑ j : Finset.Icc 2 1, j.1 * a j = 2) = ∅ := by
      ext a
      simp only [Finset.notMem_empty, Finset.mem_filter, Fintype.mem_piFinset, iff_false, not_and]
      intro _ hsum
      have hzero : ∑ j : Finset.Icc 2 1, j.1 * a j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj := Finset.mem_Icc.mp j.2
          omega
      omega
    rw [hlhs, hfilt, Finset.sum_empty, mul_zero]
    norm_num
  · have hlhs : centralMoment id 3 ((poissonOrderMeasure 2 1).map (Nat.cast : ℕ → ℝ)) = 9 := by
      rw [← cumulant_three_eq_centralMoment (zero_mem_interior_integrableExpSet_poissonOrder 2 1),
        cumulant_succ_poissonOrderMeasure]
      have hP3 : powerSum 3 2 = 9 := by
        rw [powerSum_def]
        norm_num [Finset.Icc_eq_cons_Ico, Finset.sum_Ico_succ_top]
      rw [hP3]
      norm_num
    have hfilt :
        (Fintype.piFinset fun _ : Finset.Icc 2 2 ↦ Finset.range (3 + 1)).filter
          (fun a ↦ ∑ j : Finset.Icc 2 2, j.1 * a j = 3) = ∅ := by
      ext a
      simp only [Finset.notMem_empty, Finset.mem_filter, Fintype.mem_piFinset, iff_false, not_and]
      intro _ hsum
      have hdvd : 2 ∣ ∑ j : Finset.Icc 2 2, j.1 * a j := by
        refine Finset.dvd_sum fun j _ ↦ ?_
        have hj := Finset.mem_Icc.mp j.2
        have hj2 : j.1 = 2 := by omega
        rw [hj2]
        exact dvd_mul_right 2 (a j)
      rw [hsum] at hdvd
      omega
    rw [hlhs, hfilt, Finset.sum_empty, mul_zero]
    norm_num

end Papers.arxiv_2312_00704

end
