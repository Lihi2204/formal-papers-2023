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

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.Touchard
public import PaperLib.Probability.Distributions.PoissonOrder.Basic
public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2312_00704.Defs
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Factorial Moments, Raw Moments, Recurrences, and Cumulants of Order-$k$ Poisson Laws

Formalizes the main factorial-moment, raw-moment, cumulant, and combinatorial partition-sum
theorems for the Poisson distribution of order $k$ (`poissonOrderMeasure k r`), together with the
standard Poisson ($k = 1$) Touchard polynomial and Stirling specializations.

## Main declarations

- **Pushforward, generating-function, and PMF bridges**:
  - `Papers.arxiv_2312_00704.moment_natCast_eq_moment_map_natCast`,
    `Papers.arxiv_2312_00704.factorialMoment_natCast_eq_factorialMoment_map_natCast`,
    `Papers.arxiv_2312_00704.mgf_poissonOrderMeasure_eq_pgf_exp`,
    `Papers.arxiv_2312_00704.moment_id_map_cast_poissonMeasure_eq_eval_touchardPoly`,
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_one_eq_eval_touchardPoly`,
    `Papers.arxiv_2312_00704.poissonOrderMeasure_pmf_eq_partition_prod`,
    `Papers.arxiv_2312_00704.poissonOrderMeasure_pmf_recurrence`.
- **Iterated derivative moment identities and low-order moments**:
  - `Papers.arxiv_2312_00704.iteratedDeriv_pgf_one_eq_factorialMoment`,
    `Papers.arxiv_2312_00704.iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_zero`,
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_zero`.
  - `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_one` through
    `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_four`.
  - `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_one` through
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_four`.
- **General recurrences, cumulants, Bell polynomials, and partition sums**:
  - `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_recurrence_sum`,
    `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_recurrence`,
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_recurrence`,
    `Papers.arxiv_2312_00704.cumulant_poissonOrderMeasure`.
  - `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_eq_completeBellPoly`,
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_eq_completeBellPoly`,
    `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_eq_partition_sum`,
    `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_eq_partition_choose`,
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_eq_partition_sum`,
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_eq_partition_sum_of_le`.
- **Standard Poisson ($k = 1$) specialization**:
  - `Papers.arxiv_2312_00704.factorialMoment_poissonOrderMeasure_one_right`,
    `Papers.arxiv_2312_00704.moment_poissonOrderMeasure_one_right`.

## Source correspondence

- `main.tex` (`arXiv:2312.00704`):
  - Lines 155--163 (`eq:Poisson_rawmom`):
    `moment_id_map_cast_poissonMeasure_eq_eval_touchardPoly`,
    `moment_poissonOrderMeasure_one_eq_eval_touchardPoly`,
    `moment_poissonOrderMeasure_one_right`.
  - Lines 183--188 (`eq:pmf`, Eq. (3)):
    `poissonOrderMeasure_pmf_eq_partition_prod`.
  - Lines 194--197 (`eq:facmom_orderk`, Eq. (4)):
    `factorialMoment_poissonOrderMeasure_eq_partition_choose`.
  - Lines 202--210 (`M(t) = G(e^t)`):
    `mgf_poissonOrderMeasure_eq_pgf_exp`.
  - Lines 270--289 (Eqs. (11a)--(11d)):
    `factorialMoment_poissonOrderMeasure_one` through
    `factorialMoment_poissonOrderMeasure_four`,
    `moment_poissonOrderMeasure_one` through
    `moment_poissonOrderMeasure_four`.
  - Lines 292--320 (`eq:rec_Pn_me`, `eq:rec_facmom_me`, `eq:rec_rawmom_me`, Eqs. (12a)--(12c)):
    `poissonOrderMeasure_pmf_recurrence`,
    `factorialMoment_poissonOrderMeasure_recurrence_sum`,
    `factorialMoment_poissonOrderMeasure_recurrence`,
    `moment_poissonOrderMeasure_recurrence`,
    `cumulant_poissonOrderMeasure`.
  - Lines 321--348 (`eq:Pn_sol_me`, `eq:facmom_sol_me`, `eq:rawmom_sol_me`, Eqs. (13a)--(13c)):
    `poissonOrderMeasure_pmf_eq_partition_prod`,
    `factorialMoment_poissonOrderMeasure_eq_completeBellPoly`,
    `moment_poissonOrderMeasure_eq_completeBellPoly`,
    `factorialMoment_poissonOrderMeasure_eq_partition_sum`,
    `factorialMoment_poissonOrderMeasure_eq_partition_choose`,
    `moment_poissonOrderMeasure_eq_partition_sum`,
    `moment_poissonOrderMeasure_eq_partition_sum_of_le`,
    `factorialMoment_poissonOrderMeasure_one_right`,
    `moment_poissonOrderMeasure_one_right`.

## Formalization Notes

- In line 270, the prose text swaps the evaluation points $z = 0$ and $t = 1$ (whereas Eqs.
  (11a)--(11d) use $z = 1$ for $G$ and $t = 0$ for $M$).
- In Eq. (13c) (`eq:rawmom_sol_me`, line 332), the upper summation limit on $j$ is printed as $k$
  rather than $n$; `moment_poissonOrderMeasure_eq_partition_sum` formalizes the corrected limit
  $n$, and `moment_poissonOrderMeasure_eq_partition_sum_of_le` proves that the printed limit $k$
  holds when $n \le k$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2312_00704

/-! ### Measure pushforward, generating-function, and PMF bridges -/

/-- The $n$-th raw moment of `Nat.cast : ℕ → ℝ` under `poissonOrderMeasure k r` equals the
$n$-th raw moment of `id` under the real-cast pushforward measure. -/
theorem moment_natCast_eq_moment_map_natCast (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    moment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      moment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  rw [moment_def, moment_def]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n)
      ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
    fun_prop
  simpa using (integral_map Measurable.of_discrete.aemeasurable hm).symm

/-- The $n$-th factorial moment of `Nat.cast : ℕ → ℝ` under `poissonOrderMeasure k r` equals the
$n$-th factorial moment of `id` under the real-cast pushforward measure. -/
theorem factorialMoment_natCast_eq_factorialMoment_map_natCast (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      factorialMoment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  rw [factorialMoment_def, factorialMoment_def]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (descPochhammer ℝ n).eval x)
      ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) :=
    (descPochhammer ℝ n).continuous.aestronglyMeasurable
  simpa only [id_eq] using (integral_map Measurable.of_discrete.aemeasurable hm).symm

/-- Relation $M(t, k, r) = G(e^t, k, r)$ between the moment-generating function and the
probability-generating function of `poissonOrderMeasure k r`. -/
theorem mgf_poissonOrderMeasure_eq_pgf_exp (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t =
      TauCeti.Probability.pgf id (poissonOrderMeasure k r) (Real.exp t) :=
  TauCeti.Probability.mgf_id_map_natCast (poissonOrderMeasure k r) t

/-- The $n$-th raw moment of the standard Poisson distribution `Po(ℝ, r)` equals the evaluation
of the $n$-th Touchard polynomial at `r`. -/
theorem moment_id_map_cast_poissonMeasure_eq_eval_touchardPoly (r : ℝ≥0) (n : ℕ) :
    moment id n Po(ℝ, r) = (Polynomial.touchardPoly ℝ n).eval (r : ℝ) := by
  rw [moment_id_map_cast_poissonMeasure, Polynomial.touchardPoly_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- At order $k = 1$, the $n$-th raw moment of `poissonOrderMeasure 1 r` equals the evaluation of
the $n$-th Touchard polynomial at `r`. -/
theorem moment_poissonOrderMeasure_one_eq_eval_touchardPoly (r : ℝ≥0) (n : ℕ) :
    moment id n ((poissonOrderMeasure 1 r).map (Nat.cast : ℕ → ℝ)) =
      (Polynomial.touchardPoly ℝ n).eval (r : ℝ) := by
  rw [poissonOrderMeasure_one]
  exact moment_id_map_cast_poissonMeasure_eq_eval_touchardPoly r n

/-- Partition-product formula for the probability mass function of `poissonOrderMeasure k r`:
$P_n(k, r) = e^{-k r} \sum_{n_1 + 2 n_2 + \dots + k n_k = n} \prod_{j=1}^k r^{n_j} / n_j!$. -/
theorem poissonOrderMeasure_pmf_eq_partition_prod (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    (poissonOrderMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * r) *
        ∑ a ∈ poissonOrderPartitionFinset k n,
          ∏ j : Fin k, (r : ℝ) ^ a j / ((a j)! : ℝ) := by
  rw [poissonOrderMeasure_real_singleton_eq_partition_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- Recurrence relation for the probability mass function of `poissonOrderMeasure k r`:
for $n \ge 1$, $P_n(k, r) = \frac{r}{n} \sum_{j=1}^{\min(k, n)} j P_{n-j}(k, r)$. -/
theorem poissonOrderMeasure_pmf_recurrence (k : ℕ) (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (poissonOrderMeasure k r).real {n} =
      ((r : ℝ) / (n : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * (poissonOrderMeasure k r).real {n - j} :=
  poissonOrderMeasure_real_singleton_eq_recurrence k r hn

/-! ### Iterated derivative identities for factorial and raw moments -/

/-- The $n$-th iterated derivative of the PGF at $z = 1$ equals the $n$-th factorial moment of
`poissonOrderMeasure k r`. -/
theorem iteratedDeriv_pgf_one_eq_factorialMoment (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    iteratedDeriv n (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) 1 =
      factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) := by
  rw [TauCeti.Probability.iteratedDeriv_pgf_one (t := 1) zero_lt_one
    (integrable_exp_mul_poissonOrderMeasure k r 1) n, factorialMoment_natCast]

/-- The $n$-th iterated derivative of the MGF at $t = 0$ equals the $n$-th raw moment of the
real cast of `poissonOrderMeasure k r`. -/
theorem iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    iteratedDeriv n (mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) 0 =
      moment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  have hmem : (0 : ℝ) ∈ interior
      (integrableExpSet id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) := by
    rw [integrableExpSet_map_natCast_poissonOrderMeasure, interior_univ]
    trivial
  rw [iteratedDeriv_mgf_zero hmem n, moment_def]

/-- The zeroth factorial moment of `poissonOrderMeasure k r` equals $1$. -/
theorem factorialMoment_poissonOrderMeasure_zero (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 0 (poissonOrderMeasure k r) = 1 := by
  exact factorialMoment_zero_right_prob _ _

/-- The zeroth raw moment of the real cast of `poissonOrderMeasure k r` equals $1$. -/
theorem moment_poissonOrderMeasure_zero (k : ℕ) (r : ℝ≥0) :
    moment id 0 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) = 1 := by
  simp [moment_def]

/-! ### Explicit factorial and raw moments of orders 1 to 4 -/

private lemma exp_neg_mul_add_fallingFactorialPoly_one (k : ℕ) (r : ℝ≥0) :
    Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k 1) = 1 := by
  rw [fallingFactorialPoly_eval_one, fallingFactorialSum_zero, ← Real.exp_add]
  have hzero : -(k : ℝ) * (r : ℝ) + (r : ℝ) * (k : ℝ) = 0 := by ring
  rw [hzero, Real.exp_zero]

private lemma exp_neg_mul_add_expPowerSum_zero (k : ℕ) (r : ℝ≥0) :
    Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k 0) = 1 := by
  rw [expPowerSum_eval_zero, powerSum_zero, ← Real.exp_add]
  have hzero : -(k : ℝ) * (r : ℝ) + (r : ℝ) * (k : ℝ) = 0 := by ring
  rw [hzero, Real.exp_zero]

/-- First factorial moment of `poissonOrderMeasure k r`:
$M_{(1)}(k, r) = \mathcal{F}_1(k) r$. -/
theorem factorialMoment_poissonOrderMeasure_one (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure k r) =
      fallingFactorialSum 1 k * (r : ℝ) := by
  rw [← iteratedDeriv_pgf_one_eq_factorialMoment, iteratedDeriv_one,
    deriv_pgf_poissonOrderMeasure, exp_neg_mul_add_fallingFactorialPoly_one, one_mul]
  simp

/-- Second factorial moment of `poissonOrderMeasure k r`:
$M_{(2)}(k, r) = \mathcal{F}_1(k)^2 r^2 + \mathcal{F}_2(k) r$. -/
theorem factorialMoment_poissonOrderMeasure_two (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 2 (poissonOrderMeasure k r) =
      fallingFactorialSum 1 k ^ 2 * (r : ℝ) ^ 2 + fallingFactorialSum 2 k * (r : ℝ) := by
  rw [← iteratedDeriv_pgf_one_eq_factorialMoment, iteratedDeriv_two_pgf_poissonOrderMeasure,
    exp_neg_mul_add_fallingFactorialPoly_one, one_mul]
  simp

/-- Third factorial moment of `poissonOrderMeasure k r`:
$M_{(3)}(k, r) = \mathcal{F}_1(k)^3 r^3 + 3 \mathcal{F}_1(k) \mathcal{F}_2(k) r^2 +
\mathcal{F}_3(k) r$. -/
theorem factorialMoment_poissonOrderMeasure_three (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 3 (poissonOrderMeasure k r) =
      fallingFactorialSum 1 k ^ 3 * (r : ℝ) ^ 3 +
        3 * fallingFactorialSum 1 k * fallingFactorialSum 2 k * (r : ℝ) ^ 2 +
        fallingFactorialSum 3 k * (r : ℝ) := by
  rw [← iteratedDeriv_pgf_one_eq_factorialMoment, iteratedDeriv_three_pgf_poissonOrderMeasure,
    exp_neg_mul_add_fallingFactorialPoly_one, one_mul]
  simp

/-- Fourth factorial moment of `poissonOrderMeasure k r`:
$M_{(4)}(k, r) = \mathcal{F}_1(k)^4 r^4 + 6 \mathcal{F}_1(k)^2 \mathcal{F}_2(k) r^3 +
(4 \mathcal{F}_1(k) \mathcal{F}_3(k) + 3 \mathcal{F}_2(k)^2) r^2 + \mathcal{F}_4(k) r$. -/
theorem factorialMoment_poissonOrderMeasure_four (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 4 (poissonOrderMeasure k r) =
      fallingFactorialSum 1 k ^ 4 * (r : ℝ) ^ 4 +
        6 * fallingFactorialSum 1 k ^ 2 * fallingFactorialSum 2 k * (r : ℝ) ^ 3 +
        (4 * fallingFactorialSum 1 k * fallingFactorialSum 3 k +
          3 * fallingFactorialSum 2 k ^ 2) * (r : ℝ) ^ 2 +
        fallingFactorialSum 4 k * (r : ℝ) := by
  rw [← iteratedDeriv_pgf_one_eq_factorialMoment, iteratedDeriv_four_pgf_poissonOrderMeasure,
    exp_neg_mul_add_fallingFactorialPoly_one, one_mul]
  simp

/-- First raw moment of the real cast of `poissonOrderMeasure k r`:
$M_1(k, r) = \mathcal{S}_1(k) r$. -/
theorem moment_poissonOrderMeasure_one (k : ℕ) (r : ℝ≥0) :
    moment id 1 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      powerSum 1 k * (r : ℝ) := by
  rw [← iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure, iteratedDeriv_one,
    deriv_mgf_poissonOrderMeasure, exp_neg_mul_add_expPowerSum_zero, one_mul]
  simp

/-- Second raw moment of the real cast of `poissonOrderMeasure k r`:
$M_2(k, r) = \mathcal{S}_1(k)^2 r^2 + \mathcal{S}_2(k) r$. -/
theorem moment_poissonOrderMeasure_two (k : ℕ) (r : ℝ≥0) :
    moment id 2 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      powerSum 1 k ^ 2 * (r : ℝ) ^ 2 + powerSum 2 k * (r : ℝ) := by
  rw [← iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure,
    iteratedDeriv_two_mgf_poissonOrderMeasure, exp_neg_mul_add_expPowerSum_zero, one_mul]
  simp

/-- Third raw moment of the real cast of `poissonOrderMeasure k r`:
$M_3(k, r) = \mathcal{S}_1(k)^3 r^3 + 3 \mathcal{S}_1(k) \mathcal{S}_2(k) r^2 +
\mathcal{S}_3(k) r$. -/
theorem moment_poissonOrderMeasure_three (k : ℕ) (r : ℝ≥0) :
    moment id 3 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      powerSum 1 k ^ 3 * (r : ℝ) ^ 3 +
        3 * powerSum 1 k * powerSum 2 k * (r : ℝ) ^ 2 + powerSum 3 k * (r : ℝ) := by
  rw [← iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure,
    iteratedDeriv_three_mgf_poissonOrderMeasure, exp_neg_mul_add_expPowerSum_zero, one_mul]
  simp

/-- Fourth raw moment of the real cast of `poissonOrderMeasure k r`:
$M_4(k, r) = \mathcal{S}_1(k)^4 r^4 + 6 \mathcal{S}_1(k)^2 \mathcal{S}_2(k) r^3 +
(4 \mathcal{S}_1(k) \mathcal{S}_3(k) + 3 \mathcal{S}_2(k)^2) r^2 + \mathcal{S}_4(k) r$. -/
theorem moment_poissonOrderMeasure_four (k : ℕ) (r : ℝ≥0) :
    moment id 4 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      powerSum 1 k ^ 4 * (r : ℝ) ^ 4 +
        6 * powerSum 1 k ^ 2 * powerSum 2 k * (r : ℝ) ^ 3 +
        (4 * powerSum 1 k * powerSum 3 k + 3 * powerSum 2 k ^ 2) * (r : ℝ) ^ 2 +
        powerSum 4 k * (r : ℝ) := by
  rw [← iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure,
    iteratedDeriv_four_mgf_poissonOrderMeasure, exp_neg_mul_add_expPowerSum_zero, one_mul]
  simp

/-! ### Exponential-ladder Leibniz theory, general recurrences, and cumulants -/

private lemma deriv_of_hasDerivAt_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (j : ℕ) :
    deriv (f j) = f (j + 1) :=
  funext fun x ↦ (hf j x).deriv

private lemma contDiff_of_hasDerivAt_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (m j : ℕ) :
    ContDiff ℝ m (f j) := by
  induction m generalizing j with
  | zero =>
    exact contDiff_zero.mpr (Differentiable.continuous fun x ↦ (hf j x).differentiableAt)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hf j x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [deriv_of_hasDerivAt_ladder hf j]
    exact ih (j + 1)

private lemma iteratedDeriv_of_hasDerivAt_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (m j : ℕ) (x : ℝ) :
    iteratedDeriv m (f j) x = f (j + m) x := by
  induction m generalizing j with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ', deriv_of_hasDerivAt_ladder hf j, ih (j + 1)]
    congr 1
    omega

private lemma contDiff_exp_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r : ℝ) (m : ℕ) :
    ContDiff ℝ m (fun y ↦ c * Real.exp (r * f 0 y)) :=
  contDiff_const.mul
    ((Real.contDiff_exp (n := m)).comp
      (contDiff_const.mul (contDiff_of_hasDerivAt_ladder hf m 0)))

private lemma iteratedDeriv_succ_exp_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun y ↦ c * Real.exp (r * f 0 y)) x =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (r * f (j + 1) x) *
          iteratedDeriv (n - j) (fun y ↦ c * Real.exp (r * f 0 y)) x := by
  have hderiv : deriv (fun y ↦ c * Real.exp (r * f 0 y)) =
      fun y ↦ (r * f 1 y) * (c * Real.exp (r * f 0 y)) := by
    ext y
    have h1 : HasDerivAt (fun z ↦ r * f 0 z) (r * f 1 y) y := (hf 0 y).const_mul r
    have h2 : HasDerivAt (fun z ↦ c * Real.exp (r * f 0 z))
        (c * (Real.exp (r * f 0 y) * (r * f 1 y))) y :=
      h1.exp.const_mul c
    rw [h2.deriv]
    ring
  rw [iteratedDeriv_succ', hderiv]
  have hf1 : ContDiffAt ℝ n (fun y ↦ r * f 1 y) x :=
    (contDiff_const.mul (contDiff_of_hasDerivAt_ladder hf n 1)).contDiffAt
  have hg : ContDiffAt ℝ n (fun y ↦ c * Real.exp (r * f 0 y)) x :=
    (contDiff_exp_ladder hf c r n).contDiffAt
  rw [iteratedDeriv_fun_mul hf1 hg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_of_hasDerivAt_ladder hf j 1 x,
    Nat.add_comm 1 j]

private lemma iteratedDeriv_exp_ladder_recurrence {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r x₀ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun y ↦ c * Real.exp (r * f 0 y)) x₀ =
      r * ∑ j ∈ Finset.Icc 1 n,
        ((n - 1).choose (j - 1) : ℝ) * f j x₀ *
          iteratedDeriv (n - j) (fun y ↦ c * Real.exp (r * f 0 y)) x₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDeriv_succ_exp_ladder hf c r m x₀, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    have hsub1 : m + 1 - 1 = m := rfl
    have hsub2 : j + 1 - 1 = j := rfl
    have hsub3 : m + 1 - (j + 1) = m - j := by omega
    rw [hsub1, hsub2, hsub3]
    ring

private lemma iteratedDeriv_exp_ladder_eq_completeBellPoly {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r x₀ : ℝ)
    (hx₀ : c * Real.exp (r * f 0 x₀) = 1) (n : ℕ) :
    iteratedDeriv n (fun y ↦ c * Real.exp (r * f 0 y)) x₀ =
      Combinatorics.completeBellPoly n (fun j ↦ r * f j x₀) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa [iteratedDeriv_zero] using hx₀
    | succ m =>
      rw [iteratedDeriv_succ_exp_ladder hf c r m x₀,
        Combinatorics.completeBellPoly_succ_eq_sum_choose]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : m - j < m + 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [ih (m - j) hjm]

/-- Full-range recurrence relation for the factorial moments of `poissonOrderMeasure k r`:
for $n \ge 1$,
$M_{(n)}(k, r) = r \sum_{j=1}^n \binom{n-1}{j-1} \mathcal{F}_j(k) M_{(n-j)}(k, r)$. -/
theorem factorialMoment_poissonOrderMeasure_recurrence_sum (k : ℕ) (r : ℝ≥0) {n : ℕ}
    (hn : 1 ≤ n) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (r : ℝ) * ∑ j ∈ Finset.Icc 1 n,
        ((n - 1).choose (j - 1) : ℝ) * fallingFactorialSum j k *
          factorialMoment (fun m : ℕ ↦ (m : ℝ)) (n - j) (poissonOrderMeasure k r) := by
  have hpgf : TauCeti.Probability.pgf id (poissonOrderMeasure k r) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k y) :=
    funext (pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly k r)
  simp_rw [← iteratedDeriv_pgf_one_eq_factorialMoment, hpgf, ← fallingFactorialPoly_eval_one]
  exact iteratedDeriv_exp_ladder_recurrence
    (fun j x ↦ hasDerivAt_fallingFactorialPoly j k x) _ _ 1 hn

/-- Truncated recurrence relation for the factorial moments of `poissonOrderMeasure k r`:
for $n \ge 1$, $M_{(n)}(k, r) = r \sum_{j=1}^{\min(n, k)} \binom{n-1}{j-1}
\mathcal{F}_j(k) M_{(n-j)}(k, r)$. -/
theorem factorialMoment_poissonOrderMeasure_recurrence (k : ℕ) (r : ℝ≥0) {n : ℕ}
    (hn : 1 ≤ n) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (r : ℝ) * ∑ j ∈ Finset.Icc 1 (min n k),
        ((n - 1).choose (j - 1) : ℝ) * fallingFactorialSum j k *
          factorialMoment (fun m : ℕ ↦ (m : ℝ)) (n - j) (poissonOrderMeasure k r) := by
  rw [factorialMoment_poissonOrderMeasure_recurrence_sum k r hn]
  congr 1
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, le_trans hj.2 (min_le_left n k)⟩
  · simp only [Finset.mem_Icc] at hj hnot
    have hkj : k < j := by omega
    rw [fallingFactorialSum_eq_zero_of_lt hkj, mul_zero, zero_mul]

/-- Recurrence relation for the raw moments of the real cast of `poissonOrderMeasure k r`:
for $n \ge 1$, $M_n(k, r) = r \sum_{j=1}^n \binom{n-1}{j-1} \mathcal{S}_j(k) M_{n-j}(k, r)$. -/
theorem moment_poissonOrderMeasure_recurrence (k : ℕ) (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    moment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * ∑ j ∈ Finset.Icc 1 n,
        ((n - 1).choose (j - 1) : ℝ) * powerSum j k *
          moment id (n - j) ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  have hmgf : mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k y) :=
    funext (mgf_poissonOrderMeasure_eq_exp_expPowerSum k r)
  simp_rw [← iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure, hmgf, ← expPowerSum_eval_zero]
  exact iteratedDeriv_exp_ladder_recurrence (fun j x ↦ hasDerivAt_expPowerSum j k x) _ _ 0 hn

/-- For $n \ge 1$, the $n$-th classical cumulant of the real cast of `poissonOrderMeasure k r`
equals $r \mathcal{S}_n(k)$. -/
theorem cumulant_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    cumulant id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * powerSum n k := by
  have hcgf : cgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun t ↦ -(k : ℝ) * (r : ℝ) + (r : ℝ) * expPowerSum 0 k t := by
    ext t
    rw [cgf, mgf_poissonOrderMeasure_eq_exp_expPowerSum, ← Real.exp_add, Real.log_exp]
  rw [cumulant_def, hcgf, iteratedDeriv_const_add hn, iteratedDeriv_const_mul_field,
    iteratedDeriv_of_hasDerivAt_ladder (fun j x ↦ hasDerivAt_expPowerSum j k x) n 0 0,
    zero_add, expPowerSum_eval_zero]

/-! ### Complete Bell polynomial and explicit partition-sum formulas -/

/-- The $n$-th factorial moment of `poissonOrderMeasure k r` as a complete exponential Bell
polynomial: $M_{(n)}(k, r) = B_n(r \mathcal{F}_1(k), \dots, r \mathcal{F}_n(k))$. -/
theorem factorialMoment_poissonOrderMeasure_eq_completeBellPoly (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      Combinatorics.completeBellPoly n (fun j ↦ (r : ℝ) * fallingFactorialSum j k) := by
  have hpgf : TauCeti.Probability.pgf id (poissonOrderMeasure k r) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k y) :=
    funext (pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly k r)
  rw [← iteratedDeriv_pgf_one_eq_factorialMoment, hpgf]
  have heq := iteratedDeriv_exp_ladder_eq_completeBellPoly
    (fun j x ↦ hasDerivAt_fallingFactorialPoly j k x)
    (Real.exp (-(k : ℝ) * (r : ℝ))) (r : ℝ) 1 (exp_neg_mul_add_fallingFactorialPoly_one k r) n
  simpa only [fallingFactorialPoly_eval_one] using heq

/-- The $n$-th raw moment of the real cast of `poissonOrderMeasure k r` as a complete exponential
Bell polynomial: $M_n(k, r) = B_n(r \mathcal{S}_1(k), \dots, r \mathcal{S}_n(k))$. -/
theorem moment_poissonOrderMeasure_eq_completeBellPoly (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    moment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      Combinatorics.completeBellPoly n (fun j ↦ (r : ℝ) * powerSum j k) := by
  have hmgf : mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k y) :=
    funext (mgf_poissonOrderMeasure_eq_exp_expPowerSum k r)
  rw [← iteratedDeriv_mgf_zero_eq_moment_poissonOrderMeasure, hmgf]
  have heq := iteratedDeriv_exp_ladder_eq_completeBellPoly
    (fun j x ↦ hasDerivAt_expPowerSum j k x)
    (Real.exp (-(k : ℝ) * (r : ℝ))) (r : ℝ) 0 (exp_neg_mul_add_expPowerSum_zero k r) n
  simpa only [expPowerSum_eval_zero] using heq

private lemma completeBellPoly_mul_eq_partition_sum (r : ℝ≥0) (y : ℕ → ℝ) (n : ℕ) :
    Combinatorics.completeBellPoly n (fun j ↦ (r : ℝ) * y j) =
      (n ! : ℝ) * ∑ c ∈ poissonOrderPartitionFinset n n,
        ∏ j : Fin n, ((r : ℝ) ^ c j / ((c j)! : ℝ)) *
          (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ c j := by
  rw [Combinatorics.completeBellPoly_eq_sum_fin, ← poissonOrderPartitionFinset_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfac_ne : ∀ j : Fin n, ((c j)! : ℝ) ≠ 0 :=
    fun j ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c j))
  have hprod_ne : (∏ j : Fin n, ((c j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j
  have hrat :
      algebraMap ℚ ℝ ((n ! : ℚ) / ∏ j : Fin n, ((c j)! : ℚ)) =
        (n ! : ℝ) * ∏ j : Fin n, ((c j)! : ℝ)⁻¹ := by
    simp [div_eq_mul_inv, Finset.prod_inv_distrib]
  have hterm :
      ∏ j : Fin n,
          (algebraMap ℚ ℝ (((j.1 + 1)! : ℚ)⁻¹) * ((r : ℝ) * y (j.1 + 1))) ^ c j =
        ∏ j : Fin n, (r : ℝ) ^ c j * (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ c j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have heq : algebraMap ℚ ℝ (((j.1 + 1)! : ℚ)⁻¹) * ((r : ℝ) * y (j.1 + 1)) =
        (r : ℝ) * (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) := by
      simp [div_eq_mul_inv]
      ring
    rw [heq, mul_pow]
  rw [hrat, hterm, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

private lemma sum_extend_zero_eq {m N : ℕ} (hm : m ≤ N) (a : Fin N → ℕ)
    (ha : ∀ j : Fin N, m ≤ j.1 → a j = 0) :
    ∑ j : Fin m, (j.1 + 1) * a (Fin.castLE hm j) = ∑ j : Fin N, (j.1 + 1) * a j := by
  let g : ℕ → ℕ := fun i ↦ if hi : i < N then (i + 1) * a ⟨i, hi⟩ else 0
  have h1 : ∑ j : Fin m, (j.1 + 1) * a (Fin.castLE hm j) = ∑ i ∈ Finset.range m, g i := by
    rw [← Fin.sum_univ_eq_sum_range g m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : j.1 < N := lt_of_lt_of_le j.2 hm
    simp [g, hjN, Fin.castLE]
  have h2 : ∑ j : Fin N, (j.1 + 1) * a j = ∑ i ∈ Finset.range N, g i := by
    rw [← Fin.sum_univ_eq_sum_range g N]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, j.2]
  rw [h1, h2]
  refine Finset.sum_subset (Finset.range_mono hm) fun i hi hnot ↦ ?_
  rw [Finset.mem_range] at hi hnot
  have him : m ≤ i := by omega
  simp [g, hi, ha ⟨i, hi⟩ him]

private lemma prod_extend_zero_eq {m N : ℕ} (hm : m ≤ N) (r : ℝ≥0) (y : ℕ → ℝ) (a : Fin N → ℕ)
    (ha : ∀ j : Fin N, m ≤ j.1 → a j = 0) :
    ∏ j : Fin m, ((r : ℝ) ^ a (Fin.castLE hm j) / ((a (Fin.castLE hm j))! : ℝ)) *
        (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ a (Fin.castLE hm j) =
      ∏ j : Fin N, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
        (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j := by
  let g : ℕ → ℝ := fun i ↦
    if hi : i < N then
      ((r : ℝ) ^ a ⟨i, hi⟩ / ((a ⟨i, hi⟩)! : ℝ)) *
        (y (i + 1) / (((i + 1)! : ℕ) : ℝ)) ^ a ⟨i, hi⟩
    else 1
  have h1 :
      ∏ j : Fin m, ((r : ℝ) ^ a (Fin.castLE hm j) / ((a (Fin.castLE hm j))! : ℝ)) *
          (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ a (Fin.castLE hm j) =
        ∏ i ∈ Finset.range m, g i := by
    rw [← Fin.prod_univ_eq_prod_range g m]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hjN : j.1 < N := lt_of_lt_of_le j.2 hm
    simp [g, hjN, Fin.castLE]
  have h2 :
      ∏ j : Fin N, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
          (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j =
        ∏ i ∈ Finset.range N, g i := by
    rw [← Fin.prod_univ_eq_prod_range g N]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [g, j.2]
  rw [h1, h2]
  refine Finset.prod_subset (Finset.range_mono hm) fun i hi hnot ↦ ?_
  rw [Finset.mem_range] at hi hnot
  have him : m ≤ i := by omega
  simp [g, hi, ha ⟨i, hi⟩ him]

private lemma sum_poissonOrderPartitionFinset_eq_of_le {k n : ℕ} (hnk : n ≤ k)
    (r : ℝ≥0) (y : ℕ → ℝ) :
    ∑ a ∈ poissonOrderPartitionFinset k n,
        ∏ j : Fin k, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
          (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j =
      ∑ c ∈ poissonOrderPartitionFinset n n,
        ∏ j : Fin n, ((r : ℝ) ^ c j / ((c j)! : ℝ)) *
          (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ c j := by
  have hzero : ∀ a ∈ poissonOrderPartitionFinset k n, ∀ j : Fin k, n ≤ j.1 → a j = 0 := by
    intro a ha j hj
    rw [mem_poissonOrderPartitionFinset] at ha
    have hle : (j.1 + 1) * a j ≤ ∑ i : Fin k, (i.1 + 1) * a i :=
      Finset.single_le_sum (f := fun i : Fin k ↦ (i.1 + 1) * a i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    nlinarith
  refine Finset.sum_bij (fun a _ j ↦ a (Fin.castLE hnk j)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_poissonOrderPartitionFinset, sum_extend_zero_eq hnk a (hzero a ha)]
    exact (mem_poissonOrderPartitionFinset k n a).mp ha
  · intro a₁ ha₁ a₂ ha₂ heq
    ext j
    by_cases hj : j.1 < n
    · exact congrFun heq ⟨j.1, hj⟩
    · have hnle : n ≤ j.1 := Nat.le_of_not_lt hj
      rw [hzero a₁ ha₁ j hnle, hzero a₂ ha₂ j hnle]
  · intro c hc
    let a : Fin k → ℕ := fun j ↦ if hj : j.1 < n then c ⟨j.1, hj⟩ else 0
    have ha_zero : ∀ j : Fin k, n ≤ j.1 → a j = 0 := fun j hj ↦ by
      have hnot : ¬ j.1 < n := Nat.not_lt.mpr hj
      simp [a, hnot]
    have ha_res : (fun j : Fin n ↦ a (Fin.castLE hnk j)) = c := by
      ext j
      simp [a, j.2]
    have ha_sum : ∑ j : Fin n, (j.1 + 1) * a (Fin.castLE hnk j) =
        ∑ j : Fin n, (j.1 + 1) * c j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [congrFun ha_res j]
    refine ⟨a, ?_, ha_res⟩
    rw [mem_poissonOrderPartitionFinset, ← sum_extend_zero_eq hnk a ha_zero, ha_sum]
    exact (mem_poissonOrderPartitionFinset n n c).mp hc
  · intro a ha
    exact (prod_extend_zero_eq hnk r y a (hzero a ha)).symm

private lemma sum_poissonOrderPartitionFinset_eq_of_zero_gt {k n : ℕ} (r : ℝ≥0)
    {y : ℕ → ℝ} (hy : ∀ m, k < m → y m = 0) :
    ∑ c ∈ poissonOrderPartitionFinset n n,
        ∏ j : Fin n, ((r : ℝ) ^ c j / ((c j)! : ℝ)) *
          (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ c j =
      ∑ a ∈ poissonOrderPartitionFinset k n,
        ∏ j : Fin k, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
          (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j := by
  by_cases hnk : n ≤ k
  · exact (sum_poissonOrderPartitionFinset_eq_of_le hnk r y).symm
  · have hkn : k ≤ n := Nat.le_of_not_ge hnk
    let S := (poissonOrderPartitionFinset n n).filter (fun c ↦ ∀ j : Fin n, k ≤ j.1 → c j = 0)
    have htrim :
        ∑ c ∈ poissonOrderPartitionFinset n n,
            ∏ j : Fin n, ((r : ℝ) ^ c j / ((c j)! : ℝ)) *
              (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ c j =
          ∑ c ∈ S,
            ∏ j : Fin n, ((r : ℝ) ^ c j / ((c j)! : ℝ)) *
              (y (j.1 + 1) / (((j.1 + 1)! : ℕ) : ℝ)) ^ c j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_
      simp only [S, Finset.mem_filter, hc, true_and, not_forall] at hnot
      obtain ⟨j, hkj, hcj⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hy0 : y (j.1 + 1) = 0 := hy (j.1 + 1) (Nat.lt_succ_of_le hkj)
      rw [hy0, zero_div, zero_pow hcj, mul_zero]
    rw [htrim]
    refine Finset.sum_bij (fun c _ j ↦ c (Fin.castLE hkn j)) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [S, Finset.mem_filter] at hc
      rw [mem_poissonOrderPartitionFinset, sum_extend_zero_eq hkn c hc.2]
      exact (mem_poissonOrderPartitionFinset n n c).mp hc.1
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [S, Finset.mem_filter] at hc₁ hc₂
      ext j
      by_cases hj : j.1 < k
      · exact congrFun heq ⟨j.1, hj⟩
      · have hkje : k ≤ j.1 := Nat.le_of_not_lt hj
        rw [hc₁.2 j hkje, hc₂.2 j hkje]
    · intro a ha
      let c : Fin n → ℕ := fun j ↦ if hj : j.1 < k then a ⟨j.1, hj⟩ else 0
      have hc_zero : ∀ j : Fin n, k ≤ j.1 → c j = 0 := fun j hj ↦ by
        have hnot : ¬ j.1 < k := Nat.not_lt.mpr hj
        simp [c, hnot]
      have hc_res : (fun j : Fin k ↦ c (Fin.castLE hkn j)) = a := by
        ext j
        simp [c, j.2]
      have hc_sum : ∑ j : Fin k, (j.1 + 1) * c (Fin.castLE hkn j) =
          ∑ j : Fin k, (j.1 + 1) * a j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [congrFun hc_res j]
      refine ⟨c, ?_, hc_res⟩
      simp only [S, Finset.mem_filter, mem_poissonOrderPartitionFinset]
      refine ⟨?_, hc_zero⟩
      rw [← sum_extend_zero_eq hkn c hc_zero, hc_sum]
      exact (mem_poissonOrderPartitionFinset k n a).mp ha
    · intro c hc
      simp only [S, Finset.mem_filter] at hc
      exact (prod_extend_zero_eq hkn r y c hc.2).symm

/-- Explicit combinatorial partition sum for the $n$-th factorial moment of
`poissonOrderMeasure k r`:
$M_{(n)}(k, r) = n! \sum_{n_1 + 2 n_2 + \dots + k n_k = n}
\prod_{j=1}^k \frac{r^{n_j}}{n_j!} (\frac{\mathcal{F}_j(k)}{j!})^{n_j}$. -/
theorem factorialMoment_poissonOrderMeasure_eq_partition_sum (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (n ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset k n,
        ∏ j : Fin k, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
          (fallingFactorialSum (j.1 + 1) k / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j := by
  rw [factorialMoment_poissonOrderMeasure_eq_completeBellPoly,
    completeBellPoly_mul_eq_partition_sum]
  congr 1
  exact sum_poissonOrderPartitionFinset_eq_of_zero_gt r
    fun _ hm ↦ fallingFactorialSum_eq_zero_of_lt hm

/-- Closed-form binomial partition sum for the $n$-th factorial moment of
`poissonOrderMeasure k r`:
$M_{(n)}(k, r) = n! \sum_{n_1 + 2 n_2 + \dots + k n_k = n}
\prod_{j=1}^k \frac{r^{n_j}}{n_j!} \binom{k + 1}{j + 1}^{n_j}$. -/
theorem factorialMoment_poissonOrderMeasure_eq_partition_choose (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      (n ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset k n,
        ∏ j : Fin k, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
          ((k + 1).choose (j.1 + 2) : ℝ) ^ a j := by
  rw [factorialMoment_poissonOrderMeasure_eq_partition_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fallingFactorialSum_div_factorial (Nat.succ_pos j.1) k]

/-- Repaired explicit combinatorial partition sum for the $n$-th raw moment of the real cast of
`poissonOrderMeasure k r` with upper index limit $n$:
$M_n(k, r) = n! \sum_{n_1 + 2 n_2 + \dots + n n_n = n}
\prod_{j=1}^n \frac{r^{n_j}}{n_j!} (\frac{\mathcal{S}_j(k)}{j!})^{n_j}$. -/
theorem moment_poissonOrderMeasure_eq_partition_sum (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    moment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (n ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset n n,
        ∏ j : Fin n, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
          (powerSum (j.1 + 1) k / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j := by
  rw [moment_poissonOrderMeasure_eq_completeBellPoly, completeBellPoly_mul_eq_partition_sum]

/-- When $n \le k$, the combinatorial partition sum for the $n$-th raw moment of
`poissonOrderMeasure k r` holds with upper index limit $k$:
$M_n(k, r) = n! \sum_{n_1 + 2 n_2 + \dots + k n_k = n}
\prod_{j=1}^k \frac{r^{n_j}}{n_j!} (\frac{\mathcal{S}_j(k)}{j!})^{n_j}$. -/
theorem moment_poissonOrderMeasure_eq_partition_sum_of_le {k n : ℕ} (hnk : n ≤ k) (r : ℝ≥0) :
    moment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (n ! : ℝ) * ∑ a ∈ poissonOrderPartitionFinset k n,
        ∏ j : Fin k, ((r : ℝ) ^ a j / ((a j)! : ℝ)) *
          (powerSum (j.1 + 1) k / (((j.1 + 1)! : ℕ) : ℝ)) ^ a j := by
  rw [moment_poissonOrderMeasure_eq_partition_sum]
  congr 1
  exact (sum_poissonOrderPartitionFinset_eq_of_le hnk r fun j ↦ powerSum j k).symm

/-! ### Standard Poisson ($k = 1$) specialization from order-$k$ formulas -/

/-- For the standard Poisson distribution ($k = 1$), the partition formula for the $n$-th
factorial moment collapses to the single term $r^n$. -/
theorem factorialMoment_poissonOrderMeasure_one_right (r : ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure 1 r) = (r : ℝ) ^ n := by
  rw [factorialMoment_poissonOrderMeasure_eq_partition_choose]
  let c : Fin 1 → ℕ := fun _ ↦ n
  have hpart : poissonOrderPartitionFinset 1 n = {c} := by
    ext a
    rw [mem_poissonOrderPartitionFinset, Finset.mem_singleton]
    constructor
    · intro ha
      ext j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      simpa using ha
    · rintro rfl
      simp [c]
  rw [hpart, Finset.sum_singleton, Fin.prod_univ_one]
  have hchoose : ((1 + 1 : ℕ).choose (0 + 2) : ℝ) = 1 := by norm_num
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Fin.val_zero, zero_add, hchoose, one_pow, mul_one, c]
  field_simp

/-- For the standard Poisson distribution ($k = 1$) and $n \ge 1$, the Bell-polynomial formula
for the $n$-th raw moment specializes to the Touchard sum
$\sum_{j=1}^n {n \brace j} r^j$. -/
theorem moment_poissonOrderMeasure_one_right (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    moment id n ((poissonOrderMeasure 1 r).map (Nat.cast : ℕ → ℝ)) =
      ∑ j ∈ Finset.Icc 1 n, (Nat.stirlingSecond n j : ℝ) * (r : ℝ) ^ j := by
  rw [moment_poissonOrderMeasure_eq_completeBellPoly]
  have hconst : (fun j ↦ (r : ℝ) * powerSum j 1) = fun _ ↦ (r : ℝ) := by
    ext j
    rw [powerSum_one_right, mul_one]
  rw [hconst, Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.touchardBellPoly_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  have h0 : Nat.stirlingSecond n 0 = 0 := by
    cases n with
    | zero => omega
    | succ m => exact Nat.stirlingSecond_succ_zero m
  rw [h0, Nat.cast_zero, zero_mul, zero_add]
  rfl

end Papers.arxiv_2312_00704

end
