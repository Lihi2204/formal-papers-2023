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
public import PaperLib.Probability.Distributions.PoissonOrder.Basic
public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2312_00704.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Central Moments and Polynomial Structure for the Poisson Distribution of Order $k$

Formalizes the mean, variance, centered moment-generating function, cumulants, central moment
recurrence, complete Bell polynomial representation, repaired combinatorial partition sum,
explicit central moments $\tilde{M}_2$ through $\tilde{M}_7$, polynomial structure in the rate
parameter $r$, and standard Poisson ($k = 1$) specialization $\mu_2$ through $\mu_7$ for the
Poisson distribution of order $k$, `poissonOrderMeasure k r`.

## Main declarations

- **Mean, variance, and centered MGF/cumulants**:
  - `Papers.arxiv_2312_00704.poissonOrderMean`,
    `Papers.arxiv_2312_00704.poissonOrderMean_def`,
    `Papers.arxiv_2312_00704.poissonOrderMean_eq_div`,
    `Papers.arxiv_2312_00704.integral_map_natCast_poissonOrderMeasure`.
  - `Papers.arxiv_2312_00704.centralMoment_natCast_eq_centralMoment_map_natCast`,
    `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_zero`,
    `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_one`,
    `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_two`,
    `Papers.arxiv_2312_00704.variance_poissonOrderMeasure`.
  - `Papers.arxiv_2312_00704.mgf_sub_mean_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.cumulant_sub_mean_poissonOrderMeasure_one`,
    `Papers.arxiv_2312_00704.cumulant_sub_mean_poissonOrderMeasure_of_two_le`.
- **Recurrence, Bell polynomial, and repaired combinatorial sum**:
  - `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_recurrence`,
    `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_eq_completeBellPoly`,
    `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_eq_partition_sum`,
    `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_eq_partition_sum_of_le`.
- **Explicit central moments $\tilde{M}_3 \dots \tilde{M}_7$**:
  - `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_three` through
    `Papers.arxiv_2312_00704.centralMoment_poissonOrderMeasure_seven`.
- **Polynomial structure in $r$**:
  - `Papers.arxiv_2312_00704.centralMomentPoly`,
    `Papers.arxiv_2312_00704.centralMomentPoly_def`,
    `Papers.arxiv_2312_00704.eval_centralMomentPoly`,
    `Papers.arxiv_2312_00704.coeff_centralMomentPoly_eq_incompleteBellPoly`,
    `Papers.arxiv_2312_00704.coeff_centralMomentPoly_zero`,
    `Papers.arxiv_2312_00704.coeff_centralMomentPoly_one`,
    `Papers.arxiv_2312_00704.coeff_centralMomentPoly_eq_zero_of_lt`,
    `Papers.arxiv_2312_00704.coeff_centralMomentPoly_pos`,
    `Papers.arxiv_2312_00704.natDegree_centralMomentPoly`.
- **Standard Poisson ($k = 1$) specialization**:
  - `Papers.arxiv_2312_00704.poissonOrderMean_one`,
    `Papers.arxiv_2312_00704.variance_poissonOrderMeasure_one`,
    `Papers.arxiv_2312_00704.centralMoment_poissonMeasure_two` through
    `Papers.arxiv_2312_00704.centralMoment_poissonMeasure_seven`.

## Source correspondence

- `main.tex` (`arXiv:2312.00704`):
  - Lines 351--359 (Eqs. (14)--(15)): `poissonOrderMean`, `poissonOrderMean_eq_div`,
    `centralMoment_poissonOrderMeasure_two`, `variance_poissonOrderMeasure`.
  - Lines 360--370 (Eqs. (16)--(17)): `centralMoment_poissonOrderMeasure_eq_partition_sum`,
    `centralMoment_poissonOrderMeasure_eq_partition_sum_of_le`,
    `centralMoment_poissonOrderMeasure_recurrence`,
    `centralMoment_poissonOrderMeasure_eq_completeBellPoly`.
  - Lines 371--384 (Eq. (18)): `centralMoment_poissonOrderMeasure_three` through
    `centralMoment_poissonOrderMeasure_seven`.
  - Lines 385--387: `centralMomentPoly` through `natDegree_centralMomentPoly`.
  - Lines 388--402 (Eq. (19)): `poissonOrderMean_one`, `variance_poissonOrderMeasure_one`,
    `centralMoment_poissonMeasure_two` through `centralMoment_poissonMeasure_seven`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2312_00704

/-! ### Mean, variance, centered MGF, and cumulants -/

/-- Mean $\mu(k, r) = r \mathcal{S}_1(k)$ of the Poisson distribution of order $k$ with rate
parameter $r$. -/
def poissonOrderMean (k : ℕ) (r : ℝ≥0) : ℝ :=
  (r : ℝ) * powerSum 1 k

/-- Unfolding formula for `poissonOrderMean`. -/
theorem poissonOrderMean_def (k : ℕ) (r : ℝ≥0) :
    poissonOrderMean k r = (r : ℝ) * powerSum 1 k := by
  rfl

/-- Closed-form division expression for the mean of `poissonOrderMeasure k r`:
$\mu(k, r) = \frac{k (k + 1)}{2} r$. -/
theorem poissonOrderMean_eq_div (k : ℕ) (r : ℝ≥0) :
    poissonOrderMean k r = (k : ℝ) * ((k : ℝ) + 1) / 2 * (r : ℝ) := by
  rw [poissonOrderMean_def, powerSum_one]
  ring

/-- Expectation of `id` under the real pushforward `(poissonOrderMeasure k r).map Nat.cast`
equals `poissonOrderMean k r`. -/
theorem integral_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    ∫ x : ℝ, x ∂((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) = poissonOrderMean k r := by
  rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_natCast_poissonOrderMeasure_eq_div, poissonOrderMean_eq_div]

private lemma isProbabilityMeasure_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    IsProbabilityMeasure ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) :=
  MeasureTheory.instIsProbabilityMeasureMap

/-- The $n$-th central moment of `Nat.cast : ℕ → ℝ` under `poissonOrderMeasure k r` coincides
with the $n$-th central moment of `id` under the real pushforward
`(poissonOrderMeasure k r).map Nat.cast`. -/
theorem centralMoment_natCast_eq_centralMoment_map_natCast (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    centralMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      centralMoment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq]
  have hint :
      ∫ x : ℝ, x ∂((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
        ∫ m : ℕ, (m : ℝ) ∂poissonOrderMeasure k r :=
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)
  rw [hint]
  have hm :
      AEStronglyMeasurable
          (fun x : ℝ ↦ (x - ∫ m : ℕ, (m : ℝ) ∂poissonOrderMeasure k r) ^ n)
          ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) :=
    ((continuous_id.sub continuous_const).pow n).aestronglyMeasurable
  exact (integral_map Measurable.of_discrete.aemeasurable hm).symm

/-- Zeroth central moment of `(poissonOrderMeasure k r).map Nat.cast` equals $1$. -/
theorem centralMoment_poissonOrderMeasure_zero (k : ℕ) (r : ℝ≥0) :
    centralMoment id 0 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) = 1 := by
  have := isProbabilityMeasure_map_natCast_poissonOrderMeasure k r
  simp [centralMoment_zero_right]

/-- First central moment of `(poissonOrderMeasure k r).map Nat.cast` equals $0$. -/
theorem centralMoment_poissonOrderMeasure_one (k : ℕ) (r : ℝ≥0) :
    centralMoment id 1 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) = 0 := by
  have := isProbabilityMeasure_map_natCast_poissonOrderMeasure k r
  exact centralMoment_one

/-- Moment-generating function of the centered variable $X - \mu(k, r)$ under
`(poissonOrderMeasure k r).map Nat.cast`. -/
theorem mgf_sub_mean_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    mgf (fun x : ℝ ↦ x - poissonOrderMean k r)
        ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t =
      Real.exp ((r : ℝ) * (expPowerSum 0 k t - (k : ℝ)) - poissonOrderMean k r * t) := by
  have hsub : (fun x : ℝ ↦ x - poissonOrderMean k r) =
      fun x : ℝ ↦ id x + (-poissonOrderMean k r) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub, mgf_add_const, mgf_poissonOrderMeasure_eq_exp_expPowerSum, mul_assoc, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

private lemma cgf_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    cgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t =
      (r : ℝ) * expPowerSum 0 k t - (r : ℝ) * (k : ℝ) := by
  rw [cgf, mgf_poissonOrderMeasure_eq_exp_expPowerSum, ← Real.exp_add, log_exp]
  ring

private lemma iteratedDeriv_expPowerSum (n k : ℕ) (t : ℝ) :
    iteratedDeriv n (expPowerSum 0 k) t = expPowerSum n k t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (expPowerSum 0 k) = expPowerSum n k :=
      funext ih
    rw [iteratedDeriv_succ, hfun, deriv_expPowerSum]

private lemma cumulant_id_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) {n : ℕ}
    (hn : 1 ≤ n) :
    cumulant id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * powerSum n k := by
  have hcgf : cgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun t ↦ (r : ℝ) * expPowerSum 0 k t - (r : ℝ) * (k : ℝ) :=
    funext (cgf_map_natCast_poissonOrderMeasure k r)
  have hsum : (fun t : ℝ ↦ (r : ℝ) * expPowerSum 0 k t) =
      fun t : ℝ ↦ (r : ℝ) * ∑ s ∈ Finset.Icc 1 k, Real.exp ((s : ℝ) * t) := by
    ext t
    simp [expPowerSum_zero]
  have hd : ContDiffAt ℝ n (fun t ↦ (r : ℝ) * expPowerSum 0 k t) 0 := by
    rw [hsum]
    fun_prop
  rw [cumulant_def, hcgf, iteratedDeriv_fun_sub hd contDiffAt_const,
    iteratedDeriv_const_mul_field, iteratedDeriv_expPowerSum, expPowerSum_eval_zero,
    iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hn), sub_zero]

private lemma zero_mem_interior_integrableExpSet_map_natCast (k : ℕ) (r : ℝ≥0) :
    (0 : ℝ) ∈ interior
      (integrableExpSet id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) := by
  rw [integrableExpSet_map_natCast_poissonOrderMeasure, interior_univ]
  trivial

/-- First cumulant of the centered variable $X - \mu(k, r)$ under
`(poissonOrderMeasure k r).map Nat.cast` vanishes. -/
theorem cumulant_sub_mean_poissonOrderMeasure_one (k : ℕ) (r : ℝ≥0) :
    cumulant (fun x : ℝ ↦ x - poissonOrderMean k r) 1
        ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) = 0 := by
  have := isProbabilityMeasure_map_natCast_poissonOrderMeasure k r
  have hsub : (fun x : ℝ ↦ x - poissonOrderMean k r) =
      fun x : ℝ ↦ id x + (-poissonOrderMean k r) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub, cumulant_add_const_one (zero_mem_interior_integrableExpSet_map_natCast k r),
    cumulant_id_map_natCast_poissonOrderMeasure k r le_rfl, poissonOrderMean_def]
  ring

/-- Higher cumulants ($n \ge 2$) of the centered variable $X - \mu(k, r)$ under
`(poissonOrderMeasure k r).map Nat.cast` equal $r \mathcal{S}_n(k)$. -/
theorem cumulant_sub_mean_poissonOrderMeasure_of_two_le (k : ℕ) (r : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    cumulant (fun x : ℝ ↦ x - poissonOrderMean k r) n
        ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * powerSum n k := by
  have := isProbabilityMeasure_map_natCast_poissonOrderMeasure k r
  have hsub : (fun x : ℝ ↦ x - poissonOrderMean k r) =
      fun x : ℝ ↦ id x - poissonOrderMean k r := rfl
  rw [hsub, cumulant_sub_const_of_two_le (zero_mem_interior_integrableExpSet_map_natCast k r)
      (poissonOrderMean k r) hn,
    cumulant_id_map_natCast_poissonOrderMeasure k r (by omega)]

/-- Second central moment of `(poissonOrderMeasure k r).map Nat.cast` equals
$r \mathcal{S}_2(k)$. -/
theorem centralMoment_poissonOrderMeasure_two (k : ℕ) (r : ℝ≥0) :
    centralMoment id 2 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * powerSum 2 k := by
  have := isProbabilityMeasure_map_natCast_poissonOrderMeasure k r
  rw [← cumulant_two_eq_centralMoment (zero_mem_interior_integrableExpSet_map_natCast k r),
    cumulant_id_map_natCast_poissonOrderMeasure k r (by decide)]

/-- Variance of `(poissonOrderMeasure k r).map Nat.cast` equals
$\frac{k (k + 1) (2 k + 1)}{6} r$. -/
theorem variance_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    variance id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 * (r : ℝ) := by
  have hmem := aemeasurable_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_map_natCast k r)
  rw [← centralMoment_two_eq_variance hmem, centralMoment_poissonOrderMeasure_two, powerSum_two]
  ring

/-! ### Central moment recurrence and complete Bell polynomial identity -/

/-- Recurrence relation for the central moments of `poissonOrderMeasure k r`: for $n \ge 2$,
$\tilde{M}_n = r \sum_{j=2}^n \binom{n-1}{j-1} \mathcal{S}_j(k) \tilde{M}_{n-j}$. -/
theorem centralMoment_poissonOrderMeasure_recurrence (k : ℕ) (r : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    centralMoment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (r : ℝ) * ∑ j ∈ Finset.Icc 2 n,
        ((n - 1).choose (j - 1) : ℝ) * powerSum j k *
          centralMoment id (n - j) ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  have := isProbabilityMeasure_map_natCast_poissonOrderMeasure k r
  let μ := (poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)
  let Y : ℝ → ℝ := fun x ↦ x - poissonOrderMean k r
  have hY_int : (0 : ℝ) ∈ interior (integrableExpSet Y μ) := by
    have hsub : Y = fun x : ℝ ↦ id x + (-poissonOrderMean k r) := by
      ext x
      simp [Y, sub_eq_add_neg]
    rw [hsub]
    exact zero_mem_interior_integrableExpSet_add_const
      (zero_mem_interior_integrableExpSet_map_natCast k r) (-poissonOrderMean k r)
  have hmean : ∫ x : ℝ, x ∂μ = poissonOrderMean k r :=
    integral_map_natCast_poissonOrderMeasure k r
  have hmom_eq (m : ℕ) : moment Y m μ = centralMoment id m μ := by
    simp only [moment_def, centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq, Y, hmean]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : 1 ≤ m := by omega
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hY_int m
  rw [hmom_eq (m + 1), Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)] at hrec
  have h0 : (m.choose 0 : ℝ) * moment Y (m - 0) μ * cumulant Y (0 + 1) μ = 0 := by
    rw [zero_add, cumulant_sub_mean_poissonOrderMeasure_one, mul_zero]
  rw [h0, zero_add] at hrec
  rw [hrec, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    have hchoose : m.succ - 1 = m := rfl
    have hsub : m.succ - (i + 1) = m - i := by omega
    rw [hchoose, Nat.add_sub_cancel, hsub, hmom_eq (m - i),
      cumulant_sub_mean_poissonOrderMeasure_of_two_le k r (by omega)]
    ring

/-- Complete exponential Bell polynomial representation of the central moments of
`poissonOrderMeasure k r`:
$\tilde{M}_n = B_n(0, r\mathcal{S}_2(k), r\mathcal{S}_3(k), \dots)$. -/
theorem centralMoment_poissonOrderMeasure_eq_completeBellPoly (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    centralMoment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      Combinatorics.completeBellPoly n
        (fun j ↦ if j = 1 then 0 else (r : ℝ) * powerSum j k) := by
  let x : ℕ → ℝ := fun j ↦ if j = 1 then 0 else (r : ℝ) * powerSum j k
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · rw [centralMoment_poissonOrderMeasure_zero, Combinatorics.completeBellPoly_zero]
    · rcases n with _ | m
      · rw [centralMoment_poissonOrderMeasure_one, Combinatorics.completeBellPoly_one]
        simp
      · rw [centralMoment_poissonOrderMeasure_recurrence k r (by omega),
          Combinatorics.completeBellPoly_succ_eq_sum_choose,
          Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1))]
        have h0 : ((m + 1).choose 0 : ℝ) * x (0 + 1) *
            Combinatorics.completeBellPoly (m + 1 - 0) x = 0 := by
          simp [x]
        rw [h0, zero_add, Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro i hi
          simp only [Finset.mem_Ico] at hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have hj1 : j - 1 + 1 = j := by omega
          have hjne : j ≠ 1 := by omega
          have hsub : m + 1 - (j - 1) = m + 1 + 1 - j := by omega
          rw [Nat.add_sub_cancel, hj1, hsub, ih (m + 1 + 1 - j) (by omega),
            ite_eq_right hjne]
          ring

/-! ### Repaired combinatorial partition sum (Eq. (16)) -/

/-- Repaired combinatorial sum formula for the central moments of `poissonOrderMeasure k r`
(valid for all $n \ge 2$ and all $k \in \mathbb{N}$):
$\tilde{M}_n = n! \sum_{2 n_2 + \dots + n n_n = n}
\prod_{j=2}^n \frac{r^{n_j}}{n_j!} \left(\frac{\mathcal{S}_j(k)}{j!}\right)^{n_j}$. -/
theorem centralMoment_poissonOrderMeasure_eq_partition_sum (k : ℕ) (r : ℝ≥0) {n : ℕ}
    (hn : 2 ≤ n) :
    centralMoment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (n ! : ℝ) *
        ∑ c ∈ (Fintype.piFinset fun _ : Finset.Icc 2 n ↦ Finset.range (n + 1)).filter
            (fun c ↦ ∑ j : Finset.Icc 2 n, j.1 * c j = n),
          ∏ j : Finset.Icc 2 n,
            ((r : ℝ) ^ c j / ((c j)! : ℝ)) *
              (powerSum j.1 k / ((j.1 ! : ℕ) : ℝ)) ^ c j := by
  let x : ℕ → ℝ := fun j ↦ if j = 1 then 0 else (r : ℝ) * powerSum j k
  rw [centralMoment_poissonOrderMeasure_eq_completeBellPoly,
    Combinatorics.completeBellPoly_eq_sum_piAntidiag (by omega : 1 ≤ n) x]
  let S₁ := (Fintype.piFinset fun _ : Finset.Icc 1 n ↦ Finset.range (n + 1)).filter
    (fun l ↦ ∑ i : Finset.Icc 1 n, i.1 * l i = n)
  let i₁ : Finset.Icc 1 n := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hzero :
      ∑ l ∈ S₁,
          algebraMap ℚ ℝ ((n.factorial : ℚ) / ∏ i : Finset.Icc 1 n, ((l i).factorial : ℚ)) *
            ∏ i : Finset.Icc 1 n, (algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) * x i.1) ^ l i =
        ∑ l ∈ S₁.filter (fun l ↦ l i₁ = 0),
          algebraMap ℚ ℝ ((n.factorial : ℚ) / ∏ i : Finset.Icc 1 n, ((l i).factorial : ℚ)) *
            ∏ i : Finset.Icc 1 n,
              (algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) * x i.1) ^ l i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_
    simp only [Finset.mem_filter] at hnot
    have hne : l i₁ ≠ 0 := fun h0 ↦ hnot ⟨hl, h0⟩
    have hfactor : (algebraMap ℚ ℝ ((i₁.1.factorial : ℚ)⁻¹) * x i₁.1) ^ l i₁ = 0 := by
      simp [x, i₁, hne]
    have hprod0 :
        ∏ i : Finset.Icc 1 n, (algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) * x i.1) ^ l i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₁) hfactor
    rw [hprod0, mul_zero]
  rw [hzero, Finset.mul_sum]
  let castIcc (j : Finset.Icc 2 n) : Finset.Icc 1 n :=
    ⟨j.1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp j.2; omega, (Finset.mem_Icc.mp j.2).2⟩⟩
  let hequiv : Finset.Icc 2 n ≃ {i : Finset.Icc 1 n // i ≠ i₁} :=
    { toFun := fun j ↦ ⟨castIcc j, fun h ↦ by
        have := Finset.mem_Icc.mp j.2
        have hv := congrArg Subtype.val h
        dsimp [castIcc, i₁] at hv
        omega⟩
      invFun := fun i ↦ ⟨i.1.1, Finset.mem_Icc.mpr
        ⟨by have := Finset.mem_Icc.mp i.1.2
            have hne : i.1.1 ≠ 1 := fun h1 ↦ i.2 (Subtype.ext h1)
            omega,
         (Finset.mem_Icc.mp i.1.2).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Finset.sum_bij (fun l _ j ↦ l (castIcc j)) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, S₁] at hl
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j ↦ hl.1.1 _, ?_⟩
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun i : Finset.Icc 1 n ↦ i.1 * l i) i₁
    have hl1 : l i₁ = 0 := hl.2
    rw [hl.1.2] at hsplit
    rw [hl1, mul_zero, zero_add] at hsplit
    have heqv := Fintype.sum_equiv hequiv
      (fun j : Finset.Icc 2 n ↦ j.1 * l (castIcc j))
      (fun i : {i : Finset.Icc 1 n // i ≠ i₁} ↦ i.1.1 * l i.1) (fun _ ↦ rfl)
    rw [heqv, ← hsplit]
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_filter, S₁] at hl₁ hl₂
    ext i
    by_cases hi : i = i₁
    · subst hi; exact hl₁.2.trans hl₂.2.symm
    · have hi2 : 2 ≤ i.1 := by
        have := Finset.mem_Icc.mp i.2
        have hne : i.1 ≠ 1 := fun h1 ↦ hi (Subtype.ext h1)
        omega
      exact congrFun heq ⟨i.1, Finset.mem_Icc.mpr ⟨hi2, (Finset.mem_Icc.mp i.2).2⟩⟩
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    let l : Finset.Icc 1 n → ℕ := fun i ↦
      if h : 2 ≤ i.1 then c ⟨i.1, Finset.mem_Icc.mpr ⟨h, (Finset.mem_Icc.mp i.2).2⟩⟩ else 0
    have hl_eq : ∀ j : Finset.Icc 2 n, l (castIcc j) = c j := fun j ↦ by
      have := Finset.mem_Icc.mp j.2
      simp [l, castIcc, show 2 ≤ j.1 by omega]
    refine ⟨l, ?_, funext hl_eq⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, S₁]
    refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · by_cases hi : 2 ≤ i.1
      · simp [l, hi, hc.1 _]
      · simp [l, hi]
    · have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun i : Finset.Icc 1 n ↦ i.1 * l i) i₁
      have hl1 : l i₁ = 0 := by simp [l, i₁]
      have heqv := Fintype.sum_equiv hequiv
        (fun j : Finset.Icc 2 n ↦ j.1 * c j)
        (fun i : {i : Finset.Icc 1 n // i ≠ i₁} ↦ i.1.1 * l i.1)
        (fun j ↦ by dsimp [hequiv]; rw [hl_eq j])
      rw [hsplit, hl1, mul_zero, zero_add, ← heqv]
      exact hc.2
    · simp [l, i₁]
  · intro l hl
    simp only [Finset.mem_filter, S₁] at hl
    have hl1 : l i₁ = 0 := hl.2
    have hprod_fac :
        ∏ i : Finset.Icc 1 n, ((l i).factorial : ℝ) =
          ∏ j : Finset.Icc 2 n, ((l (castIcc j)).factorial : ℝ) := by
      have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
        (fun i : Finset.Icc 1 n ↦ ((l i).factorial : ℝ)) i₁
      rw [hl1, Nat.factorial_zero, Nat.cast_one, one_mul] at hsplit
      rw [hsplit]
      have heqv := Fintype.prod_equiv hequiv
        (fun j : Finset.Icc 2 n ↦ ((l (castIcc j)).factorial : ℝ))
        (fun i : {i : Finset.Icc 1 n // i ≠ i₁} ↦ ((l i.1).factorial : ℝ))
        (fun _ ↦ rfl)
      exact heqv.symm
    have hprod_x :
        ∏ i : Finset.Icc 1 n, (algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) * x i.1) ^ l i =
          ∏ j : Finset.Icc 2 n,
            ((r : ℝ) * (powerSum j.1 k / ((j.1 ! : ℕ) : ℝ))) ^ l (castIcc j) := by
      have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
        (fun i : Finset.Icc 1 n ↦ (algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) * x i.1) ^ l i) i₁
      rw [hl1, pow_zero, one_mul] at hsplit
      rw [hsplit]
      have heqv := Fintype.prod_equiv hequiv
        (fun j : Finset.Icc 2 n ↦
          ((r : ℝ) * (powerSum j.1 k / ((j.1 ! : ℕ) : ℝ))) ^ l (castIcc j))
        (fun i : {i : Finset.Icc 1 n // i ≠ i₁} ↦
          (algebraMap ℚ ℝ ((i.1.1.factorial : ℚ)⁻¹) * x i.1.1) ^ l i.1)
        (fun j ↦ by
          have hj2 : j.1 ≠ 1 := by have := Finset.mem_Icc.mp j.2; omega
          change ((r : ℝ) * (powerSum j.1 k / ((j.1 ! : ℕ) : ℝ))) ^ l (castIcc j) =
            (algebraMap ℚ ℝ ((j.1.factorial : ℚ)⁻¹) *
              (if j.1 = 1 then 0 else (r : ℝ) * powerSum j.1 k)) ^ l (castIcc j)
          rw [ite_eq_right hj2]
          simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
          ring)
      exact heqv.symm
    have hrat :
        algebraMap ℚ ℝ ((n.factorial : ℚ) / ∏ i : Finset.Icc 1 n, ((l i).factorial : ℚ)) =
          (n ! : ℝ) / ∏ i : Finset.Icc 1 n, ((l i).factorial : ℝ) := by
      simp
    rw [hrat, hprod_fac, hprod_x, div_eq_mul_inv, mul_assoc, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_pow, inv_eq_one_div, div_mul_eq_mul_div, mul_comm (1 : ℝ)]
    ring

/-- When $2 \le n \le k$, the repaired partition sum over `Finset.Icc 2 n` agrees with the
`Finset.Icc 2 k`-indexed sum in Eq. (16). -/
theorem centralMoment_poissonOrderMeasure_eq_partition_sum_of_le {k n : ℕ}
    (hn : 2 ≤ n) (hnk : n ≤ k) (r : ℝ≥0) :
    centralMoment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      (n ! : ℝ) *
        ∑ c ∈ (Fintype.piFinset fun _ : Finset.Icc 2 k ↦ Finset.range (n + 1)).filter
            (fun c ↦ ∑ j : Finset.Icc 2 k, j.1 * c j = n),
          ∏ j : Finset.Icc 2 k,
            ((r : ℝ) ^ c j / ((c j)! : ℝ)) *
              (powerSum j.1 k / ((j.1 ! : ℕ) : ℝ)) ^ c j := by
  rw [centralMoment_poissonOrderMeasure_eq_partition_sum k r hn]
  congr 1
  let e : Finset.Icc 2 n ≃ {j : Finset.Icc 2 k // j.1 ≤ n} :=
    { toFun := fun j ↦ ⟨⟨j.1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp j.2).1, (Finset.mem_Icc.mp j.2).2.trans hnk⟩⟩,
        (Finset.mem_Icc.mp j.2).2⟩
      invFun := fun j ↦ ⟨j.1.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp j.1.2).1, j.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let extC (c : Finset.Icc 2 n → ℕ) : Finset.Icc 2 k → ℕ :=
    fun j ↦ if hj : j.1 ≤ n then c ⟨j.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp j.2).1, hj⟩⟩
      else 0
  refine Finset.sum_bij (fun c _ ↦ extC c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc ⊢
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp [extC]; split_ifs
      · exact hc.1 _
      · exact Nat.succ_pos n
    · rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Finset.Icc 2 k ↦ j.1 ≤ n)
        (fun j : Finset.Icc 2 k ↦ j.1 * extC c j)]
      have hhi : ∑ j : {j : Finset.Icc 2 k // ¬j.1 ≤ n}, j.1.1 * extC c j.1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [extC, j.2]
      have heqv := Fintype.sum_equiv e
        (fun j : Finset.Icc 2 n ↦ j.1 * c j)
        (fun j : {j : Finset.Icc 2 k // j.1 ≤ n} ↦ j.1.1 * extC c j.1)
        (fun j ↦ by simp [e, extC, (Finset.mem_Icc.mp j.2).2])
      rw [hhi, add_zero, ← heqv]
      exact hc.2
  · intro c₁ _ c₂ _ heq
    ext j
    have hj := (Finset.mem_Icc.mp j.2).2
    simpa [extC, hj] using congrFun heq
      ⟨j.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp j.2).1, hj.trans hnk⟩⟩
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    have hc_hi : ∀ j : Finset.Icc 2 k, n < j.1 → c j = 0 := by
      intro j hj
      by_contra h0
      have hpos : 1 ≤ c j := Nat.one_le_iff_ne_zero.mpr h0
      have hle : j.1 * c j ≤ ∑ i : Finset.Icc 2 k, i.1 * c i :=
        Finset.single_le_sum (f := fun i : Finset.Icc 2 k ↦ i.1 * c i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hmul : j.1 ≤ j.1 * c j := Nat.le_mul_of_pos_right j.1 hpos
      omega
    refine ⟨fun j ↦ c ⟨j.1, Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp j.2).1, (Finset.mem_Icc.mp j.2).2.trans hnk⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun j ↦ hc.1 _, ?_⟩
      have heqv := Fintype.sum_equiv e
        (fun j : Finset.Icc 2 n ↦
          j.1 * c ⟨j.1, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp j.2).1, (Finset.mem_Icc.mp j.2).2.trans hnk⟩⟩)
        (fun j : {j : Finset.Icc 2 k // j.1 ≤ n} ↦ j.1.1 * c j.1)
        (fun _ ↦ rfl)
      rw [heqv]
      have hsplit := Fintype.sum_subtype_add_sum_subtype
        (fun j : Finset.Icc 2 k ↦ j.1 ≤ n) (fun j : Finset.Icc 2 k ↦ j.1 * c j)
      have hhi : ∑ j : {j : Finset.Icc 2 k // ¬j.1 ≤ n}, j.1.1 * c j.1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hc_hi j.1 (by omega), mul_zero]
      rw [hhi, add_zero] at hsplit
      exact hsplit.trans hc.2
    · ext j
      dsimp [extC]
      split_ifs with hj
      · rfl
      · exact (hc_hi j (by omega)).symm
  · intro c _
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Finset.Icc 2 k ↦ j.1 ≤ n)
      (fun j : Finset.Icc 2 k ↦
        ((r : ℝ) ^ extC c j / ((extC c j)! : ℝ)) *
          (powerSum j.1 k / ((j.1 ! : ℕ) : ℝ)) ^ extC c j)]
    have hhi : ∏ j : {j : Finset.Icc 2 k // ¬j.1 ≤ n},
        ((r : ℝ) ^ extC c j.1 / ((extC c j.1)! : ℝ)) *
          (powerSum j.1.1 k / ((j.1.1 ! : ℕ) : ℝ)) ^ extC c j.1 = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [extC, j.2]
    rw [hhi, mul_one]
    exact Fintype.prod_equiv e _ _ fun j ↦ by simp [e, extC, (Finset.mem_Icc.mp j.2).2]

/-! ### Explicit central moments $\tilde{M}_3$ through $\tilde{M}_7$ (Eq. (18)) -/

/-- Third central moment of `(poissonOrderMeasure k r).map Nat.cast`:
$\tilde{M}_3 = \mathcal{S}_3(k) r$. -/
theorem centralMoment_poissonOrderMeasure_three (k : ℕ) (r : ℝ≥0) :
    centralMoment id 3 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      powerSum 3 k * (r : ℝ) := by
  rw [centralMoment_poissonOrderMeasure_recurrence k r (by decide)]
  rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide)]
  rw [centralMoment_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_zero]
  norm_num [Nat.choose]
  ring

/-- Fourth central moment of `(poissonOrderMeasure k r).map Nat.cast`:
$\tilde{M}_4 = 3 \mathcal{S}_2(k)^2 r^2 + \mathcal{S}_4(k) r$. -/
theorem centralMoment_poissonOrderMeasure_four (k : ℕ) (r : ℝ≥0) :
    centralMoment id 4 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      3 * powerSum 2 k ^ 2 * (r : ℝ) ^ 2 + powerSum 4 k * (r : ℝ) := by
  rw [centralMoment_poissonOrderMeasure_recurrence k r (by decide)]
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [centralMoment_poissonOrderMeasure_two, centralMoment_poissonOrderMeasure_one,
    centralMoment_poissonOrderMeasure_zero]
  norm_num [Nat.choose]
  ring

/-- Fifth central moment of `(poissonOrderMeasure k r).map Nat.cast`:
$\tilde{M}_5 = 10 \mathcal{S}_2(k) \mathcal{S}_3(k) r^2 + \mathcal{S}_5(k) r$. -/
theorem centralMoment_poissonOrderMeasure_five (k : ℕ) (r : ℝ≥0) :
    centralMoment id 5 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      10 * powerSum 2 k * powerSum 3 k * (r : ℝ) ^ 2 + powerSum 5 k * (r : ℝ) := by
  rw [centralMoment_poissonOrderMeasure_recurrence k r (by decide)]
  rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [centralMoment_poissonOrderMeasure_three, centralMoment_poissonOrderMeasure_two,
    centralMoment_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_zero]
  norm_num [Nat.choose]
  ring

/-- Sixth central moment of `(poissonOrderMeasure k r).map Nat.cast`:
$\tilde{M}_6 = 15 \mathcal{S}_2(k)^3 r^3 +
(15 \mathcal{S}_2(k) \mathcal{S}_4(k) + 10 \mathcal{S}_3(k)^2) r^2 + \mathcal{S}_6(k) r$. -/
theorem centralMoment_poissonOrderMeasure_six (k : ℕ) (r : ℝ≥0) :
    centralMoment id 6 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      15 * powerSum 2 k ^ 3 * (r : ℝ) ^ 3 +
        (15 * powerSum 2 k * powerSum 4 k + 10 * powerSum 3 k ^ 2) * (r : ℝ) ^ 2 +
        powerSum 6 k * (r : ℝ) := by
  rw [centralMoment_poissonOrderMeasure_recurrence k r (by decide)]
  rw [show Finset.Icc 2 6 = {2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [centralMoment_poissonOrderMeasure_four, centralMoment_poissonOrderMeasure_three,
    centralMoment_poissonOrderMeasure_two, centralMoment_poissonOrderMeasure_one,
    centralMoment_poissonOrderMeasure_zero]
  norm_num [Nat.choose]
  ring

/-- Seventh central moment of `(poissonOrderMeasure k r).map Nat.cast`:
$\tilde{M}_7 = 105 \mathcal{S}_2(k)^2 \mathcal{S}_3(k) r^3 +
(21 \mathcal{S}_2(k) \mathcal{S}_5(k) + 35 \mathcal{S}_3(k) \mathcal{S}_4(k)) r^2 +
\mathcal{S}_7(k) r$. -/
theorem centralMoment_poissonOrderMeasure_seven (k : ℕ) (r : ℝ≥0) :
    centralMoment id 7 ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      105 * powerSum 2 k ^ 2 * powerSum 3 k * (r : ℝ) ^ 3 +
        (21 * powerSum 2 k * powerSum 5 k + 35 * powerSum 3 k * powerSum 4 k) * (r : ℝ) ^ 2 +
        powerSum 7 k * (r : ℝ) := by
  rw [centralMoment_poissonOrderMeasure_recurrence k r (by decide)]
  rw [show Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [centralMoment_poissonOrderMeasure_five, centralMoment_poissonOrderMeasure_four,
    centralMoment_poissonOrderMeasure_three, centralMoment_poissonOrderMeasure_two,
    centralMoment_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_zero]
  norm_num [Nat.choose]
  ring

/-! ### Polynomial structure in the rate parameter $r$ -/

/-- The central moment polynomial $\tilde{M}_n(k, X) \in \mathbb{R}[X]$ whose evaluation at $r$
gives the $n$-th central moment of `poissonOrderMeasure k r`. -/
def centralMomentPoly (k n : ℕ) : Polynomial ℝ :=
  Combinatorics.completeBellPoly n
    (fun j ↦ if j = 1 then 0 else Polynomial.C (powerSum j k) * Polynomial.X)

/-- Unfolding formula for `centralMomentPoly`. -/
theorem centralMomentPoly_def (k n : ℕ) :
    centralMomentPoly k n =
      Combinatorics.completeBellPoly n
        (fun j ↦ if j = 1 then 0 else Polynomial.C (powerSum j k) * Polynomial.X) := by
  rfl

/-- Evaluating `centralMomentPoly k n` at `(r : ℝ)` recovers the $n$-th central moment of
`(poissonOrderMeasure k r).map Nat.cast`. -/
theorem eval_centralMomentPoly (k n : ℕ) (r : ℝ≥0) :
    (centralMomentPoly k n).eval (r : ℝ) =
      centralMoment id n ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  rw [centralMomentPoly_def, ← Polynomial.coe_evalRingHom,
    Combinatorics.map_completeBellPoly (Polynomial.evalRingHom (r : ℝ)),
    centralMoment_poissonOrderMeasure_eq_completeBellPoly]
  refine Combinatorics.completeBellPoly_congr fun j _ _ ↦ ?_
  by_cases hj : j = 1
  · simp [hj]
  · simp only [hj, ↓reduceIte, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    ring

/-- Each coefficient of `centralMomentPoly k n` is given by an incomplete Bell polynomial in
`(0, \mathcal{S}_2(k), \mathcal{S}_3(k), \dots)`. -/
theorem coeff_centralMomentPoly_eq_incompleteBellPoly (k n m : ℕ) :
    (centralMomentPoly k n).coeff m =
      Combinatorics.incompleteBellPoly n m (fun j ↦ if j = 1 then 0 else powerSum j k) := by
  let a : ℕ → ℝ := fun j ↦ if j = 1 then 0 else powerSum j k
  have hfun :
      (fun j ↦
          if j = 1 then (0 : Polynomial ℝ) else Polynomial.C (powerSum j k) * Polynomial.X) =
        fun j ↦ Polynomial.X * Polynomial.C (a j) := by
    funext j
    by_cases hj : j = 1
    · simp [hj, a]
    · simp only [hj, ↓reduceIte, a]
      exact mul_comm _ _
  have hpoly : centralMomentPoly k n =
      ∑ l ∈ Finset.range (n + 1),
        Polynomial.C (Combinatorics.incompleteBellPoly n l a) * Polynomial.X ^ l := by
    rw [centralMomentPoly_def, hfun, Combinatorics.completeBellPoly_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Combinatorics.incompleteBellPoly_smul,
      ← Combinatorics.map_incompleteBellPoly Polynomial.C, mul_comm]
  rw [hpoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]; rfl
    · intro l _ hlm
      exact ite_eq_right (Ne.symm hlm)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero]
    · exact (Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega) a).symm
    · intro l hl
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact ite_eq_right (by omega : m ≠ l)

/-- For $n \ge 1$, `centralMomentPoly k n` has zero constant term. -/
theorem coeff_centralMomentPoly_zero (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (centralMomentPoly k n).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [coeff_centralMomentPoly_eq_incompleteBellPoly, Combinatorics.incompleteBellPoly_succ_zero]

/-- For $n \ge 2$, the linear coefficient of `centralMomentPoly k n` equals $\mathcal{S}_n(k)$. -/
theorem coeff_centralMomentPoly_one (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (centralMomentPoly k n).coeff 1 = powerSum n k := by
  rw [coeff_centralMomentPoly_eq_incompleteBellPoly,
    Combinatorics.incompleteBellPoly_one (by omega)]
  simp [show n ≠ 1 by omega]

private lemma incompleteBellPoly_eq_zero_of_two_mul_gt {x : ℕ → ℝ} (hx1 : x 1 = 0) :
    ∀ m n : ℕ, n < 2 * m → Combinatorics.incompleteBellPoly n m x = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, 0, _ => Combinatorics.incompleteBellPoly_zero_succ m x
  | m + 1, n + 1, h => by
    rw [Combinatorics.incompleteBellPoly_succ_succ]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases j with _ | j
    · simp [hx1]
    · rw [incompleteBellPoly_eq_zero_of_two_mul_gt hx1 m (n - (j + 1)) (by omega), mul_zero]

/-- All coefficients of `centralMomentPoly k n` of degree strictly exceeding
$\lfloor n / 2 \rfloor$ vanish. -/
theorem coeff_centralMomentPoly_eq_zero_of_lt (k n m : ℕ) (hm : n / 2 < m) :
    (centralMomentPoly k n).coeff m = 0 := by
  rw [coeff_centralMomentPoly_eq_incompleteBellPoly]
  exact incompleteBellPoly_eq_zero_of_two_mul_gt (by simp) m n (by omega)

private lemma incompleteBellPoly_nonneg_of_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∀ m n : ℕ, 0 ≤ Combinatorics.incompleteBellPoly n m x
  | 0, 0 => by rw [Combinatorics.incompleteBellPoly_zero_zero]; positivity
  | 0, n + 1 => by rw [Combinatorics.incompleteBellPoly_succ_zero]
  | m + 1, 0 => by rw [Combinatorics.incompleteBellPoly_zero_succ]
  | m + 1, n + 1 => by
    rw [Combinatorics.incompleteBellPoly_succ_succ]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx _))
        (incompleteBellPoly_nonneg_of_nonneg hx m (n - j))

private lemma incompleteBellPoly_pos_of_pos {x : ℕ → ℝ} (hx : ∀ j, 2 ≤ j → 0 < x j)
    (hx0 : ∀ j, 0 ≤ x j) :
    ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 2 * m ≤ n → 0 < Combinatorics.incompleteBellPoly n m x
  | 0, hm, _, _ => absurd hm (by decide)
  | 1, _, n, hn => by
    rw [Combinatorics.incompleteBellPoly_one (by omega)]
    exact hx n hn
  | m + 2, _, n, hn => by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Combinatorics.incompleteBellPoly_succ_succ]
    have h1_mem : 1 ∈ Finset.range (n' + 1) := Finset.mem_range.mpr (by omega)
    have h1_pos :
        0 < (n'.choose 1 : ℝ) * x (1 + 1) *
          Combinatorics.incompleteBellPoly (n' - 1) (m + 1) x := by
      have hc : (0 : ℝ) < (n'.choose 1 : ℝ) := by
        rw [Nat.choose_one_right]
        exact_mod_cast (by omega : 0 < n')
      have hx2 : 0 < x (1 + 1) := hx 2 le_rfl
      have hbell : 0 < Combinatorics.incompleteBellPoly (n' - 1) (m + 1) x :=
        incompleteBellPoly_pos_of_pos hx hx0 (m + 1) (Nat.succ_pos m) (n' - 1) (by omega)
      positivity
    refine h1_pos.trans_le (Finset.single_le_sum
      (f := fun j ↦ (n'.choose j : ℝ) * x (j + 1) *
        Combinatorics.incompleteBellPoly (n' - j) (m + 1) x)
      (fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx0 _))
        (incompleteBellPoly_nonneg_of_nonneg hx0 (m + 1) (n' - j)))
      h1_mem)

/-- For $k \ge 1$ and $n \ge 2$, every coefficient of $r^m$ in `centralMomentPoly k n` with
$1 \le m \le \lfloor n / 2 \rfloor$ is strictly positive. -/
theorem coeff_centralMomentPoly_pos {k n m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hm1 : 1 ≤ m) (hm2 : m ≤ n / 2) :
    0 < (centralMomentPoly k n).coeff m := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [coeff_centralMomentPoly_eq_incompleteBellPoly]
      refine incompleteBellPoly_pos_of_pos (fun j hj ↦ ?_) (fun j ↦ ?_) m hm1 (n + 2) (by omega)
      · simp [show j ≠ 1 by omega, powerSum_pos hk j]
      · split_ifs
        · exact le_rfl
        · exact (powerSum_pos hk j).le

/-- For $k \ge 1$ and $n \ge 2$, `centralMomentPoly k n` has degree $\lfloor n / 2 \rfloor$. -/
theorem natDegree_centralMomentPoly {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (centralMomentPoly k n).natDegree = n / 2 := by
  have hpos := coeff_centralMomentPoly_pos hk hn (Nat.div_pos hn (by decide)) le_rfl
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hpos.ne')
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun m hm ↦ coeff_centralMomentPoly_eq_zero_of_lt k n m hm

/-! ### Standard Poisson ($k = 1$) specialization (Eq. (19)) -/

/-- For the standard Poisson distribution ($k = 1$), the mean equals $r$. -/
theorem poissonOrderMean_one (r : ℝ≥0) : poissonOrderMean 1 r = (r : ℝ) := by
  rw [poissonOrderMean_def, powerSum_one_right, mul_one]

/-- For the standard Poisson distribution ($k = 1$), the variance equals $r$. -/
theorem variance_poissonOrderMeasure_one (r : ℝ≥0) :
    variance id ((poissonOrderMeasure 1 r).map (Nat.cast : ℕ → ℝ)) = (r : ℝ) := by
  rw [variance_poissonOrderMeasure]
  norm_num

private lemma map_natCast_poissonOrderMeasure_one (r : ℝ≥0) :
    (poissonOrderMeasure 1 r).map (Nat.cast : ℕ → ℝ) = Po(ℝ, r) := by
  rw [poissonOrderMeasure_one]

/-- Second central moment of the standard Poisson distribution `Po(ℝ, r)`: $\mu_2 = r$. -/
theorem centralMoment_poissonMeasure_two (r : ℝ≥0) :
    centralMoment id 2 Po(ℝ, r) = (r : ℝ) := by
  rw [← map_natCast_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_two,
    powerSum_one_right, mul_one]

/-- Third central moment of the standard Poisson distribution `Po(ℝ, r)`: $\mu_3 = r$. -/
theorem centralMoment_poissonMeasure_three (r : ℝ≥0) :
    centralMoment id 3 Po(ℝ, r) = (r : ℝ) := by
  rw [← map_natCast_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_three,
    powerSum_one_right, one_mul]

/-- Fourth central moment of the standard Poisson distribution `Po(ℝ, r)`:
$\mu_4 = 3 r^2 + r$. -/
theorem centralMoment_poissonMeasure_four (r : ℝ≥0) :
    centralMoment id 4 Po(ℝ, r) = 3 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [← map_natCast_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_four]
  simp only [powerSum_one_right]
  ring

/-- Fifth central moment of the standard Poisson distribution `Po(ℝ, r)`:
$\mu_5 = 10 r^2 + r$. -/
theorem centralMoment_poissonMeasure_five (r : ℝ≥0) :
    centralMoment id 5 Po(ℝ, r) = 10 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [← map_natCast_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_five]
  simp only [powerSum_one_right]
  ring

/-- Sixth central moment of the standard Poisson distribution `Po(ℝ, r)`:
$\mu_6 = 15 r^3 + 25 r^2 + r$. -/
theorem centralMoment_poissonMeasure_six (r : ℝ≥0) :
    centralMoment id 6 Po(ℝ, r) = 15 * (r : ℝ) ^ 3 + 25 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [← map_natCast_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_six]
  simp only [powerSum_one_right]
  ring

/-- Seventh central moment of the standard Poisson distribution `Po(ℝ, r)`:
$\mu_7 = 105 r^3 + 56 r^2 + r$. -/
theorem centralMoment_poissonMeasure_seven (r : ℝ≥0) :
    centralMoment id 7 Po(ℝ, r) = 105 * (r : ℝ) ^ 3 + 56 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [← map_natCast_poissonOrderMeasure_one, centralMoment_poissonOrderMeasure_seven]
  simp only [powerSum_one_right]
  ring

end Papers.arxiv_2312_00704

end
