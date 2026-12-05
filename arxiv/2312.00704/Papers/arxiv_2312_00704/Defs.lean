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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.GeneratingFunction

import PaperLib.Combinatorics.Enumerative.Touchard
import PaperLib.Probability.Moments.Cumulant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Auxiliary Polynomials and Moments for the Poisson Distribution of Order $k$

Defines the auxiliary falling-factorial polynomials $F_j(k, z)$, exponential power sums
$S_j(k, t)$, and their constant values $\mathcal{F}_j(k) = F_j(k, 1)$ and
$\mathcal{S}_j(k) = S_j(k, 0)$ for the Poisson distribution of order $k$, `poissonOrderMeasure k r`,
and proves their closed-form identities, derivative ladders, PGF/MGF reformulations, exponential
integrability on all of $\mathbb{R}$, low-order derivatives of the PGF and MGF, and the standard
Poisson ($k = 1$) Touchard polynomial raw moments and factorial moments.

## Main declarations

- **Auxiliary polynomials and sums**:
  - `Papers.arxiv_2312_00704.fallingFactorialPoly` ($F_j(k, z)$) and `_def`, `_zero`,
    `_eq_zero_of_lt`, `_eval_one`.
  - `Papers.arxiv_2312_00704.expPowerSum` ($S_j(k, t)$) and `_def`, `_zero`, `_pos`,
    `_ne_zero`, `_eval_zero`.
  - `Papers.arxiv_2312_00704.fallingFactorialSum` ($\mathcal{F}_j(k)$) and `_def`,
    `_eq_zero_of_lt`, `_eq_factorial_mul_choose`.
  - `Papers.arxiv_2312_00704.powerSum` ($\mathcal{S}_j(k)$) and `_def`, `_one_left`,
    `_pos`, `_ne_zero`, `_one`, `_two`, `_eq_sum_stirlingSecond_descFactorial`,
    `_eq_sum_stirlingSecond_choose`.
- **Derivative ladders**:
  - `Papers.arxiv_2312_00704.hasDerivAt_fallingFactorialPoly`,
    `Papers.arxiv_2312_00704.deriv_fallingFactorialPoly`.
  - `Papers.arxiv_2312_00704.hasDerivAt_expPowerSum`,
    `Papers.arxiv_2312_00704.deriv_expPowerSum`.
- **Generating functions and integrability**:
  - `Papers.arxiv_2312_00704.pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly`,
    `Papers.arxiv_2312_00704.mgf_poissonOrderMeasure_eq_exp_expPowerSum`,
    `Papers.arxiv_2312_00704.integrable_exp_mul_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.integrableExpSet_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.integrable_pow_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.integrable_descFactorial_poissonOrderMeasure`.
- **Explicit derivatives of order $1$ to $4$**:
  - `Papers.arxiv_2312_00704.deriv_pgf_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.iteratedDeriv_two_pgf_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.iteratedDeriv_three_pgf_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.iteratedDeriv_four_pgf_poissonOrderMeasure`.
  - `Papers.arxiv_2312_00704.deriv_mgf_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.iteratedDeriv_two_mgf_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.iteratedDeriv_three_mgf_poissonOrderMeasure`,
    `Papers.arxiv_2312_00704.iteratedDeriv_four_mgf_poissonOrderMeasure`.
- **Standard Poisson ($k = 1$) moments**:
  - `Papers.arxiv_2312_00704.poissonMeasure_mean`,
    `Papers.arxiv_2312_00704.poissonMeasure_variance`,
    `Papers.arxiv_2312_00704.poissonMeasure_factorialMoment`,
    `Papers.arxiv_2312_00704.poissonMeasure_moment_zero`,
    `Papers.arxiv_2312_00704.poissonMeasure_moment_eq_sum_stirlingSecond`,
    `Papers.arxiv_2312_00704.poissonMeasure_moment_one` through
    `Papers.arxiv_2312_00704.poissonMeasure_moment_six`,
    `Papers.arxiv_2312_00704.poissonOrderMeasure_one_pmf`.

## Source correspondence

- `main.tex` (`arXiv:2312.00704`):
  - Lines 155--179 (`eq:Poisson_rawmom`, Eq. (2a)--(2f)): `poissonMeasure_mean`,
    `poissonMeasure_variance`, `poissonMeasure_factorialMoment`, `poissonMeasure_moment_zero`,
    `poissonMeasure_moment_eq_sum_stirlingSecond`, `poissonMeasure_moment_one` through
    `poissonMeasure_moment_six`.
  - Lines 180--188 (`eq:pmf` for $k = 1$): `poissonOrderMeasure_one_pmf`.
  - Lines 202--210: `pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly`,
    `mgf_poissonOrderMeasure_eq_exp_expPowerSum`.
  - Lines 212--231: `fallingFactorialPoly`, `expPowerSum`, `fallingFactorialSum`, `powerSum`,
    `fallingFactorialPoly_eq_zero_of_lt`, `expPowerSum_ne_zero`,
    `fallingFactorialSum_eq_factorial_mul_choose`, `powerSum_eq_sum_stirlingSecond_descFactorial`,
    `powerSum_eq_sum_stirlingSecond_choose`.
  - Lines 233--243: `pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly`,
    `mgf_poissonOrderMeasure_eq_exp_expPowerSum`, `deriv_fallingFactorialPoly`,
    `deriv_expPowerSum`.
  - Lines 245--269: `deriv_pgf_poissonOrderMeasure` through
    `iteratedDeriv_four_pgf_poissonOrderMeasure`, `deriv_mgf_poissonOrderMeasure` through
    `iteratedDeriv_four_mgf_poissonOrderMeasure`.

## Formalization Notes

- In Eq. (1) (`eq:Poisson_rawmom`, line 161), the upper summation limit is printed as $k$ rather
  than $n$; `poissonMeasure_moment_eq_sum_stirlingSecond` formalizes the corrected limit $n$.
- In Eq. (2e) (line 175), the leading term of $M_5$ is printed as $\lambda^6$ rather than
  $\lambda^5$; `poissonMeasure_moment_five` formalizes the corrected leading term $\lambda^5$.
- In Eq. (10c) (line 258), the exponential prefactor of $d^3 M / dt^3$ is printed as
  $e^{\lambda F_0}$ rather than $e^{\lambda S_0}$; `iteratedDeriv_three_mgf_poissonOrderMeasure`
  formalizes the corrected prefactor $e^{\lambda S_0}$.
- Compiling counterexamples to the printed statements appear in
  `Papers/arxiv_2312_00704/Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2312_00704

/-! ### Auxiliary falling-factorial polynomials and exponential power sums -/

/-- The falling-factorial polynomial $F_j(k, z)$ for the Poisson distribution of order $k$:
for $j = 0$, $F_0(k, z) = \sum_{s=1}^k z^s$; for $j \ge 1$,
$F_j(k, z) = \sum_{s=j}^k s_{(j)} z^{s-j}$. -/
def fallingFactorialPoly (j k : ℕ) (z : ℝ) : ℝ :=
  if j = 0 then ∑ s ∈ Finset.Icc 1 k, z ^ s
  else ∑ s ∈ Finset.Icc j k, (s.descFactorial j : ℝ) * z ^ (s - j)

/-- Unfolding formula for `fallingFactorialPoly`. -/
theorem fallingFactorialPoly_def (j k : ℕ) (z : ℝ) :
    fallingFactorialPoly j k z =
      if j = 0 then ∑ s ∈ Finset.Icc 1 k, z ^ s
      else ∑ s ∈ Finset.Icc j k, (s.descFactorial j : ℝ) * z ^ (s - j) := by
  rfl

/-- At $j = 0$, $F_0(k, z) = \sum_{s=1}^k z^s$. -/
@[simp]
theorem fallingFactorialPoly_zero (k : ℕ) (z : ℝ) :
    fallingFactorialPoly 0 k z = ∑ s ∈ Finset.Icc 1 k, z ^ s := by
  simp [fallingFactorialPoly_def]

/-- For $j \ge 1$, $F_j(k, z) = \sum_{s=j}^k s_{(j)} z^{s-j}$. -/
theorem fallingFactorialPoly_of_pos {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (z : ℝ) :
    fallingFactorialPoly j k z =
      ∑ s ∈ Finset.Icc j k, (s.descFactorial j : ℝ) * z ^ (s - j) := by
  have hj0 : j ≠ 0 := by omega
  simp [fallingFactorialPoly_def, hj0]

/-- When $j > k$, the falling-factorial polynomial $F_j(k, z)$ vanishes identically. -/
theorem fallingFactorialPoly_eq_zero_of_lt {j k : ℕ} (h : k < j) (z : ℝ) :
    fallingFactorialPoly j k z = 0 := by
  have hj0 : j ≠ 0 := by omega
  rw [fallingFactorialPoly_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj0,
    Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- For $k = 0$, $F_j(0, z) = 0$ for every $j$. -/
@[simp]
theorem fallingFactorialPoly_zero_right (j : ℕ) (z : ℝ) :
    fallingFactorialPoly j 0 z = 0 := by
  rcases j with _ | j
  · simp
  · exact fallingFactorialPoly_eq_zero_of_lt (Nat.succ_pos j) z

/-- The exponential power sum $S_j(k, t) = \sum_{s=1}^k s^j e^{s t}$ for all $j, k \in \mathbb{N}$
and $t \in \mathbb{R}$. -/
def expPowerSum (j k : ℕ) (t : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 k, (s : ℝ) ^ j * Real.exp ((s : ℝ) * t)

/-- Unfolding formula for `expPowerSum`. -/
theorem expPowerSum_def (j k : ℕ) (t : ℝ) :
    expPowerSum j k t = ∑ s ∈ Finset.Icc 1 k, (s : ℝ) ^ j * Real.exp ((s : ℝ) * t) := by
  rfl

/-- At $j = 0$, $S_0(k, t) = \sum_{s=1}^k e^{s t}$. -/
@[simp]
theorem expPowerSum_zero (k : ℕ) (t : ℝ) :
    expPowerSum 0 k t = ∑ s ∈ Finset.Icc 1 k, Real.exp ((s : ℝ) * t) := by
  simp [expPowerSum_def]

/-- For $k = 0$, $S_j(0, t) = 0$. -/
@[simp]
theorem expPowerSum_zero_right (j : ℕ) (t : ℝ) :
    expPowerSum j 0 t = 0 := by
  simp [expPowerSum_def]

/-- For $k \ge 1$, the exponential power sum $S_j(k, t)$ is strictly positive for every $j$ and
$t \in \mathbb{R}$. -/
theorem expPowerSum_pos {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (t : ℝ) :
    0 < expPowerSum j k t := by
  rw [expPowerSum_def]
  exact Finset.sum_pos (fun s hs ↦ by
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

/-- For $k \ge 1$, $S_j(k, t) \neq 0$ for every $j$ and $t \in \mathbb{R}$. -/
theorem expPowerSum_ne_zero {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (t : ℝ) :
    expPowerSum j k t ≠ 0 :=
  (expPowerSum_pos hk j t).ne'

/-- Constant falling-factorial sum $\mathcal{F}_j(k) = \sum_{s=j}^k s_{(j)}$ for $j \ge 1$
(and $\mathcal{F}_0(k) = k$ matching $F_0(k, 1)$). -/
def fallingFactorialSum (j k : ℕ) : ℝ :=
  fallingFactorialPoly j k 1

/-- Unfolding formula for `fallingFactorialSum`. -/
theorem fallingFactorialSum_def (j k : ℕ) :
    fallingFactorialSum j k = fallingFactorialPoly j k 1 := by
  rfl

/-- Evaluation of $F_j(k, z)$ at $z = 1$ gives $\mathcal{F}_j(k)$. -/
@[simp]
theorem fallingFactorialPoly_eval_one (j k : ℕ) :
    fallingFactorialPoly j k 1 = fallingFactorialSum j k := by
  rfl

/-- At $j = 0$, $\mathcal{F}_0(k) = k$. -/
@[simp]
theorem fallingFactorialSum_zero (k : ℕ) :
    fallingFactorialSum 0 k = (k : ℝ) := by
  rw [fallingFactorialSum_def, fallingFactorialPoly_zero]
  have hcard : (Finset.Icc 1 k).card = k := by simp only [Nat.card_Icc]; omega
  simp [hcard]

/-- For $j \ge 1$, $\mathcal{F}_j(k) = \sum_{s=j}^k s_{(j)}$. -/
theorem fallingFactorialSum_of_pos {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    fallingFactorialSum j k = ∑ s ∈ Finset.Icc j k, (s.descFactorial j : ℝ) := by
  rw [fallingFactorialSum_def, fallingFactorialPoly_of_pos hj]
  simp

/-- When $j > k$, $\mathcal{F}_j(k) = 0$. -/
theorem fallingFactorialSum_eq_zero_of_lt {j k : ℕ} (h : k < j) :
    fallingFactorialSum j k = 0 :=
  fallingFactorialPoly_eq_zero_of_lt h 1

/-- For $k = 0$, $\mathcal{F}_j(0) = 0$. -/
@[simp]
theorem fallingFactorialSum_zero_right (j : ℕ) :
    fallingFactorialSum j 0 = 0 :=
  fallingFactorialPoly_zero_right j 1

/-- Natural-number hockey-stick identity for falling factorials:
for $j \ge 1$, $\sum_{s=j}^k s_{(j)} = j! \binom{k+1}{j+1}$. -/
private lemma sum_Icc_descFactorial_eq_factorial_mul_choose {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ∑ s ∈ Finset.Icc j k, s.descFactorial j = j ! * (k + 1).choose (j + 1) := by
  induction k with
  | zero =>
    have h0 : 0 < j := hj
    rw [Finset.Icc_eq_empty_of_lt h0, Finset.sum_empty]
    have hlt : 1 < j + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
  | succ k ih =>
    by_cases hjk : j ≤ k + 1
    · have hsplit : Finset.Icc j (k + 1) = insert (k + 1) (Finset.Icc j k) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc j k := by simp
      rw [hsplit, Finset.sum_insert hnotmem, ih, Nat.choose_succ_succ (k + 1) j, mul_add]
      have hdesc : (k + 1).descFactorial j = j ! * (k + 1).choose j := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      rw [hdesc, add_comm]
    · have hlt : k + 1 < j := by omega
      rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
      have hlt' : k + 2 < j + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt', mul_zero]

/-- Closed-form binomial identity for $\mathcal{F}_j(k)$: for $j \ge 1$,
$\mathcal{F}_j(k) = j! \binom{k+1}{j+1}$. -/
theorem fallingFactorialSum_eq_factorial_mul_choose {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    fallingFactorialSum j k = (j ! : ℝ) * ((k + 1).choose (j + 1) : ℝ) := by
  rw [fallingFactorialSum_of_pos hj]
  exact_mod_cast sum_Icc_descFactorial_eq_factorial_mul_choose hj k

/-- Equivalent quotient form: for $j \ge 1$, $\mathcal{F}_j(k) / j! = \binom{k+1}{j+1}$. -/
theorem fallingFactorialSum_div_factorial {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    fallingFactorialSum j k / (j ! : ℝ) = ((k + 1).choose (j + 1) : ℝ) := by
  rw [fallingFactorialSum_eq_factorial_mul_choose hj]
  have hne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

/-- At $k = 1$, $\mathcal{F}_1(1) = 1$ and $\mathcal{F}_j(1) = 0$ for $j \ge 2$. -/
@[simp]
theorem fallingFactorialSum_one_one : fallingFactorialSum 1 1 = 1 := by
  rw [fallingFactorialSum_eq_factorial_mul_choose le_rfl]
  norm_num

/-- Power sum $\mathcal{S}_j(k) = \sum_{s=1}^k s^j$, equal to $S_j(k, 0)$. -/
def powerSum (j k : ℕ) : ℝ :=
  expPowerSum j k 0

/-- Unfolding formula for `powerSum`. -/
theorem powerSum_def (j k : ℕ) :
    powerSum j k = ∑ s ∈ Finset.Icc 1 k, (s : ℝ) ^ j := by
  simp [powerSum, expPowerSum_def]

/-- Evaluation of $S_j(k, t)$ at $t = 0$ gives $\mathcal{S}_j(k)$. -/
@[simp]
theorem expPowerSum_eval_zero (j k : ℕ) :
    expPowerSum j k 0 = powerSum j k := by
  rfl

/-- At $j = 0$, $\mathcal{S}_0(k) = k$. -/
@[simp]
theorem powerSum_zero (k : ℕ) :
    powerSum 0 k = (k : ℝ) := by
  rw [powerSum_def]
  have hcard : (Finset.Icc 1 k).card = k := by simp only [Nat.card_Icc]; omega
  simp [hcard]

/-- At $k = 0$, $\mathcal{S}_j(0) = 0$. -/
@[simp]
theorem powerSum_zero_right (j : ℕ) :
    powerSum j 0 = 0 := by
  simp [powerSum_def]

/-- At $k = 1$, $\mathcal{S}_j(1) = 1$ for every $j \in \mathbb{N}$. -/
@[simp]
theorem powerSum_one_right (j : ℕ) :
    powerSum j 1 = 1 := by
  simp [powerSum_def]

/-- For $k \ge 1$, $\mathcal{S}_j(k) > 0$ for every $j \in \mathbb{N}$. -/
theorem powerSum_pos {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    0 < powerSum j k :=
  expPowerSum_pos hk j 0

/-- For $k \ge 1$, $\mathcal{S}_j(k) \neq 0$ for every $j \in \mathbb{N}$. -/
theorem powerSum_ne_zero {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    powerSum j k ≠ 0 :=
  (powerSum_pos hk j).ne'

/-- Closed form for $\mathcal{S}_1(k) = k (k + 1) / 2$. -/
theorem powerSum_one (k : ℕ) :
    powerSum 1 k = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  rw [powerSum_def]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Closed form for $\mathcal{S}_2(k) = k (k + 1) (2 k + 1) / 6$. -/
theorem powerSum_two (k : ℕ) :
    powerSum 2 k = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  rw [powerSum_def]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- Stirling-binomial expansion of $\mathcal{S}_j(k)$: for $j \ge 1$,
$\mathcal{S}_j(k) = \sum_{s=1}^k {j \brace s} s! \binom{k+1}{s+1}$. -/
theorem powerSum_eq_sum_stirlingSecond_choose {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    powerSum j k =
      ∑ s ∈ Finset.Icc 1 k,
        (Nat.stirlingSecond j s : ℝ) * (s ! : ℝ) * ((k + 1).choose (s + 1) : ℝ) := by
  have hnat :
      ∑ r ∈ Finset.Icc 1 k, r ^ j =
        ∑ s ∈ Finset.Icc 1 k, Nat.stirlingSecond j s * (s ! * (k + 1).choose (s + 1)) := by
    have hpow : ∀ r ∈ Finset.Icc 1 k,
        r ^ j = ∑ s ∈ Finset.Icc 1 (max j k), Nat.stirlingSecond j s * r.descFactorial s := by
      intro r _
      rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
      have hj_pos : 0 < j := hj
      have h0 : Nat.stirlingSecond j 0 = 0 := by
        cases j with
        | zero => omega
        | succ m => exact Nat.stirlingSecond_succ_zero m
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos j), h0, zero_mul,
        zero_add]
      have hsub : Finset.Ico 1 (j + 1) ⊆ Finset.Icc 1 (max j k) := by
        intro s hs
        simp only [Finset.mem_Ico] at hs
        exact Finset.mem_Icc.mpr ⟨hs.1, le_trans (Nat.lt_succ_iff.mp hs.2) (le_max_left j k)⟩
      refine Finset.sum_subset hsub fun s hs hnot ↦ ?_
      simp only [Finset.mem_Icc] at hs
      simp only [Finset.mem_Ico] at hnot
      have hlt : j < s := by omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt, zero_mul]
    rw [Finset.sum_congr rfl hpow, Finset.sum_comm]
    have hinner : ∀ s ∈ Finset.Icc 1 (max j k),
        ∑ r ∈ Finset.Icc 1 k, Nat.stirlingSecond j s * r.descFactorial s =
          Nat.stirlingSecond j s * (s ! * (k + 1).choose (s + 1)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      rw [← Finset.mul_sum]
      congr 1
      have htrim : ∑ r ∈ Finset.Icc 1 k, r.descFactorial s =
          ∑ r ∈ Finset.Icc s k, r.descFactorial s := by
        symm
        refine Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)
        · simp only [Finset.mem_Icc] at hr ⊢
          exact ⟨le_trans hs1 hr.1, hr.2⟩
        · simp only [Finset.mem_Icc] at hr hnot
          have hlt : r < s := by omega
          exact Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      rw [htrim, sum_Icc_descFactorial_eq_factorial_mul_choose hs1 k]
    rw [Finset.sum_congr rfl hinner]
    symm
    refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
    · simp only [Finset.mem_Icc] at hs ⊢
      exact ⟨hs.1, le_trans hs.2 (le_max_right j k)⟩
    · simp only [Finset.mem_Icc] at hs hnot
      have hlt : k + 1 < s + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, mul_zero]
  rw [powerSum_def]
  have hcast :
      ((∑ r ∈ Finset.Icc 1 k, r ^ j : ℕ) : ℝ) =
        ((∑ s ∈ Finset.Icc 1 k,
          Nat.stirlingSecond j s * (s ! * (k + 1).choose (s + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_sum, mul_assoc] using hcast

/-- Stirling--falling-factorial expansion of $\mathcal{S}_j(k)$: for $j \ge 1$,
$\mathcal{S}_j(k) = \sum_{s=1}^k {j \brace s} \frac{(k+1)_{(s+1)}}{s+1}$. -/
theorem powerSum_eq_sum_stirlingSecond_descFactorial {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    powerSum j k =
      ∑ s ∈ Finset.Icc 1 k,
        (Nat.stirlingSecond j s : ℝ) *
          (((k + 1).descFactorial (s + 1) : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
  rw [powerSum_eq_sum_stirlingSecond_choose hj]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdesc : ((k + 1).descFactorial (s + 1) : ℝ) =
      ((s + 1)! : ℝ) * ((k + 1).choose (s + 1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (k + 1) (s + 1)
  have hfac : ((s + 1)! : ℝ) = ((s + 1 : ℕ) : ℝ) * (s ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ s
  have hne : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hdesc, hfac]
  field_simp

/-! ### Derivative ladders for $F_j(k, z)$ and $S_j(k, t)$ -/

/-- The derivative of $F_j(k, z)$ with respect to $z$ is $F_{j+1}(k, z)$. -/
theorem hasDerivAt_fallingFactorialPoly (j k : ℕ) (z : ℝ) :
    HasDerivAt (fallingFactorialPoly j k) (fallingFactorialPoly (j + 1) k z) z := by
  rcases j with _ | j
  · have hfun : fallingFactorialPoly 0 k = fun x : ℝ ↦ ∑ s ∈ Finset.Icc 1 k, x ^ s :=
      funext (fallingFactorialPoly_zero k)
    rw [hfun, fallingFactorialPoly_of_pos (Nat.succ_pos 0)]
    have hsum : HasDerivAt (fun x : ℝ ↦ ∑ s ∈ Finset.Icc 1 k, x ^ s)
        (∑ s ∈ Finset.Icc 1 k, (s : ℝ) * z ^ (s - 1)) z := by
      have hterm : ∀ s ∈ Finset.Icc 1 k,
          HasDerivAt (fun x : ℝ ↦ x ^ s) ((s : ℝ) * z ^ (s - 1)) z :=
        fun s _ ↦ hasDerivAt_pow s z
      simpa using HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  · set m := j + 1
    have hm : 1 ≤ m := Nat.succ_pos j
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hfun : fallingFactorialPoly m k =
        fun x : ℝ ↦ ∑ s ∈ Finset.Icc m k, (s.descFactorial m : ℝ) * x ^ (s - m) :=
      funext (fallingFactorialPoly_of_pos hm k)
    rw [hfun, fallingFactorialPoly_of_pos hm1]
    have hsum :
        HasDerivAt (fun x : ℝ ↦ ∑ s ∈ Finset.Icc m k, (s.descFactorial m : ℝ) * x ^ (s - m))
          (∑ s ∈ Finset.Icc m k,
            (s.descFactorial m : ℝ) * (((s - m : ℕ) : ℝ) * z ^ (s - m - 1))) z := by
      have hterm : ∀ s ∈ Finset.Icc m k,
          HasDerivAt (fun x : ℝ ↦ (s.descFactorial m : ℝ) * x ^ (s - m))
            ((s.descFactorial m : ℝ) * (((s - m : ℕ) : ℝ) * z ^ (s - m - 1))) z :=
        fun s _ ↦ (hasDerivAt_pow (s - m) z).const_mul (s.descFactorial m : ℝ)
      simpa using HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    have hsub : Finset.Icc (m + 1) k ⊆ Finset.Icc m k := by
      intro s hs
      simp only [Finset.mem_Icc] at hs ⊢
      exact ⟨Nat.le_of_succ_le hs.1, hs.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hms : m + 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hdesc : s.descFactorial (m + 1) = (s - m) * s.descFactorial m :=
        Nat.descFactorial_succ s m
      have hsub_eq : s - m - 1 = s - (m + 1) := by omega
      rw [hdesc, hsub_eq]
      push_cast
      ring
    · intro s hs hnot
      simp only [Finset.mem_Icc] at hs hnot
      have hsm : s = m := by omega
      subst hsm
      simp

/-- Derivative formula $\frac{d}{dz} F_j(k, z) = F_{j+1}(k, z)$. -/
theorem deriv_fallingFactorialPoly (j k : ℕ) (z : ℝ) :
    deriv (fallingFactorialPoly j k) z = fallingFactorialPoly (j + 1) k z :=
  (hasDerivAt_fallingFactorialPoly j k z).deriv

/-- The derivative of $S_j(k, t)$ with respect to $t$ is $S_{j+1}(k, t)$. -/
theorem hasDerivAt_expPowerSum (j k : ℕ) (t : ℝ) :
    HasDerivAt (expPowerSum j k) (expPowerSum (j + 1) k t) t := by
  have hfun : expPowerSum j k =
      fun x : ℝ ↦ ∑ s ∈ Finset.Icc 1 k, (s : ℝ) ^ j * Real.exp ((s : ℝ) * x) :=
    funext (expPowerSum_def j k)
  rw [hfun, expPowerSum_def]
  have hterm : ∀ s ∈ Finset.Icc 1 k,
      HasDerivAt (fun x : ℝ ↦ (s : ℝ) ^ j * Real.exp ((s : ℝ) * x))
        ((s : ℝ) ^ (j + 1) * Real.exp ((s : ℝ) * t)) t := by
    intro s _
    have hlin : HasDerivAt (fun x : ℝ ↦ (s : ℝ) * x) (s : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (s : ℝ)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp ((s : ℝ) * x))
        (Real.exp ((s : ℝ) * t) * (s : ℝ)) t :=
      hlin.exp
    refine (hexp.const_mul ((s : ℝ) ^ j)).congr_deriv ?_
    ring
  exact HasDerivAt.fun_sum hterm

/-- Derivative formula $\frac{d}{dt} S_j(k, t) = S_{j+1}(k, t)$. -/
theorem deriv_expPowerSum (j k : ℕ) (t : ℝ) :
    deriv (expPowerSum j k) t = expPowerSum (j + 1) k t :=
  (hasDerivAt_expPowerSum j k t).deriv

/-! ### Generating functions and exponential integrability -/

/-- Probability generating function of `poissonOrderMeasure k r` written in terms of $F_0(k, z)$:
$G(z, k, r) = e^{-k r} e^{r F_0(k, z)}$. -/
theorem pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly (k : ℕ) (r : ℝ≥0) (z : ℝ) :
    TauCeti.Probability.pgf id (poissonOrderMeasure k r) z =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k z) := by
  rw [pgf_poissonOrderMeasure, fallingFactorialPoly_zero, Finset.sum_sub_distrib]
  have hones : ∑ _ ∈ Finset.Icc 1 k, (1 : ℝ) = (k : ℝ) := by
    have hcard : (Finset.Icc 1 k).card = k := by simp only [Nat.card_Icc]; omega
    simp [hcard]
  rw [hones, ← Real.exp_add]
  congr 1
  ring

/-- Moment generating function of the real cast of `poissonOrderMeasure k r` written in terms of
$S_0(k, t)$: $M(t, k, r) = e^{-k r} e^{r S_0(k, t)}$. -/
theorem mgf_poissonOrderMeasure_eq_exp_expPowerSum (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k t) := by
  rw [mgf_id_map_natCast_poissonOrderMeasure, expPowerSum_zero, Finset.sum_sub_distrib]
  have hones : ∑ _ ∈ Finset.Icc 1 k, (1 : ℝ) = (k : ℝ) := by
    have hcard : (Finset.Icc 1 k).card = k := by simp only [Nat.card_Icc]; omega
    simp [hcard]
  rw [hones, ← Real.exp_add]
  congr 1
  ring

/-- The exponential function $n \mapsto e^{t n}$ is integrable under `poissonOrderMeasure k r`
for every $t \in \mathbb{R}$. -/
theorem integrable_exp_mul_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (poissonOrderMeasure k r) := by
  have hmgf :
      mgf (fun n : ℕ ↦ (n : ℝ)) (poissonOrderMeasure k r) t =
        mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t := by
    rw [mgf_id_map Measurable.of_discrete.aemeasurable]
  have hpos : 0 < mgf (fun n : ℕ ↦ (n : ℝ)) (poissonOrderMeasure k r) t := by
    rw [hmgf, mgf_poissonOrderMeasure_eq_exp_expPowerSum]
    positivity
  exact (mgf_pos_iff (X := fun n : ℕ ↦ (n : ℝ)) (μ := poissonOrderMeasure k r) (t := t)).mp hpos

/-- The exponential function $x \mapsto e^{t x}$ is integrable under the real-cast pushforward
`(poissonOrderMeasure k r).map Nat.cast` for every $t \in \mathbb{R}$. -/
theorem integrable_exp_mul_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x))
      ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) := by
  have hpos : 0 < mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t := by
    rw [mgf_poissonOrderMeasure_eq_exp_expPowerSum]
    positivity
  exact (mgf_pos_iff (X := (id : ℝ → ℝ))
    (μ := (poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) (t := t)).mp hpos

/-- Every real $t$ belongs to the exponential integrability set of `poissonOrderMeasure k r`. -/
theorem integrableExpSet_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    integrableExpSet (fun n : ℕ ↦ (n : ℝ)) (poissonOrderMeasure k r) = Set.univ := by
  ext t
  simp [integrableExpSet, integrable_exp_mul_poissonOrderMeasure]

/-- Every real $t$ belongs to the exponential integrability set of the real-cast pushforward
`(poissonOrderMeasure k r).map Nat.cast`. -/
theorem integrableExpSet_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    integrableExpSet id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  ext t
  simp [integrableExpSet, integrable_exp_mul_map_natCast_poissonOrderMeasure]

/-- Every polynomial power $n \mapsto (n : \mathbb{R})^m$ is integrable under
`poissonOrderMeasure k r`. -/
theorem integrable_pow_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (m : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ m) (poissonOrderMeasure k r) := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet (fun n : ℕ ↦ (n : ℝ))
      (poissonOrderMeasure k r)) := by
    rw [integrableExpSet_poissonOrderMeasure, interior_univ]
    trivial
  exact integrable_pow_of_zero_mem_interior_integrableExpSet hmem m

/-- Every falling factorial $n \mapsto n_{(m)}$ is integrable under `poissonOrderMeasure k r`. -/
theorem integrable_descFactorial_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (m : ℕ) :
    Integrable (fun n : ℕ ↦ (n.descFactorial m : ℝ)) (poissonOrderMeasure k r) :=
  TauCeti.Probability.integrable_descFactorial_of_integrable_pow_natCast
    (integrable_pow_poissonOrderMeasure k r m)

/-! ### Explicit derivatives of orders $1$ to $4$ for $G$ and $M$ -/

private lemma hasDerivAt_exp_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r : ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ c * Real.exp (r * f 0 y))
      (c * Real.exp (r * f 0 x) * (r * f 1 x)) x := by
  have h1 : HasDerivAt (fun y ↦ r * f 0 y) (r * f 1 x) x :=
    (hf 0 x).const_mul r
  have h2 : HasDerivAt (fun y ↦ Real.exp (r * f 0 y))
      (Real.exp (r * f 0 x) * (r * f 1 x)) x :=
    h1.exp
  refine (h2.const_mul c).congr_deriv ?_
  ring

private lemma hasDerivAt_exp_ladder_mul {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) {p : ℝ → ℝ} {p' : ℝ} (c r x : ℝ)
    (hp : HasDerivAt p p' x) :
    HasDerivAt (fun y ↦ c * Real.exp (r * f 0 y) * p y)
      (c * Real.exp (r * f 0 x) * (r * f 1 x * p x + p')) x := by
  have hexp := hasDerivAt_exp_ladder hf c r x
  refine (hexp.mul hp).congr_deriv ?_
  ring

private lemma deriv_exp_ladder_one {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r x : ℝ) :
    deriv (fun y ↦ c * Real.exp (r * f 0 y)) x =
      c * Real.exp (r * f 0 x) * (f 1 x * r) := by
  have h := hasDerivAt_exp_ladder hf c r x
  rw [h.deriv]
  ring

private lemma iteratedDeriv_two_exp_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r x : ℝ) :
    iteratedDeriv 2 (fun y ↦ c * Real.exp (r * f 0 y)) x =
      c * Real.exp (r * f 0 x) * (f 1 x ^ 2 * r ^ 2 + f 2 x * r) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun y ↦ c * Real.exp (r * f 0 y)) =
      fun y ↦ c * Real.exp (r * f 0 y) * (f 1 y * r) :=
    funext fun y ↦ deriv_exp_ladder_one hf c r y
  rw [hfn]
  have hp : HasDerivAt (fun y ↦ f 1 y * r) (f 2 x * r) x := (hf 1 x).mul_const r
  rw [(hasDerivAt_exp_ladder_mul hf c r x hp).deriv]
  ring

private lemma iteratedDeriv_three_exp_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r x : ℝ) :
    iteratedDeriv 3 (fun y ↦ c * Real.exp (r * f 0 y)) x =
      c * Real.exp (r * f 0 x) *
        (f 1 x ^ 3 * r ^ 3 + 3 * f 1 x * f 2 x * r ^ 2 + f 3 x * r) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 2 (fun y ↦ c * Real.exp (r * f 0 y)) =
      fun y ↦ c * Real.exp (r * f 0 y) * (f 1 y ^ 2 * r ^ 2 + f 2 y * r) :=
    funext fun y ↦ iteratedDeriv_two_exp_ladder hf c r y
  rw [hfn]
  have hp1 : HasDerivAt (fun y ↦ f 1 y ^ 2 * r ^ 2)
      ((2 * f 1 x ^ (2 - 1) * f 2 x) * r ^ 2) x :=
    ((hf 1 x).pow 2).mul_const (r ^ 2)
  have hp2 : HasDerivAt (fun y ↦ f 2 y * r) (f 3 x * r) x := (hf 2 x).mul_const r
  rw [(hasDerivAt_exp_ladder_mul hf c r x (hp1.fun_add hp2)).deriv]
  ring

private lemma iteratedDeriv_four_exp_ladder {f : ℕ → ℝ → ℝ}
    (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (c r x : ℝ) :
    iteratedDeriv 4 (fun y ↦ c * Real.exp (r * f 0 y)) x =
      c * Real.exp (r * f 0 x) *
        (f 1 x ^ 4 * r ^ 4 + 6 * f 1 x ^ 2 * f 2 x * r ^ 3 +
          (4 * f 1 x * f 3 x + 3 * f 2 x ^ 2) * r ^ 2 + f 4 x * r) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 3 (fun y ↦ c * Real.exp (r * f 0 y)) =
      fun y ↦ c * Real.exp (r * f 0 y) *
        (f 1 y ^ 3 * r ^ 3 + 3 * f 1 y * f 2 y * r ^ 2 + f 3 y * r) :=
    funext fun y ↦ iteratedDeriv_three_exp_ladder hf c r y
  rw [hfn]
  have hp1 : HasDerivAt (fun y ↦ f 1 y ^ 3 * r ^ 3)
      ((3 * f 1 x ^ (3 - 1) * f 2 x) * r ^ 3) x :=
    ((hf 1 x).pow 3).mul_const (r ^ 3)
  have hp2 : HasDerivAt (fun y ↦ 3 * f 1 y * f 2 y * r ^ 2)
      (((3 * f 2 x) * f 2 x + (3 * f 1 x) * f 3 x) * r ^ 2) x :=
    (((hf 1 x).const_mul 3).mul (hf 2 x)).mul_const (r ^ 2)
  have hp3 : HasDerivAt (fun y ↦ f 3 y * r) (f 4 x * r) x := (hf 3 x).mul_const r
  rw [(hasDerivAt_exp_ladder_mul hf c r x ((hp1.fun_add hp2).fun_add hp3)).deriv]
  ring

/-- First derivative of the PGF of `poissonOrderMeasure k r`:
$\frac{dG}{dz} = e^{-k r} e^{r F_0(k, z)} F_1(k, z) r$. -/
theorem deriv_pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (z : ℝ) :
    deriv (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) z =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k z) *
        (fallingFactorialPoly 1 k z * (r : ℝ)) := by
  have hfun : TauCeti.Probability.pgf id (poissonOrderMeasure k r) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k y) :=
    funext (pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly k r)
  rw [hfun]
  exact deriv_exp_ladder_one (fun j y ↦ hasDerivAt_fallingFactorialPoly j k y) _ _ z

/-- Second derivative of the PGF of `poissonOrderMeasure k r`:
$\frac{d^2 G}{dz^2} = e^{-k r} e^{r F_0} (F_1^2 r^2 + F_2 r)$. -/
theorem iteratedDeriv_two_pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (z : ℝ) :
    iteratedDeriv 2 (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) z =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k z) *
        (fallingFactorialPoly 1 k z ^ 2 * (r : ℝ) ^ 2 +
          fallingFactorialPoly 2 k z * (r : ℝ)) := by
  have hfun : TauCeti.Probability.pgf id (poissonOrderMeasure k r) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k y) :=
    funext (pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly k r)
  rw [hfun]
  exact iteratedDeriv_two_exp_ladder (fun j y ↦ hasDerivAt_fallingFactorialPoly j k y) _ _ z

/-- Third derivative of the PGF of `poissonOrderMeasure k r`:
$\frac{d^3 G}{dz^3} = e^{-k r} e^{r F_0} (F_1^3 r^3 + 3 F_1 F_2 r^2 + F_3 r)$. -/
theorem iteratedDeriv_three_pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (z : ℝ) :
    iteratedDeriv 3 (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) z =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k z) *
        (fallingFactorialPoly 1 k z ^ 3 * (r : ℝ) ^ 3 +
          3 * fallingFactorialPoly 1 k z * fallingFactorialPoly 2 k z * (r : ℝ) ^ 2 +
          fallingFactorialPoly 3 k z * (r : ℝ)) := by
  have hfun : TauCeti.Probability.pgf id (poissonOrderMeasure k r) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k y) :=
    funext (pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly k r)
  rw [hfun]
  exact iteratedDeriv_three_exp_ladder (fun j y ↦ hasDerivAt_fallingFactorialPoly j k y) _ _ z

/-- Fourth derivative of the PGF of `poissonOrderMeasure k r`:
$\frac{d^4 G}{dz^4} = e^{-k r} e^{r F_0} (F_1^4 r^4 + 6 F_1^2 F_2 r^3 +
(4 F_1 F_3 + 3 F_2^2) r^2 + F_4 r)$. -/
theorem iteratedDeriv_four_pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (z : ℝ) :
    iteratedDeriv 4 (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) z =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k z) *
        (fallingFactorialPoly 1 k z ^ 4 * (r : ℝ) ^ 4 +
          6 * fallingFactorialPoly 1 k z ^ 2 * fallingFactorialPoly 2 k z * (r : ℝ) ^ 3 +
          (4 * fallingFactorialPoly 1 k z * fallingFactorialPoly 3 k z +
            3 * fallingFactorialPoly 2 k z ^ 2) * (r : ℝ) ^ 2 +
          fallingFactorialPoly 4 k z * (r : ℝ)) := by
  have hfun : TauCeti.Probability.pgf id (poissonOrderMeasure k r) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * fallingFactorialPoly 0 k y) :=
    funext (pgf_poissonOrderMeasure_eq_exp_fallingFactorialPoly k r)
  rw [hfun]
  exact iteratedDeriv_four_exp_ladder (fun j y ↦ hasDerivAt_fallingFactorialPoly j k y) _ _ z

/-- First derivative of the MGF of `poissonOrderMeasure k r`:
$\frac{dM}{dt} = e^{-k r} e^{r S_0(k, t)} S_1(k, t) r$. -/
theorem deriv_mgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    deriv (mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) t =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k t) *
        (expPowerSum 1 k t * (r : ℝ)) := by
  have hfun : mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k y) :=
    funext (mgf_poissonOrderMeasure_eq_exp_expPowerSum k r)
  rw [hfun]
  exact deriv_exp_ladder_one (fun j y ↦ hasDerivAt_expPowerSum j k y) _ _ t

/-- Second derivative of the MGF of `poissonOrderMeasure k r`:
$\frac{d^2 M}{dt^2} = e^{-k r} e^{r S_0} (S_1^2 r^2 + S_2 r)$. -/
theorem iteratedDeriv_two_mgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    iteratedDeriv 2 (mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) t =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k t) *
        (expPowerSum 1 k t ^ 2 * (r : ℝ) ^ 2 + expPowerSum 2 k t * (r : ℝ)) := by
  have hfun : mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k y) :=
    funext (mgf_poissonOrderMeasure_eq_exp_expPowerSum k r)
  rw [hfun]
  exact iteratedDeriv_two_exp_ladder (fun j y ↦ hasDerivAt_expPowerSum j k y) _ _ t

/-- Third derivative of the MGF of `poissonOrderMeasure k r`:
$\frac{d^3 M}{dt^3} = e^{-k r} e^{r S_0} (S_1^3 r^3 + 3 S_1 S_2 r^2 + S_3 r)$. -/
theorem iteratedDeriv_three_mgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    iteratedDeriv 3 (mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) t =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k t) *
        (expPowerSum 1 k t ^ 3 * (r : ℝ) ^ 3 +
          3 * expPowerSum 1 k t * expPowerSum 2 k t * (r : ℝ) ^ 2 +
          expPowerSum 3 k t * (r : ℝ)) := by
  have hfun : mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k y) :=
    funext (mgf_poissonOrderMeasure_eq_exp_expPowerSum k r)
  rw [hfun]
  exact iteratedDeriv_three_exp_ladder (fun j y ↦ hasDerivAt_expPowerSum j k y) _ _ t

/-- Fourth derivative of the MGF of `poissonOrderMeasure k r`:
$\frac{d^4 M}{dt^4} = e^{-k r} e^{r S_0} (S_1^4 r^4 + 6 S_1^2 S_2 r^3 +
(4 S_1 S_3 + 3 S_2^2) r^2 + S_4 r)$. -/
theorem iteratedDeriv_four_mgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    iteratedDeriv 4 (mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ))) t =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k t) *
        (expPowerSum 1 k t ^ 4 * (r : ℝ) ^ 4 +
          6 * expPowerSum 1 k t ^ 2 * expPowerSum 2 k t * (r : ℝ) ^ 3 +
          (4 * expPowerSum 1 k t * expPowerSum 3 k t +
            3 * expPowerSum 2 k t ^ 2) * (r : ℝ) ^ 2 +
          expPowerSum 4 k t * (r : ℝ)) := by
  have hfun : mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) =
      fun y ↦ Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * expPowerSum 0 k y) :=
    funext (mgf_poissonOrderMeasure_eq_exp_expPowerSum k r)
  rw [hfun]
  exact iteratedDeriv_four_exp_ladder (fun j y ↦ hasDerivAt_expPowerSum j k y) _ _ t

/-! ### Standard Poisson ($k = 1$) PMF, factorial moments, and Touchard raw moments -/

/-- For $k = 1$, the PMF of `poissonOrderMeasure 1 r` simplifies to the standard Poisson PMF
$e^{-r} r^n / n!$. -/
theorem poissonOrderMeasure_one_pmf (r : ℝ≥0) (n : ℕ) :
    (poissonOrderMeasure 1 r).real {n} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) := by
  rw [poissonOrderMeasure_one, poissonMeasure_real_singleton]

/-- Mean of the standard Poisson distribution `Po(ℝ, r)` equals `r`. -/
theorem poissonMeasure_mean (r : ℝ≥0) :
    moment id 1 Po(ℝ, r) = (r : ℝ) := by
  rw [moment_id_map_cast_poissonMeasure]
  simp [Finset.sum_range_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]

/-- Variance of the standard Poisson distribution `Po(ℝ, r)` equals `r`. -/
theorem poissonMeasure_variance (r : ℝ≥0) :
    variance id Po(ℝ, r) = (r : ℝ) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 Po(ℝ, r) :=
    TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
  rw [variance_eq_factorialMoment_two_add_sub_sq hmem,
    factorialMoment_id_map_cast_poissonMeasure, poissonMeasure_mean]
  ring

/-- The $n$-th factorial moment of the standard Poisson distribution `Po(ℝ, r)` equals $r^n$. -/
theorem poissonMeasure_factorialMoment (r : ℝ≥0) (n : ℕ) :
    factorialMoment id n Po(ℝ, r) = (r : ℝ) ^ n :=
  factorialMoment_id_map_cast_poissonMeasure r n

/-- Zeroth raw moment of the standard Poisson distribution `Po(ℝ, r)` equals $1$. -/
theorem poissonMeasure_moment_zero (r : ℝ≥0) :
    moment id 0 Po(ℝ, r) = 1 := by
  simp

/-- Touchard polynomial formula for the $n$-th raw moment of the standard Poisson distribution
`Po(ℝ, r)`: for $n \ge 1$, $M_n = \sum_{j=1}^n {n \brace j} r^j$. -/
theorem poissonMeasure_moment_eq_sum_stirlingSecond (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    moment id n Po(ℝ, r) =
      ∑ j ∈ Finset.Icc 1 n, (Nat.stirlingSecond n j : ℝ) * (r : ℝ) ^ j := by
  rw [moment_id_map_cast_poissonMeasure, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  have h0 : Nat.stirlingSecond n 0 = 0 := by
    cases n with
    | zero => omega
    | succ m => exact Nat.stirlingSecond_succ_zero m
  rw [h0, Nat.cast_zero, zero_mul, zero_add]
  rfl

/-- First raw moment of `Po(ℝ, r)`: $M_1 = r$. -/
theorem poissonMeasure_moment_one (r : ℝ≥0) :
    moment id 1 Po(ℝ, r) = (r : ℝ) :=
  poissonMeasure_mean r

/-- Second raw moment of `Po(ℝ, r)`: $M_2 = r^2 + r$. -/
theorem poissonMeasure_moment_two (r : ℝ≥0) :
    moment id 2 Po(ℝ, r) = (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [moment_id_map_cast_poissonMeasure]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.stirlingSecond]
  ring

/-- Third raw moment of `Po(ℝ, r)`: $M_3 = r^3 + 3 r^2 + r$. -/
theorem poissonMeasure_moment_three (r : ℝ≥0) :
    moment id 3 Po(ℝ, r) = (r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [moment_id_map_cast_poissonMeasure]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.stirlingSecond]
  ring

/-- Fourth raw moment of `Po(ℝ, r)`: $M_4 = r^4 + 6 r^3 + 7 r^2 + r$. -/
theorem poissonMeasure_moment_four (r : ℝ≥0) :
    moment id 4 Po(ℝ, r) =
      (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [moment_id_map_cast_poissonMeasure]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.stirlingSecond]
  ring

/-- Fifth raw moment of `Po(ℝ, r)`: $M_5 = r^5 + 10 r^4 + 25 r^3 + 15 r^2 + r$. -/
theorem poissonMeasure_moment_five (r : ℝ≥0) :
    moment id 5 Po(ℝ, r) =
      (r : ℝ) ^ 5 + 10 * (r : ℝ) ^ 4 + 25 * (r : ℝ) ^ 3 + 15 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [moment_id_map_cast_poissonMeasure]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.stirlingSecond]
  ring

/-- Sixth raw moment of `Po(ℝ, r)`:
$M_6 = r^6 + 15 r^5 + 65 r^4 + 90 r^3 + 31 r^2 + r$. -/
theorem poissonMeasure_moment_six (r : ℝ≥0) :
    moment id 6 Po(ℝ, r) =
      (r : ℝ) ^ 6 + 15 * (r : ℝ) ^ 5 + 65 * (r : ℝ) ^ 4 + 90 * (r : ℝ) ^ 3 +
        31 * (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [moment_id_map_cast_poissonMeasure]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.stirlingSecond]
  ring

end Papers.arxiv_2312_00704

end
