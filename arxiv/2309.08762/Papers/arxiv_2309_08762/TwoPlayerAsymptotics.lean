module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_08762.TwoPlayerChain
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Equal-Capital Asymptotics of Two-Player Gambler's Ruin Moments

This module proves the general equal-capital (`A = B = a → ∞`) asymptotic limits of all binomial,
raw, central, and scaled central moments of the fair two-player gambler's ruin duration `D(a, a)`
from `arXiv:2309.08762v1`, and evaluates the exact closed forms and 20-digit decimal approximations
for the third through twentieth scaled central moments.

We introduce the continuous 1D Poisson polynomial family `P_i(x)` solving `-(1/2) P_i''(x) =
P_{i-1}(x)` with `P_i(±1) = 0` and `P_0(x) = 1`. Using a uniform second-difference Taylor bound
and the discrete Poisson comparison principle (`twoPlayer_poisson_comparison`), we prove by
induction on `i : ℕ` that `twoPlayerBinomMoment A B i` agrees with the homogeneous leading term
`((A + B) / 2)^(2i) * P_i((A - B) / (A + B))` up to `O((A + B)^(2i - 2))`. Passing to the
diagonal `A = B = a` yields the limits of all binomial, raw, central, and scaled central moments
for every `i : ℕ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_08762.twoPlayerScaledCentralMoment`: scaled `i`-th central moment
  `m_i / m_2^(i / 2)`.
* `Papers.arxiv_2309_08762.twoPlayerLimitCoeff`, `Papers.arxiv_2309_08762.twoPlayerLimitPoly`,
  `Papers.arxiv_2309_08762.twoPlayerLeadApprox`: continuous 1D Poisson polynomials and leading
  homogeneous approximation.
* `Papers.arxiv_2309_08762.twoPlayerBinomMoment_approx`: uniform `O((A + B)^(2i - 2))`
  discrete-to-continuous approximation for all `i : ℕ`.
* `Papers.arxiv_2309_08762.twoPlayerRawLimitQ`,
  `Papers.arxiv_2309_08762.twoPlayerCentralLimitQ`,
  `Papers.arxiv_2309_08762.twoPlayerScaledLimit`: exact limiting moment constants.
* `Papers.arxiv_2309_08762.tendsto_twoPlayerBinomMoment_diag_div`,
  `Papers.arxiv_2309_08762.tendsto_twoPlayerRawMoment_diag_div`,
  `Papers.arxiv_2309_08762.tendsto_twoPlayerCentralMoment_diag_div`,
  `Papers.arxiv_2309_08762.tendsto_twoPlayerScaledCentralMoment_diag`: general equal-capital
  limit theorems for all `i : ℕ`.
* `Papers.arxiv_2309_08762.twoPlayerScaledLimit_three` through
  `Papers.arxiv_2309_08762.twoPlayerScaledLimit_twenty` and matching `*_approx` bounds: exact
  closed forms and decimal verifications for `r = 3..20`, plus limiting skewness and kurtosis
  corollaries.

## Source correspondence

* `main.tex` lines 356–386 (scaled central moments, equal-capital
  two-player limits for `r = 3..20`, limiting skewness, and limiting kurtosis).

## Formalization Notes

At `r = 15` (`main.tex` line 376) and `r = 19` (`main.tex` line 379), the 20-significant-digit
decimals printed by Maple (`434668787296.09441079` and `39273259761289810.763`) exhibit ~`1.20` ULP
and ~`0.51` ULP last-digit rounding drift relative to the exact values
`434668787296.0944108020...` and `39273259761289810.762489...`; both the sharp half-ULP bounds for
the correctly rounded 20-digit strings (`*_true_approx`) and the `> 0.5`-ULP lower bounds on the
printed strings (`erratum_twoPlayerScaledLimit_*_printed_gt_half_ulp`) are proved here.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2309_08762

section ScaledCentralMoment

/-- Scaled `i`-th central moment `m_i(D(A, B)) / m_2(D(A, B))^(i / 2)` for the two-player fair
gambler's ruin duration. -/
noncomputable def twoPlayerScaledCentralMoment (A B i : ℕ) : ℝ :=
  twoPlayerCentralMoment A B i / (twoPlayerCentralMoment A B 2) ^ ((i : ℝ) / 2)

/-- Definitional unfolding of `twoPlayerScaledCentralMoment`. -/
theorem twoPlayerScaledCentralMoment_def (A B i : ℕ) :
    twoPlayerScaledCentralMoment A B i =
      twoPlayerCentralMoment A B i / (twoPlayerCentralMoment A B 2) ^ ((i : ℝ) / 2) := (rfl)

private lemma twoPlayerBinomMoment_one_eq (A B : ℕ) :
    twoPlayerBinomMoment A B 1 = (A : ℝ) * B := by
  symm
  refine twoPlayerBinomMoment_unique (i := 1) one_pos (g := fun a b ↦ (a : ℝ) * b) ?_ ?_ A B
  · intro a b hab; rcases hab with rfl | rfl <;> simp
  · intro a b ha hb
    simp only [Nat.sub_self, twoPlayerBinomMoment_zero]
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 1 ≤ a)]
    push_cast; ring

private lemma twoPlayerRawMoment_one_eq (A B : ℕ) :
    twoPlayerRawMoment A B 1 = (A : ℝ) * B := by
  rw [twoPlayerRawMoment_eq_stirling, Finset.sum_range_succ, Finset.sum_range_one]
  simp [twoPlayerBinomMoment_one_eq, Nat.stirlingSecond_self]

end ScaledCentralMoment

section ContinuousPoissonPoly

private def twoPlayerLimitConst : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      -∑ j : Fin (n + 1),
        ((-2 : ℚ) ^ (n + 1 - j.1) / ((2 * (n + 1 - j.1)).factorial : ℚ)) *
          twoPlayerLimitConst j.1

private lemma twoPlayerLimitConst_succ (n : ℕ) :
    twoPlayerLimitConst (n + 1) =
      -∑ j ∈ Finset.range (n + 1),
        ((-2 : ℚ) ^ (n + 1 - j) / ((2 * (n + 1 - j)).factorial : ℚ)) *
          twoPlayerLimitConst j := by
  rw [twoPlayerLimitConst, Fin.sum_univ_eq_sum_range (fun j ↦
    ((-2 : ℚ) ^ (n + 1 - j) / ((2 * (n + 1 - j)).factorial : ℚ)) * twoPlayerLimitConst j)]

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ m ∈ Finset.range n, f (m + 1) := by
  induction n with
  | zero => rw [Finset.Icc_eq_empty (by omega)]; simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]

/-- Rational coefficient of `x^(2k)` in the `i`-th continuous 1D Poisson polynomial `P_i(x)`
solving `-(1/2) P_i''(x) = P_{i-1}(x)` with `P_i(±1) = 0` and `P_0(x) = 1`. -/
def twoPlayerLimitCoeff (i k : ℕ) : ℚ :=
  if k ≤ i then ((-2 : ℚ) ^ k / ((2 * k).factorial : ℚ)) * twoPlayerLimitConst (i - k) else 0

private lemma twoPlayerLimitCoeff_zero_right (i : ℕ) :
    twoPlayerLimitCoeff i 0 = twoPlayerLimitConst i := by
  simp [twoPlayerLimitCoeff]

/-- Zeroth-level coefficients of the continuous 1D Poisson polynomial family: `P_0(x) = 1`. -/
theorem twoPlayerLimitCoeff_zero (k : ℕ) :
    twoPlayerLimitCoeff 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [twoPlayerLimitCoeff, twoPlayerLimitConst]

/-- Coefficients of `x^(2k)` vanish beyond degree `2i`. -/
theorem twoPlayerLimitCoeff_eq_zero_of_lt {i k : ℕ} (h : i < k) :
    twoPlayerLimitCoeff i k = 0 := by
  simp [twoPlayerLimitCoeff, Nat.not_le.mpr h]

/-- Recursive formula for positive-index coefficients `c(i + 1, k + 1)` of `P_{i+1}`. -/
theorem twoPlayerLimitCoeff_succ_succ (i k : ℕ) :
    twoPlayerLimitCoeff (i + 1) (k + 1) =
      (-2 : ℚ) * twoPlayerLimitCoeff i k /
        (((2 * k + 1 : ℕ) : ℚ) * ((2 * k + 2 : ℕ) : ℚ)) := by
  by_cases hk : k ≤ i
  · have hk1 : k + 1 ≤ i + 1 := by omega
    simp only [twoPlayerLimitCoeff, hk, hk1, ↓reduceIte, Nat.add_sub_add_right]
    have hfac : ((2 * (k + 1)).factorial : ℚ) =
        (((2 * k + 2 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) * ((2 * k).factorial : ℚ) := by
      have h : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
          mul_assoc]
      exact_mod_cast h
    have hne1 : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : ((2 * k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hnef : ((2 * k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
    rw [pow_succ', hfac]; field_simp
  · simp [twoPlayerLimitCoeff, hk]

/-- Constant-term formula ensuring `P_{i+1}(±1) = 0`:
`c(i + 1, 0) = -∑_{k=1}^{i+1} c(i + 1, k)`. -/
theorem twoPlayerLimitCoeff_succ_zero (i : ℕ) :
    twoPlayerLimitCoeff (i + 1) 0 =
      -∑ k ∈ Finset.Icc 1 (i + 1), twoPlayerLimitCoeff (i + 1) k := by
  rw [twoPlayerLimitCoeff_zero_right, twoPlayerLimitConst_succ, sum_Icc_one_eq_sum_range]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [twoPlayerLimitCoeff, (by omega : m + 1 ≤ i + 1), ↓reduceIte]
  rw [show i + 1 - (i + 1 - 1 - m) = m + 1 by omega,
    show i + 1 - 1 - m = i + 1 - (m + 1) by omega]

/-- The `i`-th continuous 1D Poisson polynomial `P_i(x) = ∑_{k=0}^i c(i, k) x^(2k)`. -/
noncomputable def twoPlayerLimitPoly (i : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (i + 1), (twoPlayerLimitCoeff i k : ℝ) * x ^ (2 * k)

/-- Definitional unfolding of `twoPlayerLimitPoly`. -/
theorem twoPlayerLimitPoly_def (i : ℕ) (x : ℝ) :
    twoPlayerLimitPoly i x =
      ∑ k ∈ Finset.range (i + 1), (twoPlayerLimitCoeff i k : ℝ) * x ^ (2 * k) := (rfl)

/-- Zeroth continuous 1D Poisson polynomial is identically `1`. -/
@[simp, grind =]
theorem twoPlayerLimitPoly_zero (x : ℝ) : twoPlayerLimitPoly 0 x = 1 := by
  simp [twoPlayerLimitPoly_def, twoPlayerLimitCoeff_zero]

/-- Each continuous 1D Poisson polynomial `P_i` is an even function. -/
theorem twoPlayerLimitPoly_neg (i : ℕ) (x : ℝ) :
    twoPlayerLimitPoly i (-x) = twoPlayerLimitPoly i x := by
  rw [twoPlayerLimitPoly_def, twoPlayerLimitPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul, neg_sq, ← pow_mul]

/-- Value of `P_i` at `0` equals its constant coefficient `c(i, 0)`. -/
@[simp, grind =]
theorem twoPlayerLimitPoly_at_zero (i : ℕ) :
    twoPlayerLimitPoly i 0 = (twoPlayerLimitCoeff i 0 : ℝ) := by
  rw [twoPlayerLimitPoly_def, Finset.sum_range_succ']; simp

/-- Boundary condition `P_i(1) = 0` for all `i > 0`. -/
theorem twoPlayerLimitPoly_one_eq_zero {i : ℕ} (hi : 0 < i) :
    twoPlayerLimitPoly i 1 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [twoPlayerLimitPoly_def, Finset.sum_range_succ']
  simp only [one_pow, mul_one, twoPlayerLimitCoeff_succ_zero, Rat.cast_neg, Rat.cast_sum,
    sum_Icc_one_eq_sum_range, add_neg_cancel]

/-- Boundary condition `P_i(-1) = 0` for all `i > 0`. -/
theorem twoPlayerLimitPoly_neg_one_eq_zero {i : ℕ} (hi : 0 < i) :
    twoPlayerLimitPoly i (-1) = 0 := by
  rw [twoPlayerLimitPoly_neg, twoPlayerLimitPoly_one_eq_zero hi]

end ContinuousPoissonPoly

section DiscreteApproximation

private lemma even_pow_second_diff_bound (k : ℕ) {x h : ℝ} (hx : |x| ≤ 1) (hh : |h| ≤ 1) :
    |(x + h) ^ (2 * k) + (x - h) ^ (2 * k) - 2 * x ^ (2 * k) -
      (((2 * k) * (2 * k - 1) : ℕ) : ℝ) * x ^ (2 * k - 2) * h ^ 2| ≤
        2 * (2 : ℝ) ^ (2 * k) * h ^ 4 := by
  match k with
  | 0 =>
      rw [show (x + h) ^ (2 * 0) + (x - h) ^ (2 * 0) - 2 * x ^ (2 * 0) -
          (((2 * 0) * (2 * 0 - 1) : ℕ) : ℝ) * x ^ (2 * 0 - 2) * h ^ 2 = 0 by norm_num, abs_zero]
      positivity
  | 1 =>
      rw [show (x + h) ^ (2 * 1) + (x - h) ^ (2 * 1) - 2 * x ^ (2 * 1) -
          (((2 * 1) * (2 * 1 - 1) : ℕ) : ℝ) * x ^ (2 * 1 - 2) * h ^ 2 = 0 by norm_num; ring,
        abs_zero]
      positivity
  | k' + 2 =>
      set n : ℕ := 2 * (k' + 2)
      let f : ℕ → ℝ := fun m ↦ (1 + (-1 : ℝ) ^ m) * h ^ m * x ^ (n - m) * (n.choose m : ℝ)
      have hadd : (x + h) ^ n + (x - h) ^ n = ∑ m ∈ Finset.range (n + 1), f m := by
        rw [show x + h = h + x by ring, show x - h = -h + x by ring, add_pow, add_pow,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by
          dsimp only [f]; rw [neg_eq_neg_one_mul, mul_pow]; ring
      have hsplit : ∑ m ∈ Finset.range (n + 1), f m =
          (∑ m ∈ Finset.range (2 * k' + 1), f (m + 4)) + f 3 + f 2 + f 1 + f 0 := by
        rw [show n + 1 = 2 * k' + 1 + 1 + 1 + 1 + 1 by omega]
        simp only [Finset.sum_range_succ']
      have hch2R : (2 : ℝ) * (n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        have hch2 : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left ⟨k' + 2, by omega⟩ _)
        exact_mod_cast hch2
      have hf2 : f 2 = ((n * (n - 1) : ℕ) : ℝ) * x ^ (n - 2) * h ^ 2 := by
        dsimp only [f]
        calc
          (1 + (-1 : ℝ) ^ 2) * h ^ 2 * x ^ (n - 2) * (n.choose 2 : ℝ)
              = (2 * (n.choose 2 : ℝ)) * x ^ (n - 2) * h ^ 2 := by ring
          _ = ((n * (n - 1) : ℕ) : ℝ) * x ^ (n - 2) * h ^ 2 := by rw [hch2R]
      rw [show (x + h) ^ n + (x - h) ^ n - 2 * x ^ n -
          ((n * (n - 1) : ℕ) : ℝ) * x ^ (n - 2) * h ^ 2 =
            ∑ m ∈ Finset.range (2 * k' + 1), f (m + 4) by
        rw [hadd, hsplit, show f 0 = 2 * x ^ n by dsimp only [f]; norm_num,
          show f 1 = 0 by dsimp only [f]; norm_num, hf2,
          show f 3 = 0 by dsimp only [f]; norm_num]; ring]
      have hterm : ∀ m ∈ Finset.range (2 * k' + 1),
          |f (m + 4)| ≤ 2 * (n.choose (m + 4) : ℝ) * h ^ 4 := fun m _ ↦ by
        dsimp only [f]
        have h1 : |1 + (-1 : ℝ) ^ (m + 4)| ≤ 2 :=
          (abs_add_le _ _).trans (by simp; norm_num)
        have h2 : |h ^ (m + 4)| ≤ h ^ 4 := by
          rw [abs_pow, pow_add]
          have h4 : |h| ^ 4 = h ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
          calc |h| ^ m * |h| ^ 4 ≤ 1 * |h| ^ 4 :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg h) hh) (by positivity)
            _ = h ^ 4 := by rw [one_mul, h4]
        have h3 : |x ^ (n - (m + 4))| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
        have h4 : |(n.choose (m + 4) : ℝ)| = (n.choose (m + 4) : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, abs_mul, abs_mul, h4]
        have h123 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
          (abs_nonneg _) (by positivity)
        have := mul_le_mul_of_nonneg_right h123 (Nat.cast_nonneg (α := ℝ) (n.choose (m + 4)))
        linarith
      have hsum_le : ∑ m ∈ Finset.range (2 * k' + 1), (n.choose (m + 4) : ℝ) ≤ (2 : ℝ) ^ n := by
        have hshift : ∑ m ∈ Finset.range (2 * k' + 1), n.choose (m + 4) =
            ∑ m ∈ Finset.Ico 4 (n + 1), n.choose m := by
          rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 4 = 2 * k' + 1 by dsimp only [n]; omega]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
        have hnat : ∑ m ∈ Finset.range (2 * k' + 1), n.choose (m + 4) ≤ 2 ^ n := by
          rw [hshift, ← Nat.sum_range_choose n]
          exact Finset.sum_le_sum_of_subset fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
        exact_mod_cast hnat
      calc
        |∑ m ∈ Finset.range (2 * k' + 1), f (m + 4)|
            ≤ ∑ m ∈ Finset.range (2 * k' + 1), |f (m + 4)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range (2 * k' + 1), (2 * (n.choose (m + 4) : ℝ) * h ^ 4) :=
            Finset.sum_le_sum hterm
        _ = 2 * (∑ m ∈ Finset.range (2 * k' + 1), (n.choose (m + 4) : ℝ)) * h ^ 4 := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ 2 * (2 : ℝ) ^ n * h ^ 4 := by
            have hnn : 0 ≤ h ^ 4 := by positivity
            nlinarith

private lemma twoPlayerLimitPoly_laplacian_bound (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, |x| ≤ 1 → |h| ≤ 1 →
      |(twoPlayerLimitPoly (i + 1) x -
          (1 / 2 : ℝ) * (twoPlayerLimitPoly (i + 1) (x + h) +
            twoPlayerLimitPoly (i + 1) (x - h))) -
          h ^ 2 * twoPlayerLimitPoly i x| ≤ C * h ^ 4 := by
  refine ⟨∑ k ∈ Finset.range (i + 2), |(twoPlayerLimitCoeff (i + 1) k : ℝ)| * (2 : ℝ) ^ (2 * k),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun x h hx hh ↦ ?_⟩
  have hmain : h ^ 2 * twoPlayerLimitPoly i x =
      ∑ k ∈ Finset.range (i + 2),
        (-(1 / 2 : ℝ)) * (twoPlayerLimitCoeff (i + 1) k : ℝ) *
          (((2 * k) * (2 * k - 1) : ℕ) : ℝ) * x ^ (2 * k - 2) * h ^ 2 := by
    rw [Finset.sum_range_succ', twoPlayerLimitPoly_def, Finset.mul_sum]
    simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [twoPlayerLimitCoeff_succ_succ,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    push_cast
    have hne1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  rw [show (twoPlayerLimitPoly (i + 1) x -
        (1 / 2 : ℝ) * (twoPlayerLimitPoly (i + 1) (x + h) +
          twoPlayerLimitPoly (i + 1) (x - h))) -
        h ^ 2 * twoPlayerLimitPoly i x =
      ∑ k ∈ Finset.range (i + 2),
        (-(1 / 2 : ℝ)) * (twoPlayerLimitCoeff (i + 1) k : ℝ) *
          ((x + h) ^ (2 * k) + (x - h) ^ (2 * k) - 2 * x ^ (2 * k) -
            (((2 * k) * (2 * k - 1) : ℕ) : ℝ) * x ^ (2 * k - 2) * h ^ 2) by
    rw [hmain, twoPlayerLimitPoly_def, twoPlayerLimitPoly_def, twoPlayerLimitPoly_def,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  calc
    |∑ k ∈ Finset.range (i + 2), _|
      ≤ ∑ k ∈ Finset.range (i + 2),
          |(-(1 / 2 : ℝ)) * (twoPlayerLimitCoeff (i + 1) k : ℝ) *
            ((x + h) ^ (2 * k) + (x - h) ^ (2 * k) - 2 * x ^ (2 * k) -
              (((2 * k) * (2 * k - 1) : ℕ) : ℝ) * x ^ (2 * k - 2) * h ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (i + 2),
          |(twoPlayerLimitCoeff (i + 1) k : ℝ)| * (2 : ℝ) ^ (2 * k) * h ^ 4 :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul, show |(-(1 / 2 : ℝ))| = 1 / 2 by norm_num]
            have := mul_le_mul_of_nonneg_left (even_pow_second_diff_bound k hx hh)
              (by positivity : 0 ≤ (1 / 2 : ℝ) * |(twoPlayerLimitCoeff (i + 1) k : ℝ)|)
            linarith
    _ = _ := by rw [Finset.sum_mul]

private lemma twoPlayerLimitPoly_avg_bound (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, |x| ≤ 1 → |h| ≤ 1 →
      |(1 / 2 : ℝ) * (twoPlayerLimitPoly i (x + h) + twoPlayerLimitPoly i (x - h)) -
          twoPlayerLimitPoly i x| ≤ C * h ^ 2 := by
  refine ⟨∑ k ∈ Finset.range (i + 1),
      |(twoPlayerLimitCoeff i k : ℝ)| *
        ((((2 * k) * (2 * k - 1) : ℕ) : ℝ) / 2 + (2 : ℝ) ^ (2 * k)),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun x h hx hh ↦ ?_⟩
  rw [show (1 / 2 : ℝ) * (twoPlayerLimitPoly i (x + h) + twoPlayerLimitPoly i (x - h)) -
        twoPlayerLimitPoly i x =
      ∑ k ∈ Finset.range (i + 1),
        (1 / 2 : ℝ) * (twoPlayerLimitCoeff i k : ℝ) *
          ((x + h) ^ (2 * k) + (x - h) ^ (2 * k) - 2 * x ^ (2 * k)) by
    rw [twoPlayerLimitPoly_def, twoPlayerLimitPoly_def, twoPlayerLimitPoly_def,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hh4 : h ^ 4 ≤ h ^ 2 := by
    have hh2 : h ^ 2 ≤ 1 := by
      have := pow_le_one₀ (abs_nonneg h) hh (n := 2)
      rwa [sq_abs] at this
    nlinarith [sq_nonneg h]
  calc
    |∑ k ∈ Finset.range (i + 1), _|
      ≤ ∑ k ∈ Finset.range (i + 1),
          |(1 / 2 : ℝ) * (twoPlayerLimitCoeff i k : ℝ) *
            ((x + h) ^ (2 * k) + (x - h) ^ (2 * k) - 2 * x ^ (2 * k))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (i + 1),
          |(twoPlayerLimitCoeff i k : ℝ)| *
            ((((2 * k) * (2 * k - 1) : ℕ) : ℝ) / 2 + (2 : ℝ) ^ (2 * k)) * h ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
            have hb := even_pow_second_diff_bound k hx hh
            have hxpow : |x ^ (2 * k - 2)| ≤ 1 := by
              rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
            have hmain : |(((2 * k) * (2 * k - 1) : ℕ) : ℝ) * x ^ (2 * k - 2) * h ^ 2| ≤
                (((2 * k) * (2 * k - 1) : ℕ) : ℝ) * h ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg h)]
              have h1 := mul_le_mul_of_nonneg_left hxpow
                (Nat.cast_nonneg (α := ℝ) ((2 * k) * (2 * k - 1)))
              linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg h)]
            have hsub := abs_add_le
              ((x + h) ^ (2 * k) + (x - h) ^ (2 * k) - 2 * x ^ (2 * k) -
                (((2 * k) * (2 * k - 1) : ℕ) : ℝ) * x ^ (2 * k - 2) * h ^ 2)
              ((((2 * k) * (2 * k - 1) : ℕ) : ℝ) * x ^ (2 * k - 2) * h ^ 2)
            rw [sub_add_cancel] at hsub
            have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by positivity
            have htri : |(x + h) ^ (2 * k) + (x - h) ^ (2 * k) - 2 * x ^ (2 * k)| ≤
                ((((2 * k) * (2 * k - 1) : ℕ) : ℝ) + 2 * (2 : ℝ) ^ (2 * k)) * h ^ 2 := by
              nlinarith
            have := mul_le_mul_of_nonneg_left htri
              (by positivity : 0 ≤ (1 / 2 : ℝ) * |(twoPlayerLimitCoeff i k : ℝ)|)
            linarith
    _ = _ := by rw [Finset.sum_mul]

/-- Leading homogeneous approximation `((A + B)/2)^(2i) * P_i((A - B) / (A + B))` to the `i`-th
two-player binomial moment `f_i(A, B)`. -/
noncomputable def twoPlayerLeadApprox (i A B : ℕ) : ℝ :=
  if A + B = 0 then (if i = 0 then 1 else 0)
  else (((A + B : ℝ) / 2) ^ (2 * i)) * twoPlayerLimitPoly i (((A : ℝ) - B) / ((A : ℝ) + B))

/-- Definitional unfolding of `twoPlayerLeadApprox`. -/
theorem twoPlayerLeadApprox_def (i A B : ℕ) :
    twoPlayerLeadApprox i A B =
      if A + B = 0 then (if i = 0 then 1 else 0)
      else (((A + B : ℝ) / 2) ^ (2 * i)) *
        twoPlayerLimitPoly i (((A : ℝ) - B) / ((A : ℝ) + B)) := (rfl)

private lemma twoPlayerLeadApprox_of_ne_zero {i A B : ℕ} (h : A + B ≠ 0) :
    twoPlayerLeadApprox i A B =
      (((A + B : ℝ) / 2) ^ (2 * i)) * twoPlayerLimitPoly i (((A : ℝ) - B) / ((A : ℝ) + B)) := by
  rw [twoPlayerLeadApprox_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]

private lemma twoPlayerLeadApprox_zero (A B : ℕ) : twoPlayerLeadApprox 0 A B = 1 := by
  by_cases h : A + B = 0 <;> simp [twoPlayerLeadApprox_def, h]

private lemma twoPlayerLeadApprox_one (A B : ℕ) : twoPlayerLeadApprox 1 A B = (A : ℝ) * B := by
  by_cases h : A + B = 0
  · simp [twoPlayerLeadApprox_def, (by omega : A = 0), (by omega : B = 0)]
  · rw [twoPlayerLeadApprox_of_ne_zero h]
    have hpos : (A : ℝ) + B ≠ 0 := by exact_mod_cast h
    have hc1 : twoPlayerLimitCoeff 1 1 = -1 := by
      rw [twoPlayerLimitCoeff_succ_succ, twoPlayerLimitCoeff_zero]; norm_num
    have hc0 : twoPlayerLimitCoeff 1 0 = 1 := by
      rw [twoPlayerLimitCoeff_succ_zero, Finset.Icc_self, Finset.sum_singleton, hc1]; norm_num
    have hP1 : ∀ x : ℝ, twoPlayerLimitPoly 1 x = 1 - x ^ 2 := fun x ↦ by
      rw [twoPlayerLimitPoly_def, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
      norm_num; ring
    rw [hP1]; field_simp; ring

private lemma twoPlayerLeadApprox_of_boundary {i A B : ℕ} (hi : 0 < i) (h : A = 0 ∨ B = 0) :
    twoPlayerLeadApprox i A B = 0 := by
  by_cases h0 : A + B = 0
  · simp [twoPlayerLeadApprox_def, h0, hi.ne']
  · rw [twoPlayerLeadApprox_of_ne_zero h0]
    rcases h with rfl | rfl
    · have hB : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      rw [show (((0 : ℕ) : ℝ) - B) / (((0 : ℕ) : ℝ) + B) = -1 by simp [neg_div, div_self hB],
        twoPlayerLimitPoly_neg_one_eq_zero hi, mul_zero]
    · have hA : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
      rw [show ((A : ℝ) - ((0 : ℕ) : ℝ)) / ((A : ℝ) + ((0 : ℕ) : ℝ)) = 1 by simp [div_self hA],
        twoPlayerLimitPoly_one_eq_zero hi, mul_zero]

private lemma twoPlayerLeadApprox_diag {i a : ℕ} (ha : 0 < a) :
    twoPlayerLeadApprox i a a = (a : ℝ) ^ (2 * i) * (twoPlayerLimitCoeff i 0 : ℝ) := by
  rw [twoPlayerLeadApprox_of_ne_zero (by omega), show ((a : ℝ) + a) / 2 = a by ring,
    show ((a : ℝ) - a) / ((a : ℝ) + a) = 0 by simp, twoPlayerLimitPoly_at_zero]

/-- **Uniform discrete-to-continuous approximation theorem** for all `i : ℕ`: the two-player
binomial moment `f_i(A, B)` agrees with its continuous 1D Poisson leading approximation
`((A + B)/2)^(2i) P_i((A - B)/(A + B))` up to `O((A + B)^(2i - 2))`. -/
theorem twoPlayerBinomMoment_approx (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : ℕ,
      |twoPlayerBinomMoment A B i - twoPlayerLeadApprox i A B| ≤
        C * ((A + B : ℝ) ^ (2 * i - 2)) := by
  induction i with
  | zero => exact ⟨0, le_rfl, fun A B ↦ by simp [twoPlayerLeadApprox_zero]⟩
  | succ i ih =>
      cases i with
      | zero =>
          exact ⟨0, le_rfl, fun A B ↦ by
            simp [twoPlayerBinomMoment_one_eq, twoPlayerLeadApprox_one]⟩
      | succ j =>
          obtain ⟨C_ih, hC_ih, h_ih⟩ := ih
          obtain ⟨C₁, hC₁, h_lap⟩ := twoPlayerLimitPoly_laplacian_bound (j + 1)
          obtain ⟨C₂, hC₂, h_avg⟩ := twoPlayerLimitPoly_avg_bound (j + 1)
          refine ⟨C_ih + C₂ + C₁, by linarith, fun A B ↦ ?_⟩
          set M : ℕ := A + B
          let e : ℕ → ℕ → ℝ := fun a b ↦
            twoPlayerBinomMoment a b (j + 2) - twoPlayerLeadApprox (j + 2) a b
          have hbdry : ∀ a b : ℕ, a = 0 ∨ b = 0 → e a b = 0 := fun a b hab ↦ by
            dsimp only [e]
            rw [twoPlayerBinomMoment_of_boundary hab (by omega),
              twoPlayerLeadApprox_of_boundary (by omega) hab, sub_zero]
          have hstep : ∀ a b : ℕ, a + b = M → 0 < a → 0 < b →
              |e a b - (1 / 2 : ℝ) * (e (a + 1) (b - 1) + e (a - 1) (b + 1))| ≤
                (C_ih + C₂ + C₁) * (M : ℝ) ^ (2 * j) := fun a b hab ha hb ↦ by
            have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
            have habR : (a : ℝ) + b = (M : ℝ) := by exact_mod_cast hab
            have hab1R : ((a + 1 : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ) = (M : ℝ) := by
              exact_mod_cast (by omega : (a + 1) + (b - 1) = M)
            have hab2R : ((a - 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) = (M : ℝ) := by
              exact_mod_cast (by omega : (a - 1) + (b + 1) = M)
            set x : ℝ := ((a : ℝ) - b) / (M : ℝ)
            set h : ℝ := 2 / (M : ℝ)
            have hx : |x| ≤ 1 := abs_le.mpr
              ⟨(le_div_iff₀ hMpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) a]),
                (div_le_iff₀ hMpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) b])⟩
            have hh : |h| ≤ 1 := by
              rw [abs_of_nonneg (by positivity), div_le_one hMpos]
              exact_mod_cast (by omega : 2 ≤ M)
            have hx_p : (((a + 1 : ℕ) : ℝ) - ((b - 1 : ℕ) : ℝ)) /
                (((a + 1 : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ)) = x + h := by
              rw [hab1R, Nat.cast_sub (by omega : 1 ≤ b)]
              dsimp only [x, h]; push_cast; field_simp; ring
            have hx_m : (((a - 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ)) /
                (((a - 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ)) = x - h := by
              rw [hab2R, Nat.cast_sub (by omega : 1 ≤ a)]
              dsimp only [x, h]; push_cast; field_simp; ring
            have hL0 : ∀ k, twoPlayerLeadApprox k a b =
                ((M : ℝ) / 2) ^ (2 * k) * twoPlayerLimitPoly k x := fun k ↦ by
              rw [twoPlayerLeadApprox_of_ne_zero (by omega), habR]
            have hLp : ∀ k, twoPlayerLeadApprox k (a + 1) (b - 1) =
                ((M : ℝ) / 2) ^ (2 * k) * twoPlayerLimitPoly k (x + h) := fun k ↦ by
              rw [twoPlayerLeadApprox_of_ne_zero (by omega), hx_p, hab1R]
            have hLm : ∀ k, twoPlayerLeadApprox k (a - 1) (b + 1) =
                ((M : ℝ) / 2) ^ (2 * k) * twoPlayerLimitPoly k (x - h) := fun k ↦ by
              rw [twoPlayerLeadApprox_of_ne_zero (by omega), hx_m, hab2R]
            set tA : ℝ := (1 / 2 : ℝ) *
              ((twoPlayerBinomMoment (a + 1) (b - 1) (j + 1) -
                  twoPlayerLeadApprox (j + 1) (a + 1) (b - 1)) +
                (twoPlayerBinomMoment (a - 1) (b + 1) (j + 1) -
                  twoPlayerLeadApprox (j + 1) (a - 1) (b + 1)))
            set tB : ℝ := (1 / 2 : ℝ) * (twoPlayerLeadApprox (j + 1) (a + 1) (b - 1) +
                twoPlayerLeadApprox (j + 1) (a - 1) (b + 1)) - twoPlayerLeadApprox (j + 1) a b
            set tC : ℝ := (twoPlayerLeadApprox (j + 2) a b -
                (1 / 2 : ℝ) * (twoPlayerLeadApprox (j + 2) (a + 1) (b - 1) +
                  twoPlayerLeadApprox (j + 2) (a - 1) (b + 1))) - twoPlayerLeadApprox (j + 1) a b
            have hdecomp : e a b - (1 / 2 : ℝ) * (e (a + 1) (b - 1) + e (a - 1) (b + 1)) =
                tA + tB - tC := by
              have hf := twoPlayerBinomMoment_step (i := j + 2) ha hb (by omega)
              rw [show j + 2 - 1 = j + 1 by omega] at hf
              dsimp only [e, tA, tB, tC]; linarith
            have hMhalf : ((M : ℝ) / 2) ^ (2 * j) ≤ (M : ℝ) ^ (2 * j) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
            have hA : |tA| ≤ C_ih * (M : ℝ) ^ (2 * j) := by
              have h1 := h_ih (a + 1) (b - 1); have h2 := h_ih (a - 1) (b + 1)
              rw [show 2 * (j + 1) - 2 = 2 * j by omega, hab1R] at h1
              rw [show 2 * (j + 1) - 2 = 2 * j by omega, hab2R] at h2
              dsimp only [tA]; rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
              linarith [abs_add_le
                (twoPlayerBinomMoment (a + 1) (b - 1) (j + 1) -
                  twoPlayerLeadApprox (j + 1) (a + 1) (b - 1))
                (twoPlayerBinomMoment (a - 1) (b + 1) (j + 1) -
                  twoPlayerLeadApprox (j + 1) (a - 1) (b + 1))]
            have hB : |tB| ≤ C₂ * (M : ℝ) ^ (2 * j) := by
              dsimp only [tB]; rw [hL0 (j + 1), hLp (j + 1), hLm (j + 1)]
              have hc : ((M : ℝ) / 2) ^ (2 * (j + 1)) * h ^ 2 = ((M : ℝ) / 2) ^ (2 * j) := by
                rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; dsimp only [h]; field_simp
              rw [show (1 / 2 : ℝ) * (((M : ℝ) / 2) ^ (2 * (j + 1)) *
                      twoPlayerLimitPoly (j + 1) (x + h) +
                    ((M : ℝ) / 2) ^ (2 * (j + 1)) * twoPlayerLimitPoly (j + 1) (x - h)) -
                  ((M : ℝ) / 2) ^ (2 * (j + 1)) * twoPlayerLimitPoly (j + 1) x =
                ((M : ℝ) / 2) ^ (2 * (j + 1)) *
                  ((1 / 2 : ℝ) * (twoPlayerLimitPoly (j + 1) (x + h) +
                    twoPlayerLimitPoly (j + 1) (x - h)) - twoPlayerLimitPoly (j + 1) x) by ring,
                abs_mul, abs_of_nonneg (by positivity)]
              calc
                _ ≤ ((M : ℝ) / 2) ^ (2 * (j + 1)) * (C₂ * h ^ 2) :=
                      mul_le_mul_of_nonneg_left (h_avg x h hx hh) (by positivity)
                _ = C₂ * ((M : ℝ) / 2) ^ (2 * j) := by rw [← hc]; ring
                _ ≤ C₂ * (M : ℝ) ^ (2 * j) := mul_le_mul_of_nonneg_left hMhalf hC₂
            have hC : |tC| ≤ C₁ * (M : ℝ) ^ (2 * j) := by
              dsimp only [tC]; rw [hL0 (j + 2), hLp (j + 2), hLm (j + 2), hL0 (j + 1)]
              have hsq : ((M : ℝ) / 2) ^ (2 * (j + 2)) * h ^ 2 =
                  ((M : ℝ) / 2) ^ (2 * (j + 1)) := by
                rw [show 2 * (j + 2) = 2 * (j + 1) + 2 by omega, pow_add]
                dsimp only [h]; field_simp
              have hc4 : ((M : ℝ) / 2) ^ (2 * (j + 2)) * h ^ 4 = ((M : ℝ) / 2) ^ (2 * j) := by
                rw [show 2 * (j + 2) = 2 * j + 4 by omega, pow_add]; dsimp only [h]; field_simp
              rw [show (((M : ℝ) / 2) ^ (2 * (j + 2)) * twoPlayerLimitPoly (j + 2) x -
                    (1 / 2 : ℝ) * (((M : ℝ) / 2) ^ (2 * (j + 2)) *
                        twoPlayerLimitPoly (j + 2) (x + h) +
                      ((M : ℝ) / 2) ^ (2 * (j + 2)) * twoPlayerLimitPoly (j + 2) (x - h))) -
                  ((M : ℝ) / 2) ^ (2 * (j + 1)) * twoPlayerLimitPoly (j + 1) x =
                ((M : ℝ) / 2) ^ (2 * (j + 2)) *
                  ((twoPlayerLimitPoly (j + 2) x -
                      (1 / 2 : ℝ) * (twoPlayerLimitPoly (j + 2) (x + h) +
                        twoPlayerLimitPoly (j + 2) (x - h))) -
                    h ^ 2 * twoPlayerLimitPoly (j + 1) x) by rw [← hsq]; ring,
                abs_mul, abs_of_nonneg (by positivity)]
              calc
                _ ≤ ((M : ℝ) / 2) ^ (2 * (j + 2)) * (C₁ * h ^ 4) :=
                      mul_le_mul_of_nonneg_left (h_lap x h hx hh) (by positivity)
                _ = C₁ * ((M : ℝ) / 2) ^ (2 * j) := by rw [← hc4]; ring
                _ ≤ C₁ * (M : ℝ) ^ (2 * j) := mul_le_mul_of_nonneg_left hMhalf hC₁
            rw [hdecomp]
            linarith [abs_sub (tA + tB) tC, abs_add_le tA tB]
          have hcmp := twoPlayer_poisson_comparison hbdry hstep (A := A) (B := B) rfl
          have hMcast : (M : ℝ) = (A : ℝ) + B := by exact_mod_cast (rfl : M = A + B)
          have hABle : twoPlayerBinomMoment A B 1 ≤ (M : ℝ) ^ 2 := by
            rw [twoPlayerBinomMoment_one_eq, hMcast]
            nlinarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
          rw [show 2 * (j + 2) - 2 = 2 * j + 2 by omega, pow_add, ← hMcast]
          calc
            |e A B| ≤ (C_ih + C₂ + C₁) * (M : ℝ) ^ (2 * j) * twoPlayerBinomMoment A B 1 := hcmp
            _ ≤ (C_ih + C₂ + C₁) * (M : ℝ) ^ (2 * j) * (M : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hABle (by positivity)
            _ = (C_ih + C₂ + C₁) * ((M : ℝ) ^ (2 * j) * (M : ℝ) ^ 2) := by ring

end DiscreteApproximation

section GeneralLimits

/-- Limiting normalized raw moment `lim_{a → ∞} E[D(a, a)^i] / a^(2i) = i! * c(i, 0)`. -/
def twoPlayerRawLimitQ (i : ℕ) : ℚ := (i.factorial : ℚ) * twoPlayerLimitCoeff i 0

/-- Definitional unfolding of `twoPlayerRawLimitQ`. -/
theorem twoPlayerRawLimitQ_def (i : ℕ) :
    twoPlayerRawLimitQ i = (i.factorial : ℚ) * twoPlayerLimitCoeff i 0 := (rfl)

/-- Limiting normalized central moment `lim_{a → ∞} m_i(D(a, a)) / a^(2i)`. -/
def twoPlayerCentralLimitQ (i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (i + 1),
    (i.choose j : ℚ) * (-1 : ℚ) ^ (i - j) * twoPlayerRawLimitQ j

/-- Definitional unfolding of `twoPlayerCentralLimitQ`. -/
theorem twoPlayerCentralLimitQ_def (i : ℕ) :
    twoPlayerCentralLimitQ i =
      ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℚ) * (-1 : ℚ) ^ (i - j) * twoPlayerRawLimitQ j := (rfl)

/-- Limiting scaled central moment `lim_{a → ∞} m_i(D(a, a)) / m_2(D(a, a))^(i / 2)`. -/
noncomputable def twoPlayerScaledLimit (i : ℕ) : ℝ :=
  (twoPlayerCentralLimitQ i : ℝ) / ((2 / 3 : ℝ) ^ ((i : ℝ) / 2))

/-- Definitional unfolding of `twoPlayerScaledLimit`. -/
theorem twoPlayerScaledLimit_def (i : ℕ) :
    twoPlayerScaledLimit i =
      (twoPlayerCentralLimitQ i : ℝ) / ((2 / 3 : ℝ) ^ ((i : ℝ) / 2)) := (rfl)

private lemma tendsto_sum_range {n : ℕ} {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ j < n, Tendsto (f j) atTop (𝓝 (L j))) :
    Tendsto (fun a ↦ ∑ j ∈ Finset.range n, f j a) atTop (𝓝 (∑ j ∈ Finset.range n, L j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma tendsto_const_div_nat_pow_pos (c : ℝ) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun a : ℕ ↦ c / (a : ℝ) ^ k) atTop (𝓝 0) := by
  have hpow : Tendsto (fun a : ℕ ↦ (a : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop hk.ne').comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun a : ℕ ↦ c * ((a : ℝ) ^ k)⁻¹) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
  simpa only [div_eq_mul_inv, mul_zero] using hmul

/-- **Equal-capital binomial moment limit**: for every `i : ℕ`,
`f_i(a, a) / a^(2i) → c(i, 0)` as `a → ∞`. -/
theorem tendsto_twoPlayerBinomMoment_diag_div (i : ℕ) :
    Tendsto (fun a : ℕ ↦ twoPlayerBinomMoment a a i / (a : ℝ) ^ (2 * i))
      atTop (𝓝 (twoPlayerLimitCoeff i 0 : ℝ)) := by
  cases i with
  | zero => simp [twoPlayerLimitCoeff_zero]
  | succ j =>
      obtain ⟨C, hC, hbound⟩ := twoPlayerBinomMoment_approx (j + 1)
      rw [Metric.tendsto_atTop]
      have hzero := Metric.tendsto_atTop.mp
        (tendsto_const_div_nat_pow_pos (C * (2 : ℝ) ^ (2 * j)) (k := 2) (by norm_num))
      intro ε hε
      obtain ⟨N, hN⟩ := hzero ε hε
      refine ⟨max N 1, fun a ha ↦ ?_⟩
      have ha1 : 1 ≤ a := le_of_max_le_right ha
      have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hpow_pos : (0 : ℝ) < (a : ℝ) ^ (2 * (j + 1)) := by positivity
      rw [Real.dist_eq, show twoPlayerBinomMoment a a (j + 1) / (a : ℝ) ^ (2 * (j + 1)) -
          (twoPlayerLimitCoeff (j + 1) 0 : ℝ) =
          (twoPlayerBinomMoment a a (j + 1) - twoPlayerLeadApprox (j + 1) a a) /
            (a : ℝ) ^ (2 * (j + 1)) by rw [twoPlayerLeadApprox_diag (by omega : 0 < a)]; field_simp,
        abs_div, abs_of_pos hpow_pos]
      have hb := hbound a a
      rw [show 2 * (j + 1) - 2 = 2 * j by omega, show (a : ℝ) + a = 2 * a by ring, mul_pow] at hb
      have hdiv : |twoPlayerBinomMoment a a (j + 1) - twoPlayerLeadApprox (j + 1) a a| /
          (a : ℝ) ^ (2 * (j + 1)) ≤ C * (2 : ℝ) ^ (2 * j) / (a : ℝ) ^ 2 := by
        calc
          _ ≤ (C * ((2 : ℝ) ^ (2 * j) * (a : ℝ) ^ (2 * j))) / (a : ℝ) ^ (2 * (j + 1)) :=
                div_le_div_of_nonneg_right hb hpow_pos.le
          _ = C * (2 : ℝ) ^ (2 * j) / (a : ℝ) ^ 2 := by
                rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; field_simp
      have hlt := hN a (le_of_max_le_left ha)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact lt_of_le_of_lt hdiv hlt

/-- **Equal-capital raw moment limit**: for every `i : ℕ`,
`E[D(a, a)^i] / a^(2i) → i! * c(i, 0)` as `a → ∞`. -/
theorem tendsto_twoPlayerRawMoment_diag_div (i : ℕ) :
    Tendsto (fun a : ℕ ↦ twoPlayerRawMoment a a i / (a : ℝ) ^ (2 * i))
      atTop (𝓝 (twoPlayerRawLimitQ i : ℝ)) := by
  have hev : ∀ᶠ a : ℕ in atTop,
      twoPlayerRawMoment a a i / (a : ℝ) ^ (2 * i) =
        (∑ j ∈ Finset.range i,
          (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ) *
            (twoPlayerBinomMoment a a j / (a : ℝ) ^ (2 * j)) *
            ((1 : ℝ) / (a : ℝ) ^ (2 * (i - j)))) +
        (i.factorial : ℝ) * (twoPlayerBinomMoment a a i / (a : ℝ) ^ (2 * i)) := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    rw [twoPlayerRawMoment_eq_stirling, Finset.sum_range_succ, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := le_of_lt (Finset.mem_range.mp hj)
      rw [show (a : ℝ) ^ (2 * i) = (a : ℝ) ^ (2 * j) * (a : ℝ) ^ (2 * (i - j)) by
        rw [← pow_add]; congr 1; omega]
      field_simp
    · rw [Nat.stirlingSecond_self]; push_cast; ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hrest : Tendsto (fun a : ℕ ↦
      ∑ j ∈ Finset.range i,
        (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ) *
          (twoPlayerBinomMoment a a j / (a : ℝ) ^ (2 * j)) *
          ((1 : ℝ) / (a : ℝ) ^ (2 * (i - j)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _j ∈ Finset.range i, (0 : ℝ) by simp]
    refine tendsto_sum_range fun j hj ↦ ?_
    have ht1 := (tendsto_const_nhds (x := (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ))).mul
      (tendsto_twoPlayerBinomMoment_diag_div j)
    simpa only [mul_zero] using ht1.mul (tendsto_const_div_nat_pow_pos 1 (by omega))
  have hlead : Tendsto (fun a : ℕ ↦
      (i.factorial : ℝ) * (twoPlayerBinomMoment a a i / (a : ℝ) ^ (2 * i)))
      atTop (𝓝 (twoPlayerRawLimitQ i : ℝ)) := by
    rw [twoPlayerRawLimitQ_def]; push_cast
    exact tendsto_const_nhds.mul (tendsto_twoPlayerBinomMoment_diag_div i)
  simpa only [zero_add] using hrest.add hlead

/-- **Equal-capital central moment limit**: for every `i : ℕ`,
`m_i(D(a, a)) / a^(2i) → twoPlayerCentralLimitQ i` as `a → ∞`. -/
theorem tendsto_twoPlayerCentralMoment_diag_div (i : ℕ) :
    Tendsto (fun a : ℕ ↦ twoPlayerCentralMoment a a i / (a : ℝ) ^ (2 * i))
      atTop (𝓝 (twoPlayerCentralLimitQ i : ℝ)) := by
  have hev : ∀ᶠ a : ℕ in atTop,
      twoPlayerCentralMoment a a i / (a : ℝ) ^ (2 * i) =
        ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * (-1 : ℝ) ^ (i - j) *
            (twoPlayerRawMoment a a j / (a : ℝ) ^ (2 * j)) := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    rw [twoPlayerCentralMoment_eq_sum_rawMoment, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [twoPlayerRawMoment_one_eq, show -((a : ℝ) * a) = (-1 : ℝ) * (a : ℝ) ^ 2 by ring,
      mul_pow, ← pow_mul, show (a : ℝ) ^ (2 * i) = (a : ℝ) ^ (2 * (i - j)) * (a : ℝ) ^ (2 * j) by
        rw [← pow_add]; congr 1; omega]
    field_simp
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [twoPlayerCentralLimitQ_def]; push_cast
  exact tendsto_sum_range fun j _ ↦
    tendsto_const_nhds.mul (tendsto_twoPlayerRawMoment_diag_div j)

private lemma twoPlayerCentralLimitQ_eq_sum_fact (i : ℕ) :
    twoPlayerCentralLimitQ i =
      ∑ j ∈ Finset.range (i + 1),
        ((i.factorial : ℚ) / ((i - j).factorial : ℚ)) * (-1 : ℚ) ^ (i - j) *
          twoPlayerLimitConst j := by
  rw [twoPlayerCentralLimitQ_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : ((i.choose j : ℚ) * (j.factorial : ℚ)) * ((i - j).factorial : ℚ) =
      (i.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hji
  have hne : ((i - j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i - j)
  have hquot := eq_div_of_mul_eq hne hfac
  rw [twoPlayerRawLimitQ_def, twoPlayerLimitCoeff_zero_right]
  calc
    (i.choose j : ℚ) * (-1 : ℚ) ^ (i - j) * ((j.factorial : ℚ) * twoPlayerLimitConst j)
        = ((i.choose j : ℚ) * (j.factorial : ℚ)) * (-1 : ℚ) ^ (i - j) * twoPlayerLimitConst j := by
          ring
    _ = ((i.factorial : ℚ) / ((i - j).factorial : ℚ)) * (-1 : ℚ) ^ (i - j) *
          twoPlayerLimitConst j := by rw [hquot]

private lemma twoPlayerCentralLimitQ_two : twoPlayerCentralLimitQ 2 = 2 / 3 := by
  have h0 : twoPlayerLimitConst 0 = 1 := by rw [twoPlayerLimitConst]
  have h1 : twoPlayerLimitConst 1 = 1 := by
    rw [twoPlayerLimitConst_succ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0]
    norm_num
  have h2 : twoPlayerLimitConst 2 = 5 / 6 := by
    rw [twoPlayerLimitConst_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1]
    norm_num
  rw [twoPlayerCentralLimitQ_eq_sum_fact]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2]
  norm_num

/-- **General equal-capital scaled central moment limit**: for every `i : ℕ`,
`m_i(D(a, a)) / m_2(D(a, a))^(i / 2) → twoPlayerScaledLimit i` as `a → ∞`. -/
theorem tendsto_twoPlayerScaledCentralMoment_diag (i : ℕ) :
    Tendsto (fun a : ℕ ↦ twoPlayerScaledCentralMoment a a i)
      atTop (𝓝 (twoPlayerScaledLimit i)) := by
  have hm2 : Tendsto (fun a : ℕ ↦ twoPlayerCentralMoment a a 2 / (a : ℝ) ^ 4)
      atTop (𝓝 (2 / 3 : ℝ)) := by
    have h := tendsto_twoPlayerCentralMoment_diag_div 2
    rw [twoPlayerCentralLimitQ_two] at h
    simpa using h
  have hpos : ∀ᶠ a : ℕ in atTop, 0 < twoPlayerCentralMoment a a 2 / (a : ℝ) ^ 4 :=
    hm2.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3))
  have hev : ∀ᶠ a : ℕ in atTop,
      twoPlayerScaledCentralMoment a a i =
        (twoPlayerCentralMoment a a i / (a : ℝ) ^ (2 * i)) /
          (twoPlayerCentralMoment a a 2 / (a : ℝ) ^ 4) ^ ((i : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop 1, hpos] with a ha hm2pos
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hm2_nonneg : 0 ≤ twoPlayerCentralMoment a a 2 := by
      have := mul_pos hm2pos (pow_pos ha_pos 4)
      rw [div_mul_cancel₀ _ (pow_pos ha_pos 4).ne'] at this
      exact this.le
    rw [twoPlayerScaledCentralMoment_def, Real.div_rpow hm2_nonneg (pow_nonneg ha_pos.le 4)]
    have hpow : ((a : ℝ) ^ (4 : ℕ)) ^ ((i : ℝ) / 2) = (a : ℝ) ^ (2 * i) := by
      rw [← Real.rpow_natCast (a : ℝ) 4, ← Real.rpow_mul ha_pos.le,
        show ((4 : ℕ) : ℝ) * ((i : ℝ) / 2) = ((2 * i : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hpow, div_div_div_cancel_right₀ (pow_pos ha_pos (2 * i)).ne']
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [twoPlayerScaledLimit_def]
  exact (tendsto_twoPlayerCentralMoment_diag_div i).div
    (hm2.rpow_const (Or.inl (by norm_num)))
    (Real.rpow_pos_of_pos (by norm_num) _).ne'

end GeneralLimits

section ClosedFormsAndDecimals

/-- Even-order limiting scaled central moment expressed as a rational number. -/
theorem twoPlayerScaledLimit_even (k : ℕ) :
    twoPlayerScaledLimit (2 * k) =
      ((twoPlayerCentralLimitQ (2 * k) * (3 / 2 : ℚ) ^ k : ℚ) : ℝ) := by
  rw [twoPlayerScaledLimit_def, show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  push_cast; rw [div_eq_mul_inv, ← inv_pow]; norm_num

/-- Odd-order limiting scaled central moment expressed as a rational multiple of `√6`. -/
theorem twoPlayerScaledLimit_odd (k : ℕ) :
    twoPlayerScaledLimit (2 * k + 1) =
      ((twoPlayerCentralLimitQ (2 * k + 1) * (3 / 2 : ℚ) ^ k * (1 / 2 : ℚ) : ℚ) : ℝ) *
        Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_def,
    show ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hsqrt : (Real.sqrt (2 / 3))⁻¹ = (1 / 2 : ℝ) * Real.sqrt 6 := by
    have hmul : (1 / 2 : ℝ) * Real.sqrt 6 * Real.sqrt (2 / 3) = 1 := by
      rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
        show (6 : ℝ) * (2 / 3) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  push_cast; rw [div_eq_mul_inv, mul_inv, ← inv_pow, hsqrt]; norm_num; ring

private def c0Val : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 5 / 6
  | 3 => 61 / 90
  | 4 => 277 / 504
  | 5 => 50521 / 113400
  | 6 => 540553 / 1496880
  | 7 => 199360981 / 681080400
  | 8 => 3878302429 / 16345929600
  | 9 => 2404879675441 / 12504636144000
  | 10 => 14814847529501 / 95035234694400
  | 11 => 69348874393137901 / 548828480360160000
  | 12 => 238685140977801337 / 2330410162760064000
  | 13 => 4087072509293123892361 / 49229914688306352000000
  | 14 => 13181680435827682794403 / 195883239496629484800000
  | 15 => 441543893249023104553682821 / 8094874872198213459360000000
  | 16 => 2088463430347521052196056349 / 47235975724827222068736000000
  | 17 => 80723299235887898062168247453281 / 2252447502438386084347676160000000
  | 18 => 634185543684887724959185841096293 / 21831414254402818971369784320000000
  | 19 => 23489580527043108252017828576198947741 / 997586474354936812896742294502400000000
  | 20 => 594046028724599200715086271256233067377 / 31124697999874028562378359588474880000000
  | _ => 0

private lemma c0_step (m : ℕ)
    (hprev : ∀ j ≤ m, twoPlayerLimitConst j = c0Val j)
    (heq : -∑ j ∈ Finset.range (m + 1),
      ((-2 : ℚ) ^ (m + 1 - j) / ((2 * (m + 1 - j)).factorial : ℚ)) * c0Val j =
      c0Val (m + 1)) :
    ∀ j ≤ m + 1, twoPlayerLimitConst j = c0Val j := by
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · rw [twoPlayerLimitConst_succ, ← heq]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hprev k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · exact hprev j (Nat.lt_succ_iff.mp hlt)

private lemma c0_le_0 : ∀ j ≤ 0, twoPlayerLimitConst j = c0Val j := fun j hj ↦ by
  rw [Nat.le_zero.mp hj, twoPlayerLimitConst]; rfl
private lemma c0_le_1 : ∀ j ≤ 1, twoPlayerLimitConst j = c0Val j :=
  c0_step 0 c0_le_0 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_2 : ∀ j ≤ 2, twoPlayerLimitConst j = c0Val j :=
  c0_step 1 c0_le_1 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_3 : ∀ j ≤ 3, twoPlayerLimitConst j = c0Val j :=
  c0_step 2 c0_le_2 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_4 : ∀ j ≤ 4, twoPlayerLimitConst j = c0Val j :=
  c0_step 3 c0_le_3 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_5 : ∀ j ≤ 5, twoPlayerLimitConst j = c0Val j :=
  c0_step 4 c0_le_4 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_6 : ∀ j ≤ 6, twoPlayerLimitConst j = c0Val j :=
  c0_step 5 c0_le_5 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_7 : ∀ j ≤ 7, twoPlayerLimitConst j = c0Val j :=
  c0_step 6 c0_le_6 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_8 : ∀ j ≤ 8, twoPlayerLimitConst j = c0Val j :=
  c0_step 7 c0_le_7 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_9 : ∀ j ≤ 9, twoPlayerLimitConst j = c0Val j :=
  c0_step 8 c0_le_8 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_10 : ∀ j ≤ 10, twoPlayerLimitConst j = c0Val j :=
  c0_step 9 c0_le_9 (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_11 : ∀ j ≤ 11, twoPlayerLimitConst j = c0Val j :=
  c0_step 10 c0_le_10
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_12 : ∀ j ≤ 12, twoPlayerLimitConst j = c0Val j :=
  c0_step 11 c0_le_11
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_13 : ∀ j ≤ 13, twoPlayerLimitConst j = c0Val j :=
  c0_step 12 c0_le_12
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_14 : ∀ j ≤ 14, twoPlayerLimitConst j = c0Val j :=
  c0_step 13 c0_le_13
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_15 : ∀ j ≤ 15, twoPlayerLimitConst j = c0Val j :=
  c0_step 14 c0_le_14
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_16 : ∀ j ≤ 16, twoPlayerLimitConst j = c0Val j :=
  c0_step 15 c0_le_15
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_17 : ∀ j ≤ 17, twoPlayerLimitConst j = c0Val j :=
  c0_step 16 c0_le_16
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_18 : ∀ j ≤ 18, twoPlayerLimitConst j = c0Val j :=
  c0_step 17 c0_le_17
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma c0_le_19 : ∀ j ≤ 19, twoPlayerLimitConst j = c0Val j :=
  c0_step 18 c0_le_18
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)
private lemma twoPlayerLimitConst_eq_c0Val : ∀ j ≤ 20, twoPlayerLimitConst j = c0Val j :=
  c0_step 19 c0_le_19
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num)

private lemma twoPlayerCentralLimitQ_eq_c0Val {i : ℕ} (hi : i ≤ 20) :
    twoPlayerCentralLimitQ i =
      ∑ j ∈ Finset.range (i + 1),
        ((i.factorial : ℚ) / ((i - j).factorial : ℚ)) * (-1 : ℚ) ^ (i - j) * c0Val j := by
  rw [twoPlayerCentralLimitQ_eq_sum_fact]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [twoPlayerLimitConst_eq_c0Val j (by have := Finset.mem_range.mp hj; omega)]

/-- Exact limiting third scaled central moment (skewness): `(4 / 5) * √6`. -/
theorem twoPlayerScaledLimit_three :
    twoPlayerScaledLimit 3 = (4 / 5 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 1, show 2 * 1 + 1 = 3 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting fourth scaled central moment (kurtosis): `309 / 35`. -/
theorem twoPlayerScaledLimit_four :
    twoPlayerScaledLimit 4 = (309 / 35 : ℝ) := by
  rw [twoPlayerScaledLimit_even 2, show 2 * 2 = 4 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting fifth scaled central moment: `(1832 / 105) * √6`. -/
theorem twoPlayerScaledLimit_five :
    twoPlayerScaledLimit 5 = (1832 / 105 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 2, show 2 * 2 + 1 = 5 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting sixth scaled central moment: `98443 / 385`. -/
theorem twoPlayerScaledLimit_six :
    twoPlayerScaledLimit 6 = (98443 / 385 : ℝ) := by
  rw [twoPlayerScaledLimit_even 3, show 2 * 3 = 6 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting seventh scaled central moment: `(3628244 / 5005) * √6`. -/
theorem twoPlayerScaledLimit_seven :
    twoPlayerScaledLimit 7 = (3628244 / 5005 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 3, show 2 * 3 + 1 = 7 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting eighth scaled central moment: `70588909 / 5005`. -/
theorem twoPlayerScaledLimit_eight :
    twoPlayerScaledLimit 8 = (70588909 / 5005 : ℝ) := by
  rw [twoPlayerScaledLimit_even 4, show 2 * 4 = 8 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting ninth scaled central moment: `(1683488816 / 32725) * √6`. -/
theorem twoPlayerScaledLimit_nine :
    twoPlayerScaledLimit 9 = (1683488816 / 32725 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 4, show 2 * 4 + 1 = 9 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting tenth scaled central moment: `2022316706127 / 1616615`. -/
theorem twoPlayerScaledLimit_ten :
    twoPlayerScaledLimit 10 = (2022316706127 / 1616615 : ℝ) := by
  rw [twoPlayerScaledLimit_even 5, show 2 * 5 = 10 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting eleventh scaled central moment: `(315551389735444 / 56581525) * √6`. -/
theorem twoPlayerScaledLimit_eleven :
    twoPlayerScaledLimit 11 = (315551389735444 / 56581525 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 5, show 2 * 5 + 1 = 11 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting twelfth scaled central moment: `211782797094099093 / 1301375075`. -/
theorem twoPlayerScaledLimit_twelve :
    twoPlayerScaledLimit 12 = (211782797094099093 / 1301375075 : ℝ) := by
  rw [twoPlayerScaledLimit_even 6, show 2 * 6 = 12 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting thirteenth scaled central moment:
`(27895508756695287336 / 32534376875) * √6`. -/
theorem twoPlayerScaledLimit_thirteen :
    twoPlayerScaledLimit 13 = (27895508756695287336 / 32534376875 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 6, show 2 * 6 + 1 = 13 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting fourteenth scaled central moment: `2849017213439645886259 / 97603130625`. -/
theorem twoPlayerScaledLimit_fourteen :
    twoPlayerScaledLimit 14 = (2849017213439645886259 / 97603130625 : ℝ) := by
  rw [twoPlayerScaledLimit_even 7, show 2 * 7 = 14 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting fifteenth scaled central moment:
`(71754069361466848452508 / 404355826875) * √6`. -/
theorem twoPlayerScaledLimit_fifteen :
    twoPlayerScaledLimit 15 = (71754069361466848452508 / 404355826875 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 7, show 2 * 7 + 1 = 15 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting sixteenth scaled central moment:
`201937276266589813412619649 / 29248404810625`. -/
theorem twoPlayerScaledLimit_sixteen :
    twoPlayerScaledLimit 16 = (201937276266589813412619649 / 29248404810625 : ℝ) := by
  rw [twoPlayerScaledLimit_even 8, show 2 * 8 = 16 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting seventeenth scaled central moment:
`(45913415525773470799081475552 / 965197358750625) * √6`. -/
theorem twoPlayerScaledLimit_seventeen :
    twoPlayerScaledLimit 17 =
      (45913415525773470799081475552 / 965197358750625 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 8, show 2 * 8 + 1 = 17 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting eighteenth scaled central moment:
`4689217618982932709142011324669 / 2252127170418125`. -/
theorem twoPlayerScaledLimit_eighteen :
    twoPlayerScaledLimit 18 = (4689217618982932709142011324669 / 2252127170418125 : ℝ) := by
  rw [twoPlayerScaledLimit_even 9, show 2 * 9 = 18 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting nineteenth scaled central moment:
`(392949772819805245598203287799012 / 24508442736903125) * √6`. -/
theorem twoPlayerScaledLimit_nineteen :
    twoPlayerScaledLimit 19 =
      (392949772819805245598203287799012 / 24508442736903125 : ℝ) * Real.sqrt 6 := by
  rw [twoPlayerScaledLimit_odd 9, show 2 * 9 + 1 = 19 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- Exact limiting twentieth scaled central moment:
`49688041845424812751300769418612299 / 63721951115948125`. -/
theorem twoPlayerScaledLimit_twenty :
    twoPlayerScaledLimit 20 = (49688041845424812751300769418612299 / 63721951115948125 : ℝ) := by
  rw [twoPlayerScaledLimit_even 10, show 2 * 10 = 20 from rfl,
    twoPlayerCentralLimitQ_eq_c0Val (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0Val]; norm_num

/-- **Limiting skewness for equal-capital two-player gambler's ruin**:
`m_3(D(a, a)) / m_2(D(a, a))^(3 / 2) → (4 / 5) * √6` as `a → ∞`. -/
theorem tendsto_twoPlayerScaledCentralMoment_diag_three :
    Tendsto (fun a : ℕ ↦ twoPlayerScaledCentralMoment a a 3)
      atTop (𝓝 ((4 / 5 : ℝ) * Real.sqrt 6)) :=
  twoPlayerScaledLimit_three ▸ tendsto_twoPlayerScaledCentralMoment_diag 3

/-- **Limiting kurtosis for equal-capital two-player gambler's ruin**:
`m_4(D(a, a)) / m_2(D(a, a))^2 → 309 / 35` as `a → ∞`. -/
theorem tendsto_twoPlayerScaledCentralMoment_diag_four :
    Tendsto (fun a : ℕ ↦ twoPlayerScaledCentralMoment a a 4)
      atTop (𝓝 (309 / 35 : ℝ)) :=
  twoPlayerScaledLimit_four ▸ tendsto_twoPlayerScaledCentralMoment_diag 4

private lemma sqrt_six_gt : ((24494897427831780981972 : ℝ) / 10 ^ 22) < Real.sqrt 6 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private lemma sqrt_six_lt : Real.sqrt 6 < ((24494897427831780981973 : ℝ) / 10 ^ 22) :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma abs_mul_sqrt_six_sub_lt {q d ε : ℝ} (hq : 0 ≤ q)
    (hlo : d - ε < q * ((24494897427831780981972 : ℝ) / 10 ^ 22))
    (hhi : q * ((24494897427831780981973 : ℝ) / 10 ^ 22) < d + ε) :
    |q * Real.sqrt 6 - d| < ε := by
  rw [abs_sub_lt_iff]
  have h1 := mul_le_mul_of_nonneg_left sqrt_six_gt.le hq
  have h2 := mul_le_mul_of_nonneg_left sqrt_six_lt.le hq
  constructor <;> linarith

/-- Decimal verification of the limiting third scaled central moment (skewness). -/
theorem twoPlayerScaledLimit_three_approx :
    |twoPlayerScaledLimit 3 - 1.9595917942265424786| < 5 / 10 ^ 20 := by
  rw [twoPlayerScaledLimit_three]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting fourth scaled central moment (kurtosis). -/
theorem twoPlayerScaledLimit_four_approx :
    |twoPlayerScaledLimit 4 - 8.8285714285714285714| < 5 / 10 ^ 20 := by
  rw [twoPlayerScaledLimit_four]; norm_num

/-- Decimal verification of the limiting fifth scaled central moment. -/
theorem twoPlayerScaledLimit_five_approx :
    |twoPlayerScaledLimit 5 - 42.737763893131259770| < 5 / 10 ^ 19 := by
  rw [twoPlayerScaledLimit_five]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting sixth scaled central moment. -/
theorem twoPlayerScaledLimit_six_approx :
    |twoPlayerScaledLimit 6 - 255.69610389610389610| < 5 / 10 ^ 18 := by
  rw [twoPlayerScaledLimit_six]; norm_num

/-- Decimal verification of the limiting seventh scaled central moment. -/
theorem twoPlayerScaledLimit_seven_approx :
    |twoPlayerScaledLimit 7 - 1775.6935988640577894| < 5 / 10 ^ 17 := by
  rw [twoPlayerScaledLimit_seven]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting eighth scaled central moment. -/
theorem twoPlayerScaledLimit_eight_approx :
    |twoPlayerScaledLimit 8 - 14103.678121878121878| < 5 / 10 ^ 16 := by
  rw [twoPlayerScaledLimit_eight]; norm_num

/-- Decimal verification of the limiting ninth scaled central moment. -/
theorem twoPlayerScaledLimit_nine_approx :
    |twoPlayerScaledLimit 9 - 126010.34642879135344| < 5 / 10 ^ 15 := by
  rw [twoPlayerScaledLimit_nine]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting tenth scaled central moment. -/
theorem twoPlayerScaledLimit_ten_approx :
    |twoPlayerScaledLimit 10 - 1250957.5292367075649| < 5 / 10 ^ 14 := by
  rw [twoPlayerScaledLimit_ten]; norm_num

/-- Decimal verification of the limiting eleventh scaled central moment. -/
theorem twoPlayerScaledLimit_eleven_approx :
    |twoPlayerScaledLimit 11 - 13660640.862506747726| < 5 / 10 ^ 13 := by
  rw [twoPlayerScaledLimit_eleven]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting twelfth scaled central moment. -/
theorem twoPlayerScaledLimit_twelve_approx :
    |twoPlayerScaledLimit 12 - 162737708.10778675241| < 5 / 10 ^ 12 := by
  rw [twoPlayerScaledLimit_twelve]; norm_num

/-- Decimal verification of the limiting thirteenth scaled central moment. -/
theorem twoPlayerScaledLimit_thirteen_approx :
    |twoPlayerScaledLimit 13 - 2100232711.7489454497| < 5 / 10 ^ 11 := by
  rw [twoPlayerScaledLimit_thirteen]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting fourteenth scaled central moment. -/
theorem twoPlayerScaledLimit_fourteen_approx :
    |twoPlayerScaledLimit 14 - 29189813843.019299016| < 5 / 10 ^ 10 := by
  rw [twoPlayerScaledLimit_fourteen]; norm_num

/-- Sharp half-ULP decimal verification of the true 20-digit rounded fifteenth scaled central
moment (`434668787296.09441080`). -/
theorem twoPlayerScaledLimit_fifteen_true_approx :
    |twoPlayerScaledLimit 15 - 434668787296.09441080| < 5 / 10 ^ 9 := by
  rw [twoPlayerScaledLimit_fifteen]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- The decimal `434668787296.09441079` printed on line 376 of `main.tex` differs from
`twoPlayerScaledLimit 15` by more than `0.5` ULP (`5 / 10 ^ 9`), reflecting ~`1.20` ULP
20-digit floating-point rounding drift. -/
theorem erratum_twoPlayerScaledLimit_fifteen_printed_gt_half_ulp :
    5 / 10 ^ 9 < |twoPlayerScaledLimit 15 - 434668787296.09441079| := by
  rw [twoPlayerScaledLimit_fifteen]
  have hgt : 434668787296.09441079 + 5 / 10 ^ 9 <
      (71754069361466848452508 / 404355826875 : ℝ) *
        ((24494897427831780981972 : ℝ) / 10 ^ 22) := by norm_num
  have hmul : (71754069361466848452508 / 404355826875 : ℝ) *
      ((24494897427831780981972 : ℝ) / 10 ^ 22) <
      (71754069361466848452508 / 404355826875 : ℝ) * Real.sqrt 6 :=
    mul_lt_mul_of_pos_left sqrt_six_gt (by norm_num)
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- Decimal bound for the printed fifteenth scaled central moment (`434668787296.09441079`, within
`2` ULP). -/
theorem twoPlayerScaledLimit_fifteen_approx :
    |twoPlayerScaledLimit 15 - 434668787296.09441079| < 2 / 10 ^ 8 := by
  rw [twoPlayerScaledLimit_fifteen]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting sixteenth scaled central moment. -/
theorem twoPlayerScaledLimit_sixteen_approx :
    |twoPlayerScaledLimit 16 - 6904215035796.8421121| < 5 / 10 ^ 8 := by
  rw [twoPlayerScaledLimit_sixteen]; norm_num

/-- Decimal verification of the limiting seventeenth scaled central moment. -/
theorem twoPlayerScaledLimit_seventeen_approx :
    |twoPlayerScaledLimit 17 - 116519631313642.16450| < 5 / 10 ^ 6 := by
  rw [twoPlayerScaledLimit_seventeen]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting eighteenth scaled central moment. -/
theorem twoPlayerScaledLimit_eighteen_approx :
    |twoPlayerScaledLimit 18 - 2082128256599445.4176| < 5 / 10 ^ 5 := by
  rw [twoPlayerScaledLimit_eighteen]; norm_num

/-- Sharp half-ULP decimal verification of the true 20-digit rounded nineteenth scaled central
moment (`39273259761289810.762`). -/
theorem twoPlayerScaledLimit_nineteen_true_approx :
    |twoPlayerScaledLimit 19 - 39273259761289810.762| < 5 / 10 ^ 4 := by
  rw [twoPlayerScaledLimit_nineteen]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- The decimal `39273259761289810.763` printed on line 379 of `main.tex` differs from
`twoPlayerScaledLimit 19` by more than `0.5` ULP (`5 / 10 ^ 4`), reflecting ~`0.51` ULP
20-digit floating-point rounding drift. -/
theorem erratum_twoPlayerScaledLimit_nineteen_printed_gt_half_ulp :
    5 / 10 ^ 4 < |twoPlayerScaledLimit 19 - 39273259761289810.763| := by
  rw [twoPlayerScaledLimit_nineteen]
  have hlt : (392949772819805245598203287799012 / 24508442736903125 : ℝ) *
      ((24494897427831780981973 : ℝ) / 10 ^ 22) <
      39273259761289810.763 - 5 / 10 ^ 4 := by norm_num
  have hmul : (392949772819805245598203287799012 / 24508442736903125 : ℝ) * Real.sqrt 6 <
      (392949772819805245598203287799012 / 24508442736903125 : ℝ) *
        ((24494897427831780981973 : ℝ) / 10 ^ 22) :=
    mul_lt_mul_of_pos_left sqrt_six_lt (by norm_num)
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Decimal bound for the printed nineteenth scaled central moment (`39273259761289810.763`, within
`1` ULP). -/
theorem twoPlayerScaledLimit_nineteen_approx :
    |twoPlayerScaledLimit 19 - 39273259761289810.763| < 1 / 10 ^ 3 := by
  rw [twoPlayerScaledLimit_nineteen]
  exact abs_mul_sqrt_six_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Decimal verification of the limiting twentieth scaled central moment. -/
theorem twoPlayerScaledLimit_twenty_approx :
    |twoPlayerScaledLimit 20 - 779763346464591374.25| < 5 / 10 ^ 3 := by
  rw [twoPlayerScaledLimit_twenty]; norm_num

end ClosedFormsAndDecimals

end Papers.arxiv_2309_08762
