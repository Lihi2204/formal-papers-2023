module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, "An Efficient Framework
for Global Non-Convex Polynomial Optimization over the Hypercube", arXiv:2308.16731
(arXiv:2308.16731v1), https://arxiv.org/abs/2308.16731. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Filter.Extr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2308_16731.Defs

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Polynomial Optimization Examples on the Hypercube

Formalization of the two high-dimensional non-convex polynomial benchmark families on the
hypercube `[-1, 1]^D` (`hypercube D`) from Letourneau, Jones, Morse, and Langston
(`arXiv:2308.16731v1`):

1. **Numerical Example 1** (`exampleOnePoly`):
   `f_D(x) = (1 / D) * ∑ i, T_2(x_i) - ∏ i, T_8(x_i)`.
   We prove its algebraic/trigonometric evaluation formula on `hypercube D`, total degree bound
   `≤ 8 * D`, and for every `D ≥ 1` that `0` is the unique global minimizer on `hypercube D` with
   exact optimal value `polyMinValue D (exampleOnePoly D) = -2`.
2. **Numerical Example 2** (`exampleTwoPoly`):
   `g_D(x) = (1 / D) * ∑ i, T_4(x_i) + ((1 / D) * ∑ i, T_1(x_i))^3`.
   We prove its algebraic expansion
   `(1 / D) * ∑ i, (8 x_i^4 - 8 x_i^2 + 1) + ((1 / D) * ∑ i, x_i)^3`, total degree bound `≤ 4`, and
   for every `D ≥ 1` that the diagonal point `(t_*, ..., t_*)` with `t_* = (-3 - √2057) / 64` is
   the unique global minimizer on both `ℝ^D` and `hypercube D` with exact optimal value
   `polyMinValue D (exampleTwoPoly D) = exampleTwoMinVal`, together with the rigorous numerical
   enclosures `-0.75555 < t_* < -0.75553` and `-1.3912 < g_D(t_*, ..., t_*) < -1.3911`.

## Main declarations

* Numerical Example 1:
  - `Papers.«arxiv-2308.16731».exampleOnePoly`, `Papers.«arxiv-2308.16731».exampleOnePoly_def`,
    `Papers.«arxiv-2308.16731».eval_exampleOnePoly`,
    `Papers.«arxiv-2308.16731».eval_exampleOnePoly_eq_cos_arccos`,
    `Papers.«arxiv-2308.16731».totalDegree_exampleOnePoly_le`,
    `Papers.«arxiv-2308.16731».eval_exampleOnePoly_zero`,
    `Papers.«arxiv-2308.16731».isMinOn_exampleOnePoly_zero`,
    `Papers.«arxiv-2308.16731».polyMinValue_exampleOnePoly`,
    `Papers.«arxiv-2308.16731».eq_zero_of_eval_exampleOnePoly_le`,
    `Papers.«arxiv-2308.16731».exampleOnePoly_unique_globalMin`.
* Numerical Example 2:
  - `Papers.«arxiv-2308.16731».exampleTwoPoly`, `Papers.«arxiv-2308.16731».exampleTwoPoly_def`,
    `Papers.«arxiv-2308.16731».eval_exampleTwoPoly`,
    `Papers.«arxiv-2308.16731».eval_exampleTwoPoly_eq`,
    `Papers.«arxiv-2308.16731».totalDegree_exampleTwoPoly_le`,
    `Papers.«arxiv-2308.16731».exampleTwoMinCoord`,
    `Papers.«arxiv-2308.16731».exampleTwoMinVal`,
    `Papers.«arxiv-2308.16731».exampleTwoMinCoord_bounds`,
    `Papers.«arxiv-2308.16731».exampleTwoMinVal_bounds`,
    `Papers.«arxiv-2308.16731».eval_exampleTwoPoly_const_minCoord`,
    `Papers.«arxiv-2308.16731».exampleTwoMinVal_le_eval_exampleTwoPoly`,
    `Papers.«arxiv-2308.16731».isMinOn_exampleTwoPoly_minCoord`,
    `Papers.«arxiv-2308.16731».polyMinValue_exampleTwoPoly`,
    `Papers.«arxiv-2308.16731».eq_const_minCoord_of_eval_exampleTwoPoly_le`,
    `Papers.«arxiv-2308.16731».exampleTwoPoly_unique_globalMin`.

## Source correspondence

* `main.tex` (`arXiv:2308.16731v1`):
  - `\label{sec:numerical_example_1}`: `exampleOnePoly`, `eval_exampleOnePoly_eq_cos_arccos`,
    `polyMinValue_exampleOnePoly`, `exampleOnePoly_unique_globalMin`.
  - `\label{sec:numerical_example_2}`: `exampleTwoPoly`, `eval_exampleTwoPoly_eq`,
    `exampleTwoMinCoord_bounds`, `exampleTwoMinVal_bounds`, `polyMinValue_exampleTwoPoly`,
    `exampleTwoPoly_unique_globalMin`.
-/

public section

open MvPolynomial Polynomial.Chebyshev

namespace Papers.arxiv_2308_16731

/-! ### Helper lemmas for univariate Chebyshev polynomials -/

private lemma eval_aeval_X {D : ℕ} (p : Polynomial ℝ) (i : Fin D) (x : Fin D → ℝ) :
    MvPolynomial.eval x (p.aeval (MvPolynomial.X i : MvPolynomial (Fin D) ℝ)) = p.eval (x i) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℝ) x)
    (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) p
  simpa [MvPolynomial.aeval_def, Polynomial.aeval_def] using h.symm

private lemma totalDegree_aeval_X_le {D : ℕ} (p : Polynomial ℝ) (i : Fin D) :
    (p.aeval (MvPolynomial.X i : MvPolynomial (Fin D) ℝ)).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ k).trans ?_)
  have hX : (MvPolynomial.X i : MvPolynomial (Fin D) ℝ).totalDegree ≤ 1 := by
    simp [MvPolynomial.X]
  exact (Nat.mul_le_mul_left k hX).trans (by simpa using hk')

private lemma eval_T_two (t : ℝ) : (T ℝ 2).eval t = 2 * t ^ 2 - 1 := by
  rw [T_two]
  simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]

private lemma eval_T_four (t : ℝ) : (T ℝ 4).eval t = 8 * t ^ 4 - 8 * t ^ 2 + 1 := by
  have h3 : T ℝ 3 = 2 * Polynomial.X * T ℝ 2 - T ℝ 1 := by
    have h := T_add_two ℝ (1 : ℤ)
    norm_cast at h
  have h4 : T ℝ 4 = 2 * Polynomial.X * T ℝ 3 - T ℝ 2 := by
    have h := T_add_two ℝ (2 : ℤ)
    norm_cast at h
  rw [h4, h3, T_two, T_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  ring

private lemma eval_T_eight_zero : (T ℝ 8).eval 0 = 1 := by
  have h8 := eval_T_eq_cos_arccos 8 (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  norm_cast at h8
  rw [h8, Real.arccos_zero]
  have harg : (8 : ℝ) * (Real.pi / 2) = 2 * (2 * Real.pi) := by ring
  rw [harg, show (2 : ℝ) * (2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) by norm_num,
    Real.cos_nat_mul_two_pi]

/-! ### Section 1: Numerical Example 1 -/

section NumericalExampleOne

/-- First hypercube benchmark polynomial family in dimension `D`:
`f_D(x) = (1 / D) * ∑ i, T_2(x_i) - ∏ i, T_8(x_i)`. -/
noncomputable def exampleOnePoly (D : ℕ) : MvPolynomial (Fin D) ℝ :=
  MvPolynomial.C (1 / (D : ℝ)) *
      (∑ i : Fin D, (T ℝ 2).aeval (MvPolynomial.X i)) -
    ∏ i : Fin D, (T ℝ 8).aeval (MvPolynomial.X i)

theorem exampleOnePoly_def (D : ℕ) :
    exampleOnePoly D =
      MvPolynomial.C (1 / (D : ℝ)) *
          (∑ i : Fin D, (T ℝ 2).aeval (MvPolynomial.X i)) -
        ∏ i : Fin D, (T ℝ 8).aeval (MvPolynomial.X i) := by
  rfl

/-- Evaluation of `exampleOnePoly D` in terms of univariate Chebyshev polynomials `T_2` and
`T_8`. -/
@[simp, grind =]
theorem eval_exampleOnePoly (D : ℕ) (x : Fin D → ℝ) :
    MvPolynomial.eval x (exampleOnePoly D) =
      (1 / (D : ℝ)) * (∑ i : Fin D, (T ℝ 2).eval (x i)) -
        ∏ i : Fin D, (T ℝ 8).eval (x i) := by
  rw [exampleOnePoly_def, map_sub, map_mul, MvPolynomial.eval_C, map_sum, map_prod]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ eval_aeval_X (T ℝ 2) i x
  · exact Finset.prod_congr rfl fun i _ ↦ eval_aeval_X (T ℝ 8) i x

/-- Explicit algebraic and trigonometric evaluation of `exampleOnePoly D` on `hypercube D`:
`f_D(x) = (1 / D) * ∑ i, (2 x_i^2 - 1) - ∏ i, cos(8 arccos(x_i))`. -/
theorem eval_exampleOnePoly_eq_cos_arccos (D : ℕ) {x : Fin D → ℝ}
    (hx : x ∈ hypercube D) :
    MvPolynomial.eval x (exampleOnePoly D) =
      (1 / (D : ℝ)) * (∑ i : Fin D, (2 * (x i) ^ 2 - 1)) -
        ∏ i : Fin D, Real.cos (8 * Real.arccos (x i)) := by
  rw [eval_exampleOnePoly]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ eval_T_two (x i)
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa using eval_T_eq_cos_arccos 8 (mem_hypercube_iff.mp hx i)

/-- The total degree of `exampleOnePoly D` is at most `8 * D`. -/
theorem totalDegree_exampleOnePoly_le (D : ℕ) :
    (exampleOnePoly D).totalDegree ≤ 8 * D := by
  rw [exampleOnePoly_def, sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      have hdeg2 : (T ℝ 2).natDegree ≤ 2 :=
        Polynomial.natDegree_le_of_degree_le (degree_T_le 2)
      exact ((totalDegree_aeval_X_le (T ℝ 2) i).trans hdeg2).trans (by omega)
  · rw [← neg_one_smul ℝ]
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    have hprod : (∏ i : Fin D, (T ℝ 8).aeval (MvPolynomial.X i : MvPolynomial (Fin D) ℝ)) =
        mvChebyshev ℝ (fun _ : Fin D ↦ 8) := by
      rw [mvChebyshev_def]; norm_cast
    rw [hprod]
    simpa [mul_comm] using totalDegree_mvChebyshev_le (R := ℝ) (fun _ : Fin D ↦ 8)

/-- For every `D ≥ 1`, `exampleOnePoly D` evaluates to `-2` at the origin `0`. -/
theorem eval_exampleOnePoly_zero {D : ℕ} (hD : 1 ≤ D) :
    MvPolynomial.eval 0 (exampleOnePoly D) = -2 := by
  rw [eval_exampleOnePoly]
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i : Fin D, (T ℝ 2).eval ((0 : Fin D → ℝ) i) = -(D : ℝ) := by
    simp
  have hprod : ∏ i : Fin D, (T ℝ 8).eval ((0 : Fin D → ℝ) i) = 1 := by
    simp [eval_T_eight_zero]
  rw [hsum, hprod]
  field_simp [hD_ne]
  ring

private lemma eval_exampleOnePoly_ge_neg_two {D : ℕ} (hD : 1 ≤ D) {x : Fin D → ℝ}
    (hx : x ∈ hypercube D) :
    -2 ≤ MvPolynomial.eval x (exampleOnePoly D) := by
  rw [eval_exampleOnePoly]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hsum_ge : -(D : ℝ) ≤ ∑ i : Fin D, (T ℝ 2).eval (x i) := by
    have hconst : -(D : ℝ) = ∑ _i : Fin D, (-1 : ℝ) := by simp
    rw [hconst]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [eval_T_two]
    nlinarith [sq_nonneg (x i)]
  have havg_ge : -1 ≤ (1 / (D : ℝ)) * ∑ i : Fin D, (T ℝ 2).eval (x i) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hD_pos]
    linarith
  have hprod_abs : |∏ i : Fin D, (T ℝ 8).eval (x i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦
      abs_eval_T_real_le_one 8 (abs_le_one_of_mem_hypercube hx i)
  have hprod_le : ∏ i : Fin D, (T ℝ 8).eval (x i) ≤ 1 := (abs_le.mp hprod_abs).2
  linarith

/-- For every `D ≥ 1`, the origin `0` is a global minimizer of `exampleOnePoly D` on
`hypercube D`. -/
theorem isMinOn_exampleOnePoly_zero {D : ℕ} (hD : 1 ≤ D) :
    IsMinOn (fun x ↦ MvPolynomial.eval x (exampleOnePoly D)) (hypercube D) 0 := by
  intro x hx
  change MvPolynomial.eval 0 (exampleOnePoly D) ≤ MvPolynomial.eval x (exampleOnePoly D)
  rw [eval_exampleOnePoly_zero hD]
  exact eval_exampleOnePoly_ge_neg_two hD hx

/-- For every `D ≥ 1`, the global minimum value `polyMinValue D (exampleOnePoly D)` over
`hypercube D` equals `-2`. -/
@[simp]
theorem polyMinValue_exampleOnePoly {D : ℕ} (hD : 1 ≤ D) :
    polyMinValue D (exampleOnePoly D) = -2 := by
  rw [← eval_exampleOnePoly_zero hD]
  exact ((isMinOn_hypercube_iff_eval_eq_polyMinValue (zero_mem_hypercube D)).mp
    (isMinOn_exampleOnePoly_zero hD)).symm

/-- For every `D ≥ 1`, any point `x ∈ hypercube D` with `f_D(x) ≤ -2` must equal `0`. -/
theorem eq_zero_of_eval_exampleOnePoly_le {D : ℕ} (hD : 1 ≤ D) {x : Fin D → ℝ}
    (hx : x ∈ hypercube D)
    (hmin : MvPolynomial.eval x (exampleOnePoly D) ≤ -2) :
    x = 0 := by
  rw [eval_exampleOnePoly] at hmin
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hprod_abs : |∏ i : Fin D, (T ℝ 8).eval (x i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦
      abs_eval_T_real_le_one 8 (abs_le_one_of_mem_hypercube hx i)
  have hprod_le : ∏ i : Fin D, (T ℝ 8).eval (x i) ≤ 1 := (abs_le.mp hprod_abs).2
  have havg_le : (1 / (D : ℝ)) * ∑ i : Fin D, (T ℝ 2).eval (x i) ≤ -1 := by linarith
  have hsum_le : ∑ i : Fin D, (T ℝ 2).eval (x i) ≤ -(D : ℝ) := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hD_pos] at havg_le
    linarith
  have hsq_sum_le : ∑ i : Fin D, 2 * (x i) ^ 2 ≤ 0 := by
    have hrew : ∑ i : Fin D, (T ℝ 2).eval (x i) =
        (∑ i : Fin D, 2 * (x i) ^ 2) - (D : ℝ) := by
      simp [eval_T_two, Finset.sum_sub_distrib]
    linarith
  have hsq_sum_eq : ∑ i : Fin D, 2 * (x i) ^ 2 = 0 :=
    le_antisymm hsq_sum_le (Finset.sum_nonneg fun i _ ↦ by positivity)
  ext i
  have hi : 2 * (x i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp hsq_sum_eq i (Finset.mem_univ i)
  have hxsq : (x i) ^ 2 = 0 := by linarith
  exact sq_eq_zero_iff.mp hxsq

/-- For every `D ≥ 1`, the origin `0 ∈ hypercube D` is the unique global minimizer of
`exampleOnePoly D` on `hypercube D`, with optimal value `-2`. -/
theorem exampleOnePoly_unique_globalMin {D : ℕ} (hD : 1 ≤ D) :
    (0 : Fin D → ℝ) ∈ hypercube D ∧
      MvPolynomial.eval 0 (exampleOnePoly D) = -2 ∧
      IsMinOn (fun x ↦ MvPolynomial.eval x (exampleOnePoly D)) (hypercube D) 0 ∧
      ∀ x ∈ hypercube D,
        MvPolynomial.eval x (exampleOnePoly D) = -2 → x = 0 := by
  exact ⟨zero_mem_hypercube D,
    eval_exampleOnePoly_zero hD,
    isMinOn_exampleOnePoly_zero hD,
    fun _ hx heq ↦ eq_zero_of_eval_exampleOnePoly_le hD hx heq.le⟩

end NumericalExampleOne

/-! ### Section 2: Numerical Example 2 -/

section NumericalExampleTwo

/-- Second hypercube benchmark polynomial family in dimension `D`:
`g_D(x) = (1 / D) * ∑ i, T_4(x_i) + ((1 / D) * ∑ i, T_1(x_i))^3`. -/
noncomputable def exampleTwoPoly (D : ℕ) : MvPolynomial (Fin D) ℝ :=
  MvPolynomial.C (1 / (D : ℝ)) *
      (∑ i : Fin D, (T ℝ 4).aeval (MvPolynomial.X i)) +
    (MvPolynomial.C (1 / (D : ℝ)) *
      ∑ i : Fin D, (T ℝ 1).aeval (MvPolynomial.X i)) ^ 3

theorem exampleTwoPoly_def (D : ℕ) :
    exampleTwoPoly D =
      MvPolynomial.C (1 / (D : ℝ)) *
          (∑ i : Fin D, (T ℝ 4).aeval (MvPolynomial.X i)) +
        (MvPolynomial.C (1 / (D : ℝ)) *
          ∑ i : Fin D, (T ℝ 1).aeval (MvPolynomial.X i)) ^ 3 := by
  rfl

/-- Evaluation of `exampleTwoPoly D` in terms of univariate Chebyshev polynomials `T_4` and
`T_1`. -/
@[simp, grind =]
theorem eval_exampleTwoPoly (D : ℕ) (x : Fin D → ℝ) :
    MvPolynomial.eval x (exampleTwoPoly D) =
      (1 / (D : ℝ)) * (∑ i : Fin D, (T ℝ 4).eval (x i)) +
        ((1 / (D : ℝ)) * ∑ i : Fin D, (T ℝ 1).eval (x i)) ^ 3 := by
  rw [exampleTwoPoly_def, map_add, map_mul, map_pow, map_mul, MvPolynomial.eval_C, map_sum, map_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ eval_aeval_X (T ℝ 4) i x
  · congr 2
    exact Finset.sum_congr rfl fun i _ ↦ eval_aeval_X (T ℝ 1) i x

/-- Explicit algebraic expansion of `exampleTwoPoly D`:
`g_D(x) = (1 / D) * ∑ i, (8 x_i^4 - 8 x_i^2 + 1) + ((1 / D) * ∑ i, x_i)^3`. -/
theorem eval_exampleTwoPoly_eq (D : ℕ) (x : Fin D → ℝ) :
    MvPolynomial.eval x (exampleTwoPoly D) =
      (1 / (D : ℝ)) * (∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1)) +
        ((1 / (D : ℝ)) * ∑ i : Fin D, x i) ^ 3 := by
  rw [eval_exampleTwoPoly]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ eval_T_four (x i)
  · congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [T_one, Polynomial.eval_X]

/-- The total degree of `exampleTwoPoly D` is at most `4`. -/
theorem totalDegree_exampleTwoPoly_le (D : ℕ) :
    (exampleTwoPoly D).totalDegree ≤ 4 := by
  rw [exampleTwoPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    have hdeg4 : (T ℝ 4).natDegree ≤ 4 :=
      Polynomial.natDegree_le_of_degree_le (degree_T_le 4)
    exact (totalDegree_aeval_X_le (T ℝ 4) i).trans hdeg4
  · refine (MvPolynomial.totalDegree_pow _ 3).trans ?_
    have hlin : (MvPolynomial.C (1 / (D : ℝ)) *
        ∑ i : Fin D,
          (T ℝ 1).aeval (MvPolynomial.X i : MvPolynomial (Fin D) ℝ)).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      have hdeg1 : (T ℝ 1).natDegree ≤ 1 :=
        Polynomial.natDegree_le_of_degree_le (degree_T_le 1)
      exact (totalDegree_aeval_X_le (T ℝ 1) i).trans hdeg1
    exact (Nat.mul_le_mul_left 3 hlin).trans (by omega)

/-- Exact coordinate `t_* = (-3 - √2057) / 64 ≈ -0.75553378` of the unique diagonal global
minimizer of `exampleTwoPoly D` for every `D ≥ 1`. -/
noncomputable def exampleTwoMinCoord : ℝ :=
  (-3 - Real.sqrt 2057) / 64

theorem exampleTwoMinCoord_def :
    exampleTwoMinCoord = (-3 - Real.sqrt 2057) / 64 := by
  rfl

/-- Exact global minimum value `8 t_*^4 + t_*^3 - 8 t_*^2 + 1 ≈ -1.3911458` of
`exampleTwoPoly D` for every `D ≥ 1`. -/
noncomputable def exampleTwoMinVal : ℝ :=
  8 * exampleTwoMinCoord ^ 4 + exampleTwoMinCoord ^ 3 - 8 * exampleTwoMinCoord ^ 2 + 1

theorem exampleTwoMinVal_def :
    exampleTwoMinVal =
      8 * exampleTwoMinCoord ^ 4 + exampleTwoMinCoord ^ 3 - 8 * exampleTwoMinCoord ^ 2 + 1 := by
  rfl

private lemma exampleTwoMinCoord_quad :
    32 * exampleTwoMinCoord ^ 2 + 3 * exampleTwoMinCoord - 16 = 0 := by
  rw [exampleTwoMinCoord_def]
  have hsq : Real.sqrt 2057 ^ 2 = 2057 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sqrt_2057_bounds :
    (45354 / 1000 : ℝ) < Real.sqrt 2057 ∧ Real.sqrt 2057 < (45355 / 1000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Rigorous decimal enclosure `-0.75555 < exampleTwoMinCoord < -0.75553`. -/
theorem exampleTwoMinCoord_bounds :
    (-75555 / 100000 : ℝ) < exampleTwoMinCoord ∧ exampleTwoMinCoord < (-75553 / 100000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := sqrt_2057_bounds
  rw [exampleTwoMinCoord_def]
  constructor <;> linarith

/-- The coordinate `exampleTwoMinCoord` lies in `[-1, 1]`. -/
theorem exampleTwoMinCoord_mem_Icc :
    exampleTwoMinCoord ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := exampleTwoMinCoord_bounds
  exact ⟨by linarith, by linarith⟩

/-- Linear form of `exampleTwoMinVal` via `32 t_*^2 + 3 t_* - 16 = 0`. -/
private lemma exampleTwoMinVal_eq_linear :
    exampleTwoMinVal = (2057 / 4096 : ℝ) * exampleTwoMinCoord - 259 / 256 := by
  have hq := exampleTwoMinCoord_quad
  rw [exampleTwoMinVal_def]
  linear_combination ((1 / 4 : ℝ) * exampleTwoMinCoord ^ 2 + (1 / 128 : ℝ) * exampleTwoMinCoord -
    (515 / 4096 : ℝ)) * hq

/-- Rigorous decimal enclosure `-1.3912 < exampleTwoMinVal < -1.3911`. -/
theorem exampleTwoMinVal_bounds :
    (-13912 / 10000 : ℝ) < exampleTwoMinVal ∧ exampleTwoMinVal < (-13911 / 10000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exampleTwoMinCoord_bounds
  rw [exampleTwoMinVal_eq_linear]
  constructor <;> linarith

/-- For every `D ≥ 1`, `exampleTwoPoly D` evaluates to `exampleTwoMinVal` at the diagonal point
`(t_*, ..., t_*)`. -/
theorem eval_exampleTwoPoly_const_minCoord {D : ℕ} (hD : 1 ≤ D) :
    MvPolynomial.eval (fun _ : Fin D ↦ exampleTwoMinCoord) (exampleTwoPoly D) =
      exampleTwoMinVal := by
  rw [eval_exampleTwoPoly_eq, exampleTwoMinVal_def]
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hD_ne]
  ring

private lemma exampleTwo_univariate_sub_minVal (m : ℝ) :
    (8 * m ^ 4 + m ^ 3 - 8 * m ^ 2 + 1) - exampleTwoMinVal =
      (m - exampleTwoMinCoord) ^ 2 *
        (8 * m ^ 2 + (16 * exampleTwoMinCoord + 1) * m +
          (24 * exampleTwoMinCoord ^ 2 + 2 * exampleTwoMinCoord - 8)) := by
  have hq := exampleTwoMinCoord_quad
  rw [exampleTwoMinVal_def]
  linear_combination (m * exampleTwoMinCoord - exampleTwoMinCoord ^ 2) * hq

private lemma exampleTwo_quad_factor_pos (m : ℝ) :
    0 < 8 * m ^ 2 + (16 * exampleTwoMinCoord + 1) * m +
      (24 * exampleTwoMinCoord ^ 2 + 2 * exampleTwoMinCoord - 8) := by
  have hq := exampleTwoMinCoord_quad
  have hhi := exampleTwoMinCoord_bounds.2
  have hid :
      32 * (8 * m ^ 2 + (16 * exampleTwoMinCoord + 1) * m +
          (24 * exampleTwoMinCoord ^ 2 + 2 * exampleTwoMinCoord - 8)) =
        (16 * m + (16 * exampleTwoMinCoord + 1)) ^ 2 + (-1 - 16 * exampleTwoMinCoord) := by
    linear_combination 16 * hq
  nlinarith [sq_nonneg (16 * m + (16 * exampleTwoMinCoord + 1))]

private lemma exampleTwo_quartic_tangent (t m : ℝ) :
    (8 * t ^ 4 - 8 * t ^ 2 + 1) - (8 * m ^ 4 - 8 * m ^ 2 + 1) -
        (32 * m ^ 3 - 16 * m) * (t - m) =
      8 * (t - m) ^ 2 * ((t + m) ^ 2 + (2 * m ^ 2 - 1)) := by
  ring

/-- For every `D ≥ 1`, `exampleTwoMinVal` is a global lower bound for `exampleTwoPoly D` on all of
`ℝ^D`. -/
theorem exampleTwoMinVal_le_eval_exampleTwoPoly {D : ℕ} (hD : 1 ≤ D) (x : Fin D → ℝ) :
    exampleTwoMinVal ≤ MvPolynomial.eval x (exampleTwoPoly D) := by
  rw [eval_exampleTwoPoly_eq]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  set m : ℝ := (1 / (D : ℝ)) * ∑ i : Fin D, x i
  by_cases hm : (-71 / 100 : ℝ) ≤ m
  · have hsum_ge : -(D : ℝ) ≤ ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) := by
      have hconst : -(D : ℝ) = ∑ _i : Fin D, (-1 : ℝ) := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : 8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1 - (-1) = 2 * (2 * (x i) ^ 2 - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (x i) ^ 2 - 1)]
    have havg_ge : -1 ≤ (1 / (D : ℝ)) * ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD_pos]
      linarith
    have hcube : (-71 / 100 : ℝ) ^ 3 ≤ m ^ 3 := by
      have hid : m ^ 3 - (-71 / 100 : ℝ) ^ 3 =
          (m - (-71 / 100 : ℝ)) * ((m + (-71 / 200 : ℝ)) ^ 2 + 3 * (-71 / 200 : ℝ) ^ 2) := by
        ring
      nlinarith [sq_nonneg (m + (-71 / 200 : ℝ))]
    have hval_lt := exampleTwoMinVal_bounds.2
    norm_num at hcube
    linarith
  · push Not at hm
    have hm2 : 0 < 2 * m ^ 2 - 1 := by nlinarith
    have hpt : ∀ i : Fin D,
        (8 * m ^ 4 - 8 * m ^ 2 + 1) + (32 * m ^ 3 - 16 * m) * (x i - m) ≤
          8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1 := fun i ↦ by
      have hid := exampleTwo_quartic_tangent (x i) m
      have hnn : 0 ≤ 8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) := by
        nlinarith [sq_nonneg (x i - m), sq_nonneg (x i + m)]
      linarith
    have hsum_zero : ∑ i : Fin D, (x i - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [m]
      field_simp [hD_ne]
      ring
    have hsum_ge :
        (D : ℝ) * (8 * m ^ 4 - 8 * m ^ 2 + 1) ≤
          ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero] at h1
      exact h1
    have havg_ge :
        8 * m ^ 4 - 8 * m ^ 2 + 1 ≤
          (1 / (D : ℝ)) * ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD_pos]
      linarith
    have hmin_m : exampleTwoMinVal ≤ 8 * m ^ 4 + m ^ 3 - 8 * m ^ 2 + 1 := by
      have hsub := exampleTwo_univariate_sub_minVal m
      have hqpos := exampleTwo_quad_factor_pos m
      nlinarith [sq_nonneg (m - exampleTwoMinCoord)]
    linarith

/-- For every `D ≥ 1`, the diagonal point `(t_*, ..., t_*)` is a global minimizer of
`exampleTwoPoly D` on `hypercube D`. -/
theorem isMinOn_exampleTwoPoly_minCoord {D : ℕ} (hD : 1 ≤ D) :
    IsMinOn (fun x ↦ MvPolynomial.eval x (exampleTwoPoly D))
      (hypercube D) (fun _ ↦ exampleTwoMinCoord) := by
  intro x _
  change MvPolynomial.eval (fun _ ↦ exampleTwoMinCoord) (exampleTwoPoly D) ≤
    MvPolynomial.eval x (exampleTwoPoly D)
  rw [eval_exampleTwoPoly_const_minCoord hD]
  exact exampleTwoMinVal_le_eval_exampleTwoPoly hD x

/-- For every `D ≥ 1`, the global minimum value `polyMinValue D (exampleTwoPoly D)` over
`hypercube D` equals `exampleTwoMinVal`. -/
@[simp]
theorem polyMinValue_exampleTwoPoly {D : ℕ} (hD : 1 ≤ D) :
    polyMinValue D (exampleTwoPoly D) = exampleTwoMinVal := by
  have hx : (fun _ : Fin D ↦ exampleTwoMinCoord) ∈ hypercube D :=
    mem_hypercube_iff.mpr fun _ ↦ exampleTwoMinCoord_mem_Icc
  rw [← eval_exampleTwoPoly_const_minCoord hD]
  exact ((isMinOn_hypercube_iff_eval_eq_polyMinValue hx).mp
    (isMinOn_exampleTwoPoly_minCoord hD)).symm

/-- For every `D ≥ 1`, any point `x : Fin D → ℝ` with `g_D(x) ≤ exampleTwoMinVal` must equal the
constant diagonal point `fun _ ↦ exampleTwoMinCoord`. -/
theorem eq_const_minCoord_of_eval_exampleTwoPoly_le {D : ℕ} (hD : 1 ≤ D) {x : Fin D → ℝ}
    (hmin : MvPolynomial.eval x (exampleTwoPoly D) ≤ exampleTwoMinVal) :
    x = fun _ ↦ exampleTwoMinCoord := by
  rw [eval_exampleTwoPoly_eq] at hmin
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  set m : ℝ := (1 / (D : ℝ)) * ∑ i : Fin D, x i
  have hm : m < (-71 / 100 : ℝ) := by
    by_contra hge
    push Not at hge
    have hsum_ge : -(D : ℝ) ≤ ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) := by
      have hconst : -(D : ℝ) = ∑ _i : Fin D, (-1 : ℝ) := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : 8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1 - (-1) = 2 * (2 * (x i) ^ 2 - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (x i) ^ 2 - 1)]
    have havg_ge : -1 ≤ (1 / (D : ℝ)) * ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD_pos]
      linarith
    have hcube : (-71 / 100 : ℝ) ^ 3 ≤ m ^ 3 := by
      have hid : m ^ 3 - (-71 / 100 : ℝ) ^ 3 =
          (m - (-71 / 100 : ℝ)) * ((m + (-71 / 200 : ℝ)) ^ 2 + 3 * (-71 / 200 : ℝ) ^ 2) := by
        ring
      nlinarith [sq_nonneg (m + (-71 / 200 : ℝ))]
    have hval_lt := exampleTwoMinVal_bounds.2
    norm_num at hcube
    linarith
  have hm2 : 0 < 2 * m ^ 2 - 1 := by nlinarith
  have hsum_zero : ∑ i : Fin D, (x i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [m]
    field_simp [hD_ne]
    ring
  have hterm_nn : ∀ i : Fin D,
      0 ≤ 8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) := fun i ↦ by
    nlinarith [sq_nonneg (x i - m), sq_nonneg (x i + m)]
  have hdiff_sum :
      (∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1)) -
          (D : ℝ) * (8 * m ^ 4 - 8 * m ^ 2 + 1) =
        ∑ i : Fin D, 8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) := by
    have hrew : ∀ i : Fin D,
        (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) - (8 * m ^ 4 - 8 * m ^ 2 + 1) =
          8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) +
            (32 * m ^ 3 - 16 * m) * (x i - m) := fun i ↦ by
      linarith [exampleTwo_quartic_tangent (x i) m]
    calc (∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1)) -
            (D : ℝ) * (8 * m ^ 4 - 8 * m ^ 2 + 1)
        = ∑ i : Fin D, ((8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) - (8 * m ^ 4 - 8 * m ^ 2 + 1)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ∑ i : Fin D, (8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) +
            (32 * m ^ 3 - 16 * m) * (x i - m)) :=
          Finset.sum_congr rfl fun i _ ↦ hrew i
      _ = (∑ i : Fin D, 8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1))) +
            (32 * m ^ 3 - 16 * m) * ∑ i : Fin D, (x i - m) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i : Fin D, 8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) := by
          rw [hsum_zero, mul_zero, add_zero]
  have hsum_nn : 0 ≤ ∑ i : Fin D, 8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nn i
  have havg_ge :
      8 * m ^ 4 - 8 * m ^ 2 + 1 ≤
        (1 / (D : ℝ)) * ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hD_pos]
    linarith
  have hm_eq : m = exampleTwoMinCoord := by
    have hsub := exampleTwo_univariate_sub_minVal m
    have hqpos := exampleTwo_quad_factor_pos m
    have hle0 : (m - exampleTwoMinCoord) ^ 2 *
        (8 * m ^ 2 + (16 * exampleTwoMinCoord + 1) * m +
          (24 * exampleTwoMinCoord ^ 2 + 2 * exampleTwoMinCoord - 8)) ≤ 0 := by linarith
    have hsq0 : (m - exampleTwoMinCoord) ^ 2 = 0 := by
      nlinarith [sq_nonneg (m - exampleTwoMinCoord)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hsum_eq_zero :
      ∑ i : Fin D, 8 * (x i - m) ^ 2 * ((x i + m) ^ 2 + (2 * m ^ 2 - 1)) = 0 := by
    have hval_m : 8 * m ^ 4 + m ^ 3 - 8 * m ^ 2 + 1 = exampleTwoMinVal := by
      rw [hm_eq, exampleTwoMinVal_def]
    have havg_le : (1 / (D : ℝ)) * ∑ i : Fin D, (8 * (x i) ^ 4 - 8 * (x i) ^ 2 + 1) ≤
        8 * m ^ 4 - 8 * m ^ 2 + 1 := by linarith
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hD_pos] at havg_le
    linarith
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp
    hsum_eq_zero i (Finset.mem_univ i)
  have hpos : 0 < (x i + m) ^ 2 + (2 * m ^ 2 - 1) := by nlinarith [sq_nonneg (x i + m)]
  have hsq : (x i - m) ^ 2 = 0 := by
    have h8 : 8 * (x i - m) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_right hpos.ne'
    linarith
  rw [← hm_eq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For every `D ≥ 1`, the diagonal point `(t_*, ..., t_*) ∈ hypercube D` is the unique global
minimizer of `exampleTwoPoly D` on `hypercube D` (and on all of `ℝ^D`), with optimal value
`exampleTwoMinVal ∈ (-1.3912, -1.3911)`. -/
theorem exampleTwoPoly_unique_globalMin {D : ℕ} (hD : 1 ≤ D) :
    (fun _ : Fin D ↦ exampleTwoMinCoord) ∈ hypercube D ∧
      MvPolynomial.eval (fun _ : Fin D ↦ exampleTwoMinCoord) (exampleTwoPoly D) =
        exampleTwoMinVal ∧
      IsMinOn (fun x ↦ MvPolynomial.eval x (exampleTwoPoly D))
        (hypercube D) (fun _ ↦ exampleTwoMinCoord) ∧
      ∀ x ∈ hypercube D,
        MvPolynomial.eval x (exampleTwoPoly D) = exampleTwoMinVal →
          x = fun _ ↦ exampleTwoMinCoord := by
  exact ⟨mem_hypercube_iff.mpr fun _ ↦ exampleTwoMinCoord_mem_Icc,
    eval_exampleTwoPoly_const_minCoord hD,
    isMinOn_exampleTwoPoly_minCoord hD,
    fun _ _ heq ↦ eq_const_minCoord_of_eval_exampleTwoPoly_le hD heq.le⟩

end NumericalExampleTwo

end Papers.arxiv_2308_16731
