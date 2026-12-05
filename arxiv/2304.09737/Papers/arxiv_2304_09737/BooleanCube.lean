module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Root and Mark Kon, "The Topology of Negatively Associated Distributions",
arXiv:2304.09737 (Probab. Math. Statist. Vol. 44, 2024, pp. 157-178),
https://arxiv.org/abs/2304.09737. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_09737.Basic
public import PaperLib.MeasureTheory.Measure.TotalVariationTopology
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Marginals, Polynomial Representation, and Frontier/Interior on the Boolean Cube

Formalization of Section 2.2 of Root and Kon, *The Topology of Negatively
Associated Distributions* (`arXiv:2304.09737v1`): one-, two-, and block-dimensional marginals on
`{0, 1}^n`, polynomial reformulations of negative correlation and negative association in terms of
the simplex coordinates `ProbabilityMeasure.toMassVector`, finite-test uniform strict negative
association, closedness of `negCorrelatedSetBool` and `negAssociatedSetBool`, openness of
`strictlyNegCorrelatedSetBool` and `strictUpperSetNA_bool`, and the frontier inclusions and
nonempty interior theorem in both the weak and total variation topologies.

## Main declarations

* `Papers.arxiv_2304_09737.marginalBool`, `Papers.arxiv_2304_09737.marginalOneBool`,
  `Papers.arxiv_2304_09737.marginalTwoBool`,
  `Papers.arxiv_2304_09737.marginalBool_eq_sum_toMassVector`,
  `Papers.arxiv_2304_09737.marginalOneBool_eq_sum_toMassVector`,
  `Papers.arxiv_2304_09737.marginalTwoBool_eq_sum_toMassVector`,
  `Papers.arxiv_2304_09737.continuous_marginalBool`,
  `Papers.arxiv_2304_09737.continuous_marginalOneBool`,
  `Papers.arxiv_2304_09737.continuous_marginalTwoBool`.
* `Papers.arxiv_2304_09737.integral_coordBool_eq_marginalOneBool`,
  `Papers.arxiv_2304_09737.integral_coordBool_mul_eq_marginalTwoBool`,
  `Papers.arxiv_2304_09737.mem_negCorrelatedSetBool_iff_marginal`,
  `Papers.arxiv_2304_09737.mem_strictlyNegCorrelatedSetBool_iff_marginal`,
  `Papers.arxiv_2304_09737.covariance_bool_eq_sum_marginal`,
  `Papers.arxiv_2304_09737.mem_negAssociatedSetBool_iff_sum_marginal`.
* `Papers.arxiv_2304_09737.ncPolyBool`, `Papers.arxiv_2304_09737.naPolyBool`,
  `Papers.arxiv_2304_09737.eval_ncPolyBool_toMassVector`,
  `Papers.arxiv_2304_09737.eval_naPolyBool_toMassVector`,
  `Papers.arxiv_2304_09737.mem_negCorrelatedSetBool_iff_eval_ncPolyBool`,
  `Papers.arxiv_2304_09737.mem_negAssociatedSetBool_iff_eval_naPolyBool`,
  `Papers.arxiv_2304_09737.continuous_covariance_bool`.
* `Papers.arxiv_2304_09737.strictUpperSetNA_bool`,
  `Papers.arxiv_2304_09737.isOpen_strictUpperSetNA_bool`,
  `Papers.arxiv_2304_09737.strictUpperSetNA_bool_subset_interior`,
  `Papers.arxiv_2304_09737.strictUpperSetNA_bool_subset_strictlyNegAssociatedSetBool`,
  `Papers.arxiv_2304_09737.strictlyNAMeasureBool_mem_strictUpperSetNA_bool`,
  `Papers.arxiv_2304_09737.exists_finset_test_strictNA_bool`.
* `Papers.arxiv_2304_09737.isClosed_negCorrelatedSetBool`,
  `Papers.arxiv_2304_09737.isClosed_negAssociatedSetBool`,
  `Papers.arxiv_2304_09737.isOpen_strictlyNegCorrelatedSetBool`.
* `Papers.arxiv_2304_09737.frontier_negCorrelatedSetBool_subset`,
  `Papers.arxiv_2304_09737.frontier_negAssociatedSetBool_subset`,
  `Papers.arxiv_2304_09737.interior_negCorrelatedSetBool_nonempty`,
  `Papers.arxiv_2304_09737.interior_negAssociatedSetBool_nonempty`,
  `Papers.arxiv_2304_09737.tvInterior_negCorrelatedSetBool_nonempty`,
  `Papers.arxiv_2304_09737.tvInterior_negAssociatedSetBool_nonempty`,
  `Papers.arxiv_2304_09737.theorem_booleanCube_frontier_and_interior`.

## Source correspondence

* `\label{marginal}` and `\label{NCBoolean}` in `arXiv:2304.09737v1`, Section 2.2:
  `marginalBool`, `marginalOneBool`, `marginalTwoBool`, `integral_coordBool_eq_marginalOneBool`,
  `integral_coordBool_mul_eq_marginalTwoBool`, `mem_negCorrelatedSetBool_iff_marginal`,
  `mem_strictlyNegCorrelatedSetBool_iff_marginal`.
* `\label{NABoolean}`, and `\label{polynomialNA}` in
  `arXiv:2304.09737v1`, Section 2.2: `covariance_bool_eq_sum_marginal`,
  `mem_negAssociatedSetBool_iff_sum_marginal`, `ncPolyBool`, `naPolyBool`,
  `eval_ncPolyBool_toMassVector`, `eval_naPolyBool_toMassVector`,
  `mem_negCorrelatedSetBool_iff_eval_ncPolyBool`, `mem_negAssociatedSetBool_iff_eval_naPolyBool`.
* `\label{NAPolynomial2}` and Theorem 1 in `arXiv:2304.09737v1`, Section 2.2:
  `exists_finset_test_strictNA_bool`, `isClosed_negCorrelatedSetBool`,
  `isClosed_negAssociatedSetBool`, `isOpen_strictlyNegCorrelatedSetBool`,
  `isOpen_strictUpperSetNA_bool`, `strictUpperSetNA_bool_subset_interior`,
  `strictUpperSetNA_bool_subset_strictlyNegAssociatedSetBool`,
  `strictlyNAMeasureBool_mem_strictUpperSetNA_bool`, `frontier_negCorrelatedSetBool_subset`,
  `frontier_negAssociatedSetBool_subset`, `interior_negCorrelatedSetBool_nonempty`,
  `interior_negAssociatedSetBool_nonempty`, `tvInterior_negCorrelatedSetBool_nonempty`,
  `tvInterior_negAssociatedSetBool_nonempty`, `theorem_booleanCube_frontier_and_interior`.

## Formalization Notes

* Formalization note on `\label{NCBoolean}` and the first frontier inclusion of Theorem 1:
  negative correlation on `{0, 1}^n` restricts to distinct coordinate indices `i ≠ j` (as in
  `\label{NC}`); for `i = j`, `marginalTwoBool μ i i = marginalOneBool μ i`, which equals
  `marginalOneBool μ i * marginalOneBool μ i` only when `marginalOneBool μ i ∈ {0, 1}`. All
  characterizations and the boundary inclusion enforce `i ≠ j`.
* Formalization note on `\label{NAPolynomial2}` and the second frontier inclusion of Theorem 1:
  every monotone observable on a block `I` decomposes positively into indicators of nonempty
  proper upper sets (`monotone_eq_const_add_sum_upperSet_indicator`), yielding the finite test
  family of nonempty proper upper-set indicator pairs on disjoint blocks `(I, J)`. Its strict
  negativity locus `strictUpperSetNA_bool n` is an open subset of
  `interior (negAssociatedSetBool n)` containing `strictlyNAMeasureBool n`, and any measure in
  `frontier (negAssociatedSetBool n)` witnesses `cov = 0` for a globally non-constant monotone
  indicator pair without requiring `μ`-almost-everywhere non-constancy exclusions.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_09737

open ProbabilityTheory

/-! ### 1. Marginals on the Boolean cube -/

section BooleanMarginals

/-- Marginal probability `μ^{(I)}(y)` of a block configuration `y : (i : I) → Bool` under `μ`. -/
def marginalBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (I : Finset (Fin n))
    (y : (i : I) → Bool) : ℝ :=
  (μ : Measure (Fin n → Bool)).real {x | ∀ i : I, x i.1 = y i}

theorem marginalBool_def {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (I : Finset (Fin n))
    (y : (i : I) → Bool) :
    marginalBool μ I y = (μ : Measure (Fin n → Bool)).real {x | ∀ i : I, x i.1 = y i} := by rfl

/-- One-dimensional marginal probability `μ^{(i)}(1) = μ {x | x i = true}`. -/
def marginalOneBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (i : Fin n) : ℝ :=
  (μ : Measure (Fin n → Bool)).real {x | x i = true}

theorem marginalOneBool_def {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (i : Fin n) :
    marginalOneBool μ i = (μ : Measure (Fin n → Bool)).real {x | x i = true} := by rfl

/-- Two-dimensional marginal probability `μ^{(i,j)}(1, 1) = μ {x | x i = true ∧ x j = true}`. -/
def marginalTwoBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (i j : Fin n) : ℝ :=
  (μ : Measure (Fin n → Bool)).real {x | x i = true ∧ x j = true}

theorem marginalTwoBool_def {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (i j : Fin n) :
    marginalTwoBool μ i j = (μ : Measure (Fin n → Bool)).real {x | x i = true ∧ x j = true} := by
  rfl

private lemma measureReal_setOf_eq_sum_toMassVector {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → Bool)) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    (μ : Measure (Fin n → Bool)).real {x | P x} =
      ∑ x ∈ Finset.univ.filter P, μ.toMassVector x := by
  classical
  have hset : ({x : Fin n → Bool | P x}) =
      ((Finset.univ.filter P : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    ext x; simp
  rw [hset, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ProbabilityMeasure.toMassVector_apply]

/-- Explicit finite-sum formula for `marginalBool` in terms of `μ.toMassVector`. -/
theorem marginalBool_eq_sum_toMassVector {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (I : Finset (Fin n)) (y : (i : I) → Bool) :
    marginalBool μ I y =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ i : I, x i.1 = y i),
        μ.toMassVector x := by
  classical
  rw [marginalBool_def]
  exact measureReal_setOf_eq_sum_toMassVector μ _

/-- Explicit finite-sum formula for `marginalOneBool` in terms of `μ.toMassVector`. -/
theorem marginalOneBool_eq_sum_toMassVector {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (i : Fin n) :
    marginalOneBool μ i =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true), μ.toMassVector x := by
  classical
  rw [marginalOneBool_def]
  exact measureReal_setOf_eq_sum_toMassVector μ _

/-- Explicit finite-sum formula for `marginalTwoBool` in terms of `μ.toMassVector`. -/
theorem marginalTwoBool_eq_sum_toMassVector {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (i j : Fin n) :
    marginalTwoBool μ i j =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true ∧ x j = true),
        μ.toMassVector x := by
  classical
  rw [marginalTwoBool_def]
  exact measureReal_setOf_eq_sum_toMassVector μ _

private lemma continuous_toMassVector_apply {n : ℕ} (x : Fin n → Bool) :
    Continuous fun μ : ProbabilityMeasure (Fin n → Bool) ↦ μ.toMassVector x :=
  (continuous_apply x).comp ProbabilityMeasure.isEmbedding_toMassVector.continuous

/-- The block marginal `μ ↦ marginalBool μ I y` is continuous on
`ProbabilityMeasure (Fin n → Bool)`. -/
theorem continuous_marginalBool {n : ℕ} (I : Finset (Fin n)) (y : (i : I) → Bool) :
    Continuous fun μ : ProbabilityMeasure (Fin n → Bool) ↦ marginalBool μ I y := by
  classical
  simp_rw [marginalBool_eq_sum_toMassVector]
  exact continuous_finsetSum _ fun x _ ↦ continuous_toMassVector_apply x

/-- The one-dimensional marginal `μ ↦ marginalOneBool μ i` is continuous on
`ProbabilityMeasure (Fin n → Bool)`. -/
theorem continuous_marginalOneBool {n : ℕ} (i : Fin n) :
    Continuous fun μ : ProbabilityMeasure (Fin n → Bool) ↦ marginalOneBool μ i := by
  classical
  simp_rw [marginalOneBool_eq_sum_toMassVector]
  exact continuous_finsetSum _ fun x _ ↦ continuous_toMassVector_apply x

/-- The two-dimensional marginal `μ ↦ marginalTwoBool μ i j` is continuous on
`ProbabilityMeasure (Fin n → Bool)`. -/
theorem continuous_marginalTwoBool {n : ℕ} (i j : Fin n) :
    Continuous fun μ : ProbabilityMeasure (Fin n → Bool) ↦ marginalTwoBool μ i j := by
  classical
  simp_rw [marginalTwoBool_eq_sum_toMassVector]
  exact continuous_finsetSum _ fun x _ ↦ continuous_toMassVector_apply x

private lemma memLp_two_bool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (f : (Fin n → Bool) → ℝ) : MemLp f 2 (μ : Measure (Fin n → Bool)) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ y : Fin n → Bool, |f y|) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)

private lemma integrable_bool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (f : (Fin n → Bool) → ℝ) : Integrable f (μ : Measure (Fin n → Bool)) :=
  (memLp_two_bool μ f).integrable one_le_two

private lemma integral_indicator_setOf_eq_measureReal {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → Bool)) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    ∫ x : Fin n → Bool, (if P x then (1 : ℝ) else 0) ∂(μ : Measure (Fin n → Bool)) =
      (μ : Measure (Fin n → Bool)).real {x | P x} := by
  rw [integral_fintype (integrable_bool μ _), measureReal_setOf_eq_sum_toMassVector]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, ProbabilityMeasure.toMassVector_apply]
  split_ifs <;> ring

/-- On `{0, 1}^n`, the expectation of coordinate `x i` equals `marginalOneBool μ i`. -/
theorem integral_coordBool_eq_marginalOneBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (i : Fin n) :
    ∫ x, (if x i then (1 : ℝ) else 0) ∂(μ : Measure (Fin n → Bool)) = marginalOneBool μ i := by
  rw [marginalOneBool_def, ← integral_indicator_setOf_eq_measureReal μ (fun x ↦ x i = true)]

/-- On `{0, 1}^n`, the expectation of the product `x i * x j` equals `marginalTwoBool μ i j`. -/
theorem integral_coordBool_mul_eq_marginalTwoBool {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → Bool)) (i j : Fin n) :
    ∫ x, (if x i then (1 : ℝ) else 0) * (if x j then (1 : ℝ) else 0)
        ∂(μ : Measure (Fin n → Bool)) = marginalTwoBool μ i j := by
  rw [marginalTwoBool_def,
    ← integral_indicator_setOf_eq_measureReal μ (fun x ↦ x i = true ∧ x j = true)]
  congr 1; ext x; cases x i <;> cases x j <;> simp

/-- Negative correlation on `{0, 1}^n` holds if and only if
`marginalTwoBool μ i j ≤ marginalOneBool μ i * marginalOneBool μ j` for all `i ≠ j`. -/
theorem mem_negCorrelatedSetBool_iff_marginal {n : ℕ} {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negCorrelatedSetBool n ↔
      ∀ i j : Fin n, i ≠ j → marginalTwoBool μ i j ≤ marginalOneBool μ i * marginalOneBool μ j := by
  rw [mem_negCorrelatedSetBool_iff, isNegCorrelated_iff]
  constructor
  · intro h i j hij
    have hle := (h.2 hij).2
    simpa only [integral_coordBool_mul_eq_marginalTwoBool,
      integral_coordBool_eq_marginalOneBool] using hle
  · intro h
    refine ⟨fun _ ↦ integrable_bool μ _, fun i j hij ↦ ⟨integrable_bool μ _, ?_⟩⟩
    simpa only [integral_coordBool_mul_eq_marginalTwoBool,
      integral_coordBool_eq_marginalOneBool] using h i j hij

/-- Strict negative correlation on `{0, 1}^n` holds if and only if
`marginalTwoBool μ i j < marginalOneBool μ i * marginalOneBool μ j` for all `i ≠ j`. -/
theorem mem_strictlyNegCorrelatedSetBool_iff_marginal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ strictlyNegCorrelatedSetBool n ↔
      ∀ i j : Fin n, i ≠ j → marginalTwoBool μ i j < marginalOneBool μ i * marginalOneBool μ j := by
  rw [mem_strictlyNegCorrelatedSetBool_iff, isStrictlyNegCorrelated_iff]
  constructor
  · intro h i j hij
    have hlt := (h.2 hij).2
    simpa only [integral_coordBool_mul_eq_marginalTwoBool,
      integral_coordBool_eq_marginalOneBool] using hlt
  · intro h
    refine ⟨fun _ ↦ integrable_bool μ _, fun i j hij ↦ ⟨integrable_bool μ _, ?_⟩⟩
    simpa only [integral_coordBool_mul_eq_marginalTwoBool,
      integral_coordBool_eq_marginalOneBool] using h i j hij

private lemma integral_block_eq_sum_marginal {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (I : Finset (Fin n)) (f : ((i : I) → Bool) → ℝ) :
    ∫ x, f (fun i ↦ x i.1) ∂(μ : Measure (Fin n → Bool)) =
      ∑ y : (i : I) → Bool, f y * marginalBool μ I y := by
  classical
  rw [integral_fintype (integrable_bool μ _)]
  have hpart : ∀ x : Fin n → Bool,
      (μ : Measure (Fin n → Bool)).real {x} * f (fun i ↦ x i.1) =
        ∑ y : (i : I) → Bool,
          if (∀ i : I, x i.1 = y i) then f y * (μ : Measure (Fin n → Bool)).real {x} else 0 := by
    intro x
    rw [Finset.sum_eq_single (fun i : I ↦ x i.1)]
    · simp [mul_comm]
    · intro y _ hy
      have hnot : ¬ ∀ i : I, x i.1 = y i := fun h ↦ hy (funext fun i ↦ (h i).symm)
      exact ite_eq_right (fun h ↦ absurd h hnot)
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [smul_eq_mul, hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [marginalBool_eq_sum_toMassVector, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ProbabilityMeasure.toMassVector_apply]

private lemma integral_block_mul_eq_sum_joint {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (I J : Finset (Fin n)) (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ) :
    ∫ x, f (fun i ↦ x i.1) * g (fun j ↦ x j.1) ∂(μ : Measure (Fin n → Bool)) =
      ∑ y : (i : I) → Bool, ∑ z : (j : J) → Bool,
        f y * g z *
          (μ : Measure (Fin n → Bool)).real
            {x | (∀ i : I, x i.1 = y i) ∧ (∀ j : J, x j.1 = z j)} := by
  classical
  rw [integral_fintype (integrable_bool μ _)]
  have hpart : ∀ x : Fin n → Bool,
      (μ : Measure (Fin n → Bool)).real {x} * (f (fun i ↦ x i.1) * g (fun j ↦ x j.1)) =
        ∑ y : (i : I) → Bool, ∑ z : (j : J) → Bool,
          if (∀ i : I, x i.1 = y i) ∧ (∀ j : J, x j.1 = z j) then
            f y * g z * (μ : Measure (Fin n → Bool)).real {x}
          else 0 := by
    intro x
    rw [Finset.sum_eq_single (fun i : I ↦ x i.1)]
    · rw [Finset.sum_eq_single (fun j : J ↦ x j.1)]
      · simp [mul_comm, mul_assoc]
      · intro z _ hz
        have hnot : ¬ ((∀ i : I, x i.1 = x i.1) ∧ (∀ j : J, x j.1 = z j)) := fun h ↦
          hz (funext fun j ↦ (h.2 j).symm)
        exact ite_eq_right (fun h ↦ absurd h hnot)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro y _ hy
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hnot : ¬ ((∀ i : I, x i.1 = y i) ∧ (∀ j : J, x j.1 = z j)) := fun h ↦
        hy (funext fun i ↦ (h.1 i).symm)
      exact ite_eq_right (fun h ↦ absurd h hnot)
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [smul_eq_mul, hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [measureReal_setOf_eq_sum_toMassVector, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ProbabilityMeasure.toMassVector_apply]

/-- Marginal covariance expansion on `{0, 1}^n`: for any coordinate blocks `I, J : Finset (Fin n)`
and functions `f, g` on `{0, 1}^I` and `{0, 1}^J`,
`cov[f(x_I), g(x_J); μ]` equals
`∑ y, ∑ z, f y * g z * (μ {x | x_I = y ∧ x_J = z} - marginalBool μ I y * marginalBool μ J z)`. -/
theorem covariance_bool_eq_sum_marginal {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (I J : Finset (Fin n)) (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ) :
    cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1); (μ : Measure (Fin n → Bool))] =
      ∑ y : (i : I) → Bool, ∑ z : (j : J) → Bool,
        f y * g z *
          ((μ : Measure (Fin n → Bool)).real
            {x | (∀ i : I, x i.1 = y i) ∧ (∀ j : J, x j.1 = z j)} -
            marginalBool μ I y * marginalBool μ J z) := by
  rw [covariance_eq_sub (memLp_two_bool μ _) (memLp_two_bool μ _)]
  simp only [Pi.mul_apply]
  rw [integral_block_mul_eq_sum_joint μ I J f g, integral_block_eq_sum_marginal μ I f,
    integral_block_eq_sum_marginal μ J g, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- Marginal characterization of negative association on `{0, 1}^n`: `μ ∈ negAssociatedSetBool n`
if and only if the marginal sum in `covariance_bool_eq_sum_marginal` is nonpositive for all
disjoint `I, J` and monotone `f, g`. -/
theorem mem_negAssociatedSetBool_iff_sum_marginal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negAssociatedSetBool n ↔
      ∀ I J : Finset (Fin n), Disjoint I J →
        ∀ (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ),
          Monotone f → Monotone g →
          ∑ y : (i : I) → Bool, ∑ z : (j : J) → Bool,
            f y * g z *
              ((μ : Measure (Fin n → Bool)).real
                {x | (∀ i : I, x i.1 = y i) ∧ (∀ j : J, x j.1 = z j)} -
                marginalBool μ I y * marginalBool μ J z) ≤ 0 := by
  rw [mem_negAssociatedSetBool_iff, isNegAssociated_iff]
  simp_rw [covariance_bool_eq_sum_marginal]
  constructor
  · intro h I J hIJ f g hf hg
    exact h hIJ hf hg Measurable.of_discrete Measurable.of_discrete
      (memLp_two_bool μ _) (memLp_two_bool μ _)
  · intro h I J hIJ f g hf hg _ _ _ _
    exact h I J hIJ f g hf hg

end BooleanMarginals

/-! ### 2. Quadratic polynomial representation on the Boolean simplex -/

section PolynomialRepresentation

/-- Multivariate quadratic polynomial in the point-mass variables `X x` (`x : Fin n → Bool`)
representing `marginalTwoBool μ i j - marginalOneBool μ i * marginalOneBool μ j`. -/
def ncPolyBool {n : ℕ} (i j : Fin n) : MvPolynomial (Fin n → Bool) ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true ∧ x j = true), MvPolynomial.X x) -
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true), MvPolynomial.X x) *
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x j = true), MvPolynomial.X x)

theorem ncPolyBool_def {n : ℕ} (i j : Fin n) :
    ncPolyBool i j =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true ∧ x j = true),
        MvPolynomial.X x) -
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true), MvPolynomial.X x) *
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x j = true), MvPolynomial.X x) := by
  rfl

/-- Evaluating `ncPolyBool i j` at `μ.toMassVector` recovers
`marginalTwoBool μ i j - marginalOneBool μ i * marginalOneBool μ j`. -/
theorem eval_ncPolyBool_toMassVector {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    (i j : Fin n) :
    MvPolynomial.eval μ.toMassVector (ncPolyBool i j) =
      marginalTwoBool μ i j - marginalOneBool μ i * marginalOneBool μ j := by
  classical
  rw [ncPolyBool_def, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
    MvPolynomial.eval_sum, MvPolynomial.eval_sum, MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_X, ← marginalTwoBool_eq_sum_toMassVector,
    ← marginalOneBool_eq_sum_toMassVector]

/-- Multivariate quadratic polynomial in the point-mass variables `X x` (`x : Fin n → Bool`)
representing the covariance `cov[f(x_I), g(x_J); μ]`. -/
def naPolyBool {n : ℕ} {I J : Finset (Fin n)} (f : ((i : I) → Bool) → ℝ)
    (g : ((j : J) → Bool) → ℝ) : MvPolynomial (Fin n → Bool) ℝ :=
  ∑ y : (i : I) → Bool, ∑ z : (j : J) → Bool,
    MvPolynomial.C (f y * g z) *
      ((∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
          (∀ i : I, x i.1 = y i) ∧ (∀ j : J, x j.1 = z j)), MvPolynomial.X x) -
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ i : I, x i.1 = y i),
            MvPolynomial.X x) *
          (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ j : J, x j.1 = z j),
            MvPolynomial.X x))

theorem naPolyBool_def {n : ℕ} {I J : Finset (Fin n)} (f : ((i : I) → Bool) → ℝ)
    (g : ((j : J) → Bool) → ℝ) :
    naPolyBool f g =
      ∑ y : (i : I) → Bool, ∑ z : (j : J) → Bool,
        MvPolynomial.C (f y * g z) *
          ((∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
              (∀ i : I, x i.1 = y i) ∧ (∀ j : J, x j.1 = z j)), MvPolynomial.X x) -
            (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ i : I, x i.1 = y i),
                MvPolynomial.X x) *
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ j : J, x j.1 = z j),
                MvPolynomial.X x)) := by
  rfl

/-- Evaluating `naPolyBool f g` at `μ.toMassVector` recovers `cov[f(x_I), g(x_J); μ]`. -/
theorem eval_naPolyBool_toMassVector {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool))
    {I J : Finset (Fin n)} (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ) :
    MvPolynomial.eval μ.toMassVector (naPolyBool f g) =
      cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
        (μ : Measure (Fin n → Bool))] := by
  classical
  rw [naPolyBool_def, covariance_bool_eq_sum_marginal]
  simp_rw [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_sum, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← measureReal_setOf_eq_sum_toMassVector, ← marginalBool_eq_sum_toMassVector,
    ← marginalBool_eq_sum_toMassVector]

/-- Polynomial characterization of negative correlation on `{0, 1}^n`: `μ ∈ negCorrelatedSetBool n`
if and only if `MvPolynomial.eval μ.toMassVector (ncPolyBool i j) ≤ 0` for all `i ≠ j`. -/
theorem mem_negCorrelatedSetBool_iff_eval_ncPolyBool {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negCorrelatedSetBool n ↔
      ∀ i j : Fin n, i ≠ j → MvPolynomial.eval μ.toMassVector (ncPolyBool i j) ≤ 0 := by
  rw [mem_negCorrelatedSetBool_iff_marginal]
  simp_rw [eval_ncPolyBool_toMassVector, sub_nonpos]

/-- Polynomial characterization of negative association on `{0, 1}^n`: `μ ∈ negAssociatedSetBool n`
if and only if `MvPolynomial.eval μ.toMassVector (naPolyBool f g) ≤ 0` for all disjoint `I, J` and
all monotone `f, g`. -/
theorem mem_negAssociatedSetBool_iff_eval_naPolyBool {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ negAssociatedSetBool n ↔
      ∀ I J : Finset (Fin n), Disjoint I J →
        ∀ (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ),
          Monotone f → Monotone g → MvPolynomial.eval μ.toMassVector (naPolyBool f g) ≤ 0 := by
  rw [mem_negAssociatedSetBool_iff_sum_marginal]
  simp_rw [eval_naPolyBool_toMassVector, covariance_bool_eq_sum_marginal]

/-- Continuity of the block covariance functional `μ ↦ cov[f(x_I), g(x_J); μ]` on
`ProbabilityMeasure (Fin n → Bool)`. -/
theorem continuous_covariance_bool {n : ℕ} {I J : Finset (Fin n)}
    (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ) :
    Continuous fun μ : ProbabilityMeasure (Fin n → Bool) ↦
      cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
        (μ : Measure (Fin n → Bool))] := by
  have hcomp :
      (fun μ : ProbabilityMeasure (Fin n → Bool) ↦
        cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
          (μ : Measure (Fin n → Bool))]) =
        fun μ ↦ MvPolynomial.eval μ.toMassVector (naPolyBool f g) := by
    ext μ; exact (eval_naPolyBool_toMassVector μ f g).symm
  rw [hcomp]
  exact (MvPolynomial.continuous_eval (naPolyBool f g)).comp
    ProbabilityMeasure.isEmbedding_toMassVector.continuous

end PolynomialRepresentation

/-! ### 3. Finite upper-set reduction for strict NA and topological properties -/

section TopologicalProperties

/-- The set of probability measures on `Fin n → Bool` whose indicator covariances are strictly
negative for every pair of nonempty proper upper sets on disjoint coordinate blocks `(I, J)`. -/
def strictUpperSetNA_bool (n : ℕ) : Set (ProbabilityMeasure (Fin n → Bool)) :=
  {μ | ∀ I J : Finset (Fin n), Disjoint I J →
    ∀ (A : Set ((i : I) → Bool)) (B : Set ((j : J) → Bool)),
      IsUpperSet A → A.Nonempty → A ≠ Set.univ →
      IsUpperSet B → B.Nonempty → B ≠ Set.univ →
      cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
          fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
          (μ : Measure (Fin n → Bool))] < 0}

theorem strictUpperSetNA_bool_def (n : ℕ) :
    strictUpperSetNA_bool n =
      {μ : ProbabilityMeasure (Fin n → Bool) | ∀ I J : Finset (Fin n), Disjoint I J →
        ∀ (A : Set ((i : I) → Bool)) (B : Set ((j : J) → Bool)),
          IsUpperSet A → A.Nonempty → A ≠ Set.univ →
          IsUpperSet B → B.Nonempty → B ≠ Set.univ →
          cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
              fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] < 0} := by rfl

@[simp, grind =]
theorem mem_strictUpperSetNA_bool_iff {n : ℕ} {μ : ProbabilityMeasure (Fin n → Bool)} :
    μ ∈ strictUpperSetNA_bool n ↔
      ∀ I J : Finset (Fin n), Disjoint I J →
        ∀ (A : Set ((i : I) → Bool)) (B : Set ((j : J) → Bool)),
          IsUpperSet A → A.Nonempty → A ≠ Set.univ →
          IsUpperSet B → B.Nonempty → B ≠ Set.univ →
          cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
              fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] < 0 := by rfl

/-- The set `strictUpperSetNA_bool n` is open in the weak topology on
`ProbabilityMeasure (Fin n → Bool)`. -/
theorem isOpen_strictUpperSetNA_bool (n : ℕ) : IsOpen (strictUpperSetNA_bool n) := by
  have heq : strictUpperSetNA_bool n =
      ⋂ (I : Finset (Fin n)) (J : Finset (Fin n)) (_ : Disjoint I J)
        (A : Set ((i : I) → Bool)) (B : Set ((j : J) → Bool))
        (_ : IsUpperSet A) (_ : A.Nonempty) (_ : A ≠ Set.univ)
        (_ : IsUpperSet B) (_ : B.Nonempty) (_ : B ≠ Set.univ),
        {μ : ProbabilityMeasure (Fin n → Bool) |
          cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
              fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] < 0} := by
    ext μ; simp [mem_strictUpperSetNA_bool_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun I ↦ isOpen_iInter_of_finite fun J ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun A ↦
    isOpen_iInter_of_finite fun B ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt (continuous_covariance_bool _ _) continuous_const

/-- Every measure in `strictUpperSetNA_bool n` is negatively associated on `{0, 1}^n`. -/
theorem strictUpperSetNA_bool_subset_negAssociatedSetBool (n : ℕ) :
    strictUpperSetNA_bool n ⊆ negAssociatedSetBool n := fun _ hμ ↦
  isNegAssociated_bool_iff_upperSet.mpr fun I J hIJ A B hA hAne hAu hB hBne hBu ↦
    (hμ I J hIJ A B hA hAne hAu hB hBne hBu).le

/-- Every measure in `strictUpperSetNA_bool n` lies in the weak interior of
`negAssociatedSetBool n`. -/
theorem strictUpperSetNA_bool_subset_interior (n : ℕ) :
    strictUpperSetNA_bool n ⊆ interior (negAssociatedSetBool n) :=
  interior_maximal (strictUpperSetNA_bool_subset_negAssociatedSetBool n)
    (isOpen_strictUpperSetNA_bool n)

private lemma exists_pos_cov_neg_of_mem_strictUpperSetNA_bool {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} (hμ : μ ∈ strictUpperSetNA_bool n) :
    ∃ ε > 0, ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
      ∀ ⦃A : Set ((i : I) → Bool)⦄ ⦃B : Set ((j : J) → Bool)⦄,
        IsUpperSet A → A.Nonempty → A ≠ Set.univ →
        IsUpperSet B → B.Nonempty → B ≠ Set.univ →
        cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
            fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
            (μ : Measure (Fin n → Bool))] ≤ -ε := by
  classical
  let T : Type :=
    Σ (I : Finset (Fin n)) (J : Finset (Fin n)),
      { _hIJ : Disjoint I J // True } ×
      { A : Set ((i : I) → Bool) // IsUpperSet A ∧ A.Nonempty ∧ A ≠ Set.univ } ×
      { B : Set ((j : J) → Bool) // IsUpperSet B ∧ B.Nonempty ∧ B ≠ Set.univ }
  let val : T → ℝ := fun t ↦
    -cov[fun x ↦ t.2.2.2.1.1.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
        fun x ↦ t.2.2.2.2.1.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
        (μ : Measure (Fin n → Bool))]
  have hval_pos : ∀ t : T, 0 < val t := fun ⟨I, J, ⟨hIJ, _⟩, ⟨A, hA1, hA2, hA3⟩,
      ⟨B, hB1, hB2, hB3⟩⟩ ↦
    neg_pos.mpr (hμ I J hIJ A B hA1 hA2 hA3 hB1 hB2 hB3)
  by_cases hT : Nonempty T
  · let _ := Fintype.ofFinite T
    let S : Finset ℝ := Finset.univ.image val
    have hS : S.Nonempty := Finset.univ_nonempty.image val
    let ε : ℝ := S.min' hS
    have hε_pos : 0 < ε := by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (S.min'_mem hS)
      change 0 < S.min' hS
      rw [← ht]
      exact hval_pos t
    refine ⟨ε, hε_pos, fun I J hIJ A B hA1 hA2 hA3 hB1 hB2 hB3 ↦ ?_⟩
    let t : T := ⟨I, J, ⟨hIJ, trivial⟩, ⟨A, hA1, hA2, hA3⟩, ⟨B, hB1, hB2, hB3⟩⟩
    have hle : ε ≤ val t := S.min'_le (val t) (Finset.mem_image_of_mem val (Finset.mem_univ t))
    dsimp [val] at hle
    linarith
  · refine ⟨1, one_pos, fun I J hIJ A B hA1 hA2 hA3 hB1 hB2 hB3 ↦ ?_⟩
    exact absurd ⟨I, J, ⟨hIJ, trivial⟩, ⟨A, hA1, hA2, hA3⟩, ⟨B, hB1, hB2, hB3⟩⟩ hT

private lemma monotone_nonneg_osc_pos_of_not_ae_const {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} {S : Finset (Fin n)}
    {f : ((s : S) → Bool) → ℝ} (hf : Monotone f)
    (hfc : ¬ ∃ c, (fun x : Fin n → Bool ↦ f (fun s ↦ x s.1)) =ᵐ[(μ : Measure (Fin n → Bool))]
      fun _ ↦ c) :
    0 < f (fun _ ↦ true) - f (fun _ ↦ false) :=
  sub_pos.mpr (lt_of_le_of_ne (hf fun _ ↦ Bool.false_le _) fun heq ↦
    hfc ⟨f (fun _ ↦ false), Eventually.of_forall fun _ ↦ le_antisymm
      ((hf fun _ ↦ Bool.le_true _).trans heq.symm.le) (hf fun _ ↦ Bool.false_le _)⟩)

/-- Every measure in `strictUpperSetNA_bool n` is strictly negatively associated on `{0, 1}^n`. -/
theorem strictUpperSetNA_bool_subset_strictlyNegAssociatedSetBool (n : ℕ) :
    strictUpperSetNA_bool n ⊆ strictlyNegAssociatedSetBool n := by
  intro μ hμ
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_cov_neg_of_mem_strictUpperSetNA_bool hμ
  rw [mem_strictlyNegAssociatedSetBool_iff, isStrictlyNegAssociated_iff]
  intro I J hIJ f g hf hg _ _ _ _ hfc hgc
  have hcov := covariance_le_neg_of_forall_upperSet_le_neg hε hIJ hf hg
  have hp : 0 < ε * (f (fun _ ↦ true) - f (fun _ ↦ false)) *
      (g (fun _ ↦ true) - g (fun _ ↦ false)) :=
    mul_pos (mul_pos hε_pos (monotone_nonneg_osc_pos_of_not_ae_const hf hfc))
      (monotone_nonneg_osc_pos_of_not_ae_const hg hgc)
  linarith

/-- The full-support witness `strictlyNAMeasureBool n` lies in `strictUpperSetNA_bool n`. -/
theorem strictlyNAMeasureBool_mem_strictUpperSetNA_bool (n : ℕ) :
    strictlyNAMeasureBool n ∈ strictUpperSetNA_bool n := by
  rw [mem_strictUpperSetNA_bool_iff]
  intro I J hIJ A B hA hAne hAu hB hBne hBu
  have hgap := strictlyNAMeasureBool_upperSet_cov_le hIJ hA hAne hAu hB hBne hBu
  have hpos : 0 < (((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) := by
    positivity
  linarith

private lemma monotone_indicator_upperSet_bool {ι : Type*} [Preorder ι] {U : Set ι}
    (hU : IsUpperSet U) : Monotone (U.indicator (fun _ : ι ↦ (1 : ℝ))) := by
  intro x y hxy
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hU hxy hx)]
  · by_cases hy : y ∈ U <;> simp [hx, hy]

private lemma not_const_indicator_of_nonempty_ne_univ {ι : Type*} {U : Set ι}
    (hUne : U.Nonempty) (hUuniv : U ≠ Set.univ) :
    ¬ ∃ c : ℝ, ∀ y : ι, U.indicator (fun _ ↦ (1 : ℝ)) y = c := by
  rintro ⟨c, hc⟩
  obtain ⟨y₁, hy₁⟩ := hUne
  have hnot : ∃ y₀ : ι, y₀ ∉ U := by
    by_contra hall
    push Not at hall
    exact hUuniv (Set.eq_univ_of_forall hall)
  rcases hnot with ⟨y₀, hy₀⟩
  have hc1 : (1 : ℝ) = c := by simpa [Set.indicator_of_mem hy₁] using hc y₁
  have hc0 : (0 : ℝ) = c := by simpa [Set.indicator_of_notMem hy₀] using hc y₀
  linarith

/-- Finite test-family characterization for uniform strict negative association on `{0, 1}^n`:
there exists a finite list of disjoint-block indicator pairs such that whenever all pairs in this
list have polynomial value `< -ε` at `μ.toMassVector` (for `ε > 0`), `μ` satisfies the uniform
covariance bound `cov[f(x_I), g(x_J); μ] ≤ -ε * (f ⊤ - f ⊥) * (g ⊤ - g ⊥)` for all monotone
`f, g` (and in particular `μ ∈ strictUpperSetNA_bool n` and
`μ ∈ strictlyNegAssociatedSetBool n`). Moreover, `strictlyNAMeasureBool n` realizes this strict
finite-test condition for a positive `ε`. -/
theorem exists_finset_test_strictNA_bool (n : ℕ) :
    ∃ tests : List (Σ (I J : Finset (Fin n)),
        (((i : I) → Bool) → ℝ) × (((j : J) → Bool) → ℝ)),
      (∀ t ∈ tests, Disjoint t.1 t.2.1 ∧ Monotone t.2.2.1 ∧ Monotone t.2.2.2 ∧
        (¬ ∃ c, ∀ y, t.2.2.1 y = c) ∧ (¬ ∃ c, ∀ z, t.2.2.2 z = c)) ∧
      (∀ (μ : ProbabilityMeasure (Fin n → Bool)) {ε : ℝ}, 0 < ε →
        (∀ t ∈ tests, MvPolynomial.eval μ.toMassVector (naPolyBool t.2.2.1 t.2.2.2) < -ε) →
        μ ∈ strictUpperSetNA_bool n ∧ μ ∈ strictlyNegAssociatedSetBool n ∧
          ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
            ∀ ⦃f : ((i : I) → Bool) → ℝ⦄ ⦃g : ((j : J) → Bool) → ℝ⦄,
              Monotone f → Monotone g →
              cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
                  (μ : Measure (Fin n → Bool))] ≤
                -ε * (f (fun _ ↦ true) - f (fun _ ↦ false)) *
                  (g (fun _ ↦ true) - g (fun _ ↦ false))) ∧
      (∃ ε > 0, ∀ t ∈ tests,
        MvPolynomial.eval (strictlyNAMeasureBool n).toMassVector
          (naPolyBool t.2.2.1 t.2.2.2) < -ε) := by
  classical
  let P : Type :=
    Σ (I : Finset (Fin n)) (J : Finset (Fin n)),
      { _hIJ : Disjoint I J // True } ×
      { A : Set ((i : I) → Bool) // IsUpperSet A ∧ A.Nonempty ∧ A ≠ Set.univ } ×
      { B : Set ((j : J) → Bool) // IsUpperSet B ∧ B.Nonempty ∧ B ≠ Set.univ }
  let _ := Fintype.ofFinite P
  let mkTest : P → Σ (I J : Finset (Fin n)), (((i : I) → Bool) → ℝ) × (((j : J) → Bool) → ℝ) :=
    fun p ↦ ⟨p.1, p.2.1,
      (p.2.2.2.1.1.indicator (fun _ ↦ (1 : ℝ)), p.2.2.2.2.1.indicator (fun _ ↦ (1 : ℝ)))⟩
  refine ⟨Finset.univ.toList.map mkTest, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    rcases p with ⟨I, J, ⟨hIJ, _⟩, ⟨A, hA1, hA2, hA3⟩, ⟨B, hB1, hB2, hB3⟩⟩
    exact ⟨hIJ, monotone_indicator_upperSet_bool hA1, monotone_indicator_upperSet_bool hB1,
      not_const_indicator_of_nonempty_ne_univ hA2 hA3,
      not_const_indicator_of_nonempty_ne_univ hB2 hB3⟩
  · intro μ ε hε htests
    have hupper : ∀ ⦃I J : Finset (Fin n)⦄, Disjoint I J →
        ∀ ⦃A : Set ((i : I) → Bool)⦄ ⦃B : Set ((j : J) → Bool)⦄,
          IsUpperSet A → A.Nonempty → A ≠ Set.univ →
          IsUpperSet B → B.Nonempty → B ≠ Set.univ →
          cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
              fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] ≤ -ε := by
      intro I J hIJ A B hA1 hA2 hA3 hB1 hB2 hB3
      let p : P := ⟨I, J, ⟨hIJ, trivial⟩, ⟨A, hA1, hA2, hA3⟩, ⟨B, hB1, hB2, hB3⟩⟩
      have hmem : mkTest p ∈ Finset.univ.toList.map mkTest :=
        List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
      have hlt := htests (mkTest p) hmem
      rw [eval_naPolyBool_toMassVector] at hlt
      exact hlt.le
    have hstrictUpper : μ ∈ strictUpperSetNA_bool n := by
      rw [mem_strictUpperSetNA_bool_iff]
      intro I J hIJ A B hA1 hA2 hA3 hB1 hB2 hB3
      exact (hupper hIJ hA1 hA2 hA3 hB1 hB2 hB3).trans_lt (neg_neg_iff_pos.mpr hε)
    exact ⟨hstrictUpper, strictUpperSetNA_bool_subset_strictlyNegAssociatedSetBool n hstrictUpper,
      fun I J hIJ f g hf hg ↦ covariance_le_neg_of_forall_upperSet_le_neg hupper hIJ hf hg⟩
  · let ε₀ : ℝ := (((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) / 2
    have hε₀ : 0 < ε₀ := by positivity
    refine ⟨ε₀, hε₀, fun t ht ↦ ?_⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    rcases p with ⟨I, J, ⟨hIJ, _⟩, ⟨A, hA1, hA2, hA3⟩, ⟨B, hB1, hB2, hB3⟩⟩
    rw [eval_naPolyBool_toMassVector]
    have hle := strictlyNAMeasureBool_upperSet_cov_le hIJ hA1 hA2 hA3 hB1 hB2 hB3
    have hgap : 0 < (((1 / (2 * (4 : ℝ) ^ n)) ^ (n * (n - 1))) / (2 * (4 : ℝ) ^ n)) := by
      positivity
    dsimp [mkTest, ε₀] at hle ⊢
    linarith

/-- The set `negCorrelatedSetBool n` is closed in `ProbabilityMeasure (Fin n → Bool)`. -/
theorem isClosed_negCorrelatedSetBool (n : ℕ) : IsClosed (negCorrelatedSetBool n) := by
  have heq : negCorrelatedSetBool n =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
        {μ : ProbabilityMeasure (Fin n → Bool) |
          marginalTwoBool μ i j ≤ marginalOneBool μ i * marginalOneBool μ j} := by
    ext μ; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_negCorrelatedSetBool_iff_marginal
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (continuous_marginalTwoBool i j)
    ((continuous_marginalOneBool i).mul (continuous_marginalOneBool j))

/-- The set `negAssociatedSetBool n` is closed in `ProbabilityMeasure (Fin n → Bool)`. -/
theorem isClosed_negAssociatedSetBool (n : ℕ) : IsClosed (negAssociatedSetBool n) := by
  have heq : negAssociatedSetBool n =
      ⋂ (I : Finset (Fin n)) (J : Finset (Fin n)) (_ : Disjoint I J)
        (A : Set ((i : I) → Bool)) (B : Set ((j : J) → Bool))
        (_ : IsUpperSet A) (_ : A.Nonempty) (_ : A ≠ Set.univ)
        (_ : IsUpperSet B) (_ : B.Nonempty) (_ : B ≠ Set.univ),
        {μ : ProbabilityMeasure (Fin n → Bool) |
          cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
              fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] ≤ 0} := by
    ext μ; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact isNegAssociated_bool_iff_upperSet
  rw [heq]
  refine isClosed_iInter fun I ↦ isClosed_iInter fun J ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (continuous_covariance_bool _ _) continuous_const

/-- The set `strictlyNegCorrelatedSetBool n` is open in `ProbabilityMeasure (Fin n → Bool)`. -/
theorem isOpen_strictlyNegCorrelatedSetBool (n : ℕ) :
    IsOpen (strictlyNegCorrelatedSetBool n) := by
  have heq : strictlyNegCorrelatedSetBool n =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
        {μ : ProbabilityMeasure (Fin n → Bool) |
          marginalTwoBool μ i j < marginalOneBool μ i * marginalOneBool μ j} := by
    ext μ; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_strictlyNegCorrelatedSetBool_iff_marginal
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt (continuous_marginalTwoBool i j)
    ((continuous_marginalOneBool i).mul (continuous_marginalOneBool j))

/-- Every measure in `strictlyNegCorrelatedSetBool n` lies in the weak interior of
`negCorrelatedSetBool n`. -/
theorem strictlyNegCorrelatedSetBool_subset_interior (n : ℕ) :
    strictlyNegCorrelatedSetBool n ⊆ interior (negCorrelatedSetBool n) :=
  interior_maximal (fun _ hμ ↦
    mem_negCorrelatedSetBool_iff.mpr (mem_strictlyNegCorrelatedSetBool_iff.mp hμ).isNegCorrelated)
    (isOpen_strictlyNegCorrelatedSetBool n)

/-- First frontier inclusion of Theorem 1: every measure in the topological boundary
`frontier (negCorrelatedSetBool n)` belongs to `negCorrelatedSetBool n` and achieves equality
`marginalTwoBool μ i j = marginalOneBool μ i * marginalOneBool μ j` for some `i ≠ j`. -/
theorem frontier_negCorrelatedSetBool_subset (n : ℕ) :
    frontier (negCorrelatedSetBool n) ⊆
      {μ ∈ negCorrelatedSetBool n |
        ∃ i j : Fin n, i ≠ j ∧
          marginalTwoBool μ i j = marginalOneBool μ i * marginalOneBool μ j} := by
  intro μ hμ
  rw [(isClosed_negCorrelatedSetBool n).frontier_eq] at hμ
  refine ⟨hμ.1, ?_⟩
  have hnot : μ ∉ strictlyNegCorrelatedSetBool n := fun hstrict ↦
    hμ.2 (strictlyNegCorrelatedSetBool_subset_interior n hstrict)
  rw [mem_strictlyNegCorrelatedSetBool_iff_marginal] at hnot
  push Not at hnot
  obtain ⟨i, j, hij, hge⟩ := hnot
  exact ⟨i, j, hij, le_antisymm (mem_negCorrelatedSetBool_iff_marginal.mp hμ.1 i j hij) hge⟩

/-- Second frontier inclusion of Theorem 1: every measure in the topological boundary
`frontier (negAssociatedSetBool n)` belongs to `negAssociatedSetBool n` and has zero covariance
for some pair of globally non-constant monotone functions `f, g` on disjoint blocks `(I, J)`. -/
theorem frontier_negAssociatedSetBool_subset (n : ℕ) :
    frontier (negAssociatedSetBool n) ⊆
      {μ ∈ negAssociatedSetBool n |
        ∃ (I J : Finset (Fin n)), Disjoint I J ∧
          ∃ (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ),
            Monotone f ∧ Monotone g ∧
            (¬ ∃ c, ∀ y, f y = c) ∧ (¬ ∃ c, ∀ z, g z = c) ∧
            cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] = 0} := by
  intro μ hμ
  rw [(isClosed_negAssociatedSetBool n).frontier_eq] at hμ
  refine ⟨hμ.1, ?_⟩
  have hnot : μ ∉ strictUpperSetNA_bool n := fun hstrict ↦
    hμ.2 (strictUpperSetNA_bool_subset_interior n hstrict)
  rw [mem_strictUpperSetNA_bool_iff] at hnot
  push Not at hnot
  obtain ⟨I, J, hIJ, A, B, hA1, hAne, hAu, hB1, hBne, hBu, hcov_ge⟩ := hnot
  have hcov_le :
      cov[fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x i.1),
          fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (fun j ↦ x j.1);
          (μ : Measure (Fin n → Bool))] ≤ 0 :=
    isNegAssociated_bool_iff_upperSet.mp hμ.1 I J hIJ A B hA1 hAne hAu hB1 hBne hBu
  exact ⟨I, J, hIJ, A.indicator (fun _ ↦ (1 : ℝ)), B.indicator (fun _ ↦ (1 : ℝ)),
    monotone_indicator_upperSet_bool hA1, monotone_indicator_upperSet_bool hB1,
    not_const_indicator_of_nonempty_ne_univ hAne hAu,
    not_const_indicator_of_nonempty_ne_univ hBne hBu,
    le_antisymm hcov_le hcov_ge⟩

/-- The weak interior of `negAssociatedSetBool n` is nonempty for all `n : ℕ`. -/
theorem interior_negAssociatedSetBool_nonempty (n : ℕ) :
    (interior (negAssociatedSetBool n)).Nonempty :=
  ⟨strictlyNAMeasureBool n,
    strictUpperSetNA_bool_subset_interior n (strictlyNAMeasureBool_mem_strictUpperSetNA_bool n)⟩

/-- The weak interior of `negCorrelatedSetBool n` is nonempty for all `n : ℕ`. -/
theorem interior_negCorrelatedSetBool_nonempty (n : ℕ) :
    (interior (negCorrelatedSetBool n)).Nonempty := by
  obtain ⟨μ, hμ⟩ := interior_negAssociatedSetBool_nonempty n
  exact ⟨μ, interior_mono (negAssociatedSetBool_subset_negCorrelatedSetBool n) hμ⟩

/-- The total-variation interior of `negAssociatedSetBool n` is nonempty for all `n : ℕ`. -/
theorem tvInterior_negAssociatedSetBool_nonempty (n : ℕ) :
    (@interior _ (ProbabilityMeasure.tvTopology (Fin n → Bool))
      (negAssociatedSetBool n)).Nonempty := by
  rw [ProbabilityMeasure.tvTopology_eq_weak_of_finite]
  exact interior_negAssociatedSetBool_nonempty n

/-- The total-variation interior of `negCorrelatedSetBool n` is nonempty for all `n : ℕ`. -/
theorem tvInterior_negCorrelatedSetBool_nonempty (n : ℕ) :
    (@interior _ (ProbabilityMeasure.tvTopology (Fin n → Bool))
      (negCorrelatedSetBool n)).Nonempty := by
  rw [ProbabilityMeasure.tvTopology_eq_weak_of_finite]
  exact interior_negCorrelatedSetBool_nonempty n

/-- **Theorem 1 (Root–Kon, Section 2.2) on the Boolean cube `{0, 1}^n`**:
1. `frontier (negCorrelatedSetBool n)` consists of negatively correlated distributions achieving
   `marginalTwoBool μ i j = marginalOneBool μ i * marginalOneBool μ j` for some `i ≠ j`;
2. `frontier (negAssociatedSetBool n)` consists of negatively associated distributions achieving
   zero covariance on some pair of globally non-constant monotone functions on disjoint blocks;
3. `interior (negCorrelatedSetBool n)` is nonempty in both the weak and total variation topologies;
4. `interior (negAssociatedSetBool n)` is nonempty in both the weak and total variation
   topologies. -/
theorem theorem_booleanCube_frontier_and_interior (n : ℕ) :
    (frontier (negCorrelatedSetBool n) ⊆
      {μ ∈ negCorrelatedSetBool n |
        ∃ i j : Fin n, i ≠ j ∧
          marginalTwoBool μ i j = marginalOneBool μ i * marginalOneBool μ j}) ∧
    (frontier (negAssociatedSetBool n) ⊆
      {μ ∈ negAssociatedSetBool n |
        ∃ (I J : Finset (Fin n)), Disjoint I J ∧
          ∃ (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ),
            Monotone f ∧ Monotone g ∧
            (¬ ∃ c, ∀ y, f y = c) ∧ (¬ ∃ c, ∀ z, g z = c) ∧
            cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
              (μ : Measure (Fin n → Bool))] = 0}) ∧
    (interior (negCorrelatedSetBool n)).Nonempty ∧
    (interior (negAssociatedSetBool n)).Nonempty ∧
    (@interior _ (ProbabilityMeasure.tvTopology (Fin n → Bool))
      (negCorrelatedSetBool n)).Nonempty ∧
    (@interior _ (ProbabilityMeasure.tvTopology (Fin n → Bool))
      (negAssociatedSetBool n)).Nonempty :=
  ⟨frontier_negCorrelatedSetBool_subset n,
   frontier_negAssociatedSetBool_subset n,
   interior_negCorrelatedSetBool_nonempty n,
   interior_negAssociatedSetBool_nonempty n,
   tvInterior_negCorrelatedSetBool_nonempty n,
   tvInterior_negAssociatedSetBool_nonempty n⟩

end TopologicalProperties

end Papers.arxiv_2304_09737
