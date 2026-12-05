module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Cirilo Alvarez, Nilton Rojas,
   "Statistical Hypothesis Testing for Information Value (IV)", arXiv:2309.13183,
   https://arxiv.org/abs/2309.13183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2309_13183.Defs

/-!
# Multinomial Covariance and Exact Variance Identities for Jeffreys Divergence

This module formalizes the variance expressions from Section 2 and Appendix A2 of Rojas, Alvarez,
and Rojas (`arXiv:2309.13183`) alongside the exact multinomial delta-method asymptotic variances
and their exact algebraic decomposition identities (under standard Lean axioms).

1. **Paper variance expressions and exact delta-method variances**: defines `paperV1` and
   `paperV2` matching `sample.tex` (lines 190–196) and proves agreement with Appendix A2
   (`paperV1_eq_appendix`). Defines the exact first-argument gradient `jeffreysGradP`, the
   one-trial multinomial covariance matrix `multinomialCovMatrix` (proved positive semidefinite in
   `posSemidef_multinomialCovMatrix`), and the true delta-method variances `trueV1` and `trueV2`.
2. **Sum-of-squares and positivity characterizations**: proves `trueV1_eq_sum`, `trueV2_eq_sum`,
   `paperV1_eq_sum_var`, and exact strict positivity equivalences (`0 < V ↔ p ≠ q`) for all four
   variance functionals (`paperV1_pos_iff`, `paperV2_pos_iff`, `trueV1_pos_iff`, `trueV2_pos_iff`).
3. **Exact variance discrepancy identities**: proves
   `trueV1_eq_paperV1_add_two_mul_jeffreysDivReal` and
   `trueV2_eq_paperV2_add_two_mul_jeffreysDivReal`, showing that `trueV1` and `paperV1` differ
   by `2 * jeffreysDivReal p q` (strictly positive whenever `p ≠ q`, `paperV1_lt_trueV1_of_ne`),
   and establishes measurability of all four functionals.

## Main declarations

- `Papers.arxiv_2309_13183.paperV1`, `Papers.arxiv_2309_13183.paperV2`,
  `Papers.arxiv_2309_13183.jeffreysGradP`, `Papers.arxiv_2309_13183.multinomialCovMatrix`,
  `Papers.arxiv_2309_13183.trueV1`, `Papers.arxiv_2309_13183.trueV2`.
- `Papers.arxiv_2309_13183.posSemidef_multinomialCovMatrix`,
  `Papers.arxiv_2309_13183.trueV1_eq_sum`, `Papers.arxiv_2309_13183.trueV1_pos_iff`,
  `Papers.arxiv_2309_13183.paperV1_eq_sum_var`, `Papers.arxiv_2309_13183.paperV1_pos_iff`.
- `Papers.arxiv_2309_13183.trueV1_eq_paperV1_add_two_mul_jeffreysDivReal`,
  `Papers.arxiv_2309_13183.trueV2_eq_paperV2_add_two_mul_jeffreysDivReal`,
  `Papers.arxiv_2309_13183.paperV1_lt_trueV1_of_ne`,
  `Papers.arxiv_2309_13183.paperV2_lt_trueV2_of_ne`.

## Source correspondence

Corresponds to `sample.tex`:
- Section 2 (displayed formulas for `V₁(p, q)` and `V₂(p, q)`, lines 190–196) and Appendix A2
  (variance computation, lines 428–444).

## Formalization Notes

In `sample.tex` (lines 190–196 and 431–443), the cross-covariance between `1 + log (p_j / q_j)`
and `- q_j / p_j` is dropped when passing from `(a_j - b_j)^2` and `(a_i - b_i) * (a_j - b_j)` to
`a_j^2 + b_j^2` and `a_i * a_j + b_i * b_j`. The exact missing cross-term equals
`2 * jeffreysDivReal p q` (`trueV1_eq_paperV1_add_two_mul_jeffreysDivReal`,
`trueV2_eq_paperV2_add_two_mul_jeffreysDivReal`), which is strictly positive whenever `p ≠ q`
(`paperV1_lt_trueV1_of_ne`, `paperV2_lt_trueV2_of_ne`).
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory Real WithLp
open scoped NNReal

namespace Papers.arxiv_2309_13183

section VarianceDefsAndIdentities

/-- First variance expression `V₁(p, q)` as stated in Section 2 of `sample.tex` (lines 190–191).
-/
def paperV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
    ((1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 +
      ((q.weights j : ℝ) / (p.weights j : ℝ)) ^ 2) -
  2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
    ((p.weights i : ℝ) * (p.weights j : ℝ) *
        (1 + Real.log ((p.weights i : ℝ) / (q.weights i : ℝ))) *
        (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) +
      (q.weights i : ℝ) * (q.weights j : ℝ))

/-- Definitional unfolding of `paperV1`. -/
theorem paperV1_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    paperV1 p q =
      ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
        ((1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 +
          ((q.weights j : ℝ) / (p.weights j : ℝ)) ^ 2) -
      2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
        ((p.weights i : ℝ) * (p.weights j : ℝ) *
            (1 + Real.log ((p.weights i : ℝ) / (q.weights i : ℝ))) *
            (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) +
          (q.weights i : ℝ) * (q.weights j : ℝ)) := rfl

/-- Agreement between `paperV1` and the factored form in Appendix A2 of `sample.tex` (line 433)
when `p` has strictly positive weights. -/
theorem paperV1_eq_appendix {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) :
    paperV1 p q =
      ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
        ((1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) ^ 2 +
          ((q.weights j : ℝ) / (p.weights j : ℝ)) ^ 2) -
      2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
        (p.weights i : ℝ) * (p.weights j : ℝ) *
          ((1 + Real.log ((p.weights i : ℝ) / (q.weights i : ℝ))) *
              (1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))) +
            ((q.weights i : ℝ) * (q.weights j : ℝ)) /
              ((p.weights i : ℝ) * (p.weights j : ℝ))) := by
  rw [paperV1_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hp.ne_zero i, hp.ne_zero j]

/-- Second variance expression `V₂(p, q)` from Section 2 of `sample.tex` (lines 195–196),
equal to `paperV1 q p`. -/
def paperV2 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  paperV1 q p

/-- Symmetry identification `paperV2 p q = paperV1 q p`. -/
theorem paperV2_eq_paperV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    paperV2 p q = paperV1 q p := rfl

/-- Explicit expansion of `paperV2` matching Section 2 of `sample.tex` (lines 195–196). -/
theorem paperV2_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    paperV2 p q =
      ∑ j : Fin r, (q.weights j : ℝ) * (1 - (q.weights j : ℝ)) *
        ((1 + Real.log ((q.weights j : ℝ) / (p.weights j : ℝ))) ^ 2 +
          ((p.weights j : ℝ) / (q.weights j : ℝ)) ^ 2) -
      2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
        ((q.weights i : ℝ) * (q.weights j : ℝ) *
            (1 + Real.log ((q.weights i : ℝ) / (p.weights i : ℝ))) *
            (1 + Real.log ((q.weights j : ℝ) / (p.weights j : ℝ))) +
          (p.weights i : ℝ) * (p.weights j : ℝ)) := rfl

/-- Partial-derivative gradient `∇ₚ J(p, q)` of the first argument in `EuclideanSpace ℝ (Fin r)`,
with `j`-th coordinate `1 + log (p_j / q_j) - q_j / p_j`. -/
def jeffreysGradP {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j ↦
    1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) - (q.weights j : ℝ) / (p.weights j : ℝ)

/-- Definitional unfolding of `jeffreysGradP`. -/
theorem jeffreysGradP_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    jeffreysGradP p q =
      WithLp.toLp 2 fun j ↦
        1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) -
          (q.weights j : ℝ) / (p.weights j : ℝ) := rfl

/-- Coordinate evaluation of `jeffreysGradP`. -/
@[simp, grind =]
theorem jeffreysGradP_apply {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) :
    jeffreysGradP p q j =
      1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) -
        (q.weights j : ℝ) / (p.weights j : ℝ) := rfl

/-- One-trial multinomial covariance matrix `diag(p) - p pᵀ` on `Fin r`. -/
def multinomialCovMatrix {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (fun j ↦ (p.weights j : ℝ)) -
    Matrix.vecMulVec (fun j ↦ (p.weights j : ℝ)) (fun j ↦ (p.weights j : ℝ))

/-- Definitional unfolding of `multinomialCovMatrix`. -/
theorem multinomialCovMatrix_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    multinomialCovMatrix p =
      Matrix.diagonal (fun j ↦ (p.weights j : ℝ)) -
        Matrix.vecMulVec (fun j ↦ (p.weights j : ℝ)) (fun j ↦ (p.weights j : ℝ)) := rfl

/-- Entrywise evaluation of `multinomialCovMatrix`. -/
@[simp, grind =]
theorem multinomialCovMatrix_apply {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (i j : Fin r) :
    multinomialCovMatrix p i j =
      (if i = j then (p.weights i : ℝ) else 0) - (p.weights i : ℝ) * (p.weights j : ℝ) := by
  simp [multinomialCovMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Exact delta-method asymptotic variance contribution `V₁*(p, q) = ∇ₚJᵀ Σₚ ∇ₚJ` of the first
sample. -/
def trueV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  (jeffreysGradP p q).ofLp ⬝ᵥ (multinomialCovMatrix p).mulVec (jeffreysGradP p q).ofLp

/-- Definitional unfolding of `trueV1`. -/
theorem trueV1_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueV1 p q =
      (jeffreysGradP p q).ofLp ⬝ᵥ (multinomialCovMatrix p).mulVec (jeffreysGradP p q).ofLp :=
  rfl

/-- Exact delta-method asymptotic variance contribution `V₂*(p, q) = V₁*(q, p)` of the second
sample. -/
def trueV2 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : ℝ :=
  trueV1 q p

/-- Symmetry identification `trueV2 p q = trueV1 q p`. -/
theorem trueV2_eq_trueV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueV2 p q = trueV1 q p := rfl

/-- Definitional unfolding of `trueV2`. -/
theorem trueV2_def {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueV2 p q =
      (jeffreysGradP q p).ofLp ⬝ᵥ (multinomialCovMatrix q).mulVec (jeffreysGradP q p).ofLp :=
  rfl

private lemma sum_coe_weights_eq_one {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    ∑ j : Fin r, (p.weights j : ℝ) = 1 := by
  exact_mod_cast p.total_of_fintype

private lemma dotProduct_multinomialCovMatrix_mulVec {r : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (u v : Fin r → ℝ) :
    u ⬝ᵥ (multinomialCovMatrix p).mulVec v =
      ∑ j : Fin r, (p.weights j : ℝ) * u j * v j -
        (∑ j : Fin r, (p.weights j : ℝ) * u j) * (∑ j : Fin r, (p.weights j : ℝ) * v j) := by
  simp only [dotProduct, Matrix.mulVec, multinomialCovMatrix_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, mul_sub]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro x _ hx; simp [hx.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_multinomialCovMatrix_eq_sum_sq {r : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (u : Fin r → ℝ) :
    u ⬝ᵥ (multinomialCovMatrix p).mulVec u =
      ∑ j : Fin r, (p.weights j : ℝ) *
        (u j - ∑ i : Fin r, (p.weights i : ℝ) * u i) ^ 2 := by
  let μ : ℝ := ∑ i : Fin r, (p.weights i : ℝ) * u i
  have h1 : u ⬝ᵥ (multinomialCovMatrix p).mulVec u =
      ∑ j : Fin r, (p.weights j : ℝ) * u j * u j - μ * μ :=
    dotProduct_multinomialCovMatrix_mulVec p u u
  have h2 : ∑ j : Fin r, (p.weights j : ℝ) * (u j - μ) ^ 2 =
      ∑ j : Fin r, ((p.weights j : ℝ) * u j * u j -
        2 * μ * ((p.weights j : ℝ) * u j) + μ ^ 2 * (p.weights j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_coe_weights_eq_one p, h1]
  dsimp [μ]
  ring

private lemma sum_mul_sum_eq_diag_add_two_Iio {r : ℕ} (g : Fin r → ℝ) :
    (∑ j : Fin r, g j) * (∑ i : Fin r, g i) =
      ∑ j : Fin r, g j ^ 2 + 2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j, g i * g j := by
  have hsplit (j i : Fin r) :
      g i * g j = (if i < j then g i * g j else 0) + (if i = j then g i * g j else 0) +
        (if j < i then g i * g j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, not_lt.mpr hij.le]
    · simp
    · simp [hji, hji.ne', not_lt.mpr hji.le]
  calc
    (∑ j : Fin r, g j) * (∑ i : Fin r, g i)
        = ∑ j : Fin r, ∑ i : Fin r, g i * g j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ j : Fin r, ∑ i : Fin r, ((if i < j then g i * g j else 0) +
          (if i = j then g i * g j else 0) + (if j < i then g i * g j else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hsplit j i
    _ = (∑ j : Fin r, ∑ i : Fin r, if i < j then g i * g j else 0) +
          (∑ j : Fin r, ∑ i : Fin r, if i = j then g i * g j else 0) +
          (∑ j : Fin r, ∑ i : Fin r, if j < i then g i * g j else 0) := by
      simp_rw [Finset.sum_add_distrib]
    _ = (∑ j : Fin r, ∑ i ∈ Finset.Iio j, g i * g j) + (∑ j : Fin r, g j ^ 2) +
          (∑ j : Fin r, ∑ i ∈ Finset.Iio j, g i * g j) := by
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext i; simp
        · refine Finset.sum_congr rfl fun j _ ↦ by simp [sq]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp) fun j _ ↦ mul_comm _ _
    _ = ∑ j : Fin r, g j ^ 2 + 2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j, g i * g j := by ring

private lemma dotProduct_multinomialCovMatrix_eq_Iio {r : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (u : Fin r → ℝ) :
    u ⬝ᵥ (multinomialCovMatrix p).mulVec u =
      ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) * u j ^ 2 -
        2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
          (p.weights i : ℝ) * (p.weights j : ℝ) * u i * u j := by
  rw [dotProduct_multinomialCovMatrix_mulVec,
    sum_mul_sum_eq_diag_add_two_Iio (fun j ↦ (p.weights j : ℝ) * u j)]
  have hdiag :
      ∑ j : Fin r, (p.weights j : ℝ) * u j * u j -
        ∑ j : Fin r, ((p.weights j : ℝ) * u j) ^ 2 =
      ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) * u j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcross :
      ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
        ((p.weights i : ℝ) * u i) * ((p.weights j : ℝ) * u j) =
      ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
        (p.weights i : ℝ) * (p.weights j : ℝ) * u i * u j :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hdiag, ← hcross]
  ring

/-- The multinomial covariance matrix `multinomialCovMatrix p` is positive semidefinite for every
simplex `p`. -/
theorem posSemidef_multinomialCovMatrix {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    (multinomialCovMatrix p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, multinomialCovMatrix_apply, star_trivial]
    by_cases h : i = j <;> simp [h, eq_comm, mul_comm]
  · simp only [star_trivial, dotProduct_multinomialCovMatrix_eq_sum_sq]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.weights j).coe_nonneg (sq_nonneg _)

/-- Centered-variance sum representation of `trueV1`. -/
theorem trueV1_eq_sum {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueV1 p q =
      ∑ j : Fin r, (p.weights j : ℝ) *
        (jeffreysGradP p q j - ∑ i : Fin r, (p.weights i : ℝ) * jeffreysGradP p q i) ^ 2 := by
  rw [trueV1_def]
  exact dotProduct_multinomialCovMatrix_eq_sum_sq p (jeffreysGradP p q).ofLp

/-- Centered-variance sum representation of `trueV2`. -/
theorem trueV2_eq_sum {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueV2 p q =
      ∑ j : Fin r, (q.weights j : ℝ) *
        (jeffreysGradP q p j - ∑ i : Fin r, (q.weights i : ℝ) * jeffreysGradP q p i) ^ 2 :=
  trueV1_eq_sum q p

/-- Nonnegativity of `trueV1`. -/
theorem trueV1_nonneg {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : 0 ≤ trueV1 p q := by
  rw [trueV1_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.weights j).coe_nonneg (sq_nonneg _)

/-- Nonnegativity of `trueV2`. -/
theorem trueV2_nonneg {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) : 0 ≤ trueV2 p q :=
  trueV1_nonneg q p

private lemma paperV1_eq_dotProduct_add_dotProduct {r : ℕ}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p) :
    let a : Fin r → ℝ := fun j ↦ 1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))
    let b : Fin r → ℝ := fun j ↦ (q.weights j : ℝ) / (p.weights j : ℝ)
    paperV1 p q =
      a ⬝ᵥ (multinomialCovMatrix p).mulVec a + b ⬝ᵥ (multinomialCovMatrix p).mulVec b := by
  intro a b
  rw [dotProduct_multinomialCovMatrix_eq_Iio p a, dotProduct_multinomialCovMatrix_eq_Iio p b,
    paperV1_def]
  have hdiag :
      ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) * (a j ^ 2 + b j ^ 2) =
        ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) * a j ^ 2 +
          ∑ j : Fin r, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) * b j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcross :
      ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
        ((p.weights i : ℝ) * (p.weights j : ℝ) * a i * a j +
          (q.weights i : ℝ) * (q.weights j : ℝ)) =
        ∑ j : Fin r, ∑ i ∈ Finset.Iio j, (p.weights i : ℝ) * (p.weights j : ℝ) * a i * a j +
          ∑ j : Fin r, ∑ i ∈ Finset.Iio j, (p.weights i : ℝ) * (p.weights j : ℝ) * b i * b j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : (p.weights i : ℝ) * b i = (q.weights i : ℝ) := mul_div_cancel₀ _ (hp.ne_zero i)
    have hbj : (p.weights j : ℝ) * b j = (q.weights j : ℝ) := mul_div_cancel₀ _ (hp.ne_zero j)
    calc
      (p.weights i : ℝ) * (p.weights j : ℝ) * a i * a j + (q.weights i : ℝ) * (q.weights j : ℝ)
          = (p.weights i : ℝ) * (p.weights j : ℝ) * a i * a j +
              ((p.weights i : ℝ) * b i) * ((p.weights j : ℝ) * b j) := by rw [hbi, hbj]
      _ = (p.weights i : ℝ) * (p.weights j : ℝ) * a i * a j +
            (p.weights i : ℝ) * (p.weights j : ℝ) * b i * b j := by ring
  rw [hdiag, hcross]
  ring

/-- Decomposition of `paperV1 p q` as the sum of two `p`-variances when `IsPositiveSimplex p`. -/
theorem paperV1_eq_sum_var {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    let a : Fin r → ℝ := fun j ↦ 1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))
    let b : Fin r → ℝ := fun j ↦ (q.weights j : ℝ) / (p.weights j : ℝ)
    paperV1 p q =
      (∑ j : Fin r, (p.weights j : ℝ) * (a j - ∑ i : Fin r, (p.weights i : ℝ) * a i) ^ 2) +
        (∑ j : Fin r, (p.weights j : ℝ) * (b j - ∑ i : Fin r, (p.weights i : ℝ) * b i) ^ 2) := by
  intro a b
  rw [paperV1_eq_dotProduct_add_dotProduct hp, dotProduct_multinomialCovMatrix_eq_sum_sq p a,
    dotProduct_multinomialCovMatrix_eq_sum_sq p b]

/-- Nonnegativity of `paperV1` whenever `p` is a positive simplex. -/
theorem paperV1_nonneg {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (q : Convexity.StdSimplex ℝ≥0 (Fin r)) : 0 ≤ paperV1 p q := by
  rw [paperV1_eq_sum_var hp q]
  refine add_nonneg ?_ ?_ <;>
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.weights j).coe_nonneg (sq_nonneg _)

/-- Nonnegativity of `paperV2` whenever `q` is a positive simplex. -/
theorem paperV2_nonneg {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r))
    {q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hq : IsPositiveSimplex q) : 0 ≤ paperV2 p q :=
  paperV1_nonneg hq p

/-- Exact variance discrepancy identity: `trueV1 p q = paperV1 p q + 2 * jeffreysDivReal p q`
for positive simplices `p, q`. -/
theorem trueV1_eq_paperV1_add_two_mul_jeffreysDivReal {r : ℕ}
    {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueV1 p q = paperV1 p q + 2 * jeffreysDivReal p q := by
  let a : Fin r → ℝ := fun j ↦ 1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))
  let b : Fin r → ℝ := fun j ↦ (q.weights j : ℝ) / (p.weights j : ℝ)
  have hg : (jeffreysGradP p q).ofLp = a - b := by ext j; rfl
  have hcov_ab : a ⬝ᵥ (multinomialCovMatrix p).mulVec b = -jeffreysDivReal p q := by
    rw [dotProduct_multinomialCovMatrix_mulVec]
    have hpb (j : Fin r) : (p.weights j : ℝ) * b j = (q.weights j : ℝ) :=
      mul_div_cancel₀ _ (hp.ne_zero j)
    have hsum_pb : ∑ j : Fin r, (p.weights j : ℝ) * b j = 1 := by
      simp_rw [hpb]; exact sum_coe_weights_eq_one q
    have hfirst : ∑ j : Fin r, (p.weights j : ℝ) * a j * b j =
        ∑ j : Fin r, (q.weights j : ℝ) * a j :=
      Finset.sum_congr rfl fun j _ ↦ by
        calc (p.weights j : ℝ) * a j * b j = ((p.weights j : ℝ) * b j) * a j := by ring
          _ = (q.weights j : ℝ) * a j := by rw [hpb]
    rw [hfirst, hsum_pb, mul_one, ← Finset.sum_sub_distrib, jeffreysDivReal_def]
    have hdiff : ∑ j : Fin r, ((q.weights j : ℝ) * a j - (p.weights j : ℝ) * a j) =
        (∑ j : Fin r, ((q.weights j : ℝ) - (p.weights j : ℝ))) +
          ∑ j : Fin r, ((q.weights j : ℝ) - (p.weights j : ℝ)) *
            Real.log ((p.weights j : ℝ) / (q.weights j : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [a]; ring
    have hzero : ∑ j : Fin r, ((q.weights j : ℝ) - (p.weights j : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_coe_weights_eq_one q, sum_coe_weights_eq_one p, sub_self]
    rw [hdiff, hzero, zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsymm : b ⬝ᵥ (multinomialCovMatrix p).mulVec a = a ⬝ᵥ (multinomialCovMatrix p).mulVec b := by
    rw [dotProduct_multinomialCovMatrix_mulVec, dotProduct_multinomialCovMatrix_mulVec]
    have h1 : ∑ j : Fin r, (p.weights j : ℝ) * b j * a j =
        ∑ j : Fin r, (p.weights j : ℝ) * a j * b j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, mul_comm (∑ j : Fin r, (p.weights j : ℝ) * b j)]
  rw [trueV1_def, hg, paperV1_eq_dotProduct_add_dotProduct hp]
  have hlin : (a - b) ⬝ᵥ (multinomialCovMatrix p).mulVec (a - b) =
      a ⬝ᵥ (multinomialCovMatrix p).mulVec a + b ⬝ᵥ (multinomialCovMatrix p).mulVec b -
        a ⬝ᵥ (multinomialCovMatrix p).mulVec b - b ⬝ᵥ (multinomialCovMatrix p).mulVec a := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
  rw [hlin, hsymm, hcov_ab]
  ring

/-- Exact variance discrepancy identity: `trueV2 p q = paperV2 p q + 2 * jeffreysDivReal p q`
for positive simplices `p, q`. -/
theorem trueV2_eq_paperV2_add_two_mul_jeffreysDivReal {r : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) {q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hq : IsPositiveSimplex q) :
    trueV2 p q = paperV2 p q + 2 * jeffreysDivReal p q := by
  rw [trueV2_eq_trueV1, paperV2_eq_paperV1, jeffreysDivReal_comm p q]
  exact trueV1_eq_paperV1_add_two_mul_jeffreysDivReal hq p

/-- Strict positivity characterization of `paperV1` for positive simplices:
`0 < paperV1 p q ↔ p ≠ q`. -/
theorem paperV1_pos_iff {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    0 < paperV1 p q ↔ p ≠ q := by
  let a : Fin r → ℝ := fun j ↦ 1 + Real.log ((p.weights j : ℝ) / (q.weights j : ℝ))
  let b : Fin r → ℝ := fun j ↦ (q.weights j : ℝ) / (p.weights j : ℝ)
  have hsum_pb : ∑ i : Fin r, (p.weights i : ℝ) * b i = 1 := by
    have hpb (i : Fin r) : (p.weights i : ℝ) * b i = (q.weights i : ℝ) :=
      mul_div_cancel₀ _ (hp.ne_zero i)
    simp_rw [hpb]; exact sum_coe_weights_eq_one q
  refine ⟨fun hpos heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq
    have ha1 (j : Fin r) : a j = 1 := by simp [a]
    have hb1 (j : Fin r) : b j = 1 := by simp [b, hp.ne_zero j]
    rw [paperV1_eq_sum_var hp p] at hpos
    have h0 :
        (∑ j : Fin r, (p.weights j : ℝ) * (a j - ∑ i : Fin r, (p.weights i : ℝ) * a i) ^ 2) +
          (∑ j : Fin r,
            (p.weights j : ℝ) * (b j - ∑ i : Fin r, (p.weights i : ℝ) * b i) ^ 2) = 0 := by
      simp only [ha1, hb1, mul_one, sum_coe_weights_eq_one p, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, add_zero]
    linarith
  · refine lt_of_le_of_ne (paperV1_nonneg hp q) fun h0 ↦ hne ?_
    have hvar :
        (∑ j : Fin r, (p.weights j : ℝ) * (a j - ∑ i : Fin r, (p.weights i : ℝ) * a i) ^ 2) +
          (∑ j : Fin r,
            (p.weights j : ℝ) * (b j - ∑ i : Fin r, (p.weights i : ℝ) * b i) ^ 2) = 0 := by
      rw [← paperV1_eq_sum_var hp q]; exact h0.symm
    have ha_nn :
        0 ≤ ∑ j : Fin r, (p.weights j : ℝ) * (a j - ∑ i : Fin r, (p.weights i : ℝ) * a i) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.weights j).coe_nonneg (sq_nonneg _)
    have hb_zero :
        ∑ j : Fin r, (p.weights j : ℝ) * (b j - ∑ i : Fin r, (p.weights i : ℝ) * b i) ^ 2 = 0 := by
      have hb_nn :
          0 ≤ ∑ j : Fin r, (p.weights j : ℝ) * (b j - ∑ i : Fin r, (p.weights i : ℝ) * b i) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.weights j).coe_nonneg (sq_nonneg _)
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (p.weights j).coe_nonneg (sq_nonneg _)] at hb_zero
    ext1; ext j
    have hj := hb_zero j (Finset.mem_univ j)
    rw [mul_eq_zero] at hj
    rcases hj with hp0 | hsq0
    · exact absurd hp0 (hp.ne_zero j)
    · rw [sq_eq_zero_iff, hsum_pb, sub_eq_zero] at hsq0
      exact ((div_eq_one_iff_eq (hp.ne_zero j)).mp hsq0).symm

/-- Strict positivity characterization of `paperV2` for positive simplices:
`0 < paperV2 p q ↔ p ≠ q`. -/
theorem paperV2_pos_iff {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    0 < paperV2 p q ↔ p ≠ q := by
  rw [paperV2_eq_paperV1, paperV1_pos_iff hq hp, ne_comm]

/-- Strict positivity characterization of `trueV1` for positive simplices:
`0 < trueV1 p q ↔ p ≠ q`. -/
theorem trueV1_pos_iff {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    0 < trueV1 p q ↔ p ≠ q := by
  rw [trueV1_eq_paperV1_add_two_mul_jeffreysDivReal hp q]
  refine ⟨fun hpos heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq
    have hp0 : paperV1 p p = 0 := by
      by_contra hne0
      exact (paperV1_pos_iff hp hp).mp
        (lt_of_le_of_ne (paperV1_nonneg hp p) (Ne.symm hne0)) rfl
    rw [hp0, jeffreysDivReal_self] at hpos
    linarith
  · have hp_pos : 0 < paperV1 p q := (paperV1_pos_iff hp hq).mpr hne
    have hj_nn : 0 ≤ jeffreysDivReal p q := jeffreysDivReal_nonneg hp hq
    linarith

/-- Strict positivity characterization of `trueV2` for positive simplices:
`0 < trueV2 p q ↔ p ≠ q`. -/
theorem trueV2_pos_iff {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    0 < trueV2 p q ↔ p ≠ q := by
  rw [trueV2_eq_trueV1, trueV1_pos_iff hq hp, ne_comm]

/-- Whenever `p ≠ q` are positive simplices, `paperV1 p q < trueV1 p q`. -/
theorem paperV1_lt_trueV1_of_ne {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) (hpq : p ≠ q) :
    paperV1 p q < trueV1 p q := by
  rw [trueV1_eq_paperV1_add_two_mul_jeffreysDivReal hp q]
  have hj_pos : 0 < jeffreysDivReal p q :=
    lt_of_le_of_ne (jeffreysDivReal_nonneg hp hq)
      (Ne.symm ((jeffreysDivReal_eq_zero_iff hp hq).not.mpr hpq))
  linarith

/-- Whenever `p ≠ q` are positive simplices, `paperV2 p q < trueV2 p q`. -/
theorem paperV2_lt_trueV2_of_ne {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) (hpq : p ≠ q) :
    paperV2 p q < trueV2 p q :=
  paperV1_lt_trueV1_of_ne hq hp hpq.symm

/-- Measurability of `paperV1` along measurable families of simplices. -/
@[fun_prop]
theorem measurable_paperV1 {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p q : Ω → Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun ω ↦ paperV1 (p ω) (q ω)) := by
  simp only [paperV1_def]
  have hpj (j : Fin r) : Measurable (fun ω ↦ ((p ω).weights j : ℝ)) :=
    measurable_coe_nnreal_real.comp
      ((measurable_pi_apply j).comp (StdSimplex.measurable_toFun_comp_weights.comp hp))
  have hqj (j : Fin r) : Measurable (fun ω ↦ ((q ω).weights j : ℝ)) :=
    measurable_coe_nnreal_real.comp
      ((measurable_pi_apply j).comp (StdSimplex.measurable_toFun_comp_weights.comp hq))
  refine (Finset.measurable_sum _ fun j _ ↦ ?_).sub
    ((Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_).const_mul 2)
  · have hlog :
        Measurable (fun ω ↦ 1 + Real.log (((p ω).weights j : ℝ) / ((q ω).weights j : ℝ))) :=
      measurable_const.add (Real.measurable_log.comp ((hpj j).div (hqj j)))
    exact ((hpj j).mul (measurable_const.sub (hpj j))).mul
      ((hlog.pow_const 2).add (((hqj j).div (hpj j)).pow_const 2))
  · have hli :
        Measurable (fun ω ↦ 1 + Real.log (((p ω).weights i : ℝ) / ((q ω).weights i : ℝ))) :=
      measurable_const.add (Real.measurable_log.comp ((hpj i).div (hqj i)))
    have hlj :
        Measurable (fun ω ↦ 1 + Real.log (((p ω).weights j : ℝ) / ((q ω).weights j : ℝ))) :=
      measurable_const.add (Real.measurable_log.comp ((hpj j).div (hqj j)))
    exact ((((hpj i).mul (hpj j)).mul hli).mul hlj).add ((hqj i).mul (hqj j))

/-- Measurability of `paperV2` along measurable families of simplices. -/
@[fun_prop]
theorem measurable_paperV2 {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p q : Ω → Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun ω ↦ paperV2 (p ω) (q ω)) :=
  measurable_paperV1 hq hp

/-- Measurability of `trueV1` along measurable families of simplices. -/
@[fun_prop]
theorem measurable_trueV1 {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p q : Ω → Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun ω ↦ trueV1 (p ω) (q ω)) := by
  simp_rw [trueV1_eq_sum]
  have hpj (j : Fin r) : Measurable (fun ω ↦ ((p ω).weights j : ℝ)) :=
    measurable_coe_nnreal_real.comp
      ((measurable_pi_apply j).comp (StdSimplex.measurable_toFun_comp_weights.comp hp))
  have hqj (j : Fin r) : Measurable (fun ω ↦ ((q ω).weights j : ℝ)) :=
    measurable_coe_nnreal_real.comp
      ((measurable_pi_apply j).comp (StdSimplex.measurable_toFun_comp_weights.comp hq))
  have hgrad (j : Fin r) : Measurable (fun ω ↦ jeffreysGradP (p ω) (q ω) j) := by
    simp only [jeffreysGradP_apply]
    exact (measurable_const.add (Real.measurable_log.comp ((hpj j).div (hqj j)))).sub
      ((hqj j).div (hpj j))
  have hmean :
      Measurable (fun ω ↦ ∑ i : Fin r, ((p ω).weights i : ℝ) * jeffreysGradP (p ω) (q ω) i) :=
    Finset.measurable_sum _ fun i _ ↦ (hpj i).mul (hgrad i)
  exact Finset.measurable_sum _ fun j _ ↦ (hpj j).mul (((hgrad j).sub hmean).pow_const 2)

/-- Measurability of `trueV2` along measurable families of simplices. -/
@[fun_prop]
theorem measurable_trueV2 {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p q : Ω → Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun ω ↦ trueV2 (p ω) (q ω)) :=
  measurable_trueV1 hq hp

end VarianceDefsAndIdentities

end Papers.arxiv_2309_13183

end
