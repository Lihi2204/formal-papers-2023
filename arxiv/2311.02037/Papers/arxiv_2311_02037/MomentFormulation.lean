module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pierre-David
   Letourneau, Dalton Jones, M. Harper Langston, "An Efficient Framework for Global Non-Convex
   Polynomial Optimization with Algebraic Constraints", arXiv:2311.02037,
   https://arxiv.org/abs/2311.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import PaperLib.Optimization.SumOfSquares.IntervalMoment
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2311_02037.MeasureSupport

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Polynomial Spaces, Truncated Moment Formulation, and Burer–Monteiro Reformulation

Bounded-degree polynomial spaces, truncated sum-of-product-measure moments, one-dimensional
Hankel and `(1 - x_i^2)`-localizing moment matrices, the generalized moment reformulation,
the full-rank Burer–Monteiro factorization formulation, and slack-variable semi-algebraic
equivalences.

## Main declarations

* `polySpace`, `polySupportCard`, `finrank_polySpace`, and `choose_add_le_min_pow`:
  the vector space of `D`-variable real polynomials of total degree at most `d`, its exact
  dimension `(D + d).choose d`, and sharp polynomial dimension upper bounds.
* `extendMomentSeq`, `prodMoment`, `sumProdMoment`, `singleMomentEval`, and `momentEval`:
  truncated moment arrays and polynomial inner-product pairings.
* `momentMatrix1D`, `localizingMomentMatrix1D`, `eq_zero_of_zero_of_posSemidef`, and `compMass`:
  `(d + 1) × (d + 1)` Hankel and `d × d` `(1 - x_i^2)`-localizing moment matrices and
  zero-mass vanishing.
* `ReformulationFeasible`, `reformulationObj`, `diracMoment`, and `pointMomentLift`:
  the generalized moment reformulation and feasible Dirac-product embedding.
* `BurerMonteiroFeasible`: the full-rank Gram factorization formulation with the `J` summed
  algebraic constraints `momentEval z.1 (g j ^ 2) = 0`.
* `SemiAlgebraicFeasible`, `SemiAlgebraicSlackFeasible`, and
  `fst_image_semiAlgebraicSlackFeasible`: slack-variable equivalence for semi-algebraic
  inequality constraints.

## Source correspondence

Formalizes `arXiv:2311.02037v2` (`main.tex`), Sections 2.1, 2.3,
2.4, and 3.1:
* Section 2.1, Eq. (3), Eq. (4) (dimension), Eq. (5) (support), and
  Eq. (6) (`N(p)`): `polySpace`, `finrank_polySpace`, `polySupportCard`, and
  `choose_add_le_min_pow`.
* Section 2.1, Eqs. (7)–(12): `prodMoment`, `sumProdMoment`,
  `singleMomentEval`, `momentEval`, `momentMatrix1D`, and `localizingMomentMatrix1D`.
* Section 2.2, Problem (14) and Section 2.3,
  Problem (17): `ReformulationFeasible`,
  `reformulationObj`, and `pointMomentLift`.
* Section 2.4, Problems (22)–(23): `SemiAlgebraicFeasible`, `SemiAlgebraicSlackFeasible`,
  and `fst_image_semiAlgebraicSlackFeasible`.
* Section 3.1, Problem (24) and Table 1: `BurerMonteiroFeasible` (with the `J` summed constraints
  `\gamma^{(j)} \cdot \phi(\mu) = 0`).

## Formalization Notes

* In Section 2.1, Eq. (4) (`main.tex`, line 155), the dimension upper bound
  `\binom{D + d}{d} \le \min(D^d, d^D)` fails at `(D, d) = (2, 2)` (`6 > 4`). Here
  `choose_add_le_min_pow` proves the corrected bound
  `\binom{D + d}{d} \le \min((D + 1)^d, (d + 1)^D)` for all `D, d : ℕ` (see
  `README.md#formalization-notes`).
* In Section 2.3 (`\label{eq:reformulationcontinuous_generalized}`, `main.tex`, line 245) and
  Section 3.1 (`\label{eq:reformulationcontinuous_generalized_BM}`, `main.tex`, line 348), the
  `\min` subscript writes `\mathbb{R}^{(d+1)\times D\times L}`, whereas Section 2.1 (`main.tex`,
  lines 176, 180), Section 2.2 (`\label{eq:reformulationcontinuous}`, `main.tex`, line 208),
  Proposition 1, Theorem 3, and Appendix A.1 use `\mathbb{R}^{(2d+1)\times D\times L}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_02037

open Filter MeasureTheory Set
open scoped Matrix Topology

section PolynomialSpace

/-- The vector space `P_{D, d}` of `D`-variable real polynomials of total degree at most `d`. -/
noncomputable abbrev polySpace (D d : ℕ) : Submodule ℝ (MvPolynomial (Fin D) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin D) ℝ d

/-- Membership in `polySpace D d` characterizes polynomials with `totalDegree ≤ d`. -/
theorem mem_polySpace_iff (D d : ℕ) (p : MvPolynomial (Fin D) ℝ) :
    p ∈ polySpace D d ↔ p.totalDegree ≤ d := by
  rw [polySpace, MvPolynomial.mem_restrictTotalDegree]

/-- The support cardinality `N(p) = # supp(p)` of a multivariate polynomial `p`. -/
def polySupportCard {D : ℕ} (p : MvPolynomial (Fin D) ℝ) : ℕ :=
  p.support.card

/-- Definitional unfolding of `polySupportCard`. -/
theorem polySupportCard_def {D : ℕ} (p : MvPolynomial (Fin D) ℝ) :
    polySupportCard p = p.support.card := by rfl

/-- The support cardinality of the zero polynomial is `0`. -/
@[simp]
theorem polySupportCard_zero (D : ℕ) :
    polySupportCard (0 : MvPolynomial (Fin D) ℝ) = 0 := by
  simp [polySupportCard_def]

/-- Exact vector-space dimension `Module.finrank ℝ (polySpace D d) = (D + d).choose d`. -/
theorem finrank_polySpace (D d : ℕ) :
    Module.finrank ℝ (polySpace D d) = (D + d).choose d := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
  calc (d + D).choose D
      = (D + d).choose D := by rw [add_comm]
    _ = (D + d).choose ((D + d) - d) := by rw [Nat.add_sub_cancel_right]
    _ = (D + d).choose d := Nat.choose_symm (Nat.le_add_left d D)

/-- Cardinality of `Optimization.SumOfSquares.BoundedDegreeIndex (Fin D) d` equals
`(D + d).choose d`. -/
theorem card_boundedDegreeIndex_fin (D d : ℕ) :
    Fintype.card (Optimization.SumOfSquares.BoundedDegreeIndex (Fin D) d) =
      (D + d).choose d := by
  rw [Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin]
  calc (d + D).choose D
      = (D + d).choose D := by rw [add_comm]
    _ = (D + d).choose ((D + d) - d) := by rw [Nat.add_sub_cancel_right]
    _ = (D + d).choose d := Nat.choose_symm (Nat.le_add_left d D)

/-- Polynomial dimension bound `(D + d).choose d ≤ (D + 1) ^ d` (sharpening `(D + d) ^ d` and
holding for all `D, d : ℕ`). -/
theorem choose_add_le_add_one_pow (D d : ℕ) : (D + d).choose d ≤ (D + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : (D + (d + 1)).choose (d + 1) * (d + 1) =
        (D + d + 1) * (D + d).choose d := by
      rw [show D + (d + 1) = D + d + 1 by omega, ← Nat.add_one_mul_choose_eq]
    have hstep : D + d + 1 ≤ (D + 1) * (d + 1) := by nlinarith
    have hle : (D + (d + 1)).choose (d + 1) * (d + 1) ≤ (D + 1) ^ (d + 1) * (d + 1) := by
      calc (D + (d + 1)).choose (d + 1) * (d + 1)
          = (D + d + 1) * (D + d).choose d := hmul
        _ ≤ ((D + 1) * (d + 1)) * (D + 1) ^ d := Nat.mul_le_mul hstep ih
        _ = (D + 1) ^ (d + 1) * (d + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos d)

/-- Symmetric polynomial dimension bound `(D + d).choose d ≤ (d + 1) ^ D`. -/
theorem choose_add_le_add_one_pow' (D d : ℕ) : (D + d).choose d ≤ (d + 1) ^ D := by
  have hsym : (D + d).choose d = (d + D).choose D := by
    calc (D + d).choose d
        = (D + d).choose ((D + d) - D) := by rw [Nat.add_sub_cancel_left]
      _ = (D + d).choose D := Nat.choose_symm (Nat.le_add_right D d)
      _ = (d + D).choose D := by rw [add_comm]
  rw [hsym]
  exact choose_add_le_add_one_pow d D

/-- Combined polynomial dimension bound `(D + d).choose d ≤ min ((D + 1) ^ d) ((d + 1) ^ D)`. -/
theorem choose_add_le_min_pow (D d : ℕ) :
    (D + d).choose d ≤ min ((D + 1) ^ d) ((d + 1) ^ D) :=
  le_min (choose_add_le_add_one_pow D d) (choose_add_le_add_one_pow' D d)

end PolynomialSpace

section MomentVectors

/-- A truncated 1D moment vector `(μ_0, ..., μ_{2d}) ∈ ℝ^{2d + 1}`. -/
abbrev MomentVec1D (d : ℕ) := Fin (2 * d + 1) → ℝ

/-- A tuple of `D` truncated 1D moment vectors `(μ_1, ..., μ_D) ∈ ℝ^{(2d + 1) × D}` representing
a product measure up to coordinatewise degree `2d`. -/
abbrev ProductMomentVec (D d : ℕ) := Fin D → Fin (2 * d + 1) → ℝ

/-- A collection of `L` product-measure moment vectors `μ = {μ^{(l)}_i}_{l, i}` in
`ℝ^{(2d + 1) × D × L}`. -/
abbrev SumProductMomentVec (D d L : ℕ) := Fin L → Fin D → Fin (2 * d + 1) → ℝ

/-- Zero-extension of a finite truncated 1D moment vector `v : Fin (2 * d + 1) → ℝ` to a
sequence `ℕ → ℝ`. -/
def extendMomentSeq {d : ℕ} (v : Fin (2 * d + 1) → ℝ) : ℕ → ℝ :=
  fun k ↦ if h : k < 2 * d + 1 then v ⟨k, h⟩ else 0

/-- Definitional unfolding of `extendMomentSeq`. -/
theorem extendMomentSeq_def {d : ℕ} (v : Fin (2 * d + 1) → ℝ) :
    extendMomentSeq v = fun k ↦ if h : k < 2 * d + 1 then v ⟨k, h⟩ else 0 := by rfl

/-- Component formula for `extendMomentSeq`. -/
theorem extendMomentSeq_apply {d : ℕ} (v : Fin (2 * d + 1) → ℝ) (k : ℕ) :
    extendMomentSeq v k = if h : k < 2 * d + 1 then v ⟨k, h⟩ else 0 := by rfl

/-- Within the truncation horizon `k < 2 * d + 1`, `extendMomentSeq v k` recovers `v ⟨k, hk⟩`. -/
@[simp, grind =]
theorem extendMomentSeq_of_lt {d : ℕ} (v : Fin (2 * d + 1) → ℝ) {k : ℕ}
    (hk : k < 2 * d + 1) :
    extendMomentSeq v k = v ⟨k, hk⟩ := by
  rw [extendMomentSeq_apply]
  split_ifs
  rfl

/-- Beyond the truncation horizon `2 * d + 1 ≤ k`, `extendMomentSeq v k` vanishes. -/
@[simp, grind =]
theorem extendMomentSeq_of_le {d : ℕ} (v : Fin (2 * d + 1) → ℝ) {k : ℕ}
    (hk : 2 * d + 1 ≤ k) :
    extendMomentSeq v k = 0 := by
  rw [extendMomentSeq_apply]
  split_ifs with h
  · omega
  · rfl

/-- For `k ≤ 2 * d`, `extendMomentSeq v k = v ⟨k, Nat.lt_succ_of_le hk⟩`. -/
theorem extendMomentSeq_of_le_two_mul {d : ℕ} (v : Fin (2 * d + 1) → ℝ) {k : ℕ}
    (hk : k ≤ 2 * d) :
    extendMomentSeq v k = v ⟨k, Nat.lt_succ_of_le hk⟩ :=
  extendMomentSeq_of_lt v (Nat.lt_succ_of_le hk)

/-- Evaluating `extendMomentSeq v` at a coerced `Fin (2 * d + 1)` index returns `v k`. -/
@[simp]
theorem extendMomentSeq_fin {d : ℕ} (v : Fin (2 * d + 1) → ℝ) (k : Fin (2 * d + 1)) :
    extendMomentSeq v (k : ℕ) = v k :=
  extendMomentSeq_of_lt v k.isLt

/-- Evaluating `extendMomentSeq v` at `0` returns `v 0`. -/
theorem extendMomentSeq_zero {d : ℕ} (v : Fin (2 * d + 1) → ℝ) :
    extendMomentSeq v 0 = v 0 := by
  simp

/-- Scaling a 1D moment vector scales its zero-extension pointwise. -/
@[simp]
theorem extendMomentSeq_smul {d : ℕ} (c : ℝ) (v : Fin (2 * d + 1) → ℝ) :
    extendMomentSeq (c • v) = c • extendMomentSeq v := by
  ext k
  by_cases hk : k < 2 * d + 1
  · simp [hk]
  · simp [Nat.not_lt.mp hk]

/-- Scalar evaluation form of `extendMomentSeq_smul`. -/
theorem extendMomentSeq_smul_apply {d : ℕ} (c : ℝ) (v : Fin (2 * d + 1) → ℝ) (k : ℕ) :
    extendMomentSeq (c • v) k = c * extendMomentSeq v k := by
  rw [extendMomentSeq_smul, Pi.smul_apply, smul_eq_mul]

/-- The zero 1D moment vector extends to the zero sequence. -/
@[simp]
theorem extendMomentSeq_zero_vec {d : ℕ} :
    extendMomentSeq (0 : Fin (2 * d + 1) → ℝ) = 0 := by
  ext k
  by_cases hk : k < 2 * d + 1
  · simp [hk]
  · simp [Nat.not_lt.mp hk]

/-- Pointwise evaluation form of `extendMomentSeq_zero_vec`. -/
theorem extendMomentSeq_zero_vec_apply {d : ℕ} (k : ℕ) :
    extendMomentSeq (0 : Fin (2 * d + 1) → ℝ) k = 0 := by
  rw [extendMomentSeq_zero_vec, Pi.zero_apply]

/-- The `n`-th product moment `φ_n(v) = ∏ i, v_{i, n_i}` associated to a single product-measure
moment vector `v`. -/
def prodMoment {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) (n : Fin D →₀ ℕ) : ℝ :=
  ∏ i : Fin D, extendMomentSeq (v i) (n i)

/-- Definitional unfolding of `prodMoment`. -/
theorem prodMoment_def {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) (n : Fin D →₀ ℕ) :
    prodMoment v n = ∏ i : Fin D, extendMomentSeq (v i) (n i) := by rfl

/-- When `n i ≤ 2 * d` for all `i`, `prodMoment v n` is directly `∏ i, v i ⟨n i, _⟩`. -/
theorem prodMoment_eq_prod_of_le {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    {n : Fin D →₀ ℕ} (hn : ∀ i, n i ≤ 2 * d) :
    prodMoment v n = ∏ i : Fin D, v i ⟨n i, Nat.lt_succ_of_le (hn i)⟩ := by
  rw [prodMoment_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact extendMomentSeq_of_le_two_mul (v i) (hn i)

/-- For `0 < D`, the zero product-moment vector has vanishing `prodMoment` at every index. -/
theorem prodMoment_zero_vec {D d : ℕ} (hD : 0 < D) (n : Fin D →₀ ℕ) :
    prodMoment (0 : ProductMomentVec D d) n = 0 := by
  rw [prodMoment_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hD⟩ : Fin D)) (by simp)

/-- The `n`-th moment `φ_n(μ) = ∑ l, ∏ i, μ^{(l)}_{i, n_i}` of a sum of `L` product measures. -/
def sumProdMoment {D d L : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (n : Fin D →₀ ℕ) : ℝ :=
  ∑ l : Fin L, prodMoment (μ l) n

/-- Definitional unfolding of `sumProdMoment`. -/
theorem sumProdMoment_def {D d L : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (n : Fin D →₀ ℕ) :
    sumProdMoment μ n = ∑ l : Fin L, prodMoment (μ l) n := by rfl

/-- Evaluation `q · φ(v) = ∑ n ∈ supp(q), q_n φ_n(v)` of a polynomial `q` against a single
product-measure moment vector `v`. -/
def singleMomentEval {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    (q : MvPolynomial (Fin D) ℝ) : ℝ :=
  ∑ n ∈ q.support, q.coeff n * prodMoment v n

/-- Definitional unfolding of `singleMomentEval`. -/
theorem singleMomentEval_def {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    (q : MvPolynomial (Fin D) ℝ) :
    singleMomentEval v q = ∑ n ∈ q.support, q.coeff n * prodMoment v n := by rfl

/-- Evaluation `∑ n ∈ supp(q), q_n φ_n(μ)` of a polynomial `q` against a sum-of-product-measures
moment vector `μ`. -/
def momentEval {D d L : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (q : MvPolynomial (Fin D) ℝ) : ℝ :=
  ∑ n ∈ q.support, q.coeff n * sumProdMoment μ n

/-- Definitional unfolding of `momentEval`. -/
theorem momentEval_def {D d L : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (q : MvPolynomial (Fin D) ℝ) :
    momentEval μ q = ∑ n ∈ q.support, q.coeff n * sumProdMoment μ n := by rfl

/-- `momentEval μ q` equals the sum of `singleMomentEval (μ l) q` over `l : Fin L`. -/
theorem momentEval_eq_sum_singleMomentEval {D d L : ℕ}
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (q : MvPolynomial (Fin D) ℝ) :
    momentEval μ q = ∑ l : Fin L, singleMomentEval (μ l) q := by
  simp only [momentEval_def, sumProdMoment_def, singleMomentEval_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Evaluating `singleMomentEval v q` over any finset `s` containing `q.support` gives the same
sum. -/
theorem singleMomentEval_eq_sum_subset {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    {q : MvPolynomial (Fin D) ℝ} {s : Finset (Fin D →₀ ℕ)} (hs : q.support ⊆ s) :
    singleMomentEval v q = ∑ n ∈ s, q.coeff n * prodMoment v n := by
  rw [singleMomentEval_def]
  refine Finset.sum_subset hs fun n _ hn ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]

/-- `singleMomentEval v` is additive in the polynomial. -/
theorem singleMomentEval_add {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    (q₁ q₂ : MvPolynomial (Fin D) ℝ) :
    singleMomentEval v (q₁ + q₂) = singleMomentEval v q₁ + singleMomentEval v q₂ := by
  classical
  let s := q₁.support ∪ q₂.support
  have h12 : (q₁ + q₂).support ⊆ s := MvPolynomial.support_add
  rw [singleMomentEval_eq_sum_subset v h12,
    singleMomentEval_eq_sum_subset v Finset.subset_union_left,
    singleMomentEval_eq_sum_subset v Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [add_mul]

/-- `singleMomentEval v` is homogeneous with respect to real scalar multiplication. -/
theorem singleMomentEval_smul {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    (c : ℝ) (q : MvPolynomial (Fin D) ℝ) :
    singleMomentEval v (c • q) = c * singleMomentEval v q := by
  classical
  have hsub : (c • q).support ⊆ q.support := Finsupp.support_smul
  rw [singleMomentEval_eq_sum_subset v hsub, singleMomentEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- `singleMomentEval v 0 = 0`. -/
@[simp]
theorem singleMomentEval_zero {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) :
    singleMomentEval v 0 = 0 := by
  simp [singleMomentEval_def]

/-- `momentEval μ` is additive in the polynomial. -/
theorem momentEval_add {D d L : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (q₁ q₂ : MvPolynomial (Fin D) ℝ) :
    momentEval μ (q₁ + q₂) = momentEval μ q₁ + momentEval μ q₂ := by
  simp only [momentEval_eq_sum_singleMomentEval, singleMomentEval_add, Finset.sum_add_distrib]

/-- `momentEval μ` is homogeneous with respect to real scalar multiplication. -/
theorem momentEval_smul {D d L : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (c : ℝ) (q : MvPolynomial (Fin D) ℝ) :
    momentEval μ (c • q) = c * momentEval μ q := by
  simp only [momentEval_eq_sum_singleMomentEval, singleMomentEval_smul, Finset.mul_sum]

/-- `momentEval μ 0 = 0`. -/
@[simp]
theorem momentEval_zero {D d L : ℕ} (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    momentEval μ 0 = 0 := by
  simp [momentEval_def]

private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Each multi-index product moment `prodMoment · n` is continuous on `ProductMomentVec D d`. -/
theorem continuous_prodMoment {D d : ℕ} (n : Fin D →₀ ℕ) :
    Continuous (fun v : ProductMomentVec D d ↦ prodMoment v n) := by
  simp only [prodMoment_def]
  refine continuous_finset_prod_real Finset.univ fun i _ ↦ ?_
  by_cases h : n i < 2 * d + 1
  · simp only [extendMomentSeq_of_lt _ h]
    exact (continuous_apply (⟨n i, h⟩ : Fin (2 * d + 1))).comp (continuous_apply i)
  · simp only [extendMomentSeq_of_le _ (Nat.not_lt.mp h)]
    exact continuous_const

/-- Each multi-index sum-of-product moment `sumProdMoment · n` is continuous on
`SumProductMomentVec D d L`. -/
theorem continuous_sumProdMoment {D d L : ℕ} (n : Fin D →₀ ℕ) :
    Continuous (fun μ : SumProductMomentVec D d L ↦ sumProdMoment μ n) := by
  simp only [sumProdMoment_def]
  exact continuous_finset_sum_real Finset.univ fun l _ ↦
    (continuous_prodMoment n).comp (continuous_apply l)

/-- `singleMomentEval · q` is continuous on `ProductMomentVec D d`. -/
theorem continuous_singleMomentEval {D d : ℕ} (q : MvPolynomial (Fin D) ℝ) :
    Continuous (fun v : ProductMomentVec D d ↦ singleMomentEval v q) := by
  simp only [singleMomentEval_def]
  exact continuous_finset_sum_real q.support fun n _ ↦
    continuous_const.mul (continuous_prodMoment n)

/-- `momentEval · q` is continuous on `SumProductMomentVec D d L`. -/
theorem continuous_momentEval {D d L : ℕ} (q : MvPolynomial (Fin D) ℝ) :
    Continuous (fun μ : SumProductMomentVec D d L ↦ momentEval μ q) := by
  simp only [momentEval_def]
  exact continuous_finset_sum_real q.support fun n _ ↦
    continuous_const.mul (continuous_sumProdMoment n)

/-- Scaling only the first coordinate `i = 0` of a product-measure moment vector by `c : ℝ`. -/
def scaleFirstCoord {D d : ℕ} (c : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ) :
    Fin D → Fin (2 * d + 1) → ℝ :=
  fun i ↦ if i.1 = 0 then c • v i else v i

/-- Definitional unfolding of `scaleFirstCoord`. -/
theorem scaleFirstCoord_def {D d : ℕ} (c : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ) :
    scaleFirstCoord c v = fun i ↦ if i.1 = 0 then c • v i else v i := by rfl

/-- Component evaluation formula for `scaleFirstCoord`. -/
@[simp, grind =]
theorem scaleFirstCoord_apply {D d : ℕ} (c : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ)
    (i : Fin D) :
    scaleFirstCoord c v i = if i.1 = 0 then c • v i else v i := by rfl

/-- For `0 < D`, scaling the first coordinate by `c` scales `prodMoment v n` by `c`. -/
theorem prodMoment_scaleFirstCoord {D d : ℕ} (hD : 0 < D) (c : ℝ)
    (v : Fin D → Fin (2 * d + 1) → ℝ) (n : Fin D →₀ ℕ) :
    prodMoment (scaleFirstCoord c v) n = c * prodMoment v n := by
  let i₀ : Fin D := ⟨0, hD⟩
  rw [prodMoment_def, prodMoment_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ extendMomentSeq (v i) (n i))
      (Finset.mem_univ i₀)]
  have h0 : extendMomentSeq (scaleFirstCoord c v i₀) (n i₀) =
      c * extendMomentSeq (v i₀) (n i₀) := by
    simp [i₀, extendMomentSeq_smul_apply]
  have hrest :
      ∏ i ∈ Finset.univ.erase i₀, extendMomentSeq (scaleFirstCoord c v i) (n i) =
        ∏ i ∈ Finset.univ.erase i₀, extendMomentSeq (v i) (n i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
    simp [hne]
  rw [h0, hrest, mul_assoc]

/-- For `0 < D`, scaling the first coordinate by `c` scales `singleMomentEval v q` by `c`. -/
theorem singleMomentEval_scaleFirstCoord {D d : ℕ} (hD : 0 < D) (c : ℝ)
    (v : Fin D → Fin (2 * d + 1) → ℝ) (q : MvPolynomial (Fin D) ℝ) :
    singleMomentEval (scaleFirstCoord c v) q = c * singleMomentEval v q := by
  simp only [singleMomentEval_def, prodMoment_scaleFirstCoord hD c v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Uniformly scaling all `D` coordinates of a product-measure moment vector by `r : ℝ`. -/
def scaleAllCoords {D d : ℕ} (r : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ) :
    Fin D → Fin (2 * d + 1) → ℝ :=
  fun i ↦ r • v i

/-- Definitional unfolding of `scaleAllCoords`. -/
theorem scaleAllCoords_def {D d : ℕ} (r : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ) :
    scaleAllCoords r v = fun i ↦ r • v i := by rfl

/-- Component evaluation formula for `scaleAllCoords`. -/
@[simp, grind =]
theorem scaleAllCoords_apply {D d : ℕ} (r : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ)
    (i : Fin D) :
    scaleAllCoords r v i = r • v i := by rfl

/-- Scaling all `D` coordinates by `r` scales `prodMoment v n` by `r ^ D`. -/
theorem prodMoment_scaleAllCoords {D d : ℕ} (r : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ)
    (n : Fin D →₀ ℕ) :
    prodMoment (scaleAllCoords r v) n = r ^ D * prodMoment v n := by
  simp only [prodMoment_def, scaleAllCoords_apply, extendMomentSeq_smul_apply,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

/-- Scaling all `D` coordinates by `r` scales `singleMomentEval v q` by `r ^ D`. -/
theorem singleMomentEval_scaleAllCoords {D d : ℕ} (r : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ)
    (q : MvPolynomial (Fin D) ℝ) :
    singleMomentEval (scaleAllCoords r v) q = r ^ D * singleMomentEval v q := by
  simp only [singleMomentEval_def, prodMoment_scaleAllCoords r v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

end MomentVectors

section MomentMatrices1D

/-- The `(d + 1) × (d + 1)` 1D moment matrix `M_d(v)` associated to `v : Fin (2 * d + 1) → ℝ`. -/
noncomputable def momentMatrix1D (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  MeasureTheory.hankelMatrix (extendMomentSeq v) (d + 1)

/-- Definitional unfolding of `momentMatrix1D`. -/
theorem momentMatrix1D_def (d : ℕ) (v : Fin (2 * d + 1) → ℝ) :
    momentMatrix1D d v = MeasureTheory.hankelMatrix (extendMomentSeq v) (d + 1) := by rfl

/-- Entry `(j, k)` of `momentMatrix1D d v` equals `v ⟨j + k, _⟩`. -/
@[simp, grind =]
theorem momentMatrix1D_apply (d : ℕ) (v : Fin (2 * d + 1) → ℝ) (j k : Fin (d + 1)) :
    momentMatrix1D d v j k = v ⟨(j : ℕ) + (k : ℕ), by omega⟩ := by
  rw [momentMatrix1D_def, MeasureTheory.hankelMatrix_apply,
    extendMomentSeq_of_lt v (by omega)]

/-- `momentMatrix1D d 0` is the zero matrix. -/
@[simp]
theorem momentMatrix1D_zero (d : ℕ) :
    momentMatrix1D d (0 : Fin (2 * d + 1) → ℝ) = 0 := by
  ext j k; simp

/-- `momentMatrix1D d` commutes with scalar multiplication. -/
@[simp]
theorem momentMatrix1D_smul (d : ℕ) (c : ℝ) (v : Fin (2 * d + 1) → ℝ) :
    momentMatrix1D d (c • v) = c • momentMatrix1D d v := by
  ext j k; simp

/-- The zero 1D moment vector has positive semidefinite moment matrix. -/
theorem posSemidef_momentMatrix1D_zero (d : ℕ) :
    (momentMatrix1D d (0 : Fin (2 * d + 1) → ℝ)).PosSemidef := by
  rw [momentMatrix1D_zero]
  exact Matrix.PosSemidef.zero

/-- Positive semidefiniteness of `momentMatrix1D d v` is preserved under nonnegative scaling. -/
theorem posSemidef_momentMatrix1D_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {v : Fin (2 * d + 1) → ℝ} (hv : (momentMatrix1D d v).PosSemidef) :
    (momentMatrix1D d (c • v)).PosSemidef := by
  rw [momentMatrix1D_smul]
  exact hv.smul hc

/-- The `d × d` localizing 1D moment matrix `M_{d - 1}(v; h)` associated to
`v : Fin (2 * d + 1) → ℝ` and `h : Polynomial ℝ`. -/
noncomputable def localizingMomentMatrix1D (d : ℕ) (v : Fin (2 * d + 1) → ℝ)
    (h : Polynomial ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Optimization.SumOfSquares.localizingHankelMatrix (extendMomentSeq v) h d

/-- Definitional unfolding of `localizingMomentMatrix1D`. -/
theorem localizingMomentMatrix1D_def (d : ℕ) (v : Fin (2 * d + 1) → ℝ) (h : Polynomial ℝ) :
    localizingMomentMatrix1D d v h =
      Optimization.SumOfSquares.localizingHankelMatrix (extendMomentSeq v) h d := by rfl

/-- Entry `(j, k)` of `localizingMomentMatrix1D d v h`. -/
@[simp, grind =]
theorem localizingMomentMatrix1D_apply (d : ℕ) (v : Fin (2 * d + 1) → ℝ) (h : Polynomial ℝ)
    (j k : Fin d) :
    localizingMomentMatrix1D d v h j k =
      ∑ r ∈ h.support, h.coeff r * extendMomentSeq v (r + (j : ℕ) + (k : ℕ)) := by
  rw [localizingMomentMatrix1D_def, Optimization.SumOfSquares.localizingHankelMatrix_apply]

/-- Entry `(j, k)` of `localizingMomentMatrix1D d v (1 - Polynomial.X ^ 2)` equals
`v_{j + k} - v_{j + k + 2}`. -/
theorem localizingMomentMatrix1D_one_sub_X_sq_apply (d : ℕ) (v : Fin (2 * d + 1) → ℝ)
    (j k : Fin d) :
    localizingMomentMatrix1D d v (1 - Polynomial.X ^ 2) j k =
      v ⟨(j : ℕ) + (k : ℕ), by omega⟩ - v ⟨(j : ℕ) + (k : ℕ) + 2, by omega⟩ := by
  rw [localizingMomentMatrix1D_def,
    Optimization.SumOfSquares.localizingHankelMatrix_one_sub_X_sq_apply,
    extendMomentSeq_of_lt v (by omega), extendMomentSeq_of_lt v (by omega)]

/-- `localizingMomentMatrix1D d 0 h` is the zero matrix. -/
@[simp]
theorem localizingMomentMatrix1D_zero (d : ℕ) (h : Polynomial ℝ) :
    localizingMomentMatrix1D d (0 : Fin (2 * d + 1) → ℝ) h = 0 := by
  ext j k; simp

/-- `localizingMomentMatrix1D d · h` commutes with scalar multiplication. -/
@[simp]
theorem localizingMomentMatrix1D_smul (d : ℕ) (c : ℝ) (v : Fin (2 * d + 1) → ℝ)
    (h : Polynomial ℝ) :
    localizingMomentMatrix1D d (c • v) h = c • localizingMomentMatrix1D d v h := by
  ext j k
  simp [extendMomentSeq_smul_apply, Finset.mul_sum, mul_left_comm]

/-- The zero 1D moment vector has positive semidefinite localizing moment matrix. -/
theorem posSemidef_localizingMomentMatrix1D_zero (d : ℕ) (h : Polynomial ℝ) :
    (localizingMomentMatrix1D d (0 : Fin (2 * d + 1) → ℝ) h).PosSemidef := by
  rw [localizingMomentMatrix1D_zero]
  exact Matrix.PosSemidef.zero

/-- Positive semidefiniteness of `localizingMomentMatrix1D d v h` is preserved under nonnegative
scaling. -/
theorem posSemidef_localizingMomentMatrix1D_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {v : Fin (2 * d + 1) → ℝ} {h : Polynomial ℝ}
    (hv : (localizingMomentMatrix1D d v h).PosSemidef) :
    (localizingMomentMatrix1D d (c • v) h).PosSemidef := by
  rw [localizingMomentMatrix1D_smul]
  exact hv.smul hc

/-- **Zero-mass vanishing theorem**: if `v : Fin (2 * d + 1) → ℝ` satisfies `v 0 = 0`,
`momentMatrix1D d v ⪰ 0`, and `localizingMomentMatrix1D d v (1 - X ^ 2) ⪰ 0`, then `v = 0`. -/
theorem eq_zero_of_zero_of_posSemidef {d : ℕ} {v : Fin (2 * d + 1) → ℝ} (hv0 : v 0 = 0)
    (hM : (momentMatrix1D d v).PosSemidef)
    (hL : (localizingMomentMatrix1D d v (1 - Polynomial.X ^ 2)).PosSemidef) :
    v = 0 := by
  have heven : ∀ j : ℕ, (hj : j ≤ d) → v ⟨2 * j, by omega⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hv0
    | succ j ih =>
      intro hj
      have hj_le : j ≤ d := by omega
      have h_ih : v ⟨2 * j, by omega⟩ = 0 := ih hj_le
      have hloc_diag : 0 ≤ localizingMomentMatrix1D d v (1 - Polynomial.X ^ 2)
          ⟨j, by omega⟩ ⟨j, by omega⟩ := hL.diag_nonneg
      rw [localizingMomentMatrix1D_one_sub_X_sq_apply] at hloc_diag
      have h_le : v ⟨2 * (j + 1), by omega⟩ ≤ 0 := by
        have h_eq1 : (⟨j + j, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * j, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h_eq2 : (⟨j + j + 2, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * (j + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h_eq1, h_eq2, h_ih] at hloc_diag
        linarith
      have hmom_diag : 0 ≤ momentMatrix1D d v ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩ :=
        hM.diag_nonneg
      rw [momentMatrix1D_apply] at hmom_diag
      have h_eq3 : (⟨(j + 1) + (j + 1), by omega⟩ : Fin (2 * d + 1)) =
          ⟨2 * (j + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h_eq3] at hmom_diag
      exact le_antisymm h_le hmom_diag
  ext m
  simp only [Pi.zero_apply]
  let i0 : ℕ := min (m : ℕ) d
  let k0 : ℕ := (m : ℕ) - i0
  let i : Fin (d + 1) := ⟨i0, by omega⟩
  let k : Fin (d + 1) := ⟨k0, by omega⟩
  have hii : momentMatrix1D d v i i = 0 := by
    rw [momentMatrix1D_apply]
    have heq : (⟨(i : ℕ) + (i : ℕ), by omega⟩ : Fin (2 * d + 1)) = ⟨2 * i0, by omega⟩ :=
      Fin.ext (by dsimp [i]; omega)
    rw [heq]
    exact heven i0 (min_le_right _ _)
  have hkk : momentMatrix1D d v k k = 0 := by
    rw [momentMatrix1D_apply]
    have heq : (⟨(k : ℕ) + (k : ℕ), by omega⟩ : Fin (2 * d + 1)) = ⟨2 * k0, by omega⟩ :=
      Fin.ext (by dsimp [k]; omega)
    rw [heq]
    exact heven k0 (by omega)
  have hki : momentMatrix1D d v k i = momentMatrix1D d v i k := by
    rw [momentMatrix1D_apply, momentMatrix1D_apply]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hplus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single k 1)
  have hminus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single k 1)
  have hq_plus :
      (star (Pi.single i (1 : ℝ) + Pi.single k 1)) ⬝ᵥ
          ((momentMatrix1D d v).mulVec (Pi.single i 1 + Pi.single k 1)) =
        2 * momentMatrix1D d v i k := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, add_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hii, hkk, hki]
    ring
  have hq_minus :
      (star (Pi.single i (1 : ℝ) - Pi.single k 1)) ⬝ᵥ
          ((momentMatrix1D d v).mulVec (Pi.single i 1 - Pi.single k 1)) =
        -(2 * momentMatrix1D d v i k) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.single_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sub_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hii, hkk, hki]
    ring
  rw [hq_plus] at hplus
  rw [hq_minus] at hminus
  have hik0 : momentMatrix1D d v i k = 0 := by linarith
  rw [momentMatrix1D_apply] at hik0
  have heq_m : (⟨(i : ℕ) + (k : ℕ), by omega⟩ : Fin (2 * d + 1)) = m :=
    Fin.ext (by dsimp [i, k, i0, k0]; omega)
  rwa [heq_m] at hik0

/-- The total mass `α = ∏ i, v_{i, 0}` of a product-measure moment vector `v`. -/
def compMass {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) : ℝ :=
  ∏ i : Fin D, v i 0

/-- Definitional unfolding of `compMass`. -/
theorem compMass_def {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) :
    compMass v = ∏ i : Fin D, v i 0 := by rfl

/-- `compMass v` coincides with the zero-th multi-index moment `prodMoment v 0`. -/
theorem compMass_eq_prodMoment_zero {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) :
    compMass v = prodMoment v 0 := by
  rw [compMass_def, prodMoment_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- If every 1D moment matrix `momentMatrix1D d (v i)` is positive semidefinite, then
`0 ≤ compMass v`. -/
theorem compMass_nonneg {D d : ℕ} {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hM : ∀ i, (momentMatrix1D d (v i)).PosSemidef) :
    0 ≤ compMass v := by
  rw [compMass_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have hdiag : 0 ≤ momentMatrix1D d (v i) 0 0 := (hM i).diag_nonneg
  simpa using hdiag

/-- If `compMass v = 0` under the 1D PSD and localizing-PSD hypotheses, then every multi-index
moment `prodMoment v n` vanishes. -/
theorem prodMoment_eq_zero_of_compMass_eq_zero {D d : ℕ} {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hM : ∀ i, (momentMatrix1D d (v i)).PosSemidef)
    (hL : ∀ i, (localizingMomentMatrix1D d (v i) (1 - Polynomial.X ^ 2)).PosSemidef)
    (hzero : compMass v = 0) (n : Fin D →₀ ℕ) :
    prodMoment v n = 0 := by
  rw [compMass_def, Finset.prod_eq_zero_iff] at hzero
  obtain ⟨i₀, _, hi₀⟩ := hzero
  have hvi₀ : v i₀ = 0 := eq_zero_of_zero_of_posSemidef hi₀ (hM i₀) (hL i₀)
  rw [prodMoment_def]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  simp [hvi₀]

/-- If `compMass v = 0` under the 1D PSD and localizing-PSD hypotheses, then
`singleMomentEval v q = 0` for every polynomial `q`. -/
theorem singleMomentEval_eq_zero_of_compMass_eq_zero {D d : ℕ}
    {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hM : ∀ i, (momentMatrix1D d (v i)).PosSemidef)
    (hL : ∀ i, (localizingMomentMatrix1D d (v i) (1 - Polynomial.X ^ 2)).PosSemidef)
    (hzero : compMass v = 0) (q : MvPolynomial (Fin D) ℝ) :
    singleMomentEval v q = 0 := by
  rw [singleMomentEval_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [prodMoment_eq_zero_of_compMass_eq_zero hM hL hzero n, mul_zero]

/-- For `0 < D`, `compMass (scaleFirstCoord c v) = c * compMass v`. -/
theorem compMass_scaleFirstCoord {D d : ℕ} (hD : 0 < D) (c : ℝ)
    (v : Fin D → Fin (2 * d + 1) → ℝ) :
    compMass (scaleFirstCoord c v) = c * compMass v := by
  rw [compMass_eq_prodMoment_zero, compMass_eq_prodMoment_zero,
    prodMoment_scaleFirstCoord hD]

/-- `compMass (scaleAllCoords r v) = r ^ D * compMass v`. -/
theorem compMass_scaleAllCoords {D d : ℕ} (r : ℝ) (v : Fin D → Fin (2 * d + 1) → ℝ) :
    compMass (scaleAllCoords r v) = r ^ D * compMass v := by
  rw [compMass_eq_prodMoment_zero, compMass_eq_prodMoment_zero, prodMoment_scaleAllCoords]

end MomentMatrices1D

section ReformulationProblems

/-- Feasible set of the generalized sum-of-product-measures moment reformulation on
`Fin L → Fin D → Fin (2 * d + 1) → ℝ` with equality constraints
`g : Fin J → MvPolynomial (Fin D) ℝ`. -/
def ReformulationFeasible (D d L J : ℕ) (g : Fin J → MvPolynomial (Fin D) ℝ) :
    Set (Fin L → Fin D → Fin (2 * d + 1) → ℝ) :=
  {μ | (∀ l i, (momentMatrix1D d (μ l i)).PosSemidef) ∧
    (∀ l i, (localizingMomentMatrix1D d (μ l i) (1 - Polynomial.X ^ 2)).PosSemidef) ∧
    (∀ l j, singleMomentEval (μ l) (g j ^ 2) = 0) ∧
    sumProdMoment μ 0 = 1}

/-- Definitional unfolding of `ReformulationFeasible`. -/
theorem reformulationFeasible_def (D d L J : ℕ) (g : Fin J → MvPolynomial (Fin D) ℝ) :
    ReformulationFeasible D d L J g =
      {μ | (∀ l i, (momentMatrix1D d (μ l i)).PosSemidef) ∧
        (∀ l i, (localizingMomentMatrix1D d (μ l i) (1 - Polynomial.X ^ 2)).PosSemidef) ∧
        (∀ l j, singleMomentEval (μ l) (g j ^ 2) = 0) ∧
        sumProdMoment μ 0 = 1} := by rfl

/-- Membership characterization for `ReformulationFeasible`. -/
@[simp, grind =]
theorem mem_reformulationFeasible_iff {D d L J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    μ ∈ ReformulationFeasible D d L J g ↔
      (∀ l i, (momentMatrix1D d (μ l i)).PosSemidef) ∧
        (∀ l i, (localizingMomentMatrix1D d (μ l i) (1 - Polynomial.X ^ 2)).PosSemidef) ∧
        (∀ l j, singleMomentEval (μ l) (g j ^ 2) = 0) ∧
        sumProdMoment μ 0 = 1 := by rfl

/-- Every component mass `compMass (μ l)` of a feasible point in `ReformulationFeasible` is
nonnegative. -/
theorem compMass_nonneg_of_mem_reformulationFeasible {D d L J : ℕ}
    {g : Fin J → MvPolynomial (Fin D) ℝ} {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d L J g) (l : Fin L) :
    0 ≤ compMass (μ l) :=
  compMass_nonneg (((mem_reformulationFeasible_iff g μ).mp hμ).1 l)

/-- The component masses `compMass (μ l)` of any point in `ReformulationFeasible` sum to `1`. -/
theorem sum_compMass_eq_one_of_mem_reformulationFeasible {D d L J : ℕ}
    {g : Fin J → MvPolynomial (Fin D) ℝ} {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d L J g) :
    ∑ l : Fin L, compMass (μ l) = 1 := by
  have hsum : sumProdMoment μ 0 = 1 := ((mem_reformulationFeasible_iff g μ).mp hμ).2.2.2
  rw [sumProdMoment_def] at hsum
  simpa only [compMass_eq_prodMoment_zero] using hsum

/-- Objective function `∑ n ∈ supp(p), p_n φ_n(μ)` of the generalized moment reformulation. -/
def reformulationObj {D d L : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) : ℝ :=
  momentEval μ p

/-- Definitional unfolding of `reformulationObj`. -/
theorem reformulationObj_def {D d L : ℕ} (p : MvPolynomial (Fin D) ℝ) :
    reformulationObj (D := D) (d := d) (L := L) p = fun μ ↦ momentEval μ p := by rfl

/-- Evaluation formula for `reformulationObj`. -/
@[simp, grind =]
theorem reformulationObj_apply {D d L : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    reformulationObj p μ = momentEval μ p := by rfl

/-- The truncated moment vector `(1, x, x^2, ..., x^{2d})` of a Dirac mass at `x : ℝ`. -/
def diracMoment (d : ℕ) (x : ℝ) : Fin (2 * d + 1) → ℝ :=
  fun k ↦ x ^ (k : ℕ)

/-- Definitional unfolding of `diracMoment`. -/
theorem diracMoment_def (d : ℕ) (x : ℝ) :
    diracMoment d x = fun k : Fin (2 * d + 1) ↦ x ^ (k : ℕ) := by rfl

/-- Component formula for `diracMoment`. -/
@[simp, grind =]
theorem diracMoment_apply (d : ℕ) (x : ℝ) (k : Fin (2 * d + 1)) :
    diracMoment d x k = x ^ (k : ℕ) := by rfl

/-- For every `x : ℝ`, `momentMatrix1D d (diracMoment d x)` is positive semidefinite, since it
factors as `v vᵀ` for `v_j = x ^ j`. -/
theorem posSemidef_momentMatrix1D_diracMoment (d : ℕ) (x : ℝ) :
    (momentMatrix1D d (diracMoment d x)).PosSemidef := by
  let v : Fin (d + 1) → ℝ := fun j ↦ x ^ (j : ℕ)
  have heq : momentMatrix1D d (diracMoment d x) = Matrix.vecMulVec v v := by
    ext j k
    simp [v, Matrix.vecMulVec_apply, pow_add]
  rw [heq]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

/-- For `x ∈ [-1, 1]`, `localizingMomentMatrix1D d (diracMoment d x) (1 - X ^ 2)` is positive
semidefinite, since it equals `(1 - x ^ 2) • (v vᵀ)` with `0 ≤ 1 - x ^ 2`. -/
theorem posSemidef_localizingMomentMatrix1D_diracMoment (d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (localizingMomentMatrix1D d (diracMoment d x) (1 - Polynomial.X ^ 2)).PosSemidef := by
  let v : Fin d → ℝ := fun j ↦ x ^ (j : ℕ)
  have heq : localizingMomentMatrix1D d (diracMoment d x) (1 - Polynomial.X ^ 2) =
      (1 - x ^ 2) • Matrix.vecMulVec v v := by
    ext j k
    rw [localizingMomentMatrix1D_one_sub_X_sq_apply, diracMoment_apply, diracMoment_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    dsimp only [v]
    rw [pow_add, pow_add]
    ring
  have hnonneg : 0 ≤ 1 - x ^ 2 := by
    have habs : |x| ≤ 1 := abs_le.mpr hx
    have hsq : x ^ 2 ≤ 1 := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) habs 2
        _ = 1 := one_pow 2
    linarith
  have hv : (Matrix.vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  rw [heq]
  exact hv.smul hnonneg

/-- For multi-indices `n` with `n i ≤ 2 * d` for all `i`, `prodMoment` at `diracMoment d (x i)`
evaluates the monomial `∏ i, x i ^ n i`. -/
theorem prodMoment_diracMoment {D d : ℕ} (x : Fin D → ℝ) {n : Fin D →₀ ℕ}
    (hn : ∀ i, n i ≤ 2 * d) :
    prodMoment (fun i ↦ diracMoment d (x i)) n = ∏ i : Fin D, x i ^ n i := by
  rw [prodMoment_eq_prod_of_le _ hn]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- For any polynomial `q` of total degree at most `2 * d`, evaluating `singleMomentEval` at
`fun i ↦ diracMoment d (x i)` recovers `MvPolynomial.eval x q`. -/
theorem singleMomentEval_diracMoment {D d : ℕ} (x : Fin D → ℝ)
    {q : MvPolynomial (Fin D) ℝ} (hq : q.totalDegree ≤ 2 * d) :
    singleMomentEval (fun i ↦ diracMoment d (x i)) q = MvPolynomial.eval x q := by
  rw [singleMomentEval_def]
  have heval : MvPolynomial.eval x q =
      ∑ n ∈ q.support, q.coeff n * ∏ i : Fin D, x i ^ n i := by
    conv_lhs => rw [q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [heval]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hdeg : ∀ i, n i ≤ 2 * d := fun i ↦ by
    have hi : n i ≤ n.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact hi.trans ((MvPolynomial.le_totalDegree hn).trans hq)
  rw [prodMoment_diracMoment x hdeg]

/-- Lifting a point `x : Fin D → ℝ` to a sum-of-product-measure moment vector supported on
component `l = 0`. -/
def pointMomentLift {D d L : ℕ} [NeZero L] (x : Fin D → ℝ) :
    Fin L → Fin D → Fin (2 * d + 1) → ℝ :=
  fun l i ↦ if l = 0 then diracMoment d (x i) else 0

/-- Definitional unfolding of `pointMomentLift`. -/
theorem pointMomentLift_def {D d L : ℕ} [NeZero L] (x : Fin D → ℝ) :
    (pointMomentLift x : Fin L → Fin D → Fin (2 * d + 1) → ℝ) =
      fun l i ↦ if l = 0 then diracMoment d (x i) else 0 := by rfl

/-- Component evaluation formula for `pointMomentLift`. -/
@[simp, grind =]
theorem pointMomentLift_apply {D d L : ℕ} [NeZero L] (x : Fin D → ℝ) (l : Fin L) (i : Fin D) :
    pointMomentLift (d := d) x l i = if l = 0 then diracMoment d (x i) else 0 := by rfl

/-- Component `l = 0` of `pointMomentLift x` is `fun i ↦ diracMoment d (x i)`. -/
@[simp]
theorem pointMomentLift_zero {D d L : ℕ} [NeZero L] (x : Fin D → ℝ) :
    pointMomentLift (d := d) (L := L) x 0 = fun i ↦ diracMoment d (x i) := by
  ext i k; simp

/-- Every nonzero component `l ≠ 0` of `pointMomentLift x` vanishes. -/
theorem pointMomentLift_ne_zero {D d L : ℕ} [NeZero L] (x : Fin D → ℝ) {l : Fin L}
    (hl : l ≠ 0) :
    pointMomentLift (d := d) x l = 0 := by
  ext i k; simp [hl]

/-- Lifting any point `x ∈ algebraicSubcube g` yields a feasible point of
`ReformulationFeasible D d L J g` when `0 < D` and every constraint `g j` has degree `≤ d`. -/
theorem pointMomentLift_mem_reformulationFeasible_of_mem_algebraicSubcube
    {D d L J : ℕ} [NeZero L] (hD : 0 < D) {g : Fin J → MvPolynomial (Fin D) ℝ}
    (hg : ∀ j, (g j).totalDegree ≤ d) {x : Fin D → ℝ} (hx : x ∈ algebraicSubcube g) :
    pointMomentLift (d := d) (L := L) x ∈ ReformulationFeasible D d L J g := by
  rw [mem_algebraicSubcube_iff_unitHypercube] at hx
  rw [mem_reformulationFeasible_iff]
  refine ⟨fun l i ↦ ?_, fun l i ↦ ?_, fun l j ↦ ?_, ?_⟩
  · by_cases hl : l = 0
    · subst hl
      rw [pointMomentLift_zero]
      exact posSemidef_momentMatrix1D_diracMoment d (x i)
    · rw [pointMomentLift_ne_zero x hl, Pi.zero_apply]
      exact posSemidef_momentMatrix1D_zero d
  · by_cases hl : l = 0
    · subst hl
      rw [pointMomentLift_zero]
      have hxi : x i ∈ Set.Icc (-1 : ℝ) 1 := (mem_unitHypercube_iff_Icc D x).mp hx.1 i
      exact posSemidef_localizingMomentMatrix1D_diracMoment d hxi
    · rw [pointMomentLift_ne_zero x hl, Pi.zero_apply]
      exact posSemidef_localizingMomentMatrix1D_zero d (1 - Polynomial.X ^ 2)
  · by_cases hl : l = 0
    · subst hl
      rw [pointMomentLift_zero]
      have hdeg : (g j ^ 2).totalDegree ≤ 2 * d :=
        (MvPolynomial.totalDegree_pow (g j) 2).trans (Nat.mul_le_mul_left 2 (hg j))
      rw [singleMomentEval_diracMoment x hdeg, map_pow, hx.2 j, zero_pow two_ne_zero]
    · rw [pointMomentLift_ne_zero x hl, singleMomentEval_def]
      exact Finset.sum_eq_zero fun n _ ↦ by rw [prodMoment_zero_vec hD n, mul_zero]
  · rw [sumProdMoment_def, Finset.sum_eq_single 0]
    · rw [pointMomentLift_zero, prodMoment_diracMoment x (fun _ ↦ Nat.zero_le _)]
      simp
    · intro l _ hl
      rw [pointMomentLift_ne_zero x hl, prodMoment_zero_vec hD]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0

/-- For `0 < D` and `p.totalDegree ≤ 2 * d`, evaluating `reformulationObj p` on
`pointMomentLift x` equals `MvPolynomial.eval x p`. -/
theorem reformulationObj_pointMomentLift {D d L : ℕ} [NeZero L] (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ 2 * d) (x : Fin D → ℝ) :
    reformulationObj p (pointMomentLift (d := d) (L := L) x) = MvPolynomial.eval x p := by
  rw [reformulationObj_apply, momentEval_eq_sum_singleMomentEval, Finset.sum_eq_single 0]
  · rw [pointMomentLift_zero, singleMomentEval_diracMoment x hp]
  · intro l _ hl
    rw [pointMomentLift_ne_zero x hl, singleMomentEval_def]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [prodMoment_zero_vec hD n, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- Feasible set of the Burer–Monteiro full-rank factorization reformulation with
`(d + 1) × (d + 1)` and `d × d` real matrix factors and `J` summed scalar constraints
`momentEval z.1 (g j ^ 2) = 0`. -/
def BurerMonteiroFeasible (D d L J : ℕ) (g : Fin J → MvPolynomial (Fin D) ℝ) :
    Set (SumProductMomentVec D d L ×
      (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
      (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) :=
  {z | (∀ l i, momentMatrix1D d (z.1 l i) = z.2.1 l i * (z.2.1 l i)ᵀ) ∧
    (∀ l i, localizingMomentMatrix1D d (z.1 l i) (1 - Polynomial.X ^ 2) =
      z.2.2 l i * (z.2.2 l i)ᵀ) ∧
    (∀ j, momentEval z.1 (g j ^ 2) = 0) ∧
    sumProdMoment z.1 0 = 1}

/-- Definitional unfolding of `BurerMonteiroFeasible`. -/
theorem burerMonteiroFeasible_def (D d L J : ℕ) (g : Fin J → MvPolynomial (Fin D) ℝ) :
    BurerMonteiroFeasible D d L J g =
      {z | (∀ l i, momentMatrix1D d (z.1 l i) = z.2.1 l i * (z.2.1 l i)ᵀ) ∧
        (∀ l i, localizingMomentMatrix1D d (z.1 l i) (1 - Polynomial.X ^ 2) =
          z.2.2 l i * (z.2.2 l i)ᵀ) ∧
        (∀ j, momentEval z.1 (g j ^ 2) = 0) ∧
        sumProdMoment z.1 0 = 1} := by rfl

/-- Membership characterization for `BurerMonteiroFeasible`. -/
@[simp, grind =]
theorem mem_burerMonteiroFeasible_iff {D d L J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (μ : SumProductMomentVec D d L)
    (X : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (Y : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ) :
    (μ, X, Y) ∈ BurerMonteiroFeasible D d L J g ↔
      (∀ l i, momentMatrix1D d (μ l i) = X l i * (X l i)ᵀ) ∧
        (∀ l i, localizingMomentMatrix1D d (μ l i) (1 - Polynomial.X ^ 2) =
          Y l i * (Y l i)ᵀ) ∧
        (∀ j, momentEval μ (g j ^ 2) = 0) ∧
        sumProdMoment μ 0 = 1 := by rfl

/-- A real `n × n` matrix `M` is positive semidefinite if and only if `M = X * Xᵀ` for some
real `n × n` matrix `X`. -/
theorem posSemidef_iff_exists_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosSemidef ↔ ∃ X : Matrix (Fin n) (Fin n) ℝ, M = X * Xᵀ := by
  constructor
  · intro hM
    classical
    open scoped MatrixOrder in
    let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt M
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
    have hR_symm : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
    have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
    exact ⟨R, by rw [hR_symm, hRR]⟩
  · rintro ⟨X, rfl⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X

/-- Feasible set of the semi-algebraic polynomial optimization problem on `[-1, 1]^D` with
equality constraints `g j x = 0` and inequality constraints `0 ≤ h k x`. -/
def SemiAlgebraicFeasible {D J K : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (h : Fin K → MvPolynomial (Fin D) ℝ) : Set (Fin D → ℝ) :=
  {x ∈ unitHypercube D |
    (∀ j, MvPolynomial.eval x (g j) = 0) ∧ (∀ k, 0 ≤ MvPolynomial.eval x (h k))}

/-- Definitional unfolding of `SemiAlgebraicFeasible`. -/
theorem semiAlgebraicFeasible_def {D J K : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (h : Fin K → MvPolynomial (Fin D) ℝ) :
    SemiAlgebraicFeasible g h =
      {x ∈ unitHypercube D |
        (∀ j, MvPolynomial.eval x (g j) = 0) ∧ (∀ k, 0 ≤ MvPolynomial.eval x (h k))} := by rfl

/-- Membership characterization for `SemiAlgebraicFeasible`. -/
@[simp, grind =]
theorem mem_semiAlgebraicFeasible_iff {D J K : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (h : Fin K → MvPolynomial (Fin D) ℝ) (x : Fin D → ℝ) :
    x ∈ SemiAlgebraicFeasible g h ↔
      x ∈ unitHypercube D ∧
        (∀ j, MvPolynomial.eval x (g j) = 0) ∧ (∀ k, 0 ≤ MvPolynomial.eval x (h k)) := by rfl

/-- Feasible set of the slack-variable algebraic reformulation on `[-1, 1]^D × ℝ^K` with
equality constraints `g j x = 0` and `h k x - y k ^ 2 = 0`. -/
def SemiAlgebraicSlackFeasible {D J K : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (h : Fin K → MvPolynomial (Fin D) ℝ) : Set ((Fin D → ℝ) × (Fin K → ℝ)) :=
  {xy | xy.1 ∈ unitHypercube D ∧
    (∀ j, MvPolynomial.eval xy.1 (g j) = 0) ∧
    (∀ k, MvPolynomial.eval xy.1 (h k) - xy.2 k ^ 2 = 0)}

/-- Definitional unfolding of `SemiAlgebraicSlackFeasible`. -/
theorem semiAlgebraicSlackFeasible_def {D J K : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (h : Fin K → MvPolynomial (Fin D) ℝ) :
    SemiAlgebraicSlackFeasible g h =
      {xy | xy.1 ∈ unitHypercube D ∧
        (∀ j, MvPolynomial.eval xy.1 (g j) = 0) ∧
        (∀ k, MvPolynomial.eval xy.1 (h k) - xy.2 k ^ 2 = 0)} := by rfl

/-- Membership characterization for `SemiAlgebraicSlackFeasible`. -/
@[simp, grind =]
theorem mem_semiAlgebraicSlackFeasible_iff {D J K : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (h : Fin K → MvPolynomial (Fin D) ℝ) (x : Fin D → ℝ) (y : Fin K → ℝ) :
    (x, y) ∈ SemiAlgebraicSlackFeasible g h ↔
      x ∈ unitHypercube D ∧
        (∀ j, MvPolynomial.eval x (g j) = 0) ∧
        (∀ k, MvPolynomial.eval x (h k) - y k ^ 2 = 0) := by rfl

/-- `x ∈ unitHypercube D` satisfies `g j x = 0` and `0 ≤ h k x` if and only if there exist slack
variables `y : Fin K → ℝ` such that `g j x = 0` and `h k x - y k ^ 2 = 0`. -/
theorem mem_semiAlgebraicFeasible_iff_exists_mem_semiAlgebraicSlackFeasible {D J K : ℕ}
    (g : Fin J → MvPolynomial (Fin D) ℝ) (h : Fin K → MvPolynomial (Fin D) ℝ)
    (x : Fin D → ℝ) :
    x ∈ SemiAlgebraicFeasible g h ↔ ∃ y : Fin K → ℝ, (x, y) ∈ SemiAlgebraicSlackFeasible g h := by
  constructor
  · intro hx
    rcases (mem_semiAlgebraicFeasible_iff g h x).mp hx with ⟨hcube, hg, hh⟩
    refine ⟨fun k ↦ Real.sqrt (MvPolynomial.eval x (h k)), ?_⟩
    refine (mem_semiAlgebraicSlackFeasible_iff g h x _).mpr ⟨hcube, hg, fun k ↦ ?_⟩
    rw [Real.sq_sqrt (hh k), sub_self]
  · rintro ⟨y, hxy⟩
    rcases (mem_semiAlgebraicSlackFeasible_iff g h x y).mp hxy with ⟨hcube, hg, hh⟩
    refine (mem_semiAlgebraicFeasible_iff g h x).mpr ⟨hcube, hg, fun k ↦ ?_⟩
    have hsq : MvPolynomial.eval x (h k) = y k ^ 2 := sub_eq_zero.mp (hh k)
    rw [hsq]
    exact sq_nonneg (y k)

/-- Projection onto `x` maps `SemiAlgebraicSlackFeasible g h` onto `SemiAlgebraicFeasible g h`. -/
theorem fst_image_semiAlgebraicSlackFeasible {D J K : ℕ}
    (g : Fin J → MvPolynomial (Fin D) ℝ) (h : Fin K → MvPolynomial (Fin D) ℝ) :
    Prod.fst '' SemiAlgebraicSlackFeasible g h = SemiAlgebraicFeasible g h := by
  ext x
  rw [Set.mem_image, mem_semiAlgebraicFeasible_iff_exists_mem_semiAlgebraicSlackFeasible]
  constructor
  · rintro ⟨⟨x', y⟩, hxy, rfl⟩
    exact ⟨y, hxy⟩
  · rintro ⟨y, hxy⟩
    exact ⟨(x, y), hxy, rfl⟩

end ReformulationProblems

end Papers.arxiv_2311_02037
