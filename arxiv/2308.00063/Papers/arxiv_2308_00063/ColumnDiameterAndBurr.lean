module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Baraviera, Pedro Duarte, Longmei
   Shu, Maria Joana Torres, "Isospectral Reductions of Non-negative Matrices", arXiv:2308.00063,
   https://arxiv.org/abs/2308.00063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Column Diameter, $\ell^1$ Contraction, Spectral Gap, and Heavy-Tailed Burr Laws

This module formalizes Section 3.2 (lines 289–367: column diameter $\tau(A)$, $\ell^1$ contraction
on the probability simplex, operator norm on the zero-sum hyperplane, minimum entry $m(A)$, and
spectral gap $g(A)$) and Section 4.3 (lines 508–538: simplex and stochastic-matrix projections,
pushforward product measures, inversion-symmetric and heavy-tailed measures, and Example 4.1 on
the Burr distribution) of Baraviera, Duarte, Shu, and Torres, *Isospectral Reductions of
Non-negative Matrices* (`arXiv:2308.00063`), under standard Lean axioms.

## Main declarations

* **$\ell^1$ vector norm and column diameter (Definition 3.2, Remark 3.1)**:
  `Papers.arxiv_2308_00063.l1NormVec`, `Papers.arxiv_2308_00063.colDiameter`,
  `Papers.arxiv_2308_00063.colDiameterSeminorm`,
  `Papers.arxiv_2308_00063.colDiameter_eq_dobrushinCoeff_transpose`,
  `Papers.arxiv_2308_00063.colDiameter_eq_one_sub_sInf_sum_min`,
  `Papers.arxiv_2308_00063.colDiameter_eq_half_simplex_image_diam`.
* **$\ell^1$ contraction, zero-sum operator norm, minimum entry & spectral gap**:
  `Papers.arxiv_2308_00063.l1NormVec_mulVec_sub_le_colDiameter` (Proposition 3.2),
  `Papers.arxiv_2308_00063.colDiameter_eq_sSup_zeroSumHyperplane` (Remark 3.2),
  `Papers.arxiv_2308_00063.colDiameter_le_one_sub_card_mul_of_forall_le`,
  `Papers.arxiv_2308_00063.colDiameter_le_one_sub_of_exists_row_le`,
  `Papers.arxiv_2308_00063.colDiameter_lt_one_and_isPrimitive_of_forall_pos` (Remark 3.3),
  `Papers.arxiv_2308_00063.minEntry` (Definition 3.3),
  `Papers.arxiv_2308_00063.innerSpectralRadiusCol`, and
  `Papers.arxiv_2308_00063.colSpectralGap` (Definition 3.4).
* **Simplex projection, random stochastic matrices & Burr law (Section 4.3, Example 4.1)**:
  `Papers.arxiv_2308_00063.simplexProj`, `Papers.arxiv_2308_00063.colStochasticProj`,
  `Papers.arxiv_2308_00063.colStochasticPushforward`,
  `Papers.arxiv_2308_00063.IsInvSymmetricMeasure`, `Papers.arxiv_2308_00063.HasHeavyTail`,
  `Papers.arxiv_2308_00063.burrCDF`, `Papers.arxiv_2308_00063.burrPDF`, and
  `Papers.arxiv_2308_00063.burrMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2308_00063

private lemma sSup_image_univ_eq_sup' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    sSup (f '' Set.univ) = Finset.univ.sup' Finset.univ_nonempty f := by
  rw [← Finset.coe_univ, Finset.sup'_eq_csSup_image]

private lemma sInf_image_univ_eq_inf' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    sInf (f '' Set.univ) = Finset.univ.inf' Finset.univ_nonempty f := by
  rw [← Finset.coe_univ, Finset.inf'_eq_csInf_image]

private lemma sSup_image_univ_of_isEmpty {α : Type*} [IsEmpty α] (f : α → ℝ) :
    sSup (f '' Set.univ) = 0 := by rw [show f '' Set.univ = ∅ by ext x; simp, Real.sSup_empty]

private lemma sInf_image_univ_of_isEmpty {α : Type*} [IsEmpty α] (f : α → ℝ) :
    sInf (f '' Set.univ) = 0 := by rw [show f '' Set.univ = ∅ by ext x; simp, Real.sInf_empty]

/-! ### 1. The $\ell^1$ Norm and Column Diameter $\tau(A)$ -/

section L1AndColDiameter

variable {ι : Type*} [Fintype ι]

/-- The stochastic $\ell^1$ norm $\lVert x \rVert_1 = \sum_i |x_i|$ on `ι → ℝ`. -/
def l1NormVec (x : ι → ℝ) : ℝ := ∑ i, |x i|
/-- Definitional equality for `l1NormVec`. -/
theorem l1NormVec_def (x : ι → ℝ) : l1NormVec x = ∑ i, |x i| := rfl
/-- `l1NormVec` is nonnegative. -/
theorem l1NormVec_nonneg (x : ι → ℝ) : 0 ≤ l1NormVec x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- `l1NormVec 0 = 0`. -/
@[simp, grind =] theorem l1NormVec_zero : l1NormVec (0 : ι → ℝ) = 0 := by simp [l1NormVec_def]
/-- `l1NormVec (-x) = l1NormVec x`. -/
@[simp, grind =] theorem l1NormVec_neg (x : ι → ℝ) : l1NormVec (-x) = l1NormVec x := by
  simp [l1NormVec_def]
/-- Absolute homogeneity of `l1NormVec`. -/
@[simp, grind =] theorem l1NormVec_smul (c : ℝ) (x : ι → ℝ) :
    l1NormVec (c • x) = |c| * l1NormVec x := by simp [l1NormVec_def, abs_mul, Finset.mul_sum]
/-- `l1NormVec x = 0` if and only if `x = 0`. -/
theorem l1NormVec_eq_zero_iff {x : ι → ℝ} : l1NormVec x = 0 ↔ x = 0 := by
  rw [l1NormVec_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]; simp [funext_iff]
/-- Triangle inequality for `l1NormVec`. -/
theorem l1NormVec_add_le (x y : ι → ℝ) : l1NormVec (x + y) ≤ l1NormVec x + l1NormVec y := by
  simp only [l1NormVec_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
/-- Difference triangle inequality for `l1NormVec`. -/
theorem l1NormVec_sub_le (x y : ι → ℝ) : l1NormVec (x - y) ≤ l1NormVec x + l1NormVec y := by
  simpa [sub_eq_add_neg] using l1NormVec_add_le x (-y)
/-- Symmetry of `l1NormVec (x - y)`. -/
theorem l1NormVec_sub_comm (x y : ι → ℝ) : l1NormVec (x - y) = l1NormVec (y - x) := by
  rw [← l1NormVec_neg, neg_sub]
/-- Every probability distribution on `ι` has $\ell^1$ norm equal to `1`. -/
theorem l1NormVec_eq_one_of_isProbDist {x : ι → ℝ} (hx : IsProbDist x) : l1NormVec x = 1 := by
  rw [l1NormVec_def, Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx.nonneg i), hx.sum_eq_one]

/-- Multiplication by a column-stochastic matrix is non-expansive in `l1NormVec`. -/
theorem l1NormVec_mulVec_le_of_mem_colStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (x : ι → ℝ) : l1NormVec (A *ᵥ x) ≤ l1NormVec x := by
  simp only [l1NormVec_def, Matrix.mulVec, dotProduct]
  calc ∑ i, |∑ j, A i j * x j|
      ≤ ∑ i, ∑ j, |A i j * x j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ i, A i j) * |x j| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hA), Finset.sum_mul]
    _ = ∑ j, |x j| := by simp_rw [Matrix.sum_col_of_mem_colStochastic hA, one_mul]

/-- **Definition 3.2 (Diameter).** The column diameter $\tau(A) = \max_{i,j} \frac{1}{2} \sum_k
|a_{ki} - a_{kj}|$ of a square matrix `A` (equal to `0` when `ι` is empty). -/
noncomputable def colDiameter (A : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * sSup ((fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) '' Set.univ)
/-- Definitional equality for `colDiameter`. -/
theorem colDiameter_def (A : Matrix ι ι ℝ) :
    colDiameter A = (1 / 2 : ℝ) * sSup ((fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) '' Set.univ) :=
  rfl
/-- When `ι` is empty, `colDiameter A = 0`. -/
theorem colDiameter_eq_zero_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) : colDiameter A = 0 := by
  rw [colDiameter_def, sSup_image_univ_of_isEmpty, mul_zero]
/-- On a nonempty finite index type, `colDiameter A` equals half the `Finset.sup'` of pairwise
$\ell^1$ column distances. -/
theorem colDiameter_eq_half_sup' [Nonempty ι] (A : Matrix ι ι ℝ) :
    colDiameter A = (1 / 2 : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) := by
  rw [colDiameter_def, sSup_image_univ_eq_sup']

/-- `colDiameter` is nonnegative. -/
theorem colDiameter_nonneg (A : Matrix ι ι ℝ) : 0 ≤ colDiameter A := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact (colDiameter_eq_zero_of_isEmpty A).ge
  · have : Nonempty ι := h; obtain ⟨i₀⟩ := h; rw [colDiameter_eq_half_sup']
    exact mul_nonneg (by norm_num) ((by simp : (0 : ℝ) ≤ ∑ k, |A k i₀ - A k i₀|).trans
      (Finset.le_sup' (f := fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) (Finset.mem_univ (i₀, i₀))))

/-- Half the $\ell^1$ distance between any two columns of `A` is at most `colDiameter A`. -/
theorem half_sum_abs_sub_le_colDiameter (A : Matrix ι ι ℝ) (i j : ι) :
    (1 / 2 : ℝ) * ∑ k, |A k i - A k j| ≤ colDiameter A := by
  have : Nonempty ι := ⟨i⟩; rw [colDiameter_eq_half_sup']
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (f := fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) (Finset.mem_univ (i, j)))
    (by norm_num)

/-- Upper-bound characterization of `colDiameter A ≤ c` on a nonempty finite type. -/
theorem colDiameter_le_iff [Nonempty ι] {A : Matrix ι ι ℝ} {c : ℝ} :
    colDiameter A ≤ c ↔ ∀ i j : ι, (1 / 2 : ℝ) * ∑ k, |A k i - A k j| ≤ c := by
  refine ⟨fun h i j ↦ (half_sum_abs_sub_le_colDiameter A i j).trans h, fun h ↦ ?_⟩
  rw [colDiameter_eq_half_sup']
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) ≤ 2 * c :=
    Finset.sup'_le _ _ fun p _ ↦ by linarith [h p.1 p.2]
  linarith

/-- Convenient upper bound `colDiameter A ≤ c` from pairwise column bounds. -/
theorem colDiameter_le [Nonempty ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (h : ∀ i j : ι, (1 / 2 : ℝ) * ∑ k, |A k i - A k j| ≤ c) : colDiameter A ≤ c :=
  colDiameter_le_iff.mpr h

/-- `colDiameter 0 = 0`. -/
@[simp, grind =] theorem colDiameter_zero : colDiameter (0 : Matrix ι ι ℝ) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact colDiameter_eq_zero_of_isEmpty 0
  · exact le_antisymm (colDiameter_le fun _ _ ↦ by simp) (colDiameter_nonneg 0)

/-- Absolute homogeneity of `colDiameter`. -/
@[simp, grind =] theorem colDiameter_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    colDiameter (c • A) = |c| * colDiameter A := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [colDiameter_eq_zero_of_isEmpty]
  · simp only [colDiameter_eq_half_sup', Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      ← Finset.mul_sum]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun p : ι × ι ↦ |c| * ∑ k, |A k p.1 - A k p.2|) =
        |c| * Finset.univ.sup' Finset.univ_nonempty
          (fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) := by
      refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun q : ι × ι ↦ ∑ k, |A k q.1 - A k q.2|) (Finset.mem_univ p))
        (abs_nonneg c)) ?_
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι × ι))
        (fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|)
      rw [hp₀]; exact Finset.le_sup'
        (f := fun p : ι × ι ↦ |c| * ∑ k, |A k p.1 - A k p.2|) (Finset.mem_univ p₀)
    rw [hsup]; ring

/-- Subadditivity of `colDiameter` (Remark 3.1). -/
theorem colDiameter_add_le (A B : Matrix ι ι ℝ) :
    colDiameter (A + B) ≤ colDiameter A + colDiameter B := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [colDiameter_eq_zero_of_isEmpty]
  · refine colDiameter_le fun i j ↦ ?_
    have hsum : ∑ k, |(A + B) k i - (A + B) k j| ≤
        ∑ k, |A k i - A k j| + ∑ k, |B k i - B k j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [show (A + B) k i - (A + B) k j = (A k i - A k j) + (B k i - B k j) by
          simp only [Matrix.add_apply]; ring]
        exact abs_add_le _ _
    linarith [half_sum_abs_sub_le_colDiameter A i j, half_sum_abs_sub_le_colDiameter B i j]

private lemma half_sum_abs_sub_eq_one_sub_sum_min [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (i j : ι) :
    (1 / 2 : ℝ) * ∑ k, |A k i - A k j| = 1 - ∑ k, min (A k i) (A k j) := by
  have hpt (k : ι) : min (A k i) (A k j) + (1 / 2 : ℝ) * |A k i - A k j| =
      (A k i + A k j) / 2 := by
    rcases le_total (A k i) (A k j) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  have hsum : ∑ k, min (A k i) (A k j) + (1 / 2 : ℝ) * ∑ k, |A k i - A k j| = 1 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib,
      Matrix.sum_col_of_mem_colStochastic hA i, Matrix.sum_col_of_mem_colStochastic hA j]
    norm_num
  linarith

/-- **Overlap formula for column diameter.** For `A ∈ Matrix.colStochastic ℝ ι` on a nonempty
finite index type, $\tau(A) = 1 - \min_{i,j} \sum_k (a_{ki} \wedge a_{kj})$. -/
theorem colDiameter_eq_one_sub_inf'_sum_min [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    colDiameter A = 1 -
      Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι ↦ ∑ k, min (A k p.1) (A k p.2)) := by
  rw [colDiameter_eq_half_sup']
  have hcongr : Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ ∑ k, |A k p.1 - A k p.2|) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : ι × ι ↦ 2 * (1 - ∑ k, min (A k p.1) (A k p.2))) :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun (p : ι × ι) _ ↦ by
      linarith [half_sum_abs_sub_eq_one_sub_sum_min hA p.1 p.2]
  rw [hcongr]
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι × ι))
    (fun p : ι × ι ↦ ∑ k, min (A k p.1) (A k p.2))
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun p : ι × ι ↦ 2 * (1 - ∑ k, min (A k p.1) (A k p.2))) =
      2 * (1 - Finset.univ.inf' Finset.univ_nonempty
        (fun p : ι × ι ↦ ∑ k, min (A k p.1) (A k p.2))) := by
    refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Finset.inf'_le (f := fun q : ι × ι ↦ ∑ k, min (A k q.1) (A k q.2))
        (Finset.mem_univ p)) 1) (by norm_num)) ?_
    rw [hp₀]; exact Finset.le_sup'
      (f := fun p : ι × ι ↦ 2 * (1 - ∑ k, min (A k p.1) (A k p.2))) (Finset.mem_univ p₀)
  rw [hsup]; ring

/-- `sInf` form of the overlap identity $\tau(A) = 1 - \inf_{i,j} \sum_k (a_{ki} \wedge a_{kj})$.
-/
theorem colDiameter_eq_one_sub_sInf_sum_min [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    colDiameter A = 1 - sInf ((fun p : ι × ι ↦ ∑ k, min (A k p.1) (A k p.2)) '' Set.univ) := by
  rw [colDiameter_eq_one_sub_inf'_sum_min hA, sInf_image_univ_eq_inf']

/-- Identification of `colDiameter A` with Dobrushin's ergodicity coefficient
`Matrix.dobrushinCoeff Aᵀ` for column-stochastic matrices. -/
theorem colDiameter_eq_dobrushinCoeff_transpose [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) : colDiameter A = Matrix.dobrushinCoeff Aᵀ := by
  rw [colDiameter_eq_one_sub_inf'_sum_min hA, Matrix.dobrushinCoeff_def]; rfl

/-- For every column-stochastic matrix `A`, `colDiameter A ≤ 1`. -/
theorem colDiameter_le_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) : colDiameter A ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact (colDiameter_eq_zero_of_isEmpty A).le.trans zero_le_one
  · rw [colDiameter_eq_dobrushinCoeff_transpose hA]
    exact Matrix.dobrushinCoeff_le_one (Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hA, Matrix.sum_col_of_mem_colStochastic hA⟩)

private lemma half_l1NormVec_mulVec_sub_le_colDiameter (A : Matrix ι ι ℝ) {x y : ι → ℝ}
    (hx : IsProbDist x) (hy : IsProbDist y) :
    (1 / 2 : ℝ) * l1NormVec (A *ᵥ x - A *ᵥ y) ≤ colDiameter A := by
  have hdiff (k : ι) : (A *ᵥ x - A *ᵥ y) k = ∑ i, ∑ j, (A k i - A k j) * (x i * y j) := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    have h1 : ∑ i, A k i * x i = ∑ i, ∑ j, A k i * (x i * y j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← mul_one (A k i * x i), ← hy.sum_eq_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j, A k j * y j = ∑ i, ∑ j, A k j * (x i * y j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← one_mul (A k j * y j), ← hx.sum_eq_one, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm : l1NormVec (A *ᵥ x - A *ᵥ y) ≤ 2 * colDiameter A := by
    rw [l1NormVec_def]
    calc ∑ k, |(A *ᵥ x - A *ᵥ y) k|
        = ∑ k, |∑ i, ∑ j, (A k i - A k j) * (x i * y j)| := by simp_rw [hdiff]
      _ ≤ ∑ k, ∑ i, ∑ j, |(A k i - A k j) * (x i * y j)| :=
          Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ i, ∑ j, (∑ k, |A k i - A k j|) * (x i * y j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hx.nonneg i) (hy.nonneg j))]
      _ ≤ ∑ i, ∑ j, (2 * colDiameter A) * (x i * y j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (by linarith [half_sum_abs_sub_le_colDiameter A i j])
            (mul_nonneg (hx.nonneg i) (hy.nonneg j))
      _ = (2 * colDiameter A) * ((∑ i, x i) * ∑ j, y j) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = 2 * colDiameter A := by simp [hx.sum_eq_one, hy.sum_eq_one]
  linarith

/-- **Remark 3.1 (Simplex image diameter).** For any matrix `A` on a nonempty finite index type,
`colDiameter A` equals half the $\ell^1$-diameter of the image of the probability simplex under
`A`. -/
theorem colDiameter_eq_half_simplex_image_diam [Nonempty ι] (A : Matrix ι ι ℝ) :
    sSup {r : ℝ | ∃ x y : ι → ℝ, IsProbDist x ∧ IsProbDist y ∧
      r = (1 / 2 : ℝ) * l1NormVec (A *ᵥ x - A *ᵥ y)} = colDiameter A := by
  classical
  set S : Set ℝ := {r : ℝ | ∃ x y : ι → ℝ, IsProbDist x ∧ IsProbDist y ∧
    r = (1 / 2 : ℝ) * l1NormVec (A *ᵥ x - A *ᵥ y)}
  have hbdd : BddAbove S := ⟨colDiameter A, by
    rintro r ⟨x, y, hx, hy, rfl⟩; exact half_l1NormVec_mulVec_sub_le_colDiameter A hx hy⟩
  refine le_antisymm (Real.sSup_le ?_ (colDiameter_nonneg A)) (colDiameter_le fun i j ↦ ?_)
  · rintro r ⟨x, y, hx, hy, rfl⟩; exact half_l1NormVec_mulVec_sub_le_colDiameter A hx hy
  · rw [← show l1NormVec (A *ᵥ Pi.single i 1 - A *ᵥ Pi.single j 1) = ∑ k, |A k i - A k j| by
      simp [l1NormVec_def]]
    exact le_csSup hbdd ⟨Pi.single i 1, Pi.single j 1,
      isProbDist_pi_single i, isProbDist_pi_single j, rfl⟩

end L1AndColDiameter

/-- **Remark 3.1 (Seminorm structure).** The column diameter $A \mapsto \tau(A)$ bundled as a
`Seminorm ℝ (Matrix ι ι ℝ)`. -/
noncomputable def colDiameterSeminorm (ι : Type*) [Fintype ι] :
    Seminorm ℝ (Matrix ι ι ℝ) where
  toFun := colDiameter
  map_zero' := colDiameter_zero
  add_le' := colDiameter_add_le
  neg' A := by rw [show -A = (-1 : ℝ) • A by ext i j; simp, colDiameter_smul]; norm_num
  smul' c A := by simp [colDiameter_smul]

/-! ### 2. $\ell^1$ Contraction on the Simplex, Zero-Sum Operator Norm & Spectral Gap -/

section ContractionAndGap

/-- Zero-sum hyperplane $H = \{z \in \mathbb{R}^\iota : \sum_i z_i = 0\}$. -/
def zeroSumHyperplane (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {z : ι → ℝ | ∑ i, z i = 0}
/-- Definitional equality for `zeroSumHyperplane`. -/
theorem zeroSumHyperplane_def (ι : Type*) [Fintype ι] :
    zeroSumHyperplane ι = {z : ι → ℝ | ∑ i, z i = 0} := rfl

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `zeroSumHyperplane`. -/
@[simp, grind =] theorem mem_zeroSumHyperplane_iff {z : ι → ℝ} :
    z ∈ zeroSumHyperplane ι ↔ ∑ i, z i = 0 := Iff.rfl

/-- Multiplication by a column-stochastic matrix preserves `zeroSumHyperplane ι`. -/
theorem mulVec_mem_zeroSumHyperplane [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {z : ι → ℝ} (hz : z ∈ zeroSumHyperplane ι) :
    A *ᵥ z ∈ zeroSumHyperplane ι := by
  rw [mem_zeroSumHyperplane_iff, Matrix.sum_mulVec_of_mem_colStochastic hA]; exact hz

/-- **$\ell^1$ contraction on the zero-sum hyperplane.** For any matrix `A` and vector `z` with
$\sum_i z_i = 0$, $\lVert A z \rVert_1 \le \tau(A) \lVert z \rVert_1$. -/
theorem l1NormVec_mulVec_le_colDiameter_of_sum_eq_zero (A : Matrix ι ι ℝ)
    {z : ι → ℝ} (hz : ∑ i, z i = 0) :
    l1NormVec (A *ᵥ z) ≤ colDiameter A * l1NormVec z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  let pPos : ι → ℝ := fun i ↦ max (z i) 0
  let pNeg : ι → ℝ := fun i ↦ max (-z i) 0
  have hz_eq : z = pPos - pNeg := funext fun i ↦ by
    dsimp [pPos, pNeg]; rcases le_total 0 (z i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have habs_eq : ∀ i, |z i| = pPos i + pNeg i := fun i ↦ by
    dsimp [pPos, pNeg]; rcases le_total 0 (z i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  have hsum_eq : ∑ i, pPos i = ∑ i, pNeg i := by
    have h0 : ∑ i, (pPos i - pNeg i) = 0 := by
      have hc : ∑ i, (pPos i - pNeg i) = ∑ i, z i :=
        Finset.sum_congr rfl fun i _ ↦ (congrFun hz_eq i).symm
      rw [hc, hz]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at h0
  set α : ℝ := ∑ i, pPos i
  have hnorm_z : l1NormVec z = 2 * α := by
    rw [l1NormVec_def]; simp_rw [habs_eq]; rw [Finset.sum_add_distrib, ← hsum_eq]; ring
  have hα_pos : 0 < α := by
    have hpos : 0 < l1NormVec z :=
      lt_of_le_of_ne (l1NormVec_nonneg z) (Ne.symm (l1NormVec_eq_zero_iff.not.mpr hz0))
    linarith
  let x : ι → ℝ := α⁻¹ • pPos
  let y : ι → ℝ := α⁻¹ • pNeg
  have hx_prob : IsProbDist x := isProbDist_iff.mpr
    ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (le_max_right _ _), by
      dsimp [x]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hα_pos.ne'⟩
  have hy_prob : IsProbDist y := isProbDist_iff.mpr
    ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (le_max_right _ _), by
      dsimp [y]; rw [← Finset.mul_sum, ← hsum_eq]; exact inv_mul_cancel₀ hα_pos.ne'⟩
  have hAz : A *ᵥ z = α • (A *ᵥ x - A *ᵥ y) := by
    rw [hz_eq, Matrix.mulVec_sub]; ext i
    simp [x, y, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      mul_inv_cancel_left₀ hα_pos.ne']
  rw [hAz, l1NormVec_smul, abs_of_pos hα_pos, hnorm_z]
  nlinarith [half_l1NormVec_mulVec_sub_le_colDiameter A hx_prob hy_prob]

/-- **Proposition 3.2 ($\ell^1$ contraction on the probability simplex).** For any
column-stochastic matrix `A` and probability vectors `x, y`,
$\lVert A x - A y \rVert_1 \le \tau(A) \lVert x - y \rVert_1$. -/
theorem l1NormVec_mulVec_sub_le_colDiameter [DecidableEq ι] {A : Matrix ι ι ℝ}
    (_hA : A ∈ Matrix.colStochastic ℝ ι) {x y : ι → ℝ}
    (hx : IsProbDist x) (hy : IsProbDist y) :
    l1NormVec (A *ᵥ x - A *ᵥ y) ≤ colDiameter A * l1NormVec (x - y) := by
  rw [← Matrix.mulVec_sub]; exact l1NormVec_mulVec_le_colDiameter_of_sum_eq_zero A
    (by simp [Finset.sum_sub_distrib, hx.sum_eq_one, hy.sum_eq_one])

private lemma pow_mem_colStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (m : ℕ) :
    A ^ m ∈ Matrix.colStochastic ℝ ι := by
  induction m with
  | zero =>
    rw [pow_zero, Matrix.mem_colStochastic_iff_sum]
    exact ⟨fun _ _ ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num,
      fun _ ↦ by simp [Matrix.one_apply]⟩
  | succ m ih =>
    rw [pow_succ, Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Matrix.nonneg_of_mem_colStochastic ih) (Matrix.nonneg_of_mem_colStochastic hA),
      fun j ↦ ?_⟩
    simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, Matrix.sum_col_of_mem_colStochastic ih, one_mul,
      Matrix.sum_col_of_mem_colStochastic hA]

/-- Iterated $\ell^1$ contraction along powers of a column-stochastic matrix. -/
theorem l1NormVec_pow_mulVec_le_of_sum_eq_zero [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (m : ℕ) {z : ι → ℝ} (hz : ∑ i, z i = 0) :
    l1NormVec ((A ^ m) *ᵥ z) ≤ colDiameter A ^ m * l1NormVec z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_sum : ∑ i, ((A ^ m) *ᵥ z) i = 0 := by
      rw [Matrix.sum_mulVec_of_mem_colStochastic (pow_mem_colStochastic hA m), hz]
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    exact (l1NormVec_mulVec_le_colDiameter_of_sum_eq_zero A hm_sum).trans
      (mul_le_mul_of_nonneg_left ih (colDiameter_nonneg A))

/-- **Remark 3.2 (Operator norm on the zero-sum hyperplane).** On a nonempty finite index type,
`colDiameter A` equals the $\ell^1$ operator norm of `A` restricted to `zeroSumHyperplane ι`. -/
theorem colDiameter_eq_sSup_zeroSumHyperplane [Nonempty ι] (A : Matrix ι ι ℝ) :
    sSup {r : ℝ | ∃ z ∈ zeroSumHyperplane ι, l1NormVec z ≤ 1 ∧ r = l1NormVec (A *ᵥ z)} =
      colDiameter A := by
  classical
  set S : Set ℝ := {r : ℝ | ∃ z ∈ zeroSumHyperplane ι, l1NormVec z ≤ 1 ∧ r = l1NormVec (A *ᵥ z)}
  have hbdd : BddAbove S := ⟨colDiameter A, by
    rintro r ⟨z, hz, hz1, rfl⟩
    exact (l1NormVec_mulVec_le_colDiameter_of_sum_eq_zero A hz).trans
      (by simpa using mul_le_mul_of_nonneg_left hz1 (colDiameter_nonneg A))⟩
  refine le_antisymm (Real.sSup_le ?_ (colDiameter_nonneg A)) (colDiameter_le fun i j ↦ ?_)
  · rintro r ⟨z, hz, hz1, rfl⟩
    exact (l1NormVec_mulVec_le_colDiameter_of_sum_eq_zero A hz).trans
      (by simpa using mul_le_mul_of_nonneg_left hz1 (colDiameter_nonneg A))
  · by_cases hij : i = j
    · subst hij
      calc (1 / 2 : ℝ) * ∑ k, |A k i - A k i| = l1NormVec (A *ᵥ 0) := by simp [l1NormVec_def]
        _ ≤ sSup S := le_csSup hbdd ⟨0, by simp, by simp, by simp⟩
    · let e : ι → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
      let z : ι → ℝ := (1 / 2 : ℝ) • e
      have hz_mem : z ∈ zeroSumHyperplane ι := by
        simp [z, e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hz_norm : l1NormVec z ≤ 1 := by
        rw [l1NormVec_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), l1NormVec_def]
        have hsum : ∑ k : ι, |e k| = 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, |e k| = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              simp [e, Pi.single_eq_of_ne (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1,
                Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
          rw [hrest]; simp [e, hij, Ne.symm hij]; norm_num
        linarith
      have hAz : l1NormVec (A *ᵥ z) = (1 / 2 : ℝ) * ∑ k, |A k i - A k j| := by
        rw [show A *ᵥ z = (1 / 2 : ℝ) • (A *ᵥ e) by rw [Matrix.mulVec_smul], l1NormVec_smul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        simp [l1NormVec_def, e, Matrix.mulVec_sub]
      rw [← hAz]; exact le_csSup hbdd ⟨z, hz_mem, hz_norm, rfl⟩

/-- **Remark 3.2 (Strict contraction on the simplex).** If $\tau(A) < 1$, `A *ᵥ ·` is a strict
contraction on the probability simplex with respect to `l1NormVec`. -/
theorem contractingOn_probSimplex_of_colDiameter_lt_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (hτ : colDiameter A < 1) {x y : ι → ℝ}
    (hx : IsProbDist x) (hy : IsProbDist y) (hxy : x ≠ y) :
    l1NormVec (A *ᵥ x - A *ᵥ y) < l1NormVec (x - y) := by
  have hpos : 0 < l1NormVec (x - y) := lt_of_le_of_ne (l1NormVec_nonneg _)
    (Ne.symm (l1NormVec_eq_zero_iff.not.mpr (sub_ne_zero.mpr hxy)))
  exact (l1NormVec_mulVec_sub_le_colDiameter hA hx hy).trans_lt (mul_lt_of_lt_one_left hpos hτ)

/-- **Remark 3.3 (Part 1).** If $a_{ij} \ge c$ for all $i, j$, then $\tau(A) \le 1 - n\,c$. -/
theorem colDiameter_le_one_sub_card_mul_of_forall_le [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) {c : ℝ}
    (hc : ∀ i j : ι, c ≤ A i j) :
    colDiameter A ≤ 1 - (Fintype.card ι : ℝ) * c := by
  rw [colDiameter_eq_one_sub_inf'_sum_min hA]
  have hmin : (Fintype.card ι : ℝ) * c ≤
      Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι ↦ ∑ k, min (A k p.1) (A k p.2)) :=
    Finset.le_inf' _ _ fun p _ ↦ by
      calc (Fintype.card ι : ℝ) * c = ∑ _k : ι, c := by simp
        _ ≤ ∑ k : ι, min (A k p.1) (A k p.2) :=
            Finset.sum_le_sum fun k _ ↦ le_min (hc k p.1) (hc k p.2)
  linarith

/-- **Remark 3.3 (Part 2).** If there is a row $i_0$ such that $a_{i_0 j} \ge c$ for all $j$,
then $\tau(A) \le 1 - c$. -/
theorem colDiameter_le_one_sub_of_exists_row_le [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) {c : ℝ}
    (hc : ∃ i₀ : ι, ∀ j : ι, c ≤ A i₀ j) :
    colDiameter A ≤ 1 - c := by
  obtain ⟨i₀, hi₀⟩ := hc; rw [colDiameter_eq_one_sub_inf'_sum_min hA]
  have hmin : c ≤
      Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι ↦ ∑ k, min (A k p.1) (A k p.2)) :=
    Finset.le_inf' _ _ fun p _ ↦ (le_min (hi₀ p.1) (hi₀ p.2)).trans
      (Finset.single_le_sum (f := fun k : ι ↦ min (A k p.1) (A k p.2))
        (fun k _ ↦ le_min (Matrix.nonneg_of_mem_colStochastic hA)
          (Matrix.nonneg_of_mem_colStochastic hA)) (Finset.mem_univ i₀))
  linarith

/-- If every entry of a column-stochastic matrix `A` is strictly positive, then $\tau(A) < 1$
and `A` is primitive. -/
theorem colDiameter_lt_one_and_isPrimitive_of_forall_pos [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) (hpos : ∀ i j : ι, 0 < A i j) :
    colDiameter A < 1 ∧ A.IsPrimitive := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_min_image Finset.univ (fun j : ι ↦ A i₀ j) Finset.univ_nonempty
  have hτ : colDiameter A ≤ 1 - A i₀ j₀ :=
    colDiameter_le_one_sub_of_exists_row_le hA ⟨i₀, fun j ↦ hj₀ j (Finset.mem_univ j)⟩
  refine ⟨by linarith [hpos i₀ j₀], fun i j ↦ (hpos i j).le, 1, zero_lt_one, fun i j ↦ ?_⟩
  simpa using hpos i j

end ContractionAndGap

/-! ### 3. Minimum Entry $m(A)$, Inner Spectral Radius, and Spectral Gap $g(A)$ -/

section MinEntryAndSpectralGap

variable {ι : Type*}

/-- **Definition 3.3 (Minimum entry).** The smallest entry $m(A) = \min_{i,j} a_{ij}$ of a
square matrix `A` (equal to `0` when `ι` is empty). -/
noncomputable def minEntry (A : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun p : ι × ι ↦ A p.1 p.2) '' Set.univ)

/-- Definitional equality for `minEntry`. -/
theorem minEntry_def (A : Matrix ι ι ℝ) :
    minEntry A = sInf ((fun p : ι × ι ↦ A p.1 p.2) '' Set.univ) := rfl

/-- When `ι` is empty, `minEntry A = 0`. -/
theorem minEntry_eq_zero_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) : minEntry A = 0 := by
  rw [minEntry_def, sInf_image_univ_of_isEmpty]

/-- On a nonempty finite index type, `minEntry A` equals `Finset.univ.inf'` of all entries. -/
theorem minEntry_eq_inf' [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    minEntry A = Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι ↦ A p.1 p.2) := by
  rw [minEntry_def, sInf_image_univ_eq_inf']

/-- Every entry of `A` is at least `minEntry A`. -/
theorem minEntry_le [Finite ι] (A : Matrix ι ι ℝ) (i j : ι) : minEntry A ≤ A i j := by
  have := Fintype.ofFinite ι; have : Nonempty ι := ⟨i⟩; rw [minEntry_eq_inf']
  exact Finset.inf'_le (f := fun p : ι × ι ↦ A p.1 p.2) (Finset.mem_univ (i, j))

/-- Lower bound characterization of `minEntry` on a nonempty finite index type. -/
theorem le_minEntry [Finite ι] [Nonempty ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (h : ∀ i j : ι, c ≤ A i j) : c ≤ minEntry A := by
  have := Fintype.ofFinite ι; rw [minEntry_eq_inf']; exact Finset.le_inf' _ _ fun p _ ↦ h p.1 p.2

/-- Nonnegativity of `minEntry` for entrywise nonnegative matrices. -/
theorem minEntry_nonneg [Finite ι] {A : Matrix ι ι ℝ} (hA : ∀ i j : ι, 0 ≤ A i j) :
    0 ≤ minEntry A := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact (minEntry_eq_zero_of_isEmpty A).ge
  · exact le_minEntry hA

/-- Superadditivity $m(A) + m(B) \le m(A + B)$ (Section 3.2, line 361). -/
theorem minEntry_add_ge [Finite ι] [Nonempty ι] (A B : Matrix ι ι ℝ) :
    minEntry A + minEntry B ≤ minEntry (A + B) :=
  le_minEntry fun i j ↦ add_le_add (minEntry_le A i j) (minEntry_le B i j)

/-- For a column-stochastic matrix on a nonempty finite index type, $n\, m(A) \le 1$. -/
theorem card_mul_minEntry_le_one [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) : (Fintype.card ι : ℝ) * minEntry A ≤ 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  calc (Fintype.card ι : ℝ) * minEntry A = ∑ _i : ι, minEntry A := by simp
    _ ≤ ∑ i : ι, A i j₀ := Finset.sum_le_sum fun i _ ↦ minEntry_le A i j₀
    _ = 1 := Matrix.sum_col_of_mem_colStochastic hA j₀

/-- Characterization of the equality case $m(A) = 1 / n$ (Section 3.2, line 359): $m(A) = 1/n$
if and only if every entry of `A` equals $1/n$. -/
theorem minEntry_eq_inv_card_iff [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    minEntry A = (Fintype.card ι : ℝ)⁻¹ ↔ ∀ i j : ι, A i j = (Fintype.card ι : ℝ)⁻¹ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun hm i j ↦ ?_, fun hall ↦ ?_⟩
  · have hsum_eq : ∑ k : ι, (A k j - (Fintype.card ι : ℝ)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib, Matrix.sum_col_of_mem_colStochastic hA j, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne', sub_self]
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ sub_nonneg.mpr (hm ▸ minEntry_le A k j))).mp hsum_eq i (Finset.mem_univ i))
  · refine le_antisymm ?_ (le_minEntry fun i j ↦ (hall i j).ge)
    have h1 := card_mul_minEntry_le_one hA
    nlinarith [mul_inv_cancel₀ hcard_pos.ne']

/-- Diameter bound $\tau(A) \le 1 - n\, m(A)$ (Section 3.2, line 366). -/
theorem colDiameter_le_one_sub_card_mul_minEntry [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) :
    colDiameter A ≤ 1 - (Fintype.card ι : ℝ) * minEntry A :=
  colDiameter_le_one_sub_card_mul_of_forall_le hA fun i j ↦ minEntry_le A i j

variable [Fintype ι] [DecidableEq ι]

private lemma mem_roots_erase_one_iff_col {p : ℂ[X]} (hp : p ≠ 0) (μ : ℂ) :
    μ ∈ p.roots.erase 1 ↔ (μ ≠ 1 ∧ p.IsRoot μ) ∨ (μ = 1 ∧ 2 ≤ p.rootMultiplicity 1) := by
  by_cases hμ : μ = 1
  · subst hμ
    simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or,
      ← Multiset.count_pos, Multiset.count_erase_self, Polynomial.count_roots]; omega
  · rw [Multiset.mem_erase_of_ne hμ, Polynomial.mem_roots hp]; simp [hμ]

private lemma fold_max_zero_eq_sSup_col (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    s.fold max 0 = sSup {r : ℝ | r ∈ s} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have hb : 0 ≤ b := hs b (Multiset.mem_cons_self b s)
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.fold_cons_left, ih hs']
    have hfin : {r : ℝ | r ∈ b ::ₘ s}.Finite :=
      (b ::ₘ s).toFinset.finite_toSet.subset fun x hx ↦ Multiset.mem_toFinset.mpr hx
    have hfin_s : {r : ℝ | r ∈ s}.Finite :=
      s.toFinset.finite_toSet.subset fun x hx ↦ Multiset.mem_toFinset.mpr hx
    have hb_le : b ≤ sSup {r : ℝ | r ∈ b ::ₘ s} :=
      le_csSup hfin.bddAbove (Multiset.mem_cons_self b s)
    refine le_antisymm (max_le hb_le (Real.sSup_le
      (fun x hx ↦ le_csSup hfin.bddAbove (Multiset.mem_cons_of_mem hx)) (hb.trans hb_le))) ?_
    refine Real.sSup_le (fun x hx ↦ ?_) (le_max_of_le_left hb)
    rcases Multiset.mem_cons.mp hx with rfl | hxs
    · exact le_max_left x _
    · exact (le_csSup hfin_s.bddAbove hxs).trans (le_max_right b _)

/-- The inner spectral radius $\rho_i(A)$ defined via
`(A.map Complex.ofReal).charpoly.roots.erase 1`. -/
noncomputable def innerSpectralRadiusCol (A : Matrix ι ι ℝ) : ℝ :=
  (((A.map Complex.ofReal).charpoly.roots.erase 1).map (fun μ : ℂ ↦ ‖μ‖)).fold max 0

/-- Definitional equality for `innerSpectralRadiusCol`. -/
theorem innerSpectralRadiusCol_def (A : Matrix ι ι ℝ) :
    innerSpectralRadiusCol A =
      (((A.map Complex.ofReal).charpoly.roots.erase 1).map (fun μ : ℂ ↦ ‖μ‖)).fold max 0 := rfl

/-- `innerSpectralRadiusCol A` coincides with `Matrix.secondEigenvalueAbs A`. -/
theorem innerSpectralRadiusCol_eq_secondEigenvalueAbs (A : Matrix ι ι ℝ) :
    innerSpectralRadiusCol A = A.secondEigenvalueAbs := by
  set p := (A.map Complex.ofReal).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [innerSpectralRadiusCol_def, fold_max_zero_eq_sSup_col _ (fun r hr ↦ by
    obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg μ),
    Matrix.secondEigenvalueAbs_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, Multiset.mem_map]
  exact ⟨fun ⟨μ, hμ, hr⟩ ↦ ⟨μ, (mem_roots_erase_one_iff_col hp_ne μ).mp hμ, hr.symm⟩,
    fun ⟨μ, hμ, hr⟩ ↦ ⟨μ, (mem_roots_erase_one_iff_col hp_ne μ).mpr hμ, hr.symm⟩⟩

/-- **Definition 3.4 (Spectral gap).** The spectral gap $g(A) = 1 - \rho_i(A)$ of a matrix `A`. -/
noncomputable def colSpectralGap (A : Matrix ι ι ℝ) : ℝ := 1 - innerSpectralRadiusCol A

/-- Definitional equality for `colSpectralGap`. -/
theorem colSpectralGap_def (A : Matrix ι ι ℝ) :
    colSpectralGap A = 1 - innerSpectralRadiusCol A := rfl

/-- **Remark 3.2 (Eigenvalue bound by column diameter).** Every eigenvalue $\mu \ne 1$ of a
column-stochastic matrix `A` satisfies $\lVert \mu \rVert \le \tau(A)$. -/
theorem norm_le_colDiameter_of_mem_spectrum_of_ne_one {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ ≤ colDiameter A := by
  obtain ⟨z, hz0, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hsum_z : ∑ i : ι, z i = 0 := by
    have hmul_sum : μ * ∑ i : ι, z i = ∑ i : ι, z i := by
      calc μ * ∑ i, z i = ∑ i, (μ • z) i := by
            simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        _ = ∑ i, ((A.map Complex.ofReal) *ᵥ z) i := by rw [hAz]
        _ = ∑ j, (∑ i, (A.map Complex.ofReal) i j) * z j := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
        _ = ∑ j, z j := Finset.sum_congr rfl fun j _ ↦ by
            simp [← Complex.ofReal_sum, Matrix.sum_col_of_mem_colStochastic hA j]
    exact (mul_eq_zero.mp (by linear_combination hmul_sum : (μ - 1) * ∑ i, z i = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  let x₀ : ι → ℝ := fun i ↦ (z i).re
  let y₀ : ι → ℝ := fun i ↦ (z i).im
  have hx₀_sum : ∑ i : ι, x₀ i = 0 := by simpa [x₀] using congrArg Complex.re hsum_z
  have hy₀_sum : ∑ i : ι, y₀ i = 0 := by simpa [y₀] using congrArg Complex.im hsum_z
  have hpow_z : ∀ m : ℕ, ((A.map Complex.ofReal) ^ m) *ᵥ z = (μ ^ m) • z := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAz, smul_smul,
        mul_comm (μ ^ m) μ, pow_succ']
  have hmap_pow (m : ℕ) : (A.map Complex.ofReal) ^ m = (A ^ m).map Complex.ofReal := by
    rw [← funext Complex.ofRealHom_eq_coe, ← Matrix.map_pow]
  have hpow_bound (m : ℕ) :
      ‖μ‖ ^ m * ∑ i : ι, ‖z i‖ ≤ colDiameter A ^ m * (l1NormVec x₀ + l1NormVec y₀) := by
    have hpt (i : ι) : ‖μ‖ ^ m * ‖z i‖ ≤ |((A ^ m) *ᵥ x₀) i| + |((A ^ m) *ᵥ y₀) i| := by
      have hcoord := congrFun (hpow_z m) i; rw [hmap_pow] at hcoord
      have hre : (μ ^ m * z i).re = ((A ^ m) *ᵥ x₀) i := by
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, x₀] using
          (congrArg Complex.re hcoord).symm
      have him : (μ ^ m * z i).im = ((A ^ m) *ᵥ y₀) i := by
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, y₀] using
          (congrArg Complex.im hcoord).symm
      calc ‖μ‖ ^ m * ‖z i‖ = ‖μ ^ m * z i‖ := by rw [norm_mul, norm_pow]
        _ ≤ |(μ ^ m * z i).re| + |(μ ^ m * z i).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |((A ^ m) *ᵥ x₀) i| + |((A ^ m) *ᵥ y₀) i| := by rw [hre, him]
    calc ‖μ‖ ^ m * ∑ i, ‖z i‖ = ∑ i, ‖μ‖ ^ m * ‖z i‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (|((A ^ m) *ᵥ x₀) i| + |((A ^ m) *ᵥ y₀) i|) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = l1NormVec ((A ^ m) *ᵥ x₀) + l1NormVec ((A ^ m) *ᵥ y₀) := by
          rw [Finset.sum_add_distrib, l1NormVec_def, l1NormVec_def]
      _ ≤ colDiameter A ^ m * (l1NormVec x₀ + l1NormVec y₀) := by
          linarith [l1NormVec_pow_mulVec_le_of_sum_eq_zero hA m hx₀_sum,
            l1NormVec_pow_mulVec_le_of_sum_eq_zero hA m hy₀_sum]
  by_contra! hgt
  have hμ_pos : 0 < ‖μ‖ := (colDiameter_nonneg A).trans_lt hgt
  obtain ⟨i₀, hzi₀⟩ := Function.ne_iff.mp hz0
  have hC1_pos : 0 < ∑ i : ι, ‖z i‖ :=
    Finset.sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨i₀, Finset.mem_univ i₀, norm_pos_iff.mpr hzi₀⟩
  set C₂ : ℝ := l1NormVec x₀ + l1NormVec y₀
  have hlim : Tendsto (fun m : ℕ ↦ (colDiameter A / ‖μ‖) ^ m * C₂) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (colDiameter_nonneg A) hμ_pos.le) ((div_lt_one hμ_pos).mpr hgt)).mul_const C₂
  have hC1_le : ∑ i : ι, ‖z i‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun m ↦ by
      dsimp only; rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμ_pos m), mul_comm]
      exact hpow_bound m)
  linarith

/-- **Remark 3.2 ($\rho_i(A) \le \tau(A)$).** For every column-stochastic matrix `A`, the inner
spectral radius is bounded above by the column diameter. -/
theorem innerSpectralRadiusCol_le_colDiameter {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    innerSpectralRadiusCol A ≤ colDiameter A := by
  rw [innerSpectralRadiusCol_eq_secondEigenvalueAbs,
    Matrix.secondEigenvalueAbs_le_iff (colDiameter_nonneg A)]
  rintro μ (⟨hne, hroot⟩ | ⟨rfl, hmult⟩)
  · exact norm_le_colDiameter_of_mem_spectrum_of_ne_one hA
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot) hne
  · simp only [norm_one]
    by_contra! hlt
    have hker0 : ∀ x : ι → ℝ, ∑ i, x i = 0 → A *ᵥ x = x → x = 0 := fun x hx_sum hx_fix ↦ by
      have hle : l1NormVec x ≤ colDiameter A * l1NormVec x := by
        simpa [hx_fix] using l1NormVec_mulVec_le_colDiameter_of_sum_eq_zero A hx_sum
      refine l1NormVec_eq_zero_iff.mp (by_contra fun hne0 ↦ ?_)
      have hpos : 0 < l1NormVec x := lt_of_le_of_ne (l1NormVec_nonneg x) (Ne.symm hne0)
      nlinarith
    have hstep (x : ι → ℝ) (hx : A *ᵥ (A *ᵥ x - x) = A *ᵥ x - x) : A *ᵥ x - x = 0 :=
      hker0 (A *ᵥ x - x) (by simp [Pi.sub_apply, Finset.sum_sub_distrib,
        Matrix.sum_mulVec_of_mem_colStochastic hA]) hx
    have hsub (x : ι → ℝ) : (Matrix.toLin' A - (1 : ℝ) • 1) x = A *ᵥ x - x := by simp
    have hgen (k : ℕ) (x : ι → ℝ) (hx : ((Matrix.toLin' A - (1 : ℝ) • 1) ^ k) x = 0) :
        (Matrix.toLin' A - (1 : ℝ) • 1) x = 0 := by
      induction k generalizing x with
      | zero => simp_all
      | succ k ih =>
        rw [pow_succ, _root_.mul_apply_eq_comp] at hx
        have h := ih _ hx; rw [hsub, hsub, sub_eq_zero] at h; rw [hsub]; exact hstep x h
    let E := Module.End.eigenspace (Matrix.toLin' A) 1
    have hmax_eq : Module.End.maxGenEigenspace (Matrix.toLin' A) 1 = E := by
      refine le_antisymm (fun x hx ↦ ?_) Module.End.eigenspace_le_maxGenEigenspace
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
      have h := hgen k x hk; rw [hsub, sub_eq_zero] at h
      rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
    let sumLin : E →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ i : ι, x.1 i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
    have hinj : Function.Injective sumLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx; rw [LinearMap.mem_ker] at hx
      exact Subtype.ext (hker0 x.1 hx
        (by simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp x.2))
    have hfinrank : Module.finrank ℝ E ≤ 1 := by
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    have hrm_eq : (A.map Complex.ofReal).charpoly.rootMultiplicity 1 = Module.finrank ℝ E := by
      rw [show (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom from
        Matrix.charpoly_map A Complex.ofRealHom, ← map_one Complex.ofRealHom,
        ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1,
        ← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hmax_eq]
    omega

/-- **Spectral-gap inequality (Section 3.2, line 366).** For every column-stochastic matrix `A`,
$g(A) \ge 1 - \tau(A)$. -/
theorem one_sub_colDiameter_le_colSpectralGap {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) : 1 - colDiameter A ≤ colSpectralGap A := by
  rw [colSpectralGap_def]; linarith [innerSpectralRadiusCol_le_colDiameter hA]

/-- **Spectral-gap minimum-entry bound (Section 3.2, line 366).** On a nonempty finite index
type, $n\, m(A) \le 1 - \tau(A) \le g(A)$ for every column-stochastic matrix `A`. -/
theorem card_mul_minEntry_le_colSpectralGap [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    (Fintype.card ι : ℝ) * minEntry A ≤ colSpectralGap A := by
  linarith [colDiameter_le_one_sub_card_mul_minEntry hA,
    one_sub_colDiameter_le_colSpectralGap hA]

end MinEntryAndSpectralGap

/-! ### 4. Simplex Projection, Pushforward Product Measure & Burr Distribution (Section 4.3) -/

section ProjectionsAndBurr

section Projections

variable {ι : Type*} [Fintype ι]

/-- **Section 4.3 (Simplex projection).** Normalization $P(x)_i = x_i / \sum_k x_k$. -/
noncomputable def simplexProj (x : ι → ℝ) : ι → ℝ := fun i ↦ x i / ∑ k, x k

/-- Definitional equality for `simplexProj`. -/
theorem simplexProj_def (x : ι → ℝ) : simplexProj x = fun i ↦ x i / ∑ k, x k := rfl

/-- Coordinate evaluation for `simplexProj`. -/
@[simp, grind =]
theorem simplexProj_apply (x : ι → ℝ) (i : ι) : simplexProj x i = x i / ∑ k, x k := rfl

/-- `simplexProj x` is a probability distribution whenever `x` is entrywise nonnegative with
strictly positive sum. -/
theorem isProbDist_simplexProj {x : ι → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : 0 < ∑ k, x k) :
    IsProbDist (simplexProj x) :=
  isProbDist_iff.mpr ⟨fun i ↦ div_nonneg (hx_nn i) hx_sum.le, by
    simp [simplexProj_apply, ← Finset.sum_div, div_self hx_sum.ne']⟩

/-- `simplexProj` fixes every probability distribution. -/
theorem simplexProj_eq_self_of_isProbDist {x : ι → ℝ} (hx : IsProbDist x) :
    simplexProj x = x := by ext i; simp [simplexProj_apply, hx.sum_eq_one]

/-- **Section 4.3 (Stochastic-matrix projection).** Column normalization
$P_{ij}(A) = a_{ij} / \sum_k a_{kj}$. -/
noncomputable def colStochasticProj (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / ∑ k, A k j

/-- Definitional equality for `colStochasticProj`. -/
theorem colStochasticProj_def (A : Matrix ι ι ℝ) :
    colStochasticProj A = Matrix.of fun i j ↦ A i j / ∑ k, A k j := rfl

/-- Entry evaluation for `colStochasticProj`. -/
@[simp, grind =]
theorem colStochasticProj_apply (A : Matrix ι ι ℝ) (i j : ι) :
    colStochasticProj A i j = A i j / ∑ k, A k j := rfl

/-- `colStochasticProj A` is column-stochastic whenever `A` is entrywise nonnegative with
strictly positive column sums. -/
theorem colStochasticProj_mem_colStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_sum : ∀ j, 0 < ∑ k, A k j) :
    colStochasticProj A ∈ Matrix.colStochastic ℝ ι :=
  Matrix.mem_colStochastic_iff_sum.mpr ⟨fun i j ↦ div_nonneg (hA_nn i j) (hA_sum j).le,
    fun j ↦ by simp [colStochasticProj_apply, ← Finset.sum_div, div_self (hA_sum j).ne']⟩

/-- `colStochasticProj` fixes every column-stochastic matrix. -/
theorem colStochasticProj_eq_self_of_mem_colStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) : colStochasticProj A = A := by
  ext i j; simp [colStochasticProj_apply, Matrix.sum_col_of_mem_colStochastic hA j]

/-- Measurability of `colStochasticProj`. -/
theorem measurable_colStochasticProj :
    Measurable (colStochasticProj : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).div
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply j).comp (measurable_pi_apply k))

end Projections

section PushforwardMeasure

/-- **Section 4.3 (Pushforward product measure).** Given a law `μ` on `ℝ`, the pushforward
`P_* (μ^{ι × ι})` of the i.i.d. product measure under `colStochasticProj`. -/
noncomputable def colStochasticPushforward (ι : Type*) [Fintype ι] (μ : Measure ℝ) :
    Measure (Matrix ι ι ℝ) :=
  Measure.map (fun ω : ι × ι → ℝ ↦ colStochasticProj (Matrix.of fun i j ↦ ω (i, j)))
    (Measure.pi fun _ : ι × ι ↦ μ)

/-- Definitional equality for `colStochasticPushforward`. -/
theorem colStochasticPushforward_def (ι : Type*) [Fintype ι] (μ : Measure ℝ) :
    colStochasticPushforward ι μ =
      Measure.map (fun ω : ι × ι → ℝ ↦ colStochasticProj (Matrix.of fun i j ↦ ω (i, j)))
        (Measure.pi fun _ : ι × ι ↦ μ) := rfl

private lemma measurable_of_prod_coord {α : Type*} :
    Measurable fun ω : α × α → ℝ ↦ (Matrix.of fun i j ↦ ω (i, j) : Matrix α α ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)

/-- For any probability measure `μ` on `ℝ`, `colStochasticPushforward ι μ` is a probability
measure on `Matrix ι ι ℝ`. -/
theorem isProbabilityMeasure_colStochasticPushforward (ι : Type*) [Fintype ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (colStochasticPushforward ι μ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_colStochasticProj.comp measurable_of_prod_coord).aemeasurable).mpr inferInstance

/-- When `μ` is supported on `(0, ∞)` (`μ (Set.Ioi 0) = 1`), almost every matrix drawn from
`colStochasticPushforward ι μ` lies in `Matrix.colStochastic ℝ ι`. -/
theorem ae_mem_colStochastic_colStochasticPushforward (ι : Type*) [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Ioi 0) = 1) :
    ∀ᵐ A ∂colStochasticPushforward ι μ, A ∈ Matrix.colStochastic ℝ ι := by
  set μProd : Measure (ι × ι → ℝ) := Measure.pi fun _ : ι × ι ↦ μ
  set f : (ι × ι → ℝ) → Matrix ι ι ℝ :=
    fun ω ↦ colStochasticProj (Matrix.of fun i j ↦ ω (i, j))
  have hf : Measurable f := measurable_colStochasticProj.comp measurable_of_prod_coord
  have hae_coord : ∀ p : ι × ι, ∀ᵐ ω ∂μProd, 0 < ω p := fun p ↦ by
    have hmap := (MeasureTheory.measurePreserving_eval (fun _ : ι × ι ↦ μ) p).map_eq
    have hmeas : μProd ((fun ω : ι × ι → ℝ ↦ ω p) ⁻¹' Set.Ioi 0) = 1 := by
      rw [← Measure.map_apply (measurable_pi_apply p) measurableSet_Ioi, hmap, hμ]
    rw [ae_iff, show {ω : ι × ι → ℝ | ¬ 0 < ω p} = ((fun ω : ι × ι → ℝ ↦ ω p) ⁻¹' Set.Ioi 0)ᶜ by
      ext ω; simp, prob_compl_eq_zero_iff (measurable_pi_apply p measurableSet_Ioi)]
    exact hmeas
  have hae_all : ∀ᵐ ω ∂μProd, ∀ i j : ι, 0 < ω (i, j) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hae_coord (i, j)
  let S : Set (Matrix ι ι ℝ) := (Matrix.colStochastic ℝ ι : Set (Matrix ι ι ℝ))
  have hset_meas : MeasurableSet S := by
    rw [show S = (⋂ p : ι × ι, {A : Matrix ι ι ℝ | 0 ≤ A p.1 p.2}) ∩
        (⋂ j : ι, {A : Matrix ι ι ℝ | ∑ i : ι, A i j = 1}) by
      ext A; simp [S, Matrix.mem_colStochastic_iff_sum]]
    exact MeasurableSet.inter
      (MeasurableSet.iInter fun p ↦ measurableSet_le measurable_const
        ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)))
      (MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply j).comp (measurable_pi_apply i)) measurable_const)
  change ∀ᵐ A ∂Measure.map f μProd, A ∈ S
  rw [ae_iff, show {a | a ∉ S} = Sᶜ from rfl, Measure.map_apply hf hset_meas.compl]
  refine measure_mono_null (t := {ω : ι × ι → ℝ | ¬ ∀ i j : ι, 0 < ω (i, j)})
    (fun ω hω hall ↦ ?_) (ae_iff.mp hae_all)
  apply hω
  rcases isEmpty_or_nonempty ι with h | h
  · exact Matrix.mem_colStochastic_iff_sum.mpr
      ⟨fun i ↦ IsEmpty.elim h i, fun j ↦ IsEmpty.elim h j⟩
  · exact colStochasticProj_mem_colStochastic (fun i j ↦ (hall i j).le)
      (fun j ↦ Finset.sum_pos (fun i _ ↦ hall i j) Finset.univ_nonempty)

end PushforwardMeasure

section InvSymmetricAndBurr

/-- **Section 4.3 (Inversion symmetry).** A measure `μ` on `ℝ` is inversion-symmetric if it is
invariant under $x \mapsto x^{-1}$. -/
def IsInvSymmetricMeasure (μ : Measure ℝ) : Prop := Measure.map (fun x : ℝ ↦ x⁻¹) μ = μ

/-- Definitional equality for `IsInvSymmetricMeasure`. -/
theorem isInvSymmetricMeasure_def (μ : Measure ℝ) :
    IsInvSymmetricMeasure μ = (Measure.map (fun x : ℝ ↦ x⁻¹) μ = μ) := rfl

/-- Unfolding equivalence for `IsInvSymmetricMeasure`. -/
@[simp, grind =]
theorem isInvSymmetricMeasure_iff {μ : Measure ℝ} :
    IsInvSymmetricMeasure μ ↔ Measure.map (fun x : ℝ ↦ x⁻¹) μ = μ := Iff.rfl

/-- An inversion-symmetric measure satisfies $\mu(0, x) = \mu(x^{-1}, \infty)$ for every
$x \in (0, \infty)$ (Section 4.3, line 526). -/
theorem IsInvSymmetricMeasure.measure_Ioo_zero_eq_measure_Ioi_inv {μ : Measure ℝ}
    (hμ : IsInvSymmetricMeasure μ) {x : ℝ} (hx : 0 < x) :
    μ (Set.Ioo 0 x) = μ (Set.Ioi x⁻¹) := by
  have hpre : (fun u : ℝ ↦ u⁻¹) ⁻¹' Set.Ioo 0 x = Set.Ioi x⁻¹ := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_Ioi, inv_pos]
    exact ⟨fun ⟨hu0, hux⟩ ↦ (inv_lt_comm₀ hu0 hx).mp hux,
      fun hu ↦ ⟨(inv_pos.mpr hx).trans hu, (inv_lt_comm₀ ((inv_pos.mpr hx).trans hu) hx).mpr hu⟩⟩
  calc μ (Set.Ioo 0 x) = (Measure.map (fun u : ℝ ↦ u⁻¹) μ) (Set.Ioo 0 x) := by rw [hμ]
    _ = μ ((fun u : ℝ ↦ u⁻¹) ⁻¹' Set.Ioo 0 x) :=
        Measure.map_apply measurable_inv measurableSet_Ioo
    _ = μ (Set.Ioi x⁻¹) := by rw [hpre]

/-- **Section 4.3 (Heavy tail).** A measure `μ` on `ℝ` has a heavy tail if there exist
$\alpha \in (0, 1)$ and $c > 0$ such that $\lim_{x \to \infty} x^\alpha \mu(x, \infty) = c$. -/
def HasHeavyTail (μ : Measure ℝ) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0,
    Filter.Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Set.Ioi x)) Filter.atTop (𝓝 c)

/-- Definitional equality for `HasHeavyTail`. -/
theorem hasHeavyTail_def (μ : Measure ℝ) :
    HasHeavyTail μ =
      (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0,
        Filter.Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Set.Ioi x)) Filter.atTop (𝓝 c)) := rfl

/-- Unfolding equivalence for `HasHeavyTail`. -/
@[simp, grind =]
theorem hasHeavyTail_iff {μ : Measure ℝ} :
    HasHeavyTail μ ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0,
        Filter.Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Set.Ioi x)) Filter.atTop (𝓝 c) := Iff.rfl

/-- **Example 4.1 (Burr cumulative distribution function).**
$F_\alpha(x) = 1 - (1 + x^\alpha)^{-1}$ for $x > 0$ and $0$ for $x \le 0$. -/
noncomputable def burrCDF (α x : ℝ) : ℝ := if x ≤ 0 then 0 else 1 - 1 / (1 + x ^ α)

/-- Definitional equality for `burrCDF`. -/
theorem burrCDF_def (α x : ℝ) :
    burrCDF α x = if x ≤ 0 then 0 else 1 - 1 / (1 + x ^ α) := rfl

/-- **Example 4.1 (Burr probability density function).**
$f_\alpha(x) = \alpha x^{\alpha - 1} / (1 + x^\alpha)^2$ for $x > 0$ and $0$ for $x \le 0$. -/
noncomputable def burrPDF (α x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else α * x ^ (α - 1) / (1 + x ^ α) ^ 2

/-- Definitional equality for `burrPDF`. -/
theorem burrPDF_def (α x : ℝ) :
    burrPDF α x = if x ≤ 0 then 0 else α * x ^ (α - 1) / (1 + x ^ α) ^ 2 := rfl

/-- **Example 4.1 (Burr probability measure).** The measure $\lambda_\alpha$ on `ℝ` with density
`burrPDF α` with respect to Lebesgue measure. -/
noncomputable def burrMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (burrPDF α x))

/-- Definitional equality for `burrMeasure`. -/
theorem burrMeasure_def (α : ℝ) :
    burrMeasure α = volume.withDensity (fun x ↦ ENNReal.ofReal (burrPDF α x)) := rfl

private lemma burrPDF_nonneg {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 ≤ burrPDF α x := by
  dsimp only [burrPDF]; split_ifs with hx
  · exact le_rfl
  · push Not at hx; exact div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hx.le _)) (sq_nonneg _)

private lemma measurable_burrPDF (α : ℝ) : Measurable (burrPDF α) :=
  Measurable.ite measurableSet_Iic measurable_const
    (((measurable_id.pow_const (α - 1)).const_mul α).div
      (((measurable_id.pow_const α).const_add 1).pow_const 2))

private lemma hasDerivAt_burrCDF {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (burrCDF α) (burrPDF α x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ α) (α * x ^ (α - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_add (1 : ℝ)
  have hpos : 0 < 1 + x ^ α := by linarith [Real.rpow_pos_of_pos hx α]
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - (1 + t ^ α)⁻¹)
      (α * x ^ (α - 1) / (1 + x ^ α) ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (h1.inv hpos.ne') using 1; ring
  dsimp only [burrPDF]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht; simp [burrCDF, not_le.mpr ht]

private lemma continuousWithinAt_burrCDF {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ContinuousWithinAt (burrCDF α) (Set.Ici a) a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [ContinuousWithinAt, show burrCDF α 0 = 0 by simp [burrCDF]]
    have hpow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt, Real.zero_rpow hα.ne'] using
        (Real.continuous_rpow_const hα.le).continuousWithinAt (s := Set.Ici (0 : ℝ)) (x := 0)
    have hout : ContinuousAt (fun y : ℝ ↦ 1 - 1 / (1 + y)) 0 := by fun_prop (disch := norm_num)
    have hcomp : Tendsto (fun t : ℝ ↦ 1 - 1 / (1 + t ^ α)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      simpa [Function.comp_def] using hout.tendsto.comp hpow
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [burrCDF, Real.zero_rpow hα.ne']
    · simp [burrCDF, not_le.mpr ht_pos]
  · exact (hasDerivAt_burrCDF ha_pos).continuousAt.continuousWithinAt

private lemma tendsto_burrCDF_atTop {α : ℝ} (hα : 0 < α) : Tendsto (burrCDF α) atTop (𝓝 1) := by
  have hc1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun t : ℝ ↦ 1 - 1 / (1 + t ^ α)) atTop (𝓝 1) := by
    simpa using hc1.sub
      (hc1.div_atTop (tendsto_atTop_add_const_left atTop 1 (tendsto_rpow_atTop hα)))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [burrCDF, not_le.mpr ht]

private lemma integrableOn_Ioi_burrPDF {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    IntegrableOn (burrPDF α) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_burrCDF hα ha)
    (fun _ ht ↦ hasDerivAt_burrCDF (ha.trans_lt ht))
    (fun t _ ↦ burrPDF_nonneg hα t) (tendsto_burrCDF_atTop hα)

private lemma setIntegral_Ioi_burrPDF {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, burrPDF α t = 1 - burrCDF α a :=
  integral_Ioi_of_hasDerivAt_of_tendsto (continuousWithinAt_burrCDF hα ha)
    (fun _ ht ↦ hasDerivAt_burrCDF (ha.trans_lt ht))
    (integrableOn_Ioi_burrPDF hα ha) (tendsto_burrCDF_atTop hα)

private lemma integrable_burrPDF {α : ℝ} (hα : 0 < α) : Integrable (burrPDF α) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun
    (fun t (ht : t ≤ 0) ↦ by simp [burrPDF, ht]) measurableSet_Iic).union
    (integrableOn_Ioi_burrPDF hα le_rfl)

private lemma integral_burrPDF {α : ℝ} (hα : 0 < α) : ∫ t, burrPDF α t = 1 := by
  have hsplit : ∫ t, burrPDF α t =
      (∫ t in Set.Iic (0 : ℝ), burrPDF α t) + ∫ t in Set.Ioi (0 : ℝ), burrPDF α t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_burrPDF hα).integrableOn (integrableOn_Ioi_burrPDF hα le_rfl),
      Set.Iic_union_Ioi, Measure.restrict_univ]
  rw [hsplit, setIntegral_eq_zero_of_forall_eq_zero (fun t (ht : t ≤ 0) ↦ by simp [burrPDF, ht]),
    zero_add, setIntegral_Ioi_burrPDF hα le_rfl]
  simp [burrCDF]

/-- **Example 4.1 (Probability measure).** For every `α > 0`, `burrMeasure α` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_burrMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (burrMeasure α) := by
  refine ⟨?_⟩
  rw [burrMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_burrPDF hα)
      (Eventually.of_forall (burrPDF_nonneg hα)), integral_burrPDF hα, ENNReal.ofReal_one]

/-- `burrMeasure α` is supported on `(0, ∞)`: `burrMeasure α (Set.Iic 0) = 0`. -/
theorem burrMeasure_Iic_zero (α : ℝ) : burrMeasure α (Set.Iic 0) = 0 := by
  have heq : Set.EqOn (fun t ↦ ENNReal.ofReal (burrPDF α t)) (fun _ ↦ 0) (Set.Iic (0 : ℝ)) :=
    fun t ht ↦ by simp [burrPDF, show t ≤ 0 from ht]
  rw [burrMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic heq, lintegral_zero]

/-- `burrMeasure α (Set.Ioi 0) = 1` for every `α > 0`. -/
theorem burrMeasure_Ioi_zero {α : ℝ} (hα : 0 < α) : burrMeasure α (Set.Ioi 0) = 1 := by
  have := isProbabilityMeasure_burrMeasure hα
  have huniv : burrMeasure α (Set.Iic 0) + burrMeasure α (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi,
      measure_univ]
  rwa [burrMeasure_Iic_zero, zero_add] at huniv

private lemma burrMeasure_singleton (α x : ℝ) : burrMeasure α {x} = 0 := by
  rw [burrMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (by simp)

/-- Upper tail probability $\lambda_\alpha(x, \infty) = (1 + x^\alpha)^{-1}$ for $x > 0$. -/
theorem burrMeasure_Ioi {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    burrMeasure α (Set.Ioi x) = ENNReal.ofReal (1 / (1 + x ^ α)) := by
  rw [burrMeasure_def, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_burrPDF hα hx.le)
      (Eventually.of_forall (burrPDF_nonneg hα)), setIntegral_Ioi_burrPDF hα hx.le]
  simp [burrCDF, not_le.mpr hx]

/-- Lower tail probability $\lambda_\alpha(0, x) = 1 - (1 + x^\alpha)^{-1}$ for $x > 0$. -/
theorem burrMeasure_Ioo_zero {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    burrMeasure α (Set.Ioo 0 x) = ENNReal.ofReal (1 - 1 / (1 + x ^ α)) := by
  have hunion : Set.Ioo (0 : ℝ) x ∪ Set.Ici x = Set.Ioi 0 := by
    ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hx.trans_le h2),
      fun ht ↦ (lt_or_ge t x).imp (fun htx ↦ ⟨ht, htx⟩) id⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) x) (Set.Ici x) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h1.2 (not_lt.mpr h2)
  have hsplit : burrMeasure α (Set.Ioo 0 x) + burrMeasure α (Set.Ioi x) = 1 := by
    rw [← show burrMeasure α (Set.Ici x) = burrMeasure α (Set.Ioi x) by
      rw [← Set.Ioi_union_left, measure_union (by simp) (measurableSet_singleton x),
        burrMeasure_singleton, add_zero],
      ← measure_union hdisj measurableSet_Ici, hunion, burrMeasure_Ioi_zero hα]
  have hpos : 0 < 1 + x ^ α := by linarith [Real.rpow_pos_of_pos hx α]
  have hle : 1 / (1 + x ^ α) ≤ 1 :=
    (div_le_one hpos).mpr (by linarith [Real.rpow_pos_of_pos hx α])
  have hsum : ENNReal.ofReal (1 - 1 / (1 + x ^ α)) + ENNReal.ofReal (1 / (1 + x ^ α)) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (by positivity), sub_add_cancel,
      ENNReal.ofReal_one]
  rw [burrMeasure_Ioi hα hx] at hsplit
  exact (ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsplit).trans
    (ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum).symm

/-- **Example 4.1 (Inversion symmetry).** For every `α > 0`, `burrMeasure α` is invariant under
the involution $x \mapsto x^{-1}$. -/
theorem isInvSymmetricMeasure_burrMeasure {α : ℝ} (hα : 0 < α) :
    IsInvSymmetricMeasure (burrMeasure α) := by
  have hprob := isProbabilityMeasure_burrMeasure hα
  have hmap_prob := (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr hprob
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply measurable_inv measurableSet_Iic]
  rcases le_or_gt a 0 with ha | ha
  · have hsub : (fun x : ℝ ↦ x⁻¹) ⁻¹' Set.Iic a ⊆ Set.Iic 0 := fun x (hx : x⁻¹ ≤ a) ↦ by
      by_contra h; linarith [inv_pos.mpr (not_le.mp h)]
    rw [measure_mono_null hsub (burrMeasure_Iic_zero α),
      measure_mono_null (Set.Iic_subset_Iic.mpr ha) (burrMeasure_Iic_zero α)]
  · have hμ_Iic : burrMeasure α (Set.Iic a) = burrMeasure α (Set.Ioo 0 a) := by
      have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioo 0 a ∪ {a} = Set.Iic a := by
        ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_singleton_iff]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h0 ↦ h0.trans ha.le) (fun h2 ↦ h2.2.le))
          (fun heq ↦ heq.le), fun hta ↦ ?_⟩
        rcases le_or_gt t 0 with ht0 | ht0
        · exact Or.inl (Or.inl ht0)
        · rcases hta.eq_or_lt with rfl | hlta
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨ht0, hlta⟩)
      have hdisj1 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioo 0 a) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h2.1 (not_lt.mpr h1)
      have hdisj2 : Disjoint (Set.Iic (0 : ℝ) ∪ Set.Ioo 0 a) {a} :=
        Set.disjoint_singleton_right.mpr (by simp [ha.not_ge])
      rw [← hunion, measure_union hdisj2 (measurableSet_singleton a),
        measure_union hdisj1 measurableSet_Ioo, burrMeasure_Iic_zero, burrMeasure_singleton,
        zero_add, add_zero]
    have hpre_eq : burrMeasure α ((fun x : ℝ ↦ x⁻¹) ⁻¹' Set.Iic a) =
        burrMeasure α (Set.Ioi a⁻¹) := by
      have hunion_eq :
          ((fun x : ℝ ↦ x⁻¹) ⁻¹' Set.Iic a) ∪ Set.Iic 0 = Set.Ici a⁻¹ ∪ Set.Iic 0 := by
        ext x; simp only [Set.mem_union, Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
        rcases le_or_gt x 0 with hx0 | hx0
        · simp [hx0]
        · simp [not_le.mpr hx0, inv_le_comm₀ hx0 ha]
      have hleft : burrMeasure α (((fun x : ℝ ↦ x⁻¹) ⁻¹' Set.Iic a) ∪ Set.Iic 0) =
          burrMeasure α ((fun x : ℝ ↦ x⁻¹) ⁻¹' Set.Iic a) :=
        le_antisymm ((measure_union_le _ _).trans (by simp [burrMeasure_Iic_zero]))
          (measure_mono Set.subset_union_left)
      have hright : burrMeasure α (Set.Ici a⁻¹ ∪ Set.Iic 0) = burrMeasure α (Set.Ici a⁻¹) :=
        le_antisymm ((measure_union_le _ _).trans (by simp [burrMeasure_Iic_zero]))
          (measure_mono Set.subset_union_left)
      rw [← hleft, hunion_eq, hright, ← Set.Ioi_union_left,
        measure_union (by simp) (measurableSet_singleton a⁻¹), burrMeasure_singleton, add_zero]
    rw [hμ_Iic, hpre_eq, burrMeasure_Ioo_zero hα ha, burrMeasure_Ioi hα (inv_pos.mpr ha)]
    congr 1
    have ha_pos : 0 < a ^ α := Real.rpow_pos_of_pos ha α
    rw [Real.inv_rpow ha.le]; field_simp [ha_pos.ne']; ring

/-- **Example 4.1 (Heavy tail decay).** For every $\alpha \in (0, 1)$, `burrMeasure α` has a
heavy tail with $\lim_{x \to \infty} x^\alpha \lambda_\alpha(x, \infty) = 1$. -/
theorem hasHeavyTail_burrMeasure {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasHeavyTail (burrMeasure α) := by
  refine ⟨α, hα, 1, zero_lt_one, ?_⟩
  have hc1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun x : ℝ ↦ x ^ α / (1 + x ^ α)) atTop (𝓝 1) := by
    have hden : Tendsto (fun x : ℝ ↦ (x ^ α)⁻¹ + 1) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hα.1)).add hc1
    have hdiv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / ((x ^ α)⁻¹ + 1)) atTop (𝓝 1) := by
      convert hc1.div hden one_ne_zero using 1; norm_num
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
    field_simp [hxα.ne']
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Measure.real, burrMeasure_Ioi hα.1 hx, ENNReal.toReal_ofReal (by positivity)]; ring

/-- **Example 4.1 (Divergence of moments of order $p \ge \alpha$).** For every $\alpha > 0$ and
$p \ge \alpha$, the $p$-th moment $\int |x|^p \, d\lambda_\alpha(x)$ diverges. -/
theorem not_integrable_rpow_burrMeasure {α p : ℝ} (hα : 0 < α) (hp : α ≤ p) :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ p) (burrMeasure α) := by
  intro hint
  rw [burrMeasure_def, integrable_withDensity_iff
    (measurable_burrPDF α).ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    at hint
  have hcomp : IntegrableOn (fun x : ℝ ↦ (α / 4) * x ^ (-1 : ℝ)) (Set.Ioi 1) volume := by
    refine hint.integrableOn.mono'
      (((measurable_id.pow_const (-1 : ℝ)).const_mul (α / 4)).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x (hx : 1 < x) ↦ ?_
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxα1 : 1 ≤ x ^ α := Real.one_le_rpow hx.le hα.le
    have hxα_pos : 0 < x ^ α := zero_lt_one.trans_le hxα1
    have hxα_le_p : x ^ α ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hp
    have hden : (1 + x ^ α) ^ 2 ≤ 4 * (x ^ α) ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)),
      ENNReal.toReal_ofReal (burrPDF_nonneg hα x), abs_of_pos hx0,
      burrPDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd hx0 (not_lt.mpr h))]
    have h1 : x ^ (α - 1) = x ^ α * x ^ (-1 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1
    have hpow_id : x ^ p * (α * x ^ (α - 1)) =
        (α * x ^ (-1 : ℝ)) * ((x ^ α) ^ 2 * (x ^ p / x ^ α)) := by
      rw [h1]; field_simp [hxα_pos.ne']
    calc (α / 4) * x ^ (-1 : ℝ)
        = (α * x ^ (-1 : ℝ)) * ((x ^ α) ^ 2 * 1) / (4 * (x ^ α) ^ 2) := by
          field_simp [hxα_pos.ne']
      _ ≤ (α * x ^ (-1 : ℝ)) * ((x ^ α) ^ 2 * (x ^ p / x ^ α)) / (4 * (x ^ α) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((one_le_div hxα_pos).mpr hxα_le_p) (sq_nonneg _))
            (mul_nonneg hα.le (Real.rpow_nonneg hx0.le _))) (by positivity)
      _ ≤ (α * x ^ (-1 : ℝ)) * ((x ^ α) ^ 2 * (x ^ p / x ^ α)) / (1 + x ^ α) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hx0.le _))
            (mul_nonneg (sq_nonneg _) (div_nonneg (Real.rpow_nonneg hx0.le _) hxα_pos.le)))
            (sq_pos_of_pos (by linarith)) hden
      _ = x ^ p * (α * x ^ (α - 1) / (1 + x ^ α) ^ 2) := by rw [← hpow_id, mul_div_assoc]
  have hcomp' : IntegrableOn (fun x : ℝ ↦ (α / 4)⁻¹ * ((α / 4) * x ^ (-1 : ℝ)))
      (Set.Ioi 1) volume := hcomp.const_mul (α / 4)⁻¹
  have hraw : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi 1) volume :=
    hcomp'.congr_fun (fun x _ ↦ by field_simp [hα.ne']) measurableSet_Ioi
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl hraw

/-- **Section 4.3 (Burr-generated random stochastic matrices).** For any `α > 0`, the
pushforward product law `colStochasticPushforward ι (burrMeasure α)` is a probability measure
supported on `Matrix.colStochastic ℝ ι`. -/
theorem isProbabilityMeasure_colStochasticPushforward_burrMeasure
    (ι : Type*) [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (colStochasticPushforward ι (burrMeasure α)) ∧
      ∀ᵐ A ∂colStochasticPushforward ι (burrMeasure α), A ∈ Matrix.colStochastic ℝ ι := by
  have := isProbabilityMeasure_burrMeasure hα
  exact ⟨isProbabilityMeasure_colStochasticPushforward ι (burrMeasure α),
    ae_mem_colStochastic_colStochasticPushforward ι (burrMeasure α) (burrMeasure_Ioi_zero hα)⟩

end InvSymmetricAndBurr

end ProjectionsAndBurr

end Papers.arxiv_2308_00063
