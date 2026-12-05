module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Parzer, Peter Filzmoser, Laura
   Vana-Gür, "Sparse Data-Driven Random Projection in Regression for High-Dimensional Data",
   arXiv:2312.00130 (v2), https://arxiv.org/abs/2312.00130, DOI:
   https://doi.org/10.52933/jdssv.v5i5.138. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.CountSketch
public import PaperLib.Statistics.Classification.ConfusionMetrics
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import PaperLib.Statistics.RidgeRegression.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Definitions for Sparse Projected Averaged Regression (`arXiv:2312.00130v2`)

Core mathematical definitions and API lemmas for *Sparse Data-Driven Random Projection in
Regression for High-Dimensional Data* (Parzer, Filzmoser, Vana-Gür, `arXiv:2312.00130v2`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2312_00130.sampleMeanVec`, `centeredDesign`, `activeSet`, `activeCount`,
  `minActiveAbs`: sample predictor mean, centered design matrix via `ProbabilityTheory.centerVec`,
  active index set, and minimum nonzero signal magnitude (reusing
  `Optimization.smallestEigenvalue` and `Optimization.largestEigenvalue` for eigenvalues).
- `Papers.arxiv_2312_00130.altRidgeEstimate`, `holpEstimate`, `sisActiveSet`: dual Ridge, HOLP,
  and SIS screening sets (reusing `ProbabilityTheory.ridgeEstimate` and
  `ProbabilityTheory.empiricalCorrelation`).
- `Papers.arxiv_2312_00130.cwBinaryMatrix`, `cwProjMatrix`, `fiber`, `proportionalDiag`,
  `effectiveImage`, `effectiveMap`, `effectiveCWMatrix`, `surjectiveHashMeasure`:
  Clarkson--Woodruff binary factor (`B D = Matrix.countSketchMatrix`), projection matrix,
  proportional diagonal weights with full-rank fallback, empty-bin compression, and surjective
  conditional hash measure (reusing `Matrix.countSketchMatrix`, `Matrix.countSketchHashMeasure`,
  and `Matrix.countSketchSignMeasure`).
- `Papers.arxiv_2312_00130.projectedOlsPred`, `cTh1Main`, `cTh1Sharp`,
  `hardThreshold`, `sparEnsembleEstimate`, `rMSPE`, `precisionScore`, `recallScore`, `f1Score`,
  `compoundSymmetryMatrix`: projected OLS predictions via `ProbabilityTheory.multipleOlsEstimate`,
  Theorem 1 lower-bound quantities, SPAR thresholding ensemble, evaluation metrics (reusing
  `Statistics.residualSumSquares`, `Statistics.totalSumSquares`, `Statistics.binaryPrecision`,
  `Statistics.binaryRecall`), and compound symmetry matrices.

## Source correspondence

From `ArxivParzerSPAR.tex` (`arXiv:2312.00130v2`):

- Eq. `(1)`, Section 2: `sampleMeanVec`, `centeredDesign`, `activeSet`,
  `activeCount`, `minActiveAbs`.
- Section 2.1, `Lemma 2`–`3`: `altRidgeEstimate`, `holpEstimate`,
  `sisActiveSet`.
- `Example 1`: `compoundSymmetryMatrix`.
- `Definition 1`, `Lemma 4`, `Theorem 1`:
  `cwBinaryMatrix`, `cwProjMatrix`, `fiber`, `proportionalDiag`, `effectiveMap`,
  `effectiveCWMatrix`, `surjectiveHashMeasure`, `projectedOlsPred`, `cTh1Main`, `cTh1Sharp`.
- Section 2.4, Section 3.2:
  `hardThreshold`, `sparEnsembleEstimate`, `rMSPE`, `precisionScore`, `recallScore`, `f1Score`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_00130

/-! ### Centering and Active Variables -/

section ModelBasics

/-- Columnwise sample mean `x̄ ∈ ℝ^p` of `n` vectors in `ℝ^p`, built via
`ProbabilityTheory.sampleMean`. -/
def sampleMeanVec {n p : ℕ} (x : Fin n → Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ ProbabilityTheory.sampleMean (fun i ↦ x i j)

lemma sampleMeanVec_def {n p : ℕ} (x : Fin n → Fin p → ℝ) :
    sampleMeanVec x = fun j ↦ ProbabilityTheory.sampleMean (fun i ↦ x i j) := by rfl

@[simp]
lemma sampleMeanVec_apply {n p : ℕ} (x : Fin n → Fin p → ℝ) (j : Fin p) :
    sampleMeanVec x j = ProbabilityTheory.sampleMean (fun i ↦ x i j) := by rfl

/-- Centered predictor design matrix `X ∈ ℝ^{n × p}` with rows `x_i - x̄`, built columnwise via
`ProbabilityTheory.centerVec`. -/
def centeredDesign {n p : ℕ} (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.centerVec (fun r ↦ x r j) i

lemma centeredDesign_def {n p : ℕ} (x : Fin n → Fin p → ℝ) :
    centeredDesign x = Matrix.of fun i j ↦ ProbabilityTheory.centerVec (fun r ↦ x r j) i := by rfl

@[simp]
lemma centeredDesign_apply {n p : ℕ} (x : Fin n → Fin p → ℝ) (i : Fin n) (j : Fin p) :
    centeredDesign x i j = x i j - sampleMeanVec x j := by rfl

/-- Set of truly active predictor indices `𝒜 = {j ∈ [p] : β_j ≠ 0}`. -/
def activeSet {p : ℕ} (β : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun j ↦ β j ≠ 0

lemma activeSet_def {p : ℕ} (β : Fin p → ℝ) :
    activeSet β = Finset.univ.filter fun j ↦ β j ≠ 0 := by rfl

@[simp]
lemma mem_activeSet_iff {p : ℕ} (β : Fin p → ℝ) (j : Fin p) :
    j ∈ activeSet β ↔ β j ≠ 0 := by
  simp [activeSet_def]

/-- Number of truly active predictors `a = |𝒜|`. -/
def activeCount {p : ℕ} (β : Fin p → ℝ) : ℕ :=
  (activeSet β).card

lemma activeCount_def {p : ℕ} (β : Fin p → ℝ) :
    activeCount β = (activeSet β).card := by rfl

/-- Minimum nonzero absolute regression coefficient `τ = min_{j : β_j ≠ 0} |β_j|`, defaulting to
`0` when `β = 0`. -/
def minActiveAbs {p : ℕ} (β : Fin p → ℝ) : ℝ :=
  if h : (activeSet β).Nonempty then
    ((activeSet β).image fun j ↦ |β j|).min' (h.image _)
  else 0

lemma minActiveAbs_def {p : ℕ} (β : Fin p → ℝ) :
    minActiveAbs β =
      if h : (activeSet β).Nonempty then
        ((activeSet β).image fun j ↦ |β j|).min' (h.image _)
      else 0 := by rfl

lemma activeSet_nonempty_of_ne_zero {p : ℕ} {β : Fin p → ℝ} (hβ : β ≠ 0) :
    (activeSet β).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hβ
  ext j
  have hj : j ∉ activeSet β := by simp [h]
  simpa [mem_activeSet_iff] using hj

lemma activeCount_pos_of_ne_zero {p : ℕ} {β : Fin p → ℝ} (hβ : β ≠ 0) :
    0 < activeCount β :=
  Finset.card_pos.mpr (activeSet_nonempty_of_ne_zero hβ)

lemma minActiveAbs_pos {p : ℕ} {β : Fin p → ℝ} (hβ : β ≠ 0) :
    0 < minActiveAbs β := by
  have hne : (activeSet β).Nonempty := activeSet_nonempty_of_ne_zero hβ
  rw [minActiveAbs_def]
  split_ifs
  have hmem := Finset.min'_mem ((activeSet β).image fun j ↦ |β j|) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjEq⟩
  rw [← hjEq]
  exact abs_pos.mpr ((mem_activeSet_iff β j).mp hj)

lemma minActiveAbs_le {p : ℕ} {β : Fin p → ℝ} {j : Fin p} (hj : β j ≠ 0) :
    minActiveAbs β ≤ |β j| := by
  have hmem : j ∈ activeSet β := (mem_activeSet_iff β j).mpr hj
  have hne : (activeSet β).Nonempty := ⟨j, hmem⟩
  rw [minActiveAbs_def]
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

lemma sq_minActiveAbs_le {p : ℕ} {β : Fin p → ℝ} {j : Fin p} (hj : β j ≠ 0) :
    minActiveAbs β ^ 2 ≤ β j ^ 2 := by
  have hnonneg : 0 ≤ minActiveAbs β := by
    have hne : (activeSet β).Nonempty := ⟨j, (mem_activeSet_iff β j).mpr hj⟩
    rw [minActiveAbs_def]
    split_ifs
    rcases Finset.mem_image.mp
      (Finset.min'_mem ((activeSet β).image fun k ↦ |β k|) (hne.image _)) with ⟨k, _, hk⟩
    rw [← hk]
    exact abs_nonneg _
  have hle : minActiveAbs β ≤ |β j| := minActiveAbs_le hj
  nlinarith [sq_abs (β j)]

lemma activeCount_mul_sq_minActiveAbs_le_dotProduct {p : ℕ} (β : Fin p → ℝ) :
    (activeCount β : ℝ) * minActiveAbs β ^ 2 ≤ β ⬝ᵥ β := by
  rw [dotProduct, activeCount_def]
  have hsplit : ∑ j : Fin p, β j * β j = ∑ j ∈ activeSet β, β j ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j ↦ β j ≠ 0)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ β j ≠ 0), β j * β j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hj
        simp [hj]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j hj ↦ sq_minActiveAbs_le ((mem_activeSet_iff β j).mp hj)

end ModelBasics

/-! ### Screening Estimators (Dual Ridge, HOLP, SIS) -/

section ScreeningDefs

/-- Alternative `n × n` form of the Ridge estimator `Xᵀ (λ I_n + X Xᵀ)⁻¹ y`. -/
def altRidgeEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    Fin p → ℝ :=
  Xᵀ *ᵥ ((lam • (1 : Matrix (Fin n) (Fin n) ℝ) + X * Xᵀ)⁻¹ *ᵥ y)

lemma altRidgeEstimate_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    altRidgeEstimate X y lam =
      Xᵀ *ᵥ ((lam • (1 : Matrix (Fin n) (Fin n) ℝ) + X * Xᵀ)⁻¹ *ᵥ y) := by rfl

/-- High-Dimensional Ordinary Least Squares Projection (HOLP) estimator
`β̂_HOLP = Xᵀ (X Xᵀ)⁻¹ y`. -/
def holpEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  Xᵀ *ᵥ ((X * Xᵀ)⁻¹ *ᵥ y)

lemma holpEstimate_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    holpEstimate X y = Xᵀ *ᵥ ((X * Xᵀ)⁻¹ *ᵥ y) := by rfl

/-- SIS screened variable set `𝒜_γ = {j ∈ [p] : |w_j| > γ}` using canonical
`ProbabilityTheory.empiricalCorrelation`. -/
def sisActiveSet {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ) :
    Finset (Fin p) :=
  Finset.univ.filter fun j ↦ γ < |ProbabilityTheory.empiricalCorrelation (fun i ↦ X i j) y|

lemma sisActiveSet_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ) :
    sisActiveSet X y γ =
      Finset.univ.filter fun j ↦
        γ < |ProbabilityTheory.empiricalCorrelation (fun i ↦ X i j) y| := by rfl

end ScreeningDefs

/-! ### Clarkson–Woodruff Random Projection and Conditional Hash Law -/

section CwProjectionDefs

/-- Binary assignment matrix `B ∈ ℝ^{m × p}` with `B_{h(j), j} = 1` and `0` elsewhere. -/
def cwBinaryMatrix {m p : ℕ} (h : Fin p → Fin m) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if h j = i then 1 else 0

lemma cwBinaryMatrix_def {m p : ℕ} (h : Fin p → Fin m) :
    cwBinaryMatrix h = Matrix.of fun i j ↦ if h j = i then 1 else 0 := by rfl

@[simp]
lemma cwBinaryMatrix_apply {m p : ℕ} (h : Fin p → Fin m) (i : Fin m) (j : Fin p) :
    cwBinaryMatrix h i j = if h j = i then 1 else 0 := by rfl

/-- Definition 1 factorization bridge `Φ = B D = Matrix.countSketchMatrix h d`. -/
lemma cwBinaryMatrix_mul_diagonal {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ) :
    cwBinaryMatrix h * Matrix.diagonal d = Matrix.countSketchMatrix h d := by
  ext i j
  rw [Matrix.mul_diagonal, cwBinaryMatrix_apply, Matrix.countSketchMatrix_apply]
  split_ifs <;> simp

/-- Fiber `h⁻¹(i) = {j ∈ [p] : h(j) = i}` for a hash map `h : Fin p → Fin m`. -/
def fiber {m p : ℕ} (h : Fin p → Fin m) (i : Fin m) : Finset (Fin p) :=
  Finset.univ.filter fun j ↦ h j = i

lemma fiber_def {m p : ℕ} (h : Fin p → Fin m) (i : Fin m) :
    fiber h i = Finset.univ.filter fun j ↦ h j = i := by rfl

@[simp]
lemma mem_fiber_iff {m p : ℕ} (h : Fin p → Fin m) (i : Fin m) (j : Fin p) :
    j ∈ fiber h i ↔ h j = i := by
  simp [fiber_def]

lemma mem_fiber_self {m p : ℕ} (h : Fin p → Fin m) (j : Fin p) :
    j ∈ fiber h (h j) :=
  (mem_fiber_iff h (h j) j).mpr rfl

/-- Orthogonal projection matrix `P_Φ = Φᵀ (Φ Φᵀ)⁻¹ Φ ∈ ℝ^{p × p}` onto the row space of `Φ`. -/
def cwProjMatrix {m p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Φᵀ * (Φ * Φᵀ)⁻¹ * Φ

lemma cwProjMatrix_def {m p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) :
    cwProjMatrix Φ = Φᵀ * (Φ * Φᵀ)⁻¹ * Φ := by rfl

lemma countSketchMatrix_mul_transpose {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ) :
    Matrix.countSketchMatrix h d * (Matrix.countSketchMatrix h d)ᵀ =
      Matrix.diagonal fun i : Fin m ↦ ∑ k ∈ fiber h i, d k ^ 2 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with hii'
  · subst hii'
    calc
      ∑ k : Fin p, Matrix.countSketchMatrix h d i k * (Matrix.countSketchMatrix h d)ᵀ k i
          = ∑ k : Fin p, if h k = i then d k ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hki : h k = i
            · simp [Matrix.countSketchMatrix_apply, hki, sq]
            · simp [Matrix.countSketchMatrix_apply, hki]
      _ = ∑ k ∈ fiber h i, d k ^ 2 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext k; simp [mem_fiber_iff]) fun _ _ ↦ rfl
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : h k = i
    · simp [Matrix.countSketchMatrix_apply, hki, hii']
    · simp [Matrix.countSketchMatrix_apply, hki]

/-- Proportional diagonal entries `d_j^{pt}` from Theorem 1: `d_j = c β_j`, with the fallback
`d_{j_i} = s_i · c · τ` at `j_i = min(h⁻¹(i))` for any nonempty fiber `h⁻¹(i)` containing no
active variables. -/
def proportionalDiag {m p : ℕ} (h : Fin p → Fin m) (β : Fin p → ℝ) (c : ℝ) (s : Fin m → ℝ) :
    Fin p → ℝ :=
  fun j ↦
    if ∃ k ∈ fiber h (h j), β k ≠ 0 then
      c * β j
    else
      if j = (fiber h (h j)).min' ⟨j, mem_fiber_self h j⟩ then
        s (h j) * (c * minActiveAbs β)
      else 0

lemma proportionalDiag_def {m p : ℕ} (h : Fin p → Fin m) (β : Fin p → ℝ) (c : ℝ)
    (s : Fin m → ℝ) :
    proportionalDiag h β c s =
      fun j ↦
        if ∃ k ∈ fiber h (h j), β k ≠ 0 then
          c * β j
        else
          if j = (fiber h (h j)).min' ⟨j, mem_fiber_self h j⟩ then
            s (h j) * (c * minActiveAbs β)
          else 0 := by rfl

lemma proportionalDiag_of_ne_zero {m p : ℕ} (h : Fin p → Fin m) {β : Fin p → ℝ}
    (c : ℝ) (s : Fin m → ℝ) {j : Fin p} (hj : β j ≠ 0) :
    proportionalDiag h β c s j = c * β j := by
  have hex : ∃ k ∈ fiber h (h j), β k ≠ 0 := ⟨j, mem_fiber_self h j, hj⟩
  rw [proportionalDiag_def]
  dsimp only
  split_ifs
  rfl

lemma proportionalDiag_of_exists_active {m p : ℕ} (h : Fin p → Fin m) (β : Fin p → ℝ)
    (c : ℝ) (s : Fin m → ℝ) {j : Fin p} (hex : ∃ k ∈ fiber h (h j), β k ≠ 0) :
    proportionalDiag h β c s j = c * β j := by
  rw [proportionalDiag_def]
  dsimp only
  split_ifs
  rfl

lemma proportionalDiag_fiber_sum_sq_pos {m p : ℕ} (h : Fin p → Fin m) {β : Fin p → ℝ}
    (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0) {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0)
    {i : Fin m} (hi : (fiber h i).Nonempty) :
    0 < ∑ k ∈ fiber h i, proportionalDiag h β c s k ^ 2 := by
  by_cases hex : ∃ k ∈ fiber h i, β k ≠ 0
  · rcases hex with ⟨k₀, hk₀, hβk₀⟩
    have hk₀_val : proportionalDiag h β c s k₀ = c * β k₀ :=
      proportionalDiag_of_ne_zero h c s hβk₀
    have hpos : 0 < proportionalDiag h β c s k₀ ^ 2 := by
      rw [hk₀_val]
      exact sq_pos_of_ne_zero (mul_ne_zero hc hβk₀)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) hk₀)
  · set j₀ : Fin p := (fiber h i).min' hi
    have hj₀ : j₀ ∈ fiber h i := Finset.min'_mem (fiber h i) hi
    have hhj₀ : h j₀ = i := (mem_fiber_iff h i j₀).mp hj₀
    have hno : ¬ ∃ k ∈ fiber h (h j₀), β k ≠ 0 := by simpa [hhj₀] using hex
    have hj₀_eq : j₀ = (fiber h (h j₀)).min' ⟨j₀, mem_fiber_self h j₀⟩ := by
      simp [j₀, hhj₀]
    have hj₀_val : proportionalDiag h β c s j₀ = s i * (c * minActiveAbs β) := by
      rw [proportionalDiag_def]
      dsimp only
      split_ifs
      rw [hhj₀]
    have hpos : 0 < proportionalDiag h β c s j₀ ^ 2 := by
      rw [hj₀_val]
      exact sq_pos_of_ne_zero (mul_ne_zero (hs i) (mul_ne_zero hc (minActiveAbs_pos hβ).ne'))
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) hj₀)

/-- Image finset of `h : Fin p → Fin m`, used to discard empty rows in the i.i.d. hash model. -/
def effectiveImage {m p : ℕ} (h : Fin p → Fin m) : Finset (Fin m) :=
  Finset.univ.image h

lemma effectiveImage_def {m p : ℕ} (h : Fin p → Fin m) :
    effectiveImage h = Finset.univ.image h := by rfl

lemma effectiveImage_card_le {m p : ℕ} (h : Fin p → Fin m) :
    (effectiveImage h).card ≤ m := by
  simpa [effectiveImage_def] using
    (Finset.card_le_univ (Finset.univ.image h))

/-- Compressed hash map `Fin p → Fin (effectiveImage h).card` discarding empty bins of `h`,
making every bin nonempty (`effectiveMap_surjective`). -/
def effectiveMap {m p : ℕ} (h : Fin p → Fin m) : Fin p → Fin (effectiveImage h).card :=
  fun j ↦ ((effectiveImage h).orderIsoOfFin rfl).symm ⟨h j, Finset.mem_image_of_mem h (mem_univ j)⟩

lemma effectiveMap_eq_iff {m p : ℕ} (h : Fin p → Fin m) (j k : Fin p) :
    effectiveMap h j = effectiveMap h k ↔ h j = h k := by
  constructor
  · intro heq
    have hval := congrArg (fun x ↦ (((effectiveImage h).orderIsoOfFin rfl) x).1) heq
    simpa [effectiveMap] using hval
  · intro hjk
    simp [effectiveMap, hjk]

lemma effectiveMap_surjective {m p : ℕ} (h : Fin p → Fin m) :
    Function.Surjective (effectiveMap h) := by
  intro i
  set y : ↥(effectiveImage h) := ((effectiveImage h).orderIsoOfFin rfl) i
  have hy : y.1 ∈ Finset.univ.image h := by simpa [effectiveImage_def] using y.2
  rw [Finset.mem_image] at hy
  rcases hy with ⟨j, _, hj⟩
  refine ⟨j, ?_⟩
  apply ((effectiveImage h).orderIsoOfFin rfl).injective
  apply Subtype.ext
  simpa [effectiveMap, y] using hj

/-- Empty-bin reduced CW projection matrix `effectiveCWMatrix h d` of full row rank
`(effectiveImage h).card`, built from `Matrix.countSketchMatrix`. -/
def effectiveCWMatrix {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ) :
    Matrix (Fin (effectiveImage h).card) (Fin p) ℝ :=
  Matrix.countSketchMatrix (effectiveMap h) d

lemma effectiveCWMatrix_def {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ) :
    effectiveCWMatrix h d = Matrix.countSketchMatrix (effectiveMap h) d := by rfl

/-- Conditional uniform measure on surjective hash maps `{h : Fin p → Fin m | h.Surjective}`
matching `rank(B) = m` in Definition 1. -/
def surjectiveHashMeasure (m p : ℕ) : Measure (Fin p → Fin m) :=
  ProbabilityTheory.uniformOn {h : Fin p → Fin m | Function.Surjective h}

lemma surjectiveHashMeasure_def (m p : ℕ) :
    surjectiveHashMeasure m p =
      ProbabilityTheory.uniformOn {h : Fin p → Fin m | Function.Surjective h} := by rfl

lemma surjective_set_nonempty_of_le {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    {h : Fin p → Fin m | Function.Surjective h}.Nonempty := by
  refine ⟨fun j ↦ ⟨min j.1 (m - 1), by omega⟩, fun i ↦ ?_⟩
  refine ⟨⟨i.1, lt_of_lt_of_le i.isLt hmp⟩, ?_⟩
  ext
  exact min_eq_left (Nat.le_sub_one_of_lt i.isLt)

lemma isProbabilityMeasure_surjectiveHashMeasure {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    IsProbabilityMeasure (surjectiveHashMeasure m p) := by
  rw [surjectiveHashMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    (surjective_set_nonempty_of_le hm hmp)

end CwProjectionDefs

/-! ### Projected OLS Prediction, Theorem 1 Bounds, SPAR Ensemble, and Metrics -/

section PredictionAndMetrics

/-- Projected OLS prediction `ŷ = (Φ x̃)ᵀ (Zᵀ Z)⁻¹ Zᵀ y` where `Z = X Φᵀ`, using
`ProbabilityTheory.multipleOlsEstimate`. -/
def projectedOlsPred {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xTilde : Fin p → ℝ) : ℝ :=
  (Φ *ᵥ xTilde) ⬝ᵥ ProbabilityTheory.multipleOlsEstimate (X * Φᵀ) y

lemma projectedOlsPred_def {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xTilde : Fin p → ℝ) :
    projectedOlsPred Φ X y xTilde =
      (Φ *ᵥ xTilde) ⬝ᵥ ProbabilityTheory.multipleOlsEstimate (X * Φᵀ) y := by rfl

/-- Leading explicit formula for `C_{Th1}` in Theorem 1 (without the asymptotic `O(p⁻²)`
remainder term). -/
def cTh1Main (p m a : ℕ) (lamP normSqBeta tauSq : ℝ) : ℝ :=
  normSqBeta * (lamP * (1 - 2 * (m : ℝ) / (p : ℝ))) +
    ((a : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * tauSq *
      (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1))

lemma cTh1Main_def (p m a : ℕ) (lamP normSqBeta tauSq : ℝ) :
    cTh1Main p m a lamP normSqBeta tauSq =
      normSqBeta * (lamP * (1 - 2 * (m : ℝ) / (p : ℝ))) +
        ((a : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * tauSq *
          (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1)) := by rfl

/-- Sharp non-asymptotic lower bound `‖β‖² λ_p (1 - m / p)` strictly dominating `cTh1Main`. -/
def cTh1Sharp (p m : ℕ) (lamP normSqBeta : ℝ) : ℝ :=
  normSqBeta * lamP * (1 - (m : ℝ) / (p : ℝ))

lemma cTh1Sharp_def (p m : ℕ) (lamP normSqBeta : ℝ) :
    cTh1Sharp p m lamP normSqBeta = normSqBeta * lamP * (1 - (m : ℝ) / (p : ℝ)) := by rfl

/-- Hard thresholding operator at threshold `λ`: sets entries with `|x| < λ` to `0`. -/
def hardThreshold (lam x : ℝ) : ℝ :=
  if |x| < lam then 0 else x

lemma hardThreshold_def (lam x : ℝ) :
    hardThreshold lam x = if |x| < lam then 0 else x := by rfl

/-- SPAR ensemble estimator `β̂ = M⁻¹ ∑_{k=1}^M hardThreshold(λ, β̂^k)`. -/
def sparEnsembleEstimate {M p : ℕ} (βHat : Fin M → Fin p → ℝ) (lam : ℝ) : Fin p → ℝ :=
  fun j ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, hardThreshold lam (βHat k j)

lemma sparEnsembleEstimate_def {M p : ℕ} (βHat : Fin M → Fin p → ℝ) (lam : ℝ) :
    sparEnsembleEstimate βHat lam =
      fun j ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, hardThreshold lam (βHat k j) := by rfl

@[simp]
lemma sparEnsembleEstimate_apply {M p : ℕ} (βHat : Fin M → Fin p → ℝ) (lam : ℝ) (j : Fin p) :
    sparEnsembleEstimate βHat lam j =
      (M : ℝ)⁻¹ * ∑ k : Fin M, hardThreshold lam (βHat k j) := by rfl

/-- Relative mean squared prediction error `rMSPE`, expressed via `Statistics.residualSumSquares`
and `Statistics.totalSumSquares`. -/
def rMSPE {nTest : ℕ} (yTest yHat : Fin nTest → ℝ) : ℝ :=
  Statistics.residualSumSquares yHat yTest / Statistics.totalSumSquares yTest

lemma rMSPE_def {nTest : ℕ} (yTest yHat : Fin nTest → ℝ) :
    rMSPE yTest yHat =
      Statistics.residualSumSquares yHat yTest / Statistics.totalSumSquares yTest := by rfl

/-- Variable-selection precision `|{j : β_j ≠ 0, β̂_j ≠ 0}| / |{j : β̂_j ≠ 0}|`, delegating to
`Statistics.binaryPrecision`. -/
def precisionScore {p : ℕ} (β βHat : Fin p → ℝ) : ℝ :=
  Statistics.binaryPrecision ((activeSet β ∩ activeSet βHat).card : ℝ)
    ((activeSet βHat \ activeSet β).card : ℝ)

lemma precisionScore_def {p : ℕ} (β βHat : Fin p → ℝ) :
    precisionScore β βHat =
      ((activeSet β ∩ activeSet βHat).card : ℝ) / ((activeSet βHat).card : ℝ) := by
  rw [precisionScore, Statistics.binaryPrecision_def, ← Nat.cast_add, Finset.inter_comm,
    Finset.card_inter_add_card_sdiff]

/-- Variable-selection recall `|{j : β_j ≠ 0, β̂_j ≠ 0}| / |{j : β_j ≠ 0}|`, delegating to
`Statistics.binaryRecall`. -/
def recallScore {p : ℕ} (β βHat : Fin p → ℝ) : ℝ :=
  Statistics.binaryRecall ((activeSet β ∩ activeSet βHat).card : ℝ)
    ((activeSet β \ activeSet βHat).card : ℝ)

lemma recallScore_def {p : ℕ} (β βHat : Fin p → ℝ) :
    recallScore β βHat =
      ((activeSet β ∩ activeSet βHat).card : ℝ) / ((activeSet β).card : ℝ) := by
  rw [recallScore, Statistics.binaryRecall_def, ← Nat.cast_add, Finset.card_inter_add_card_sdiff]

/-- Variable-selection F1 score `2 · precision · recall / (precision + recall)`. -/
def f1Score {p : ℕ} (β βHat : Fin p → ℝ) : ℝ :=
  2 * (precisionScore β βHat * recallScore β βHat) /
    (precisionScore β βHat + recallScore β βHat)

lemma f1Score_def {p : ℕ} (β βHat : Fin p → ℝ) :
    f1Score β βHat =
      2 * (precisionScore β βHat * recallScore β βHat) /
        (precisionScore β βHat + recallScore β βHat) := by rfl

/-- Compound symmetry covariance matrix `Σ = ρ 1_p 1_pᵀ + (1 - ρ) I_p` from Example 1. -/
def compoundSymmetryMatrix (p : ℕ) (ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

lemma compoundSymmetryMatrix_def (p : ℕ) (ρ : ℝ) :
    compoundSymmetryMatrix p ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by rfl

@[simp]
lemma compoundSymmetryMatrix_apply (p : ℕ) (ρ : ℝ) (i j : Fin p) :
    compoundSymmetryMatrix p ρ i j = if i = j then 1 else ρ := by rfl

end PredictionAndMetrics

end Papers.arxiv_2312_00130

namespace Optimization

/-- Smallest eigenvalue of a real Hermitian matrix `Q` on a nonempty finite index type. -/
@[expose] def smallestEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℝ) (hQ : Q.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hQ.eigenvalues

/-- Unfolding formula for `smallestEigenvalue`. -/
theorem smallestEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℝ) (hQ : Q.IsHermitian) :
    smallestEigenvalue Q hQ = Finset.univ.inf' Finset.univ_nonempty hQ.eigenvalues := rfl

/-- Largest eigenvalue of a real Hermitian matrix `Q` on a nonempty finite index type. -/
@[expose] def largestEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℝ) (hQ : Q.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hQ.eigenvalues

/-- Unfolding formula for `largestEigenvalue`. -/
theorem largestEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℝ) (hQ : Q.IsHermitian) :
    largestEigenvalue Q hQ = Finset.univ.sup' Finset.univ_nonempty hQ.eigenvalues := rfl

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (hQ : Q.IsHermitian) (x : EuclideanSpace ℝ n) :
    inner ℝ (Matrix.toEuclideanLin Q x) x =
      ∑ i : n, hQ.eigenvalues i * (inner ℝ (hQ.eigenvectorBasis i) x) ^ 2 := by
  let b := hQ.eigenvectorBasis
  have hx : ∑ i : n, inner ℝ (b i) x • b i = x := b.sum_repr' x
  have hQ_apply : Matrix.toEuclideanLin Q x =
      ∑ i : n, (inner ℝ (b i) x * hQ.eigenvalues i) • b i := by
    conv_lhs => rw [← hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have hbi : Matrix.toEuclideanLin Q (b i) = hQ.eigenvalues i • b i := by
      ext j
      simpa [Matrix.toLpLin_apply, b] using congrFun (hQ.mulVec_eigenvectorBasis i) j
    rw [hbi, smul_smul]
  rw [hQ_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]
  ring

/-- Rayleigh lower bound: `λ_min(Q) ‖x‖² ≤ ⟪Q x, x⟫`. -/
theorem smallestEigenvalue_mul_norm_sq_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℝ) (hQ : Q.IsHermitian) (x : EuclideanSpace ℝ n) :
    smallestEigenvalue Q hQ * ‖x‖ ^ 2 ≤ inner ℝ (Matrix.toEuclideanLin Q x) x := by
  have hnorm : ‖x‖ ^ 2 = ∑ i : n, (inner ℝ (hQ.eigenvectorBasis i) x) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (hQ.eigenvectorBasis.sum_sq_norm_inner_right x).symm
  rw [inner_toEuclideanLin_eq_sum_eigenvalues Q hQ x, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le hQ.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

/-- Rayleigh upper bound: `⟪Q x, x⟫ ≤ λ_max(Q) ‖x‖²`. -/
theorem inner_toEuclideanLin_le_largestEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (Q : Matrix n n ℝ) (hQ : Q.IsHermitian) (x : EuclideanSpace ℝ n) :
    inner ℝ (Matrix.toEuclideanLin Q x) x ≤ largestEigenvalue Q hQ * ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = ∑ i : n, (inner ℝ (hQ.eigenvectorBasis i) x) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (hQ.eigenvectorBasis.sum_sq_norm_inner_right x).symm
  rw [inner_toEuclideanLin_eq_sum_eigenvalues Q hQ x, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' hQ.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

end Optimization
