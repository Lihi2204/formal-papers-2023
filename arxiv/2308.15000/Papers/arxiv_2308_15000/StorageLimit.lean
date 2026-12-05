module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanne L. Hall, Wayne Kelly, Yu-Chu Tian,
   "Optimal Data Distribution for Big-Data All-to-All Comparison using Finite Projective and
   Affine Planes", arXiv:2308.15000, https://arxiv.org/abs/2308.15000v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DesignCode
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# All-to-All Comparison Data Distributions and Storage Limit Lower Bound

This module formalizes All-to-All Comparison (ATAC) data distributions, machine load fractions, the
data storage limit $L(D, \vec{s})$, the minimal achievable data storage limit $L_{\min}(m)$ on $m$
machines, and the general $\lfloor\sqrt{m}\rfloor$ lower bound under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_15000.IsZeroOneMatrix`, `Papers.arxiv_2308_15000.IsSimplexVec`,
  `Papers.arxiv_2308_15000.uniformWeights`: `0`-`1` incidence matrices, probability-simplex
  data-group weight vectors, and uniform group weights.
- `Papers.arxiv_2308_15000.HasPairLocality`, `Papers.arxiv_2308_15000.IsATACMatrix`,
  `Papers.arxiv_2308_15000.isATACMatrix_iff_hasPairLocality`,
  `Papers.arxiv_2308_15000.IsATACDistribution`,
  `Papers.arxiv_2308_15000.isZeroOneMatrix_incidenceMatrix`,
  `Papers.arxiv_2308_15000.isATACMatrix_incidenceMatrix_iff`: pairwise data-group locality,
  characterization via nonvanishing of $D^{\mathsf{T}} D$, ATAC data distributions, and bridges to
  `BlockIncidence.incidenceMatrix`.
- `Papers.arxiv_2308_15000.machineFraction`, `Papers.arxiv_2308_15000.storageLimit`,
  `Papers.arxiv_2308_15000.storageLimitSet`, `Papers.arxiv_2308_15000.minStorageLimit`:
  machine load vector $\vec{f} = D\vec{s}$, storage limit $L(D, \vec{s}) = \max_i f_i$, set of
  achievable storage limits on $m$ machines, and minimal storage limit $L_{\min}(m)$ with
  equivalence-reindexing invariance and optimality criteria.
- `Papers.arxiv_2308_15000.lowerBoundTerm`,
  `Papers.arxiv_2308_15000.max_lowerBoundTerm_le_minStorageLimit`,
  `Papers.arxiv_2308_15000.max_lowerBoundTerm_eq_natSqrt`,
  `Papers.arxiv_2308_15000.lowerBound_le_minStorageLimit`,
  `Papers.arxiv_2308_15000.lowerBoundTerm_sqrt_le_minStorageLimit`,
  `Papers.arxiv_2308_15000.lowerBound_le_storageLimit`: the auxiliary bound
  $f_m(b) = \min((b + 1)/m, 1/b)$, its maximization at $\lfloor\sqrt{m}\rfloor$, and the general
  lower bound on $L_{\min}(m)$.
- `Papers.arxiv_2308_15000.fig1Matrix`, `Papers.arxiv_2308_15000.fig1Weights`,
  `Papers.arxiv_2308_15000.minStorageLimit_three`,
  `Papers.arxiv_2308_15000.fig2LowerBoundCoords`,
  `Papers.arxiv_2308_15000.fig2LowerBoundCoords_eq_lowerBoundTerm`: the optimal $3$-machine ATAC
  distribution ($24$ items in $3$ groups of $8$ items, $L_{\min}(3) = 2/3$) and exact verification
  of all $64$ plotted lower-bound coordinates for $1 \le m \le 64$.

## Source correspondence

- `01-Introduction.tex`:
  - Definition 1: `IsATACMatrix`, `HasPairLocality`, `IsATACDistribution`.
  - Equation (1) & Definition 2: `machineFraction`, `storageLimit`.
  - Figure 1 & Equation (2): `fig1Blocks`, `fig1Matrix`, `fig1Weights`,
    `fig1ItemGroup`, `fig1GroupItems`, `fig1MachineItems`, `isATACDistribution_fig1`,
    `storageLimit_fig1`, `minStorageLimit_three`.
  - Definition 3: `storageLimitSet`, `minStorageLimit`.
- `03-Lowerbound.tex`:
  - Matrix formulation & Equations (3)–(4) (lines 8–49): `IsZeroOneMatrix`, `IsSimplexVec`,
    `isATACMatrix_iff_hasPairLocality`.
  - Theorem 4 & Equation (5):
    `lowerBound_le_minStorageLimit`, `lowerBoundTerm_sqrt_le_minStorageLimit`,
    `lowerBound_le_storageLimit`, `lowerBoundTerm_sqrt_le_storageLimit`.
  - Lemma 5 & Equation (6): `lowerBoundTerm`,
    `lowerBoundTerm_le_storageLimit`, `max_lowerBoundTerm_le_minStorageLimit`,
    `lowerBoundTerm_le_minStorageLimit`.
  - Lemma 6: `max_lowerBoundTerm_eq_natSqrt`,
    `max_lowerBoundTerm_eq_floor_sqrt`, `lowerBoundTerm_le_lowerBoundTerm_sqrt`.
- `Graph.tex`:
  - Figure 2 (`\label{Graph1}`, line 8): `lowerBoundRat`, `fig2LowerBoundCoords`,
    `fig2LowerBoundCoords_eq_lowerBoundTerm`, `mem_fig2LowerBoundCoords_iff_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_15000

/-! ### Zero-one matrices, simplex weight vectors, and ATAC distributions -/

/-- Predicate asserting that every entry of a matrix `D` is either `0` or `1`. -/
def IsZeroOneMatrix {M X R : Type*} [Zero R] [One R] (D : Matrix M X R) : Prop :=
  ∀ i j, D i j = 0 ∨ D i j = 1

/-- Definitional unfolding of `IsZeroOneMatrix`. -/
lemma isZeroOneMatrix_def {M X R : Type*} [Zero R] [One R] (D : Matrix M X R) :
    IsZeroOneMatrix D = ∀ i j, D i j = 0 ∨ D i j = 1 := rfl

/-- Entrywise characterization of `IsZeroOneMatrix`. -/
@[simp, grind =]
lemma isZeroOneMatrix_iff {M X R : Type*} [Zero R] [One R] {D : Matrix M X R} :
    IsZeroOneMatrix D ↔ ∀ i j, D i j = 0 ∨ D i j = 1 := Iff.rfl

/-- Every entry of a `0`-`1` matrix over an ordered type with `0 ≤ 1` is nonnegative. -/
lemma IsZeroOneMatrix.nonneg {M X R : Type*} [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {D : Matrix M X R} (hD : IsZeroOneMatrix D) (i : M) (j : X) : 0 ≤ D i j := by
  rcases hD i j with h | h <;> simp [h]

/-- Every entry of a `0`-`1` matrix over an ordered type with `0 ≤ 1` is at most `1`. -/
lemma IsZeroOneMatrix.le_one {M X R : Type*} [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {D : Matrix M X R} (hD : IsZeroOneMatrix D) (i : M) (j : X) : D i j ≤ 1 := by
  rcases hD i j with h | h <;> simp [h]

/-- In a `0`-`1` matrix with `1 ≠ 0`, an entry equals `1` if and only if it is nonzero. -/
lemma IsZeroOneMatrix.eq_one_iff_ne_zero {M X R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {D : Matrix M X R} (hD : IsZeroOneMatrix D) (i : M) (j : X) :
    D i j = 1 ↔ D i j ≠ 0 := by
  rcases hD i j with h | h
  · simp [h]
  · simp [h, one_ne_zero]

/-- Reindexing rows and columns preserves `IsZeroOneMatrix`. -/
lemma IsZeroOneMatrix.submatrix {M X M' X' R : Type*} [Zero R] [One R]
    {D : Matrix M X R} (hD : IsZeroOneMatrix D) (eM : M' → M) (eX : X' → X) :
    IsZeroOneMatrix (D.submatrix eM eX) :=
  fun i j ↦ hD (eM i) (eX j)

/-- Transposing a matrix preserves `IsZeroOneMatrix`. -/
lemma IsZeroOneMatrix.transpose {M X R : Type*} [Zero R] [One R]
    {D : Matrix M X R} (hD : IsZeroOneMatrix D) : IsZeroOneMatrix Dᵀ :=
  fun j i ↦ hD i j

/-- Predicate asserting that `s : X → R` has nonnegative entries summing to `1`. -/
def IsSimplexVec {X R : Type*} [AddCommMonoid R] [Preorder R] [One R] [Fintype X]
    (s : X → R) : Prop :=
  (∀ j, 0 ≤ s j) ∧ ∑ j, s j = 1

/-- Definitional unfolding of `IsSimplexVec`. -/
lemma isSimplexVec_def {X R : Type*} [AddCommMonoid R] [Preorder R] [One R] [Fintype X]
    (s : X → R) : IsSimplexVec s = ((∀ j, 0 ≤ s j) ∧ ∑ j, s j = 1) := rfl

/-- Characterization of `IsSimplexVec` by entrywise nonnegativity and unit total sum. -/
@[simp, grind =]
lemma isSimplexVec_iff {X R : Type*} [AddCommMonoid R] [Preorder R] [One R] [Fintype X]
    {s : X → R} : IsSimplexVec s ↔ (∀ j, 0 ≤ s j) ∧ ∑ j, s j = 1 := Iff.rfl

/-- Every coordinate of a simplex vector is nonnegative. -/
lemma IsSimplexVec.nonneg {X R : Type*} [AddCommMonoid R] [Preorder R] [One R] [Fintype X]
    {s : X → R} (hs : IsSimplexVec s) (j : X) : 0 ≤ s j :=
  hs.1 j

/-- The coordinates of a simplex vector sum to `1`. -/
lemma IsSimplexVec.sum_eq_one {X R : Type*} [AddCommMonoid R] [Preorder R] [One R] [Fintype X]
    {s : X → R} (hs : IsSimplexVec s) : ∑ j, s j = 1 :=
  hs.2

/-- Every coordinate of a real simplex vector is at most `1`. -/
lemma IsSimplexVec.le_one {X : Type*} [Fintype X] {s : X → ℝ} (hs : IsSimplexVec s) (j : X) :
    s j ≤ 1 := by
  rw [← hs.sum_eq_one]
  exact Finset.single_le_sum (fun k _ ↦ hs.nonneg k) (Finset.mem_univ j)

/-- Existence of a simplex vector over a nontrivial semiring forces the index type to be
nonempty. -/
lemma IsSimplexVec.nonempty {X R : Type*} [Semiring R] [Preorder R] [Nontrivial R] [Fintype X]
    {s : X → R} (hs : IsSimplexVec s) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum : ∑ j : X, s j = 0 := Finset.sum_eq_zero fun j ↦ (IsEmpty.false j).elim
  exact zero_ne_one (hsum.symm.trans hs.sum_eq_one)

/-- Reindexing along an equivalence preserves `IsSimplexVec`. -/
lemma IsSimplexVec.comp_equiv {X X' R : Type*} [AddCommMonoid R] [Preorder R] [One R]
    [Fintype X] [Fintype X'] {s : X → R} (hs : IsSimplexVec s) (e : X' ≃ X) :
    IsSimplexVec (s ∘ e) :=
  ⟨fun j ↦ hs.nonneg (e j), (Equiv.sum_comp e s).trans hs.sum_eq_one⟩

/-- Uniform probability weight vector assigning `1 / |X|` to each element of a finite type `X`. -/
noncomputable def uniformWeights (X : Type*) [Fintype X] : X → ℝ :=
  fun _ ↦ 1 / (Fintype.card X : ℝ)

/-- Definitional unfolding of `uniformWeights`. -/
lemma uniformWeights_def (X : Type*) [Fintype X] :
    uniformWeights X = fun _ ↦ 1 / (Fintype.card X : ℝ) := rfl

/-- Coordinate evaluation of `uniformWeights`. -/
@[simp, grind =]
lemma uniformWeights_apply (X : Type*) [Fintype X] (j : X) :
    uniformWeights X j = 1 / (Fintype.card X : ℝ) := rfl

/-- On any nonempty finite type `X`, `uniformWeights X` is a simplex weight vector. -/
lemma isSimplexVec_uniformWeights (X : Type*) [Fintype X] [Nonempty X] :
    IsSimplexVec (uniformWeights X) := by
  refine ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformWeights, div_eq_mul_inv, hcard]

/-- Pairwise data-group locality: for every pair of data groups `j₁, j₂`, there exists at least
one machine `i` holding both groups (`D i j₁ ≠ 0` and `D i j₂ ≠ 0`). -/
def HasPairLocality {M X R : Type*} [Zero R] (D : Matrix M X R) : Prop :=
  ∀ j₁ j₂ : X, ∃ i : M, D i j₁ ≠ 0 ∧ D i j₂ ≠ 0

/-- Definitional unfolding of `HasPairLocality`. -/
lemma hasPairLocality_def {M X R : Type*} [Zero R] (D : Matrix M X R) :
    HasPairLocality D = ∀ j₁ j₂ : X, ∃ i : M, D i j₁ ≠ 0 ∧ D i j₂ ≠ 0 := rfl

/-- Characterization of `HasPairLocality`. -/
@[simp, grind =]
lemma hasPairLocality_iff {M X R : Type*} [Zero R] {D : Matrix M X R} :
    HasPairLocality D ↔ ∀ j₁ j₂ : X, ∃ i : M, D i j₁ ≠ 0 ∧ D i j₂ ≠ 0 := Iff.rfl

/-- An `M × X` real matrix `D` is an ATAC incidence matrix if it is a `0`-`1` matrix and every
entry of `Dᵀ * D` is nonzero. -/
def IsATACMatrix {M X : Type*} [Fintype M] (D : Matrix M X ℝ) : Prop :=
  IsZeroOneMatrix D ∧ ∀ j₁ j₂ : X, (Dᵀ * D) j₁ j₂ ≠ 0

/-- Definitional unfolding of `IsATACMatrix`. -/
lemma isATACMatrix_def {M X : Type*} [Fintype M] (D : Matrix M X ℝ) :
    IsATACMatrix D = (IsZeroOneMatrix D ∧ ∀ j₁ j₂ : X, (Dᵀ * D) j₁ j₂ ≠ 0) := rfl

/-- Characterization of `IsATACMatrix`. -/
@[simp, grind =]
lemma isATACMatrix_iff {M X : Type*} [Fintype M] {D : Matrix M X ℝ} :
    IsATACMatrix D ↔ IsZeroOneMatrix D ∧ ∀ j₁ j₂ : X, (Dᵀ * D) j₁ j₂ ≠ 0 := Iff.rfl

/-- For a real `0`-`1` matrix `D`, entry `(j₁, j₂)` of `Dᵀ * D` is nonzero if and only if some
row `i` is nonzero in both columns `j₁` and `j₂`. -/
theorem IsZeroOneMatrix.transpose_mul_self_ne_zero_iff {M X : Type*} [Fintype M]
    {D : Matrix M X ℝ} (hD : IsZeroOneMatrix D) (j₁ j₂ : X) :
    (Dᵀ * D) j₁ j₂ ≠ 0 ↔ ∃ i : M, D i j₁ ≠ 0 ∧ D i j₂ ≠ 0 := by
  rw [Matrix.mul_apply]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    refine hne (Finset.sum_eq_zero fun i _ ↦ ?_)
    by_cases h1 : D i j₁ = 0
    · simp [h1]
    · simp [hall i h1]
  · rintro ⟨i₀, h1, h2⟩
    have hi1 : D i₀ j₁ = 1 := (hD.eq_one_iff_ne_zero i₀ j₁).mpr h1
    have hi2 : D i₀ j₂ = 1 := (hD.eq_one_iff_ne_zero i₀ j₂).mpr h2
    have hle : (1 : ℝ) ≤ ∑ i : M, Dᵀ j₁ i * D i j₂ := by
      calc (1 : ℝ) = Dᵀ j₁ i₀ * D i₀ j₂ := by simp [hi1, hi2]
        _ ≤ ∑ i : M, Dᵀ j₁ i * D i j₂ :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (hD.nonneg i j₁) (hD.nonneg i j₂))
            (Finset.mem_univ i₀)
    linarith

/-- Equivalence between the matrix locality criterion `∀ j₁ j₂, (Dᵀ * D) j₁ j₂ ≠ 0` and pairwise
group locality `HasPairLocality D` for a real `0`-`1` matrix `D`. -/
theorem IsZeroOneMatrix.forall_transpose_mul_self_ne_zero_iff {M X : Type*} [Fintype M]
    {D : Matrix M X ℝ} (hD : IsZeroOneMatrix D) :
    (∀ j₁ j₂ : X, (Dᵀ * D) j₁ j₂ ≠ 0) ↔ HasPairLocality D :=
  forall₂_congr fun j₁ j₂ ↦ hD.transpose_mul_self_ne_zero_iff j₁ j₂

/-- Equivalence characterizing `IsATACMatrix D` as `IsZeroOneMatrix D ∧ HasPairLocality D`. -/
theorem isATACMatrix_iff_hasPairLocality {M X : Type*} [Fintype M] {D : Matrix M X ℝ} :
    IsATACMatrix D ↔ IsZeroOneMatrix D ∧ HasPairLocality D :=
  and_congr_right fun hD ↦ hD.forall_transpose_mul_self_ne_zero_iff

/-- Every ATAC matrix is a `0`-`1` matrix. -/
lemma IsATACMatrix.isZeroOneMatrix {M X : Type*} [Fintype M] {D : Matrix M X ℝ}
    (hD : IsATACMatrix D) : IsZeroOneMatrix D :=
  hD.1

/-- Every ATAC matrix satisfies pairwise data-group locality. -/
lemma IsATACMatrix.hasPairLocality {M X : Type*} [Fintype M] {D : Matrix M X ℝ}
    (hD : IsATACMatrix D) : HasPairLocality D :=
  (isATACMatrix_iff_hasPairLocality.mp hD).2

/-- In an ATAC matrix, every pair of columns shares a row where both entries equal `1`. -/
lemma IsATACMatrix.exists_eq_one_and_eq_one {M X : Type*} [Fintype M] {D : Matrix M X ℝ}
    (hD : IsATACMatrix D) (j₁ j₂ : X) : ∃ i : M, D i j₁ = 1 ∧ D i j₂ = 1 := by
  obtain ⟨i, h1, h2⟩ := hD.hasPairLocality j₁ j₂
  exact ⟨i, (hD.isZeroOneMatrix.eq_one_iff_ne_zero i j₁).mpr h1,
    (hD.isZeroOneMatrix.eq_one_iff_ne_zero i j₂).mpr h2⟩

/-- Every entry of `Dᵀ * D` for an ATAC matrix `D` is at least `1`. -/
lemma IsATACMatrix.one_le_transpose_mul_self {M X : Type*} [Fintype M] {D : Matrix M X ℝ}
    (hD : IsATACMatrix D) (j₁ j₂ : X) : 1 ≤ (Dᵀ * D) j₁ j₂ := by
  obtain ⟨i₀, hi1, hi2⟩ := hD.exists_eq_one_and_eq_one j₁ j₂
  rw [Matrix.mul_apply]
  calc (1 : ℝ) = Dᵀ j₁ i₀ * D i₀ j₂ := by simp [hi1, hi2]
    _ ≤ ∑ i : M, Dᵀ j₁ i * D i j₂ :=
      Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (hD.isZeroOneMatrix.nonneg i j₁) (hD.isZeroOneMatrix.nonneg i j₂))
        (Finset.mem_univ i₀)

/-- Every entry of `Dᵀ * D` for an ATAC matrix `D` is strictly positive. -/
lemma IsATACMatrix.transpose_mul_self_pos {M X : Type*} [Fintype M] {D : Matrix M X ℝ}
    (hD : IsATACMatrix D) (j₁ j₂ : X) : 0 < (Dᵀ * D) j₁ j₂ :=
  lt_of_lt_of_le zero_lt_one (hD.one_le_transpose_mul_self j₁ j₂)

/-- Reindexing machines and data groups along equivalences preserves `IsATACMatrix`. -/
lemma IsATACMatrix.submatrix_equiv {M X M' X' : Type*} [Fintype M] [Fintype M']
    {D : Matrix M X ℝ} (hD : IsATACMatrix D) (eM : M' ≃ M) (eX : X' ≃ X) :
    IsATACMatrix (D.submatrix eM eX) := by
  rw [isATACMatrix_iff_hasPairLocality]
  refine ⟨hD.isZeroOneMatrix.submatrix eM eX, fun j₁ j₂ ↦ ?_⟩
  obtain ⟨i, h1, h2⟩ := hD.hasPairLocality (eX j₁) (eX j₂)
  exact ⟨eM.symm i, by simpa using h1, by simpa using h2⟩

/-- An ATAC data distribution `(D, s)` on finite machine type `M` and finite data-group type `X`
consists of an ATAC `0`-`1` matrix `D` and a simplex weight vector `s`. -/
def IsATACDistribution {M X : Type*} [Fintype M] [Fintype X]
    (D : Matrix M X ℝ) (s : X → ℝ) : Prop :=
  IsATACMatrix D ∧ IsSimplexVec s

/-- Definitional unfolding of `IsATACDistribution`. -/
lemma isATACDistribution_def {M X : Type*} [Fintype M] [Fintype X]
    (D : Matrix M X ℝ) (s : X → ℝ) :
    IsATACDistribution D s = (IsATACMatrix D ∧ IsSimplexVec s) := rfl

/-- Characterization of `IsATACDistribution`. -/
@[simp, grind =]
lemma isATACDistribution_iff {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} :
    IsATACDistribution D s ↔ IsATACMatrix D ∧ IsSimplexVec s := Iff.rfl

/-- Projection to `IsATACMatrix` from `IsATACDistribution`. -/
lemma IsATACDistribution.isATACMatrix {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hDs : IsATACDistribution D s) : IsATACMatrix D :=
  hDs.1

/-- Projection to `IsZeroOneMatrix` from `IsATACDistribution`. -/
lemma IsATACDistribution.isZeroOneMatrix {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hDs : IsATACDistribution D s) : IsZeroOneMatrix D :=
  hDs.1.isZeroOneMatrix

/-- Projection to `IsSimplexVec` from `IsATACDistribution`. -/
lemma IsATACDistribution.isSimplexVec {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hDs : IsATACDistribution D s) : IsSimplexVec s :=
  hDs.2

/-- Projection to `HasPairLocality` from `IsATACDistribution`. -/
lemma IsATACDistribution.hasPairLocality {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hDs : IsATACDistribution D s) : HasPairLocality D :=
  hDs.1.hasPairLocality

/-- Every ATAC data distribution has a nonempty type of data groups. -/
lemma IsATACDistribution.nonempty_groups {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hDs : IsATACDistribution D s) : Nonempty X :=
  hDs.isSimplexVec.nonempty

/-- Every ATAC data distribution has a nonempty type of machines. -/
lemma IsATACDistribution.nonempty_machines {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hDs : IsATACDistribution D s) : Nonempty M := by
  obtain ⟨j₀⟩ := hDs.nonempty_groups
  obtain ⟨i, -⟩ := hDs.hasPairLocality j₀ j₀
  exact ⟨i⟩

/-- Reindexing machines and data groups along equivalences preserves `IsATACDistribution`. -/
lemma IsATACDistribution.submatrix_equiv {M X M' X' : Type*} [Fintype M] [Fintype X]
    [Fintype M'] [Fintype X'] {D : Matrix M X ℝ} {s : X → ℝ}
    (hDs : IsATACDistribution D s) (eM : M' ≃ M) (eX : X' ≃ X) :
    IsATACDistribution (D.submatrix eM eX) (s ∘ eX) :=
  ⟨hDs.isATACMatrix.submatrix_equiv eM eX, hDs.isSimplexVec.comp_equiv eX⟩

/-- Every block–point incidence matrix `BlockIncidence.incidenceMatrix R blocks` is a `0`-`1`
matrix. -/
theorem isZeroOneMatrix_incidenceMatrix (R : Type*) [Zero R] [One R] {M X : Type*}
    (blocks : M → Finset X) : IsZeroOneMatrix (BlockIncidence.incidenceMatrix R blocks) := by
  intro i j
  by_cases h : j ∈ blocks i <;> simp [h]

/-- Pairwise locality for `BlockIncidence.incidenceMatrix R blocks` is equivalent to every pair of
points lying in at least one common block. -/
theorem hasPairLocality_incidenceMatrix_iff (R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    {M X : Type*} (blocks : M → Finset X) :
    HasPairLocality (BlockIncidence.incidenceMatrix R blocks) ↔
      ∀ p₁ p₂ : X, ∃ i : M, p₁ ∈ blocks i ∧ p₂ ∈ blocks i := by
  refine forall₂_congr fun p₁ p₂ ↦ exists_congr fun i ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hm; exact h1 (BlockIncidence.incidenceMatrix_apply_of_notMem R hm)
    · by_contra hm; exact h2 (BlockIncidence.incidenceMatrix_apply_of_notMem R hm)
  · rintro ⟨h1, h2⟩
    simp [h1, h2, one_ne_zero]

/-- `BlockIncidence.incidenceMatrix ℝ blocks` is an ATAC matrix if and only if every pair of
points belongs to at least one common block. -/
theorem isATACMatrix_incidenceMatrix_iff {M X : Type*} [Fintype M] (blocks : M → Finset X) :
    IsATACMatrix (BlockIncidence.incidenceMatrix ℝ blocks) ↔
      ∀ p₁ p₂ : X, ∃ i : M, p₁ ∈ blocks i ∧ p₂ ∈ blocks i := by
  rw [isATACMatrix_iff_hasPairLocality, hasPairLocality_incidenceMatrix_iff]
  exact and_iff_right (isZeroOneMatrix_incidenceMatrix ℝ blocks)

/-! ### Machine load fractions, storage limit, and minimal storage limit -/

/-- Machine data-fraction vector `f = D *ᵥ s` giving the total data fraction on each machine. -/
def machineFraction {M X : Type*} [Fintype X] (D : Matrix M X ℝ) (s : X → ℝ) : M → ℝ :=
  D *ᵥ s

/-- Definitional unfolding of `machineFraction`. -/
lemma machineFraction_def {M X : Type*} [Fintype X] (D : Matrix M X ℝ) (s : X → ℝ) :
    machineFraction D s = D *ᵥ s := rfl

/-- Entrywise expansion of `machineFraction` as a sum over data groups. -/
@[simp, grind =]
lemma machineFraction_apply {M X : Type*} [Fintype X] (D : Matrix M X ℝ) (s : X → ℝ) (i : M) :
    machineFraction D s i = ∑ j : X, D i j * s j := rfl

/-- Under a `0`-`1` matrix and simplex weights, every machine's data fraction is nonnegative. -/
lemma machineFraction_nonneg {M X : Type*} [Fintype X] {D : Matrix M X ℝ} {s : X → ℝ}
    (hD : IsZeroOneMatrix D) (hs : IsSimplexVec s) (i : M) :
    0 ≤ machineFraction D s i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hD.nonneg i j) (hs.nonneg j)

/-- Under a `0`-`1` matrix and simplex weights, every machine's data fraction is at most `1`. -/
lemma machineFraction_le_one {M X : Type*} [Fintype X] {D : Matrix M X ℝ} {s : X → ℝ}
    (hD : IsZeroOneMatrix D) (hs : IsSimplexVec s) (i : M) :
    machineFraction D s i ≤ 1 := by
  calc ∑ j : X, D i j * s j ≤ ∑ j : X, 1 * s j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hD.le_one i j) (hs.nonneg j)
    _ = 1 := by simp [hs.sum_eq_one]

/-- Reindexing machines and data groups along equivalences transports `machineFraction`. -/
lemma machineFraction_submatrix_equiv {M X M' X' : Type*} [Fintype X] [Fintype X']
    (D : Matrix M X ℝ) (s : X → ℝ) (eM : M' ≃ M) (eX : X' ≃ X) (i : M') :
    machineFraction (D.submatrix eM eX) (s ∘ eX) i = machineFraction D s (eM i) := by
  simp only [machineFraction_apply, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp eX fun j ↦ D (eM i) j * s j

/-- For `BlockIncidence.incidenceMatrix ℝ blocks`, machine `i` holds the sum of weights of points
in `blocks i`. -/
theorem machineFraction_incidenceMatrix {M X : Type*} [Fintype X] (blocks : M → Finset X)
    (s : X → ℝ) (i : M) :
    machineFraction (BlockIncidence.incidenceMatrix ℝ blocks) s i = ∑ x ∈ blocks i, s x := by
  classical
  simp only [machineFraction_apply, BlockIncidence.incidenceMatrix_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite, Finset.filter_univ_mem, Finset.sum_const_zero, add_zero]

/-- Under uniform weights on `X`, machine `i` of `BlockIncidence.incidenceMatrix ℝ blocks` holds
fraction `#(blocks i) / |X|`. -/
theorem machineFraction_incidenceMatrix_uniformWeights {M X : Type*} [Fintype X]
    (blocks : M → Finset X) (i : M) :
    machineFraction (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) i =
      ((blocks i).card : ℝ) / (Fintype.card X : ℝ) := by
  rw [machineFraction_incidenceMatrix]
  simp [uniformWeights, div_eq_mul_inv]

/-- Data storage limit `L(D, s)`, defined as the maximum machine load fraction across `M` (and `0`
when `M` is empty). -/
noncomputable def storageLimit {M X : Type*} [Fintype M] [Fintype X]
    (D : Matrix M X ℝ) (s : X → ℝ) : ℝ :=
  if h : (Finset.univ : Finset M).Nonempty then
    (Finset.univ.image (machineFraction D s)).max' (h.image _)
  else 0

/-- Definitional unfolding of `storageLimit`. -/
lemma storageLimit_def {M X : Type*} [Fintype M] [Fintype X]
    (D : Matrix M X ℝ) (s : X → ℝ) :
    storageLimit D s =
      if h : (Finset.univ : Finset M).Nonempty then
        (Finset.univ.image (machineFraction D s)).max' (h.image _)
      else 0 := rfl

/-- On an empty machine set, `storageLimit` equals `0`. -/
@[simp]
lemma storageLimit_of_isEmpty {M X : Type*} [Fintype M] [Fintype X] [IsEmpty M]
    (D : Matrix M X ℝ) (s : X → ℝ) : storageLimit D s = 0 := by
  rw [storageLimit_def]
  split_ifs with h
  · obtain ⟨i, -⟩ := h
    exact (IsEmpty.false i).elim
  · rfl

/-- On a nonempty machine set, `storageLimit` equals `Finset.max'` of the image of
`machineFraction`. -/
lemma storageLimit_eq_max'_image {M X : Type*} [Fintype M] [Fintype X] [Nonempty M]
    (D : Matrix M X ℝ) (s : X → ℝ) :
    storageLimit D s =
      (Finset.univ.image (machineFraction D s)).max' (Finset.univ_nonempty.image _) := by
  rw [storageLimit_def]
  split_ifs with h
  · rfl
  · exact (h Finset.univ_nonempty).elim

/-- Every machine's data fraction is bounded above by `storageLimit D s`. -/
theorem machineFraction_le_storageLimit {M X : Type*} [Fintype M] [Fintype X]
    (D : Matrix M X ℝ) (s : X → ℝ) (i : M) :
    machineFraction D s i ≤ storageLimit D s := by
  have : Nonempty M := ⟨i⟩
  rw [storageLimit_eq_max'_image]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- On a nonempty machine set, `storageLimit D s ≤ c` holds iff every machine's fraction is at
most `c`. -/
@[simp, grind =]
theorem storageLimit_le_iff {M X : Type*} [Fintype M] [Fintype X] [Nonempty M]
    {D : Matrix M X ℝ} {s : X → ℝ} {c : ℝ} :
    storageLimit D s ≤ c ↔ ∀ i : M, machineFraction D s i ≤ c := by
  rw [storageLimit_eq_max'_image, Finset.max'_le_iff]
  simp

/-- On a nonempty machine set, some machine attains `storageLimit D s`. -/
theorem exists_machineFraction_eq_storageLimit {M X : Type*} [Fintype M] [Fintype X] [Nonempty M]
    (D : Matrix M X ℝ) (s : X → ℝ) :
    ∃ i : M, machineFraction D s i = storageLimit D s := by
  rw [storageLimit_eq_max'_image]
  have hmem := Finset.max'_mem (Finset.univ.image (machineFraction D s))
    (Finset.univ_nonempty.image _)
  simpa using hmem

/-- On a nonempty machine set, `storageLimit D s` agrees with
`sSup (Set.range (machineFraction D s))`. -/
theorem storageLimit_eq_sSup_range {M X : Type*} [Fintype M] [Fintype X] [Nonempty M]
    (D : Matrix M X ℝ) (s : X → ℝ) :
    storageLimit D s = sSup (Set.range (machineFraction D s)) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_machineFraction_eq_storageLimit D s
    rw [← hi]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact machineFraction_le_storageLimit D s i

/-- If every machine on a nonempty cluster has constant load fraction `c`, then `storageLimit`
equals `c`. -/
theorem storageLimit_eq_of_const {M X : Type*} [Fintype M] [Fintype X] [Nonempty M]
    {D : Matrix M X ℝ} {s : X → ℝ} {c : ℝ}
    (hconst : ∀ i : M, machineFraction D s i = c) :
    storageLimit D s = c := by
  obtain ⟨i₀⟩ := ‹Nonempty M›
  apply le_antisymm
  · exact storageLimit_le_iff.mpr fun i ↦ (hconst i).le
  · exact (hconst i₀).symm.trans_le (machineFraction_le_storageLimit D s i₀)

/-- Under a `0`-`1` matrix and simplex weights, `storageLimit D s` is nonnegative. -/
theorem storageLimit_nonneg {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hD : IsZeroOneMatrix D) (hs : IsSimplexVec s) :
    0 ≤ storageLimit D s := by
  by_cases hM : Nonempty M
  · obtain ⟨i⟩ := hM
    exact (machineFraction_nonneg hD hs i).trans (machineFraction_le_storageLimit D s i)
  · rw [not_nonempty_iff] at hM
    simp

/-- Under a `0`-`1` matrix and simplex weights, `storageLimit D s` is at most `1`. -/
theorem storageLimit_le_one {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} (hD : IsZeroOneMatrix D) (hs : IsSimplexVec s) :
    storageLimit D s ≤ 1 := by
  by_cases hM : Nonempty M
  · exact storageLimit_le_iff.mpr fun i ↦ machineFraction_le_one hD hs i
  · rw [not_nonempty_iff] at hM
    simp

/-- `storageLimit` is invariant under equivalences of the machine and data-group index types. -/
theorem storageLimit_submatrix_equiv {M X M' X' : Type*} [Fintype M] [Fintype X]
    [Fintype M'] [Fintype X'] (D : Matrix M X ℝ) (s : X → ℝ) (eM : M' ≃ M) (eX : X' ≃ X) :
    storageLimit (D.submatrix eM eX) (s ∘ eX) = storageLimit D s := by
  by_cases hM : Nonempty M
  · have : Nonempty M' := ⟨eM.symm hM.some⟩
    apply le_antisymm
    · rw [storageLimit_le_iff]
      intro i
      rw [machineFraction_submatrix_equiv]
      exact machineFraction_le_storageLimit D s (eM i)
    · rw [storageLimit_le_iff]
      intro i
      have h := machineFraction_le_storageLimit (D.submatrix eM eX) (s ∘ eX) (eM.symm i)
      rw [machineFraction_submatrix_equiv, eM.apply_symm_apply] at h
      exact h
  · rw [not_nonempty_iff] at hM
    have : IsEmpty M' := eM.isEmpty
    simp

/-- Set of data storage limits achievable by ATAC data distributions on `m` machines across all
finite group counts `x : ℕ`. -/
def storageLimitSet (m : ℕ) : Set ℝ :=
  {L : ℝ | ∃ (x : ℕ) (D : Matrix (Fin m) (Fin x) ℝ) (s : Fin x → ℝ),
    IsATACDistribution D s ∧ storageLimit D s = L}

/-- Definitional unfolding of `storageLimitSet`. -/
lemma storageLimitSet_def (m : ℕ) :
    storageLimitSet m = {L : ℝ | ∃ (x : ℕ) (D : Matrix (Fin m) (Fin x) ℝ) (s : Fin x → ℝ),
      IsATACDistribution D s ∧ storageLimit D s = L} := rfl

/-- Membership characterization for `storageLimitSet`. -/
@[simp, grind =]
lemma mem_storageLimitSet_iff {m : ℕ} {L : ℝ} :
    L ∈ storageLimitSet m ↔
      ∃ (x : ℕ) (D : Matrix (Fin m) (Fin x) ℝ) (s : Fin x → ℝ),
        IsATACDistribution D s ∧ storageLimit D s = L := Iff.rfl

/-- Any ATAC distribution `(D, s)` on arbitrary finite types `M, X` with `Fintype.card M = m`
achieves an element of `storageLimitSet m`. -/
theorem storageLimit_mem_storageLimitSet {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} {m : ℕ} (hm : Fintype.card M = m)
    (hDs : IsATACDistribution D s) :
    storageLimit D s ∈ storageLimitSet m := by
  let eM : Fin m ≃ M := (Fintype.equivFinOfCardEq hm).symm
  let eX : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  exact ⟨Fintype.card X, D.submatrix eM eX, s ∘ eX, hDs.submatrix_equiv eM eX,
    storageLimit_submatrix_equiv D s eM eX⟩

/-- Replicating a single data group across all `m > 0` machines shows `1 ∈ storageLimitSet m`. -/
theorem one_mem_storageLimitSet {m : ℕ} (hm : 0 < m) : (1 : ℝ) ∈ storageLimitSet m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine ⟨1, Matrix.of (fun _ _ ↦ 1), fun _ ↦ 1, ?_, ?_⟩
  · refine ⟨isATACMatrix_iff_hasPairLocality.mpr ⟨fun _ _ ↦ Or.inr rfl, ?_⟩, ?_⟩
    · exact fun _ _ ↦ ⟨⟨0, hm⟩, one_ne_zero, one_ne_zero⟩
    · exact ⟨fun _ ↦ zero_le_one, by simp⟩
  · exact storageLimit_eq_of_const fun _ ↦ by simp

/-- For `0 < m`, `storageLimitSet m` is nonempty. -/
theorem storageLimitSet_nonempty {m : ℕ} (hm : 0 < m) : (storageLimitSet m).Nonempty :=
  ⟨1, one_mem_storageLimitSet hm⟩

/-- For every `m : ℕ`, `storageLimitSet m` is bounded below by `0`. -/
theorem bddBelow_storageLimitSet (m : ℕ) : BddBelow (storageLimitSet m) := by
  refine ⟨0, ?_⟩
  rintro L ⟨x, D, s, hDs, rfl⟩
  exact storageLimit_nonneg hDs.isZeroOneMatrix hDs.isSimplexVec

/-- Minimal achievable ATAC data storage limit `L_min(m)` on `m` machines. -/
noncomputable def minStorageLimit (m : ℕ) : ℝ :=
  sInf (storageLimitSet m)

/-- Definitional unfolding of `minStorageLimit`. -/
lemma minStorageLimit_def (m : ℕ) : minStorageLimit m = sInf (storageLimitSet m) := rfl

/-- `minStorageLimit m` is nonnegative for every `m : ℕ`. -/
theorem minStorageLimit_nonneg (m : ℕ) : 0 ≤ minStorageLimit m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : storageLimitSet 0 = ∅ := by
      ext L
      simp only [mem_storageLimitSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, D, s, hDs, -⟩
      exact Fin.elim0 hDs.nonempty_machines.some
    simp [minStorageLimit_def, hemp]
  · refine le_csInf (storageLimitSet_nonempty hm) ?_
    rintro L ⟨x, D, s, hDs, rfl⟩
    exact storageLimit_nonneg hDs.isZeroOneMatrix hDs.isSimplexVec

/-- Every ATAC distribution on a cluster `M` of cardinality `m` has storage limit at least
`minStorageLimit m`. -/
theorem minStorageLimit_le_storageLimit {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} {m : ℕ} (hm : Fintype.card M = m)
    (hDs : IsATACDistribution D s) :
    minStorageLimit m ≤ storageLimit D s :=
  csInf_le (bddBelow_storageLimitSet m) (storageLimit_mem_storageLimitSet hm hDs)

/-- Characterization of lower bounds on `minStorageLimit m` for `0 < m`. -/
theorem le_minStorageLimit_iff {m : ℕ} (hm : 0 < m) {c : ℝ} :
    c ≤ minStorageLimit m ↔
      ∀ (x : ℕ) (D : Matrix (Fin m) (Fin x) ℝ) (s : Fin x → ℝ),
        IsATACDistribution D s → c ≤ storageLimit D s := by
  rw [minStorageLimit_def, le_csInf_iff (bddBelow_storageLimitSet m) (storageLimitSet_nonempty hm)]
  constructor
  · intro h x D s hDs
    exact h (storageLimit D s) ⟨x, D, s, hDs, rfl⟩
  · rintro h L ⟨x, D, s, hDs, rfl⟩
    exact h x D s hDs

/-- General finite-carrier lower bound transfer from `c ≤ minStorageLimit m`. -/
theorem le_storageLimit_of_le_minStorageLimit {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} {m : ℕ} {c : ℝ}
    (hc : c ≤ minStorageLimit m) (hm : Fintype.card M = m) (hDs : IsATACDistribution D s) :
    c ≤ storageLimit D s :=
  hc.trans (minStorageLimit_le_storageLimit hm hDs)

/-- For `0 < m`, `minStorageLimit m ≤ 1`. -/
theorem minStorageLimit_le_one {m : ℕ} (hm : 0 < m) : minStorageLimit m ≤ 1 :=
  csInf_le (bddBelow_storageLimitSet m) (one_mem_storageLimitSet hm)

/-- Optimality criterion: if an ATAC distribution on `m` machines has `storageLimit D s ≤ c` while
`c ≤ minStorageLimit m`, then both `storageLimit D s` and `minStorageLimit m` equal `c`. -/
theorem storageLimit_eq_minStorageLimit_of_le {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} {m : ℕ} {c : ℝ}
    (hm : Fintype.card M = m) (hDs : IsATACDistribution D s)
    (hDc : storageLimit D s ≤ c) (hcm : c ≤ minStorageLimit m) :
    storageLimit D s = minStorageLimit m ∧ minStorageLimit m = c := by
  have hle := minStorageLimit_le_storageLimit hm hDs
  exact ⟨by linarith, by linarith⟩

/-! ### Auxiliary lower-bound function and general `⌊√m⌋` storage limit lower bound -/

/-- Auxiliary lower-bound function `f_m(b) = min ((b + 1) / m, 1 / b)` on `ℕ`. -/
noncomputable def lowerBoundTerm (m b : ℕ) : ℝ :=
  min (((b : ℝ) + 1) / (m : ℝ)) (1 / (b : ℝ))

/-- Definitional unfolding of `lowerBoundTerm`. -/
lemma lowerBoundTerm_def (m b : ℕ) :
    lowerBoundTerm m b = min (((b : ℝ) + 1) / (m : ℝ)) (1 / (b : ℝ)) := rfl

/-- `lowerBoundTerm m b` is nonnegative for all `m, b : ℕ`. -/
lemma lowerBoundTerm_nonneg (m b : ℕ) : 0 ≤ lowerBoundTerm m b :=
  le_min (by positivity) (by positivity)

/-- Real-argument auxiliary function `min ((b + 1) / m, 1 / b)` used in the four-range analysis of
the maximization at `⌊√m⌋`. -/
private noncomputable def realLowerBoundTerm (m : ℕ) (b : ℝ) : ℝ :=
  min ((b + 1) / (m : ℝ)) (1 / b)

/-- Pointwise bound on any ATAC data distribution `(D, s)` on `m` machines: for every `b ≥ 1`,
`lowerBoundTerm m b ≤ storageLimit D s`. -/
theorem lowerBoundTerm_le_storageLimit {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} {m b : ℕ}
    (hm : Fintype.card M = m) (hDs : IsATACDistribution D s) (hb1 : 1 ≤ b) :
    lowerBoundTerm m b ≤ storageLimit D s := by
  classical
  have hM : Nonempty M := hDs.nonempty_machines
  have hm_pos : 0 < m := hm ▸ Fintype.card_pos
  let colMachines : X → Finset M := fun j ↦ Finset.univ.filter (fun i ↦ D i j = 1)
  have hcol_sum : ∀ j : X, ∑ i : M, D i j = ((colMachines j).card : ℝ) := by
    intro j
    have hcongr : ∀ i : M, D i j = if i ∈ colMachines j then (1 : ℝ) else 0 := by
      intro i
      rcases hDs.isZeroOneMatrix i j with h0 | h1
      · simp [colMachines, h0]
      · simp [colMachines, h1]
    simp_rw [hcongr, Finset.sum_boole, Finset.filter_univ_mem]
  by_cases hcase : ∃ j₀ : X, (colMachines j₀).card ≤ b
  · obtain ⟨j₀, hj₀⟩ := hcase
    let S : Finset M := colMachines j₀
    have hcover : ∀ j : X, (1 : ℝ) ≤ ∑ i ∈ S, D i j := by
      intro j
      obtain ⟨i₀, hi₀1, hi₀2⟩ := hDs.isATACMatrix.exists_eq_one_and_eq_one j₀ j
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀1⟩
      calc (1 : ℝ) = D i₀ j := hi₀2.symm
        _ ≤ ∑ i ∈ S, D i j :=
          Finset.single_le_sum (fun i _ ↦ hDs.isZeroOneMatrix.nonneg i j) hi₀S
    have hsum1 : (1 : ℝ) ≤ ∑ i ∈ S, machineFraction D s i := by
      calc (1 : ℝ) = ∑ j : X, 1 * s j := by simp [hDs.isSimplexVec.sum_eq_one]
        _ ≤ ∑ j : X, (∑ i ∈ S, D i j) * s j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hcover j) (hDs.isSimplexVec.nonneg j)
        _ = ∑ j : X, ∑ i ∈ S, D i j * s j := by simp_rw [Finset.sum_mul]
        _ = ∑ i ∈ S, machineFraction D s i := Finset.sum_comm
    have hsum2 : ∑ i ∈ S, machineFraction D s i ≤ (b : ℝ) * storageLimit D s := by
      calc ∑ i ∈ S, machineFraction D s i
          ≤ ∑ _i ∈ S, storageLimit D s :=
            Finset.sum_le_sum fun i _ ↦ machineFraction_le_storageLimit D s i
        _ = (S.card : ℝ) * storageLimit D s := by simp
        _ ≤ (b : ℝ) * storageLimit D s :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj₀)
            (storageLimit_nonneg hDs.isZeroOneMatrix hDs.isSimplexVec)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
    have hdiv : 1 / (b : ℝ) ≤ storageLimit D s :=
      (div_le_iff₀ hb_pos).mpr (by linarith)
    exact (min_le_right _ _).trans hdiv
  · push Not at hcase
    have hsum1 : ((b : ℝ) + 1) ≤ ∑ i : M, machineFraction D s i := by
      calc ((b : ℝ) + 1) = ∑ j : X, ((b : ℝ) + 1) * s j := by
            rw [← Finset.mul_sum, hDs.isSimplexVec.sum_eq_one, mul_one]
        _ ≤ ∑ j : X, (∑ i : M, D i j) * s j := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
            (hDs.isSimplexVec.nonneg j)
          rw [hcol_sum j]
          exact_mod_cast Nat.succ_le_of_lt (hcase j)
        _ = ∑ j : X, ∑ i : M, D i j * s j := by simp_rw [Finset.sum_mul]
        _ = ∑ i : M, machineFraction D s i := Finset.sum_comm
    have hsum2 : ∑ i : M, machineFraction D s i ≤ (m : ℝ) * storageLimit D s := by
      calc ∑ i : M, machineFraction D s i
          ≤ ∑ _i : M, storageLimit D s :=
            Finset.sum_le_sum fun i _ ↦ machineFraction_le_storageLimit D s i
        _ = (m : ℝ) * storageLimit D s := by simp [hm]
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hdiv : ((b : ℝ) + 1) / (m : ℝ) ≤ storageLimit D s :=
      (div_le_iff₀ hm_real).mpr (by linarith)
    exact (min_le_left _ _).trans hdiv

/-- For `0 < m`, the maximum of `lowerBoundTerm m b` over `b ∈ [1, m]` bounds `minStorageLimit m`
from below. -/
theorem max_lowerBoundTerm_le_minStorageLimit {m : ℕ} (hm : 0 < m) :
    ((Finset.Icc 1 m).image (lowerBoundTerm m)).max'
      ((Finset.nonempty_Icc.mpr hm).image _) ≤ minStorageLimit m := by
  rw [Finset.max'_le_iff]
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  rw [le_minStorageLimit_iff hm]
  intro x D s hDs
  exact lowerBoundTerm_le_storageLimit (Fintype.card_fin m) hDs (Finset.mem_Icc.mp hb).1

/-- Pointwise form of the discrete lower bound: for `0 < m` and `1 ≤ b ≤ m`,
`lowerBoundTerm m b ≤ minStorageLimit m`. -/
theorem lowerBoundTerm_le_minStorageLimit {m b : ℕ} (hm : 0 < m) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    lowerBoundTerm m b ≤ minStorageLimit m := by
  have hmem : lowerBoundTerm m b ∈ (Finset.Icc 1 m).image (lowerBoundTerm m) :=
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hb1, hbm⟩)
  exact (Finset.le_max' _ _ hmem).trans (max_lowerBoundTerm_le_minStorageLimit hm)

/-- For `0 < m`, `Nat.sqrt m` lies in `Finset.Icc 1 m`. -/
private lemma natSqrt_mem_Icc {m : ℕ} (hm : 0 < m) : Nat.sqrt m ∈ Finset.Icc 1 m :=
  Finset.mem_Icc.mpr ⟨Nat.sqrt_pos.mpr hm, Nat.sqrt_le_self m⟩

/-- Four-range comparison for `realLowerBoundTerm`:
1. at `b = √m`, `realLowerBoundTerm m √m = 1 / √m`;
2. on `b ≤ √m - 1`, `realLowerBoundTerm m b ≤ 1 / √m`;
3. on `√m - 1 < b < √m`, `1 / √m < realLowerBoundTerm m b`;
4. on `√m ≤ b`, `realLowerBoundTerm m b ≤ 1 / √m`. -/
private lemma realLowerBoundTerm_ranges {m : ℕ} (hm : 0 < m) :
    let r := Real.sqrt (m : ℝ)
    realLowerBoundTerm m r = 1 / r ∧
      (∀ b : ℝ, b ≤ r - 1 → realLowerBoundTerm m b ≤ 1 / r) ∧
      (∀ b : ℝ, r - 1 < b → b < r → 1 / r < realLowerBoundTerm m b) ∧
      (∀ b : ℝ, r ≤ b → realLowerBoundTerm m b ≤ 1 / r) := by
  intro r
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hm_real
  have hr_sq : r * r = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hdiv_r : r / (m : ℝ) = 1 / r := by
    rw [div_eq_div_iff hm_real.ne' hr_pos.ne']
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [realLowerBoundTerm]
    refine min_eq_right ?_
    rw [← hdiv_r]
    exact div_le_div_of_nonneg_right (by linarith) hm_real.le
  · intro b hb
    refine (min_le_left _ _).trans ?_
    rw [← hdiv_r]
    exact div_le_div_of_nonneg_right (by linarith) hm_real.le
  · intro b hb1 hb2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hr1 : 1 ≤ r := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hm1
    have hb_pos : 0 < b := by linarith
    refine lt_min ?_ (one_div_lt_one_div_of_lt hb_pos hb2)
    rw [← hdiv_r]
    exact div_lt_div_of_pos_right (by linarith) hm_real
  · intro b hb
    exact (min_le_right _ _).trans (one_div_le_one_div_of_le hr_pos hb)

/-- Pointwise maximization of `lowerBoundTerm m` at `Nat.sqrt m` across all `b ≥ 1`. -/
theorem lowerBoundTerm_le_lowerBoundTerm_sqrt_of_one_le {m b : ℕ} (hm : 0 < m) (hb1 : 1 ≤ b) :
    lowerBoundTerm m b ≤ lowerBoundTerm m (Nat.sqrt m) := by
  have hreal : ∀ k : ℕ, lowerBoundTerm m k = realLowerBoundTerm m (k : ℝ) := fun _ ↦ rfl
  rw [hreal b, hreal (Nat.sqrt m)]
  obtain ⟨h_eq, h_low, h_mid, h_high⟩ := realLowerBoundTerm_ranges hm
  set r := Real.sqrt (m : ℝ)
  set s := Nat.sqrt m
  have hs_nat : s ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
  have hlt_nat : m < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
  have hs_le : (s : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by exact_mod_cast hs_nat)
  have hr_lt : r < (s : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg m) (by exact_mod_cast hlt_nat)
  rcases eq_or_lt_of_le hs_le with hsr | hsr
  · rw [hsr, h_eq]
    rcases le_or_gt b (s - 1) with hbs | hbs
    · refine h_low (b : ℝ) ?_
      rw [← hsr]
      have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr hm
      exact_mod_cast hbs
    · refine h_high (b : ℝ) ?_
      rw [← hsr]
      exact_mod_cast (by omega : s ≤ b)
  · have hmid_s : 1 / r < realLowerBoundTerm m (s : ℝ) := h_mid (s : ℝ) (by linarith) hsr
    rcases lt_trichotomy b s with hbs | rfl | hbs
    · have hb_le : (b : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hbs
      exact (h_low (b : ℝ) (by linarith)).trans hmid_s.le
    · exact le_rfl
    · have hs_succ : (s : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hbs
      exact (h_high (b : ℝ) (by linarith)).trans hmid_s.le

/-- For `0 < m`, the maximum of `lowerBoundTerm m b` over `b ∈ [1, m]` is attained at
`Nat.sqrt m`. -/
theorem max_lowerBoundTerm_eq_natSqrt {m : ℕ} (hm : 0 < m) :
    ((Finset.Icc 1 m).image (lowerBoundTerm m)).max'
      ((Finset.nonempty_Icc.mpr hm).image _) = lowerBoundTerm m (Nat.sqrt m) := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact lowerBoundTerm_le_lowerBoundTerm_sqrt_of_one_le hm (Finset.mem_Icc.mp hb).1
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (natSqrt_mem_Icc hm))

/-- Floor-square-root form of the maximization of `lowerBoundTerm m b` over `b ∈ [1, m]`: for
`0 < m`, the maximum equals `lowerBoundTerm m ⌊Real.sqrt m⌋₊`. -/
theorem max_lowerBoundTerm_eq_floor_sqrt {m : ℕ} (hm : 0 < m) :
    ((Finset.Icc 1 m).image (lowerBoundTerm m)).max'
      ((Finset.nonempty_Icc.mpr hm).image _) = lowerBoundTerm m ⌊Real.sqrt (m : ℝ)⌋₊ := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact max_lowerBoundTerm_eq_natSqrt hm

/-- Pointwise maximality on `Finset.Icc 1 m`: for `0 < m` and `1 ≤ b ≤ m`,
`lowerBoundTerm m b ≤ lowerBoundTerm m (Nat.sqrt m)`. -/
theorem lowerBoundTerm_le_lowerBoundTerm_sqrt {m b : ℕ} (hm : 0 < m) (hb1 : 1 ≤ b)
    (hbm : b ≤ m) : lowerBoundTerm m b ≤ lowerBoundTerm m (Nat.sqrt m) := by
  rw [← max_lowerBoundTerm_eq_natSqrt hm]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hb1, hbm⟩))

/-- `Nat.sqrt` form of the general storage-limit lower bound: for `0 < m`,
`lowerBoundTerm m (Nat.sqrt m) ≤ minStorageLimit m`. -/
theorem lowerBoundTerm_sqrt_le_minStorageLimit {m : ℕ} (hm : 0 < m) :
    lowerBoundTerm m (Nat.sqrt m) ≤ minStorageLimit m := by
  rw [← max_lowerBoundTerm_eq_natSqrt hm]
  exact max_lowerBoundTerm_le_minStorageLimit hm

/-- Floor-square-root lower bound on the minimal ATAC data storage limit:
for every positive machine count `m`,
`min ((⌊√m⌋₊ + 1) / m, 1 / ⌊√m⌋₊) ≤ minStorageLimit m`. -/
theorem lowerBound_le_minStorageLimit {m : ℕ} (hm : 0 < m) :
    min (((⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) + 1) / (m : ℝ))
      (1 / (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ)) ≤ minStorageLimit m := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact lowerBoundTerm_sqrt_le_minStorageLimit hm

/-- Direct `Nat.sqrt` lower bound on `storageLimit D s` for any ATAC distribution on `m`
machines. -/
theorem lowerBoundTerm_sqrt_le_storageLimit {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} {m : ℕ} (hm : Fintype.card M = m)
    (hDs : IsATACDistribution D s) :
    lowerBoundTerm m (Nat.sqrt m) ≤ storageLimit D s := by
  have : Nonempty M := hDs.nonempty_machines
  have hm_pos : 0 < m := hm ▸ Fintype.card_pos
  exact (lowerBoundTerm_sqrt_le_minStorageLimit hm_pos).trans
    (minStorageLimit_le_storageLimit hm hDs)

/-- Direct floor-square-root lower bound on `storageLimit D s` for any ATAC distribution on `m`
machines. -/
theorem lowerBound_le_storageLimit {M X : Type*} [Fintype M] [Fintype X]
    {D : Matrix M X ℝ} {s : X → ℝ} {m : ℕ} (hm : Fintype.card M = m)
    (hDs : IsATACDistribution D s) :
    min (((⌊Real.sqrt (m : ℝ)⌋₊ : ℝ) + 1) / (m : ℝ))
      (1 / (⌊Real.sqrt (m : ℝ)⌋₊ : ℝ)) ≤ storageLimit D s := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact lowerBoundTerm_sqrt_le_storageLimit hm hDs

/-- Explicit regime split for `lowerBoundTerm m (Nat.sqrt m)` when `0 < m`: it equals `1 / ⌊√m⌋`
on `m ≤ s(s + 1)` and `(s + 1) / m` on `s(s + 1) < m`, where `s = Nat.sqrt m`. -/
theorem lowerBoundTerm_sqrt_eq_if {m : ℕ} (hm : 0 < m) :
    lowerBoundTerm m (Nat.sqrt m) =
      if m ≤ Nat.sqrt m * (Nat.sqrt m + 1) then 1 / (Nat.sqrt m : ℝ)
      else ((Nat.sqrt m : ℝ) + 1) / (m : ℝ) := by
  set s := Nat.sqrt m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hm)
  rw [lowerBoundTerm_def]
  split_ifs with h
  · refine min_eq_right ?_
    rw [div_le_div_iff₀ hs_pos hm_pos]
    have hcast : (m : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast h
    linarith
  · refine min_eq_left ?_
    rw [div_le_div_iff₀ hm_pos hs_pos]
    have hcast : (s : ℝ) * ((s : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast le_of_not_ge h
    linarith

/-- Multiplicative bound characterization `Nat.sqrt m = s ↔ s * s ≤ m ∧ m < (s + 1) * (s + 1)`. -/
private lemma natSqrt_eq_iff (m s : ℕ) :
    Nat.sqrt m = s ↔ s * s ≤ m ∧ m < (s + 1) * (s + 1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.sqrt_le m, Nat.lt_succ_sqrt m⟩
  · rintro ⟨h1, h2⟩
    have hle : s ≤ Nat.sqrt m := Nat.le_sqrt.mpr h1
    have hlt : Nat.sqrt m < s + 1 := Nat.sqrt_lt.mpr h2
    omega

/-- On `1` machine, the minimal ATAC data storage limit is `1`. -/
@[simp]
theorem minStorageLimit_one : minStorageLimit 1 = 1 := by
  apply le_antisymm (minStorageLimit_le_one zero_lt_one)
  have h := lowerBoundTerm_sqrt_le_minStorageLimit zero_lt_one
  have hs : Nat.sqrt 1 = 1 := (natSqrt_eq_iff 1 1).mpr (by omega)
  rw [hs, lowerBoundTerm_def] at h
  norm_num at h
  exact h

/-- If `m = 1`, then `minStorageLimit m = 1`. -/
theorem minStorageLimit_eq_one_of_eq_one {m : ℕ} (hm : m = 1) : minStorageLimit m = 1 := by
  subst hm; exact minStorageLimit_one

/-- On `2` machines, the minimal ATAC data storage limit is `1`. -/
@[simp]
theorem minStorageLimit_two : minStorageLimit 2 = 1 := by
  apply le_antisymm (minStorageLimit_le_one (by omega))
  have h := lowerBoundTerm_sqrt_le_minStorageLimit (m := 2) (by omega)
  have hs : Nat.sqrt 2 = 1 := (natSqrt_eq_iff 2 1).mpr (by omega)
  rw [hs, lowerBoundTerm_def] at h
  norm_num at h
  exact h

/-! ### Three-machine optimal distribution (`24` items in `3` groups) and `1 ≤ m ≤ 64` curve -/

/-- Block family on `Fin 3` in which each of the `3` machines stores `2` of the `3` data groups. -/
def fig1Blocks : Fin 3 → Finset (Fin 3) :=
  ![{0, 1}, {0, 2}, {1, 2}]

/-- Explicit `3 × 3` `0`-`1` ATAC incidence matrix in which each machine holds two of the three
data groups. -/
def fig1Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- Definitional unfolding of `fig1Matrix`. -/
lemma fig1Matrix_def :
    fig1Matrix = Matrix.of ![![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] := rfl

/-- Uniform `1 / 3` group weights for the three-group ATAC data distribution. -/
noncomputable def fig1Weights : Fin 3 → ℝ :=
  fun _ ↦ 1 / 3

/-- Definitional unfolding of `fig1Weights`. -/
lemma fig1Weights_def : fig1Weights = fun _ ↦ (1 : ℝ) / 3 := rfl

/-- Coordinate evaluation of `fig1Weights`. -/
@[simp, grind =]
lemma fig1Weights_apply (j : Fin 3) : fig1Weights j = 1 / 3 := rfl

/-- `fig1Matrix` agrees with `BlockIncidence.incidenceMatrix ℝ fig1Blocks`. -/
theorem incidenceMatrix_fig1Blocks :
    BlockIncidence.incidenceMatrix ℝ fig1Blocks = fig1Matrix := by
  classical
  ext i j
  rw [BlockIncidence.incidenceMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [fig1Blocks, fig1Matrix]

/-- `(fig1Matrix, fig1Weights)` is a valid ATAC data distribution on `3` machines and `3` groups. -/
theorem isATACDistribution_fig1 : IsATACDistribution fig1Matrix fig1Weights := by
  rw [← incidenceMatrix_fig1Blocks]
  refine ⟨(isATACMatrix_incidenceMatrix_iff fig1Blocks).mpr ?_, ?_⟩
  · decide
  · refine ⟨fun _ ↦ by norm_num, ?_⟩
    norm_num [Fin.sum_univ_three]

/-- Every machine in `(fig1Matrix, fig1Weights)` receives fraction `2 / 3` of the data. -/
theorem machineFraction_fig1 (i : Fin 3) :
    machineFraction fig1Matrix fig1Weights i = 2 / 3 := by
  fin_cases i <;> simp [machineFraction_apply, Fin.sum_univ_three, fig1Matrix] <;> norm_num

/-- The data storage limit of `(fig1Matrix, fig1Weights)` is `2 / 3`. -/
@[simp]
theorem storageLimit_fig1 : storageLimit fig1Matrix fig1Weights = 2 / 3 :=
  storageLimit_eq_of_const machineFraction_fig1

/-- The minimal ATAC data storage limit on `3` machines is `2 / 3`, attained by
`(fig1Matrix, fig1Weights)`. -/
@[simp]
theorem minStorageLimit_three : minStorageLimit 3 = 2 / 3 := by
  have hlow := lowerBoundTerm_sqrt_le_minStorageLimit (m := 3) (by omega)
  have hs : Nat.sqrt 3 = 1 := (natSqrt_eq_iff 3 1).mpr (by omega)
  rw [hs, lowerBoundTerm_def] at hlow
  have hlow' : (2 : ℝ) / 3 ≤ minStorageLimit 3 := by norm_num at hlow; exact hlow
  exact (storageLimit_eq_minStorageLimit_of_le (Fintype.card_fin 3)
    isATACDistribution_fig1 storageLimit_fig1.le hlow').2

/-- Partition map assigning `24` data items (`Fin 24`) into `3` data groups of `8` items each. -/
def fig1ItemGroup (d : Fin 24) : Fin 3 :=
  ⟨d.val / 8, by omega⟩

/-- The `8`-item subset of `Fin 24` belonging to data group `j : Fin 3`. -/
def fig1GroupItems (j : Fin 3) : Finset (Fin 24) :=
  Finset.univ.filter (fun d ↦ fig1ItemGroup d = j)

/-- The `16`-item subset of `Fin 24` stored on machine `i : Fin 3` under `fig1Blocks`. -/
def fig1MachineItems (i : Fin 3) : Finset (Fin 24) :=
  (fig1Blocks i).biUnion fig1GroupItems

/-- Each of the three data groups in `Fin 24` contains `8` items, every machine stores `16` items,
and every pair of the `24` data items co-resides on at least one machine. -/
theorem fig1ItemDistribution_properties :
    (∀ j : Fin 3, (fig1GroupItems j).card = 8) ∧
      (∀ j : Fin 3,
        ((fig1GroupItems j).card : ℝ) / (Fintype.card (Fin 24) : ℝ) = fig1Weights j) ∧
      (∀ i : Fin 3, (fig1MachineItems i).card = 16) ∧
      (∀ i : Fin 3, ((fig1MachineItems i).card : ℝ) / (Fintype.card (Fin 24) : ℝ) =
        machineFraction fig1Matrix fig1Weights i) ∧
      (∀ d₁ d₂ : Fin 24, ∃ i : Fin 3, d₁ ∈ fig1MachineItems i ∧ d₂ ∈ fig1MachineItems i) := by
  have hgroup : ∀ j : Fin 3, (fig1GroupItems j).card = 8 := by decide
  have hmach : ∀ i : Fin 3, (fig1MachineItems i).card = 16 := by decide
  have hpair :
      ∀ d₁ d₂ : Fin 24, ∃ i : Fin 3, d₁ ∈ fig1MachineItems i ∧ d₂ ∈ fig1MachineItems i := by
    decide
  refine ⟨hgroup, fun j ↦ ?_, hmach, fun i ↦ ?_, hpair⟩
  · rw [hgroup j]; norm_num
  · rw [hmach i, machineFraction_fig1 i]; norm_num

/-- Exact rational formula `min ((⌊√m⌋ + 1) / m, 1 / ⌊√m⌋)` for the theoretical storage-limit lower
bound. -/
def lowerBoundRat (m : ℕ) : ℚ :=
  min (((Nat.sqrt m : ℚ) + 1) / (m : ℚ)) (1 / (Nat.sqrt m : ℚ))

/-- Definitional unfolding of `lowerBoundRat`. -/
lemma lowerBoundRat_def (m : ℕ) :
    lowerBoundRat m = min (((Nat.sqrt m : ℚ) + 1) / (m : ℚ)) (1 / (Nat.sqrt m : ℚ)) := rfl

/-- Casting `lowerBoundRat m` to `ℝ` recovers `lowerBoundTerm m (Nat.sqrt m)`. -/
@[simp, grind =]
lemma coe_lowerBoundRat (m : ℕ) :
    (lowerBoundRat m : ℝ) = lowerBoundTerm m (Nat.sqrt m) := by
  simp [lowerBoundRat_def, lowerBoundTerm_def]

/-- Exact rational `(m, L)` coordinate list of the theoretical lower-bound curve for
`1 ≤ m ≤ 64`. -/
def fig2LowerBoundCoords : List (ℕ × ℚ) :=
  [(1, 1), (2, 1), (3, 2 / 3), (4, 1 / 2), (5, 1 / 2), (6, 1 / 2), (7, 3 / 7), (8, 3 / 8),
   (9, 1 / 3), (10, 1 / 3), (11, 1 / 3), (12, 1 / 3), (13, 4 / 13), (14, 2 / 7), (15, 4 / 15),
   (16, 1 / 4), (17, 1 / 4), (18, 1 / 4), (19, 1 / 4), (20, 1 / 4), (21, 5 / 21), (22, 5 / 22),
   (23, 5 / 23), (24, 5 / 24), (25, 1 / 5), (26, 1 / 5), (27, 1 / 5), (28, 1 / 5), (29, 1 / 5),
   (30, 1 / 5), (31, 6 / 31), (32, 3 / 16), (33, 2 / 11), (34, 3 / 17), (35, 6 / 35),
   (36, 1 / 6), (37, 1 / 6), (38, 1 / 6), (39, 1 / 6), (40, 1 / 6), (41, 1 / 6), (42, 1 / 6),
   (43, 7 / 43), (44, 7 / 44), (45, 7 / 45), (46, 7 / 46), (47, 7 / 47), (48, 7 / 48),
   (49, 1 / 7), (50, 1 / 7), (51, 1 / 7), (52, 1 / 7), (53, 1 / 7), (54, 1 / 7), (55, 1 / 7),
   (56, 1 / 7), (57, 8 / 57), (58, 8 / 58), (59, 8 / 59), (60, 8 / 60), (61, 8 / 61),
   (62, 8 / 62), (63, 8 / 63), (64, 1 / 8)]

/-- Integer `(m, num, den)` representation of `fig2LowerBoundCoords` for fast kernel checking. -/
private def fig2LowerBoundTriples : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 1), (2, 1, 1), (3, 2, 3), (4, 1, 2), (5, 1, 2), (6, 1, 2), (7, 3, 7), (8, 3, 8),
   (9, 1, 3), (10, 1, 3), (11, 1, 3), (12, 1, 3), (13, 4, 13), (14, 2, 7), (15, 4, 15),
   (16, 1, 4), (17, 1, 4), (18, 1, 4), (19, 1, 4), (20, 1, 4), (21, 5, 21), (22, 5, 22),
   (23, 5, 23), (24, 5, 24), (25, 1, 5), (26, 1, 5), (27, 1, 5), (28, 1, 5), (29, 1, 5),
   (30, 1, 5), (31, 6, 31), (32, 3, 16), (33, 2, 11), (34, 3, 17), (35, 6, 35),
   (36, 1, 6), (37, 1, 6), (38, 1, 6), (39, 1, 6), (40, 1, 6), (41, 1, 6), (42, 1, 6),
   (43, 7, 43), (44, 7, 44), (45, 7, 45), (46, 7, 46), (47, 7, 47), (48, 7, 48),
   (49, 1, 7), (50, 1, 7), (51, 1, 7), (52, 1, 7), (53, 1, 7), (54, 1, 7), (55, 1, 7),
   (56, 1, 7), (57, 8, 57), (58, 8, 58), (59, 8, 59), (60, 8, 60), (61, 8, 61),
   (62, 8, 62), (63, 8, 63), (64, 1, 8)]

private lemma fig2LowerBoundCoords_eq_map :
    fig2LowerBoundCoords =
      fig2LowerBoundTriples.map (fun t ↦ (t.1, (t.2.1 : ℚ) / (t.2.2 : ℚ))) := by
  simp [fig2LowerBoundCoords, fig2LowerBoundTriples]

/-- The machine-count coordinates in `fig2LowerBoundCoords` are `1, 2, ..., 64` in order. -/
theorem fig2LowerBoundCoords_fst :
    fig2LowerBoundCoords.map Prod.fst = List.range' 1 64 := by
  decide

/-- Every `(m, q)` entry in `fig2LowerBoundCoords` equals `(m, lowerBoundRat m)`. -/
theorem fig2LowerBoundCoords_eq_lowerBoundRat :
    ∀ p ∈ fig2LowerBoundCoords, p.2 = lowerBoundRat p.1 := by
  have hdec : ∀ t ∈ fig2LowerBoundTriples, 0 < t.1 ∧ 0 < t.2.2 ∧ ∃ s : Fin 9,
      0 < s.val ∧ s.val * s.val ≤ t.1 ∧ t.1 < (s.val + 1) * (s.val + 1) ∧
        (if t.1 ≤ s.val * (s.val + 1) then t.2.1 * s.val = t.2.2
         else t.2.1 * t.1 = (s.val + 1) * t.2.2) := by
    decide
  rw [fig2LowerBoundCoords_eq_map]
  intro p hp
  obtain ⟨⟨m, a, b⟩, ht, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hm, hb, s, hs, hs1, hs2, hrel⟩ := hdec (m, a, b) ht
  have hsqrt : Nat.sqrt m = s.val := (natSqrt_eq_iff m s.val).mpr ⟨hs1, hs2⟩
  apply (Rat.cast_injective (α := ℝ))
  rw [coe_lowerBoundRat, lowerBoundTerm_sqrt_eq_if hm, hsqrt]
  push_cast
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  dsimp only at hrel
  split_ifs at hrel ⊢ with hle
  · have hs_ne : (s.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    rw [div_eq_div_iff hb_ne hs_ne, one_mul]
    exact_mod_cast hrel
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [div_eq_div_iff hb_ne hm_ne]
    exact_mod_cast hrel

/-- Every `(m, q)` entry in `fig2LowerBoundCoords` equals `lowerBoundTerm m (Nat.sqrt m)` over `ℝ`
and bounds `minStorageLimit m` from below. -/
theorem fig2LowerBoundCoords_eq_lowerBoundTerm :
    ∀ p ∈ fig2LowerBoundCoords,
      (p.2 : ℝ) = lowerBoundTerm p.1 (Nat.sqrt p.1) ∧ (p.2 : ℝ) ≤ minStorageLimit p.1 := by
  have hpos : ∀ t ∈ fig2LowerBoundTriples, 0 < t.1 := by decide
  intro p hp
  have hq : (p.2 : ℝ) = lowerBoundTerm p.1 (Nat.sqrt p.1) := by
    rw [fig2LowerBoundCoords_eq_lowerBoundRat p hp, coe_lowerBoundRat]
  have hp' := hp
  rw [fig2LowerBoundCoords_eq_map] at hp'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp'
  exact ⟨hq, hq ▸ lowerBoundTerm_sqrt_le_minStorageLimit (hpos t ht)⟩

/-- For every `m ∈ Finset.Icc 1 64`, `(m, lowerBoundRat m)` belongs to `fig2LowerBoundCoords` and
its real cast equals `lowerBoundTerm m (Nat.sqrt m)`. -/
theorem mem_fig2LowerBoundCoords_iff_Icc {m : ℕ} (hm : m ∈ Finset.Icc 1 64) :
    (m, lowerBoundRat m) ∈ fig2LowerBoundCoords ∧
      (lowerBoundRat m : ℝ) = lowerBoundTerm m (Nat.sqrt m) := by
  obtain ⟨hm1, hm64⟩ := Finset.mem_Icc.mp hm
  have hmem_range : m ∈ List.range' 1 64 := List.mem_range'_1.mpr ⟨hm1, by omega⟩
  rw [← fig2LowerBoundCoords_fst] at hmem_range
  obtain ⟨⟨k, q⟩, hp, rfl⟩ := List.mem_map.mp hmem_range
  have hq : q = lowerBoundRat k := fig2LowerBoundCoords_eq_lowerBoundRat (k, q) hp
  exact ⟨hq ▸ hp, coe_lowerBoundRat k⟩

end Papers.arxiv_2308_15000
