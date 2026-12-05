module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Data.Matrix.Scaling.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

/-!
# Unbalanced Low-Rank Optimal Transport: Canonical Carriers and Matrix Primitives

This module defines the vector, matrix, simplex, marginal, scaling, and cost-matrix primitives
for *Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`), bridging directly to
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers: `Convexity.StdSimplex`,
`PMF.ofFintype`, `Matrix.HasMarginals`, `Matrix.IsDiagonalScaling`, `Matrix.rowSum`,
`Matrix.colSum`, `Matrix.frobeniusInnerProductSpace`, and `dotProduct`.

## Source correspondence

- `sections/background.tex`:
  - Positive simplex $\Delta_n^+$ and discrete measures $\mu = \sum a_i \delta_{x_i}$ (line 3):
    `IsPosSimplexVec`, `toStdSimplex`, `toPMF`, `discreteMeasure`.
  - Intra-domain and cross-domain cost matrices $A, B, C$ (lines 5–7):
    `intraCostMatrix`, `crossCostMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real MeasureTheory
open scoped BigOperators Matrix ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Positivity, Simplices, Marginals, and Matrix Operations -/

section BasicCarriers

variable {ι κ ρ : Type*}

/-- A vector `v : ι → ℝ` has nonnegative entries (`v ∈ ℝ₊^n`). -/
def IsNonnegVec (v : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ v i

theorem isNonnegVec_def (v : ι → ℝ) : IsNonnegVec v = ∀ i, 0 ≤ v i := (rfl)

@[simp, grind =]
theorem isNonnegVec_iff {v : ι → ℝ} : IsNonnegVec v ↔ ∀ i, 0 ≤ v i := Iff.rfl

/-- A vector `v : ι → ℝ` has strictly positive entries (`v ∈ ℝ_{>0}^n`). -/
def IsPosVec (v : ι → ℝ) : Prop :=
  ∀ i, 0 < v i

theorem isPosVec_def (v : ι → ℝ) : IsPosVec v = ∀ i, 0 < v i := (rfl)

@[simp, grind =]
theorem isPosVec_iff {v : ι → ℝ} : IsPosVec v ↔ ∀ i, 0 < v i := Iff.rfl

/-- Every strictly positive vector is nonnegative. -/
theorem IsPosVec.isNonnegVec {v : ι → ℝ} (hv : IsPosVec v) : IsNonnegVec v :=
  fun i ↦ (hv i).le

/-- The positive probability simplex `Δ_n⁺`: strictly positive vectors summing to `1`. -/
def IsPosSimplexVec [Fintype ι] (v : ι → ℝ) : Prop :=
  IsPosVec v ∧ ∑ i, v i = 1

theorem isPosSimplexVec_def [Fintype ι] (v : ι → ℝ) :
    IsPosSimplexVec v = (IsPosVec v ∧ ∑ i, v i = 1) := (rfl)

@[simp, grind =]
theorem isPosSimplexVec_iff [Fintype ι] {v : ι → ℝ} :
    IsPosSimplexVec v ↔ IsPosVec v ∧ ∑ i, v i = 1 := Iff.rfl

/-- Every vector in `Δ_n⁺` has strictly positive entries. -/
theorem IsPosSimplexVec.isPosVec [Fintype ι] {v : ι → ℝ} (hv : IsPosSimplexVec v) :
    IsPosVec v := hv.1

/-- Every vector in `Δ_n⁺` has nonnegative entries. -/
theorem IsPosSimplexVec.isNonnegVec [Fintype ι] {v : ι → ℝ} (hv : IsPosSimplexVec v) :
    IsNonnegVec v := hv.1.isNonnegVec

/-- Every vector in `Δ_n⁺` has entries summing to `1`. -/
theorem IsPosSimplexVec.sum_eq_one [Fintype ι] {v : ι → ℝ} (hv : IsPosSimplexVec v) :
    ∑ i, v i = 1 := hv.2

/-- Canonical `Convexity.StdSimplex ℝ ι` element associated with a nonnegative unit-sum
vector. -/
def toStdSimplex [Fintype ι] (v : ι → ℝ) (hv0 : IsNonnegVec v) (hv1 : ∑ i, v i = 1) :
    Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm v
  nonneg := fun i ↦ by simpa using hv0 i
  total := by simp [Finsupp.sum_fintype, hv1]

@[simp, grind =]
theorem toStdSimplex_weights_apply [Fintype ι] (v : ι → ℝ) (hv0 : IsNonnegVec v)
    (hv1 : ∑ i, v i = 1) (i : ι) :
    (toStdSimplex v hv0 hv1).weights i = v i := by
  simp [toStdSimplex]

/-- Equivalence between `IsPosSimplexVec v` and strict positivity plus membership in
`Convexity.StdSimplex ℝ ι`. -/
theorem isPosSimplexVec_iff_exists_stdSimplex [Fintype ι] {v : ι → ℝ} :
    IsPosSimplexVec v ↔ IsPosVec v ∧ ∃ s : Convexity.StdSimplex ℝ ι, ∀ i, s.weights i = v i := by
  refine ⟨fun hv ↦ ⟨hv.1, toStdSimplex v hv.isNonnegVec hv.sum_eq_one, fun i ↦ by simp⟩, ?_⟩
  rintro ⟨hv, s, hs⟩
  refine ⟨hv, ?_⟩
  simpa [hs] using s.total_of_fintype

/-- Canonical finite `PMF ι` associated with a nonnegative unit-sum vector `v : ι → ℝ`. -/
def toPMF [Fintype ι] (v : ι → ℝ) (hv0 : IsNonnegVec v) (hv1 : ∑ i, v i = 1) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (v i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hv0 i, hv1, ENNReal.ofReal_one])

@[simp, grind =]
theorem toPMF_apply [Fintype ι] (v : ι → ℝ) (hv0 : IsNonnegVec v) (hv1 : ∑ i, v i = 1) (i : ι) :
    toPMF v hv0 hv1 i = ENNReal.ofReal (v i) :=
  PMF.ofFintype_apply _ i

/-- Real-valued probability mass `(toPMF v hv0 hv1 i).toReal` equals `v i`. -/
theorem toReal_toPMF_apply [Fintype ι] (v : ι → ℝ) (hv0 : IsNonnegVec v) (hv1 : ∑ i, v i = 1)
    (i : ι) : (toPMF v hv0 hv1 i).toReal = v i := by
  rw [toPMF_apply, ENNReal.toReal_ofReal (hv0 i)]

/-- Discrete measure `∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)` on `X`. -/
def discreteMeasure {X : Type*} [MeasurableSpace X] [Fintype ι] (w : ι → ℝ) (x : ι → X) :
    Measure X :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

theorem discreteMeasure_def {X : Type*} [MeasurableSpace X] [Fintype ι]
    (w : ι → ℝ) (x : ι → X) :
    discreteMeasure w x = ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i) := (rfl)

/-- A matrix `P : Matrix ι κ ℝ` has nonnegative entries (`P ∈ ℝ₊^{n × m}`). -/
def IsNonnegMat (P : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 ≤ P i j

theorem isNonnegMat_def (P : Matrix ι κ ℝ) : IsNonnegMat P = ∀ i j, 0 ≤ P i j := (rfl)

@[simp, grind =]
theorem isNonnegMat_iff {P : Matrix ι κ ℝ} : IsNonnegMat P ↔ ∀ i j, 0 ≤ P i j := Iff.rfl

/-- A matrix `P : Matrix ι κ ℝ` has strictly positive entries (`P ∈ ℝ_{>0}^{n × m}`). -/
def IsPosMat (P : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 < P i j

theorem isPosMat_def (P : Matrix ι κ ℝ) : IsPosMat P = ∀ i j, 0 < P i j := (rfl)

@[simp, grind =]
theorem isPosMat_iff {P : Matrix ι κ ℝ} : IsPosMat P ↔ ∀ i j, 0 < P i j := Iff.rfl

/-- Every strictly positive matrix is nonnegative. -/
theorem IsPosMat.isNonnegMat {P : Matrix ι κ ℝ} (hP : IsPosMat P) : IsNonnegMat P :=
  fun i j ↦ (hP i j).le

theorem rowSum_eq_mulVec [Fintype κ] (P : Matrix ι κ ℝ) :
    P.rowSum = P *ᵥ (fun _ ↦ 1) := by
  funext i; simp [Matrix.rowSum_apply, Matrix.mulVec, dotProduct]

theorem colSum_eq_mulVec [Fintype ι] (P : Matrix ι κ ℝ) :
    P.colSum = Pᵀ *ᵥ (fun _ ↦ 1) := by
  funext j; simp [Matrix.colSum_apply, Matrix.mulVec, dotProduct]

/-- Bridge between `TauCeti`'s canonical `Matrix.HasMarginals` and `Matrix.rowSum` /
`Matrix.colSum`. -/
theorem hasMarginals_iff_rowSum_colSum [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    Matrix.HasMarginals P a b ↔ P.rowSum = a ∧ P.colSum = b := by
  simp only [Matrix.hasMarginals_def, funext_iff, Matrix.rowSum_apply, Matrix.colSum_apply]

/-- The row-sum vector of a nonnegative matrix is nonnegative. -/
theorem isNonnegVec_rowSum [Fintype κ] {P : Matrix ι κ ℝ} (hP : IsNonnegMat P) :
    IsNonnegVec P.rowSum :=
  fun i ↦ by rw [Matrix.rowSum_apply]; exact Finset.sum_nonneg fun j _ ↦ hP i j

/-- The column-sum vector of a nonnegative matrix is nonnegative. -/
theorem isNonnegVec_colSum [Fintype ι] {P : Matrix ι κ ℝ} (hP : IsNonnegMat P) :
    IsNonnegVec P.colSum :=
  fun j ↦ by rw [Matrix.colSum_apply]; exact Finset.sum_nonneg fun i _ ↦ hP i j

/-- The row-sum vector of a strictly positive matrix over a nonempty column index type is
strictly positive. -/
theorem isPosVec_rowSum [Fintype κ] [Nonempty κ] {P : Matrix ι κ ℝ} (hP : IsPosMat P) :
    IsPosVec P.rowSum :=
  fun i ↦ by
    rw [Matrix.rowSum_apply]
    exact Finset.sum_pos (fun j _ ↦ hP i j) Finset.univ_nonempty

/-- The column-sum vector of a strictly positive matrix over a nonempty row index type is
strictly positive. -/
theorem isPosVec_colSum [Fintype ι] [Nonempty ι] {P : Matrix ι κ ℝ} (hP : IsPosMat P) :
    IsPosVec P.colSum :=
  fun j ↦ by
    rw [Matrix.colSum_apply]
    exact Finset.sum_pos (fun i _ ↦ hP i j) Finset.univ_nonempty

/-- For any vector `w` and strictly positive vector `z` over a nonempty finite index type,
`⟨exp w, z⟩ > 0`. -/
theorem dotProduct_exp_pos {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ) {z : α → ℝ}
    (hz : IsPosVec z) : 0 < (fun i ↦ Real.exp (w i)) ⬝ᵥ z := by
  rw [dotProduct]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (Real.exp_pos (w i)) (hz i)) Finset.univ_nonempty

/-- For a strictly positive matrix `Ξ` and strictly positive vector `v` over a nonempty column
index type, `(Ξ *ᵥ v) i > 0`. -/
theorem mulVec_pos_of_isPosMat {α β : Type*} [Fintype β] [Nonempty β] {Ξ : Matrix α β ℝ}
    (hΞ : IsPosMat Ξ) {v : β → ℝ} (hv : IsPosVec v) (i : α) : 0 < (Ξ *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hΞ i j) (hv j)) Finset.univ_nonempty

/-- For a strictly positive matrix `Ξ` and strictly positive vector `u` over a nonempty row index
type, `(Ξᵀ *ᵥ u) l > 0`. -/
theorem transpose_mulVec_pos_of_isPosMat {α β : Type*} [Fintype α] [Nonempty α]
    {Ξ : Matrix α β ℝ} (hΞ : IsPosMat Ξ) {u : α → ℝ} (hu : IsPosVec u) (l : β) :
    0 < (Ξᵀ *ᵥ u) l := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hΞ i l) (hu i)) Finset.univ_nonempty

/-- Total mass `|v| = ∑ i, v i` of a vector `v : ι → ℝ`. -/
def vecMass [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, v i

theorem vecMass_def [Fintype ι] (v : ι → ℝ) : vecMass v = ∑ i, v i := (rfl)

theorem vecMass_eq_dotProduct_ones [Fintype ι] (v : ι → ℝ) :
    vecMass v = v ⬝ᵥ (fun _ ↦ 1) := by
  simp [vecMass, dotProduct]

/-- Total mass `|P| = ∑ i, ∑ j, P i j` of a matrix `P : Matrix ι κ ℝ`. -/
def matMass [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, P i j

theorem matMass_def [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    matMass P = ∑ i, ∑ j, P i j := (rfl)

/-- The total mass of a matrix equals the vector mass of its row sums. -/
theorem matMass_eq_vecMass_rowSum [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    matMass P = vecMass P.rowSum := by
  simp only [matMass_def, vecMass_def, Matrix.rowSum_apply]

/-- The total mass of a matrix equals the vector mass of its column sums. -/
theorem matMass_eq_vecMass_colSum [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    matMass P = vecMass P.colSum := by
  simp only [matMass_def, vecMass_def, Matrix.colSum_apply]
  exact Finset.sum_comm

/-- Outer sum `(f ⊕ h)_{i, l} = f_i + h_l` of vectors `f : ι → ℝ` and `h : ρ → ℝ`. -/
def outerSum (f : ι → ℝ) (h : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦ f i + h l

theorem outerSum_def (f : ι → ℝ) (h : ρ → ℝ) :
    outerSum f h = Matrix.of fun i l ↦ f i + h l := (rfl)

@[simp, grind =]
theorem outerSum_apply (f : ι → ℝ) (h : ρ → ℝ) (i : ι) (l : ρ) :
    outerSum f h i l = f i + h l := (rfl)

/-- Two-sided diagonal scaling `diag(u) ξ diag(v)` with entries `u_i ξ_{i, l} v_l`. -/
def diagScaleMat (u : ι → ℝ) (ξ : Matrix ι ρ ℝ) (v : ρ → ℝ) : Matrix ι ρ ℝ :=
  Matrix.of fun i l ↦ u i * ξ i l * v l

theorem diagScaleMat_def (u : ι → ℝ) (ξ : Matrix ι ρ ℝ) (v : ρ → ℝ) :
    diagScaleMat u ξ v = Matrix.of fun i l ↦ u i * ξ i l * v l := (rfl)

@[simp, grind =]
theorem diagScaleMat_apply (u : ι → ℝ) (ξ : Matrix ι ρ ℝ) (v : ρ → ℝ) (i : ι) (l : ρ) :
    diagScaleMat u ξ v i l = u i * ξ i l * v l := (rfl)

/-- Canonical `TauCeti` predicate: `diagScaleMat u ξ v` is a `Matrix.IsDiagonalScaling` of `ξ`. -/
theorem isDiagonalScaling_diagScaleMat (u : ι → ℝ) (ξ : Matrix ι ρ ℝ) (v : ρ → ℝ) :
    Matrix.IsDiagonalScaling (diagScaleMat u ξ v) ξ u v := by
  rw [Matrix.isDiagonalScaling_def]
  intro _ _
  rfl

/-- Matrix-product representation `diagScaleMat u ξ v = diagonal u * ξ * diagonal v`. -/
theorem diagScaleMat_eq_diagonal_mul_diagonal [Fintype ι] [DecidableEq ι] [Fintype ρ]
    [DecidableEq ρ] (u : ι → ℝ) (ξ : Matrix ι ρ ℝ) (v : ρ → ℝ) :
    diagScaleMat u ξ v = Matrix.diagonal u * ξ * Matrix.diagonal v := by
  ext i l
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Column sum of a two-sided diagonal scaling `diag(u) Ξ diag(v)` equals `(Ξᵀ *ᵥ u) l * v l`. -/
theorem colSum_diagScaleMat {α β : Type*} [Fintype α] (u : α → ℝ) (Ξ : Matrix α β ℝ)
    (v : β → ℝ) (l : β) :
    (diagScaleMat u Ξ v).colSum l = (Ξᵀ *ᵥ u) l * v l := by
  simp only [Matrix.colSum_apply, diagScaleMat_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Two-sided diagonal scaling `diag(u) Ξ diag(v)` of a strictly positive matrix by strictly
positive vectors is strictly positive. -/
theorem isPosMat_diagScaleMat {α β : Type*} {u : α → ℝ} {Ξ : Matrix α β ℝ} {v : β → ℝ}
    (hu : IsPosVec u) (hΞ : IsPosMat Ξ) (hv : IsPosVec v) :
    IsPosMat (diagScaleMat u Ξ v) :=
  fun i l ↦ mul_pos (mul_pos (hu i) (hΞ i l)) (hv l)

/-- Pairwise intra-domain cost matrix `A_{i, i'} = d_X(x_i, x_{i'})^q`. -/
def intraCostMatrix {X : Type*} [Dist X] (q : ℝ) (x : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i i' ↦ dist (x i) (x i') ^ q

theorem intraCostMatrix_def {X : Type*} [Dist X] (q : ℝ) (x : ι → X) :
    intraCostMatrix q x = Matrix.of fun i i' ↦ dist (x i) (x i') ^ q := (rfl)

@[simp, grind =]
theorem intraCostMatrix_apply {X : Type*} [Dist X] (q : ℝ) (x : ι → X) (i i' : ι) :
    intraCostMatrix q x i i' = dist (x i) (x i') ^ q := (rfl)

/-- Symmetry of the intra-domain cost matrix `A` on a pseudometric space. -/
theorem intraCostMatrix_transpose {X : Type*} [PseudoMetricSpace X] (q : ℝ) (x : ι → X) :
    (intraCostMatrix q x)ᵀ = intraCostMatrix q x := by
  ext i i'
  simp [dist_comm]

/-- Nonnegativity of the intra-domain cost matrix `A` on a pseudometric space. -/
theorem isNonnegMat_intraCostMatrix {X : Type*} [PseudoMetricSpace X] (q : ℝ) (x : ι → X) :
    IsNonnegMat (intraCostMatrix q x) :=
  fun _ _ ↦ rpow_nonneg dist_nonneg q

/-- Cross-domain cost matrix `C_{i, j} = c(x_i, y_j)`. -/
def crossCostMatrix {X Y : Type*} (c : X → Y → ℝ) (x : ι → X) (y : κ → Y) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ c (x i) (y j)

theorem crossCostMatrix_def {X Y : Type*} (c : X → Y → ℝ) (x : ι → X) (y : κ → Y) :
    crossCostMatrix c x y = Matrix.of fun i j ↦ c (x i) (y j) := (rfl)

@[simp, grind =]
theorem crossCostMatrix_apply {X Y : Type*} (c : X → Y → ℝ) (x : ι → X) (y : κ → Y)
    (i : ι) (j : κ) : crossCostMatrix c x y i j = c (x i) (y j) := (rfl)

end BasicCarriers

end Papers.arxiv_2305_19727

