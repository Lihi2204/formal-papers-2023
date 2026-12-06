module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v1),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-!
# Matrix Reformulation and Quadratic Relaxation of the Gromov--Hausdorff Distance

This module defines the matrix reformulation, bi-mapping polytope $\mathcal{S}$, vertex set
$\mathcal{R}$, distortion gap $\rho$, quadratic relaxation objective $\sigma_c$, gradient
$\nabla\sigma_c$, Frank--Wolfe gap, and nearest-vertex projection $\mathrm{proj}_{\mathcal{R}}$
from Section 2 and Section 3.1 of Vladyslav Oles, *Computing the Gromov--Hausdorff distance using
gradient methods* (`arXiv:2307.13660v1`).

## Main declarations

- `Papers.arxiv_2307_13660.distMatrix`: pairwise distance matrix of a finite pseudometric space.
- `Papers.arxiv_2307_13660.mappingPairRel`: metric correspondence induced by a bidirectional
  mapping pair $(f, g) \in (X \to Y) \times (Y \to X)$.
- `Papers.arxiv_2307_13660.biMappingPolytope`, `Papers.arxiv_2307_13660.biMappingVertices`:
  the bi-mapping polytope $\mathcal{S}$ and its binary vertex set $\mathcal{R}$, together with the
  bijection `mappingPairEquivBiMappingVertices` and convex hull identity
  `convexHull_biMappingVertices_eq`.
- `Papers.arxiv_2307_13660.matrixDistortion`,
  `Papers.arxiv_2307_13660.ghDist_eq_half_sInf_matrixDistortion`: matrix formulation of
  distortion and Equation ($\star$) expressing $d_{\mathrm{GH}}(X, Y)$ as half the minimum of
  $\mathrm{dis}(\mathbf{R})$ over $\mathbf{R} \in \mathcal{R}$.
- `Papers.arxiv_2307_13660.distortionGap`: the distortion gap $\rho(X, Y)$ between two finite
  pseudometric spaces.
- `Papers.arxiv_2307_13660.relaxObj`, `Papers.arxiv_2307_13660.gradRelaxObj`,
  `Papers.arxiv_2307_13660.fwGap`, `Papers.arxiv_2307_13660.vertexProj`: the quadratic
  relaxation objective $\sigma_c$, its Frobenius gradient, the Frank--Wolfe gap, and nearest-vertex
  projection.

## Source correspondence

In `sections/2_relaxation.tex` and `3_minimization.tex`:
- Section 2.1 (Equation ($\star$)): `distMatrix`,
  `mappingPairRel`, `oneHotMatrix`, `blockMatrixOfPair`, `biMappingVertices`,
  `mappingPairEquivBiMappingVertices`, `blockV`, `blockU`, `blockW`, `diffMatrix`,
  `matrixDistortion`, `matrixDistortion_mappingPairToMatrix`,
  `ghDist_eq_half_sInf_matrixDistortion`.
- Section 2.2 (Equation ($\star\star$)): `distortionDiffSet`,
  `distortionGap`, `entrywisePow`, `entrywiseOneNorm`, `entrywiseSupNorm`, `frobInner`, `relaxObj`.
- Section 2.3 (Equation ($\star\star\star$)):
  `biMappingPolytope`, `convexHull_biMappingVertices_eq`, `IsVertexProj`, `vertexProj`.
- Section 3.1: `gradRelaxObj`, `fwGap`.

Note: In `sections/2_relaxation.tex` (lines 33 and 99), the prose labels the zero blocks of
$\mathbf{R}$ and $\mathbf{S}$ as $m \times m$ and $n \times n$; consistent with the block
definition $\mathbf{R} = \mathrm{diag}(\mathbf{F}, \mathbf{G})$ with
$\mathbf{F} \in \mathbb{R}^{n \times m}$ and $\mathbf{G} \in \mathbb{R}^{m \times n}$, these zero
blocks have dimensions $n \times n$ (upper right, indexed by $X \times X$) and $m \times m$
(lower left, indexed by $Y \times Y$).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the non-degeneracy condition
required in Theorem 3.
-/

public section

open Filter Metric Set
open scoped Matrix

namespace Papers.arxiv_2307_13660

/-! ### Pairwise Distance Matrices, Mapping Pairs, and Matrix Norms -/

section BasicMatrices

variable {ι κ : Type*}

/-- Entrywise exponentiation $c^{\mathbf{A}}$ with entries $(c^{\mathbf{A}})_{ij} = c^{A_{ij}}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def entrywisePow (c : ℝ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ c ^ A i j

/-- Definitional formula for `entrywisePow`. -/
theorem entrywisePow_def (c : ℝ) (A : Matrix ι κ ℝ) :
    entrywisePow c A = Matrix.of fun i j ↦ c ^ A i j :=
  rfl

/-- Entry evaluation for `entrywisePow`. -/
@[simp]
theorem entrywisePow_apply (c : ℝ) (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    entrywisePow c A i j = c ^ A i j :=
  rfl

/-- Entrywise $1$-norm $\|\mathbf{A}\|_1 = \sum_{i, j} |A_{ij}|$. -/
@[nolint defsWithUnderscore, expose]
def entrywiseOneNorm [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, |A i j|

/-- Definitional formula for `entrywiseOneNorm`. -/
theorem entrywiseOneNorm_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    entrywiseOneNorm A = ∑ i : ι, ∑ j : κ, |A i j| :=
  rfl

/-- Nonnegativity of `entrywiseOneNorm`. -/
theorem entrywiseOneNorm_nonneg [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ entrywiseOneNorm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Entrywise $\infty$-norm $\|\mathbf{A}\|_\infty = \max_{i, j} |A_{ij}|$ on nonempty finite
index types. -/
@[nolint defsWithUnderscore, expose]
def entrywiseSupNorm [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun p : ι × κ ↦ |A p.1 p.2|

/-- Definitional formula for `entrywiseSupNorm`. -/
theorem entrywiseSupNorm_def [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) :
    entrywiseSupNorm A =
      Finset.sup' Finset.univ Finset.univ_nonempty fun p : ι × κ ↦ |A p.1 p.2| :=
  rfl

/-- Each entry magnitude $|A_{ij}|$ is bounded above by `entrywiseSupNorm A`. -/
theorem abs_apply_le_entrywiseSupNorm [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A i j| ≤ entrywiseSupNorm A :=
  Finset.le_sup' (fun p : ι × κ ↦ |A p.1 p.2|) (Finset.mem_univ (i, j))

/-- Characterization of upper bounds on `entrywiseSupNorm A`. -/
theorem entrywiseSupNorm_le_iff [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {A : Matrix ι κ ℝ} {b : ℝ} :
    entrywiseSupNorm A ≤ b ↔ ∀ i j, |A i j| ≤ b := by
  rw [entrywiseSupNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- Nonnegativity of `entrywiseSupNorm`. -/
theorem entrywiseSupNorm_nonneg [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) : 0 ≤ entrywiseSupNorm A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact (abs_nonneg _).trans (abs_apply_le_entrywiseSupNorm A i₀ j₀)

/-- `entrywiseSupNorm` attains its value at some index pair `(i, j)`. -/
theorem exists_abs_apply_eq_entrywiseSupNorm [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) : ∃ i j, |A i j| = entrywiseSupNorm A := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : ι × κ ↦ |A p.1 p.2|)
  exact ⟨p.1, p.2, hp.symm⟩

/-- Entrywise squared Frobenius norm $\|\mathbf{A}\|_2^2 = \sum_{i, j} A_{ij}^2$. -/
@[nolint defsWithUnderscore, expose]
def entrywiseFrobNormSq [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (A i j) ^ 2

/-- Definitional formula for `entrywiseFrobNormSq`. -/
theorem entrywiseFrobNormSq_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    entrywiseFrobNormSq A = ∑ i : ι, ∑ j : κ, (A i j) ^ 2 :=
  rfl

/-- Nonnegativity of `entrywiseFrobNormSq`. -/
theorem entrywiseFrobNormSq_nonneg [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ entrywiseFrobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Frobenius inner product $\langle \mathbf{A}, \mathbf{B} \rangle = \sum_{i, j} A_{ij} B_{ij}$. -/
@[nolint defsWithUnderscore, expose]
def frobInner [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, A i j * B i j

/-- Definitional formula for `frobInner`. -/
theorem frobInner_def [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = ∑ i : ι, ∑ j : κ, A i j * B i j :=
  rfl

/-- Symmetry of `frobInner`. -/
theorem frobInner_comm [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_def, mul_comm]

/-- Transposition invariance of `frobInner`. -/
theorem frobInner_transpose [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner Aᵀ Bᵀ = frobInner A B := by
  simp only [frobInner_def, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Left additivity of `frobInner`. -/
theorem frobInner_add_left [Fintype ι] [Fintype κ] (A B C : Matrix ι κ ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right [Fintype ι] [Fintype κ] (A B C : Matrix ι κ ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar multiplication for `frobInner`. -/
theorem frobInner_smul_left [Fintype ι] [Fintype κ] (r : ℝ) (A B : Matrix ι κ ℝ) :
    frobInner (r • A) B = r * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar multiplication for `frobInner`. -/
theorem frobInner_smul_right [Fintype ι] [Fintype κ] (r : ℝ) (A B : Matrix ι κ ℝ) :
    frobInner A (r • B) = r * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- Trace cyclic property for `frobInner`: $\langle \mathbf{A}, \mathbf{B}\mathbf{C} \rangle =
\langle \mathbf{B}^T\mathbf{A}, \mathbf{C} \rangle$. -/
theorem frobInner_mul_right {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m p ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    frobInner A (B * C) = frobInner (Bᵀ * A) C := by
  simp only [frobInner_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j ↦ ∑ x, A i j * (B i x * C x j))]
  have h1 : ∀ j : p, (∑ i : m, ∑ x : n, A i j * (B i x * C x j)) =
      ∑ x : n, ∑ i : m, A i j * (B i x * C x j) := fun j ↦
    Finset.sum_comm (f := fun i x ↦ A i j * (B i x * C x j))
  simp_rw [h1]
  rw [Finset.sum_comm (f := fun j x ↦ ∑ i, A i j * (B i x * C x j))]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Trace cyclic property on the right: $\langle \mathbf{A}, \mathbf{B}\mathbf{C} \rangle =
\langle \mathbf{A}\mathbf{C}^T, \mathbf{B} \rangle$. -/
theorem frobInner_mul_left {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m p ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    frobInner A (B * C) = frobInner (A * Cᵀ) B := by
  simp only [frobInner_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (f := fun j k ↦ A i j * (B i k * C k j))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Squared Frobenius distance expansion $\|\mathbf{S} - \mathbf{R}\|_2^2 =
\|\mathbf{S}\|_2^2 - 2\langle \mathbf{S}, \mathbf{R} \rangle + \|\mathbf{R}\|_2^2$. -/
theorem entrywiseFrobNormSq_sub [Fintype ι] [Fintype κ] (S R : Matrix ι κ ℝ) :
    entrywiseFrobNormSq (S - R) =
      entrywiseFrobNormSq S - 2 * frobInner S R + entrywiseFrobNormSq R := by
  simp only [entrywiseFrobNormSq_def, frobInner_def, Matrix.sub_apply]
  have h : ∀ i j, (S i j - R i j) ^ 2 = S i j ^ 2 - 2 * (S i j * R i j) + R i j ^ 2 :=
    fun i j ↦ by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end BasicMatrices

/-! ### Distance Matrices, Bidirectional Mapping Pairs, and the Bi-Mapping Polytope -/

section BiMappingPolytope

variable {X : Type*} {Y : Type*}

/-- Pairwise distance matrix $\mathbf{X}$ of a pseudometric space $X$ with entries
$X_{ij} = d_X(i, j)$. -/
@[nolint defsWithUnderscore, expose]
def distMatrix (X : Type*) [PseudoMetricSpace X] : Matrix X X ℝ :=
  Matrix.of fun i j ↦ dist i j

/-- Definitional formula for `distMatrix`. -/
theorem distMatrix_def (X : Type*) [PseudoMetricSpace X] :
    distMatrix X = Matrix.of fun i j ↦ dist i j :=
  rfl

/-- Entry evaluation for `distMatrix`. -/
@[simp]
theorem distMatrix_apply [PseudoMetricSpace X] (i j : X) :
    distMatrix X i j = dist i j :=
  rfl

/-- Symmetry of `distMatrix`. -/
@[simp]
theorem distMatrix_transpose (X : Type*) [PseudoMetricSpace X] :
    (distMatrix X)ᵀ = distMatrix X := by
  ext i j
  simp [dist_comm]

/-- Correspondence relation $R(f, g) = \{(x, f(x)) : x \in X\} \cup \{(g(y), y) : y \in Y\}$
induced by a bidirectional mapping pair $(f, g) \in (X \to Y) \times (Y \to X)$. -/
@[nolint defsWithUnderscore, expose]
def mappingPairRel (f : X → Y) (g : Y → X) : Set (X × Y) :=
  Set.range (fun x : X ↦ (x, f x)) ∪ Set.range (fun y : Y ↦ (g y, y))

/-- Definitional formula for `mappingPairRel`. -/
theorem mappingPairRel_def (f : X → Y) (g : Y → X) :
    mappingPairRel f g =
      Set.range (fun x : X ↦ (x, f x)) ∪ Set.range (fun y : Y ↦ (g y, y)) :=
  rfl

/-- Membership characterization for `mappingPairRel`. -/
@[simp]
theorem mem_mappingPairRel_iff {f : X → Y} {g : Y → X} {p : X × Y} :
    p ∈ mappingPairRel f g ↔ f p.1 = p.2 ∨ g p.2 = p.1 := by
  simp only [mappingPairRel_def, mem_union, mem_range]
  constructor
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · cases hx; exact Or.inl rfl
    · cases hy; exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl ⟨p.1, Prod.ext rfl h⟩
    · exact Or.inr ⟨p.2, Prod.ext h rfl⟩

/-- Every bidirectional mapping pair $(f, g)$ induces a metric correspondence
`mappingPairRel f g`. -/
theorem isMetricCorrespondence_mappingPairRel (f : X → Y) (g : Y → X) :
    Metric.IsCorrespondence (mappingPairRel f g) :=
  ⟨fun x ↦ ⟨f x, mem_mappingPairRel_iff.mpr (Or.inl rfl)⟩,
   fun y ↦ ⟨g y, mem_mappingPairRel_iff.mpr (Or.inr rfl)⟩⟩

/-- One-hot encoded matrix $\mathbf{F} \in \{0, 1\}^{X \times Y}$ of a map $f : X \to Y$. -/
@[nolint defsWithUnderscore, expose]
def oneHotMatrix [DecidableEq Y] (f : X → Y) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ if f x = y then 1 else 0

/-- Definitional formula for `oneHotMatrix`. -/
theorem oneHotMatrix_def [DecidableEq Y] (f : X → Y) :
    oneHotMatrix f = Matrix.of fun x y ↦ if f x = y then 1 else 0 :=
  rfl

/-- Entry evaluation for `oneHotMatrix`. -/
@[simp]
theorem oneHotMatrix_apply [DecidableEq Y] (f : X → Y) (x : X) (y : Y) :
    oneHotMatrix f x y = if f x = y then 1 else 0 :=
  rfl

/-- Block-diagonal matrix $\mathrm{diag}(\mathbf{F}, \mathbf{G}) \in
\mathbb{R}^{(X \oplus Y) \times (Y \oplus X)}$ with zero off-diagonal blocks. -/
@[nolint defsWithUnderscore, expose]
def blockMatrixOfPair (F : Matrix X Y ℝ) (G : Matrix Y X ℝ) :
    Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  Matrix.fromBlocks F 0 0 G

/-- Definitional formula for `blockMatrixOfPair`. -/
theorem blockMatrixOfPair_def (F : Matrix X Y ℝ) (G : Matrix Y X ℝ) :
    blockMatrixOfPair F G = Matrix.fromBlocks F 0 0 G :=
  rfl

@[simp]
theorem blockMatrixOfPair_inl_inl (F : Matrix X Y ℝ) (G : Matrix Y X ℝ) (x : X) (y : Y) :
    blockMatrixOfPair F G (Sum.inl x) (Sum.inl y) = F x y :=
  rfl

@[simp]
theorem blockMatrixOfPair_inl_inr (F : Matrix X Y ℝ) (G : Matrix Y X ℝ) (x x' : X) :
    blockMatrixOfPair F G (Sum.inl x) (Sum.inr x') = 0 :=
  rfl

@[simp]
theorem blockMatrixOfPair_inr_inl (F : Matrix X Y ℝ) (G : Matrix Y X ℝ) (y y' : Y) :
    blockMatrixOfPair F G (Sum.inr y) (Sum.inl y') = 0 :=
  rfl

@[simp]
theorem blockMatrixOfPair_inr_inr (F : Matrix X Y ℝ) (G : Matrix Y X ℝ) (y : Y) (x : X) :
    blockMatrixOfPair F G (Sum.inr y) (Sum.inr x) = G y x :=
  rfl

/-- The bi-mapping polytope $\mathcal{S} \subset \mathbb{R}^{(X \oplus Y) \times (Y \oplus X)}$:
the set of entrywise nonnegative row-stochastic matrices with zero $X \times X$ (upper right) and
$Y \times Y$ (lower left) blocks. -/
@[nolint defsWithUnderscore, expose]
def biMappingPolytope (X Y : Type*) [Fintype X] [Fintype Y] :
    Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :=
  {S | (∀ i j, 0 ≤ S i j) ∧
       (∀ x x', S (Sum.inl x) (Sum.inr x') = 0) ∧
       (∀ y y', S (Sum.inr y) (Sum.inl y') = 0) ∧
       (∀ i, ∑ j, S i j = 1)}

/-- Definitional formula for `biMappingPolytope`. -/
theorem biMappingPolytope_def (X Y : Type*) [Fintype X] [Fintype Y] :
    biMappingPolytope X Y =
      {S | (∀ i j, 0 ≤ S i j) ∧
           (∀ x x', S (Sum.inl x) (Sum.inr x') = 0) ∧
           (∀ y y', S (Sum.inr y) (Sum.inl y') = 0) ∧
           (∀ i, ∑ j, S i j = 1)} :=
  rfl

/-- Membership characterization for `biMappingPolytope`. -/
@[simp]
theorem mem_biMappingPolytope_iff [Fintype X] [Fintype Y]
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} :
    S ∈ biMappingPolytope X Y ↔
      (∀ i j, 0 ≤ S i j) ∧
      (∀ x x', S (Sum.inl x) (Sum.inr x') = 0) ∧
      (∀ y y', S (Sum.inr y) (Sum.inl y') = 0) ∧
      (∀ i, ∑ j, S i j = 1) :=
  Iff.rfl

/-- Every entry of a matrix in `biMappingPolytope X Y` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_biMappingPolytope [Fintype X] [Fintype Y]
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y)
    (i : X ⊕ Y) (j : Y ⊕ X) : S i j ∈ Icc (0 : ℝ) 1 := by
  refine ⟨hS.1 i j, ?_⟩
  calc S i j ≤ ∑ j', S i j' :=
        Finset.single_le_sum (fun j' _ ↦ hS.1 i j') (Finset.mem_univ j)
    _ = 1 := hS.2.2.2 i

/-- Row sums in the upper-left $X \times Y$ block of any $\mathbf{S} \in \mathcal{S}$ equal $1$. -/
theorem sum_inl_inl_eq_one_of_mem_biMappingPolytope [Fintype X] [Fintype Y]
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y) (x : X) :
    ∑ y : Y, S (Sum.inl x) (Sum.inl y) = 1 := by
  have h := hS.2.2.2 (Sum.inl x)
  rw [Fintype.sum_sum_type] at h
  simp only [hS.2.1, Finset.sum_const_zero, add_zero] at h
  exact h

/-- Row sums in the lower-right $Y \times X$ block of any $\mathbf{S} \in \mathcal{S}$ equal $1$. -/
theorem sum_inr_inr_eq_one_of_mem_biMappingPolytope [Fintype X] [Fintype Y]
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y) (y : Y) :
    ∑ x : X, S (Sum.inr y) (Sum.inr x) = 1 := by
  have h := hS.2.2.2 (Sum.inr y)
  rw [Fintype.sum_sum_type] at h
  simp only [hS.2.2.1, Finset.sum_const_zero, zero_add] at h
  exact h

/-- Block membership criterion for `biMappingPolytope`. -/
theorem blockMatrixOfPair_mem_biMappingPolytope_iff [Fintype X] [Fintype Y]
    (F : Matrix X Y ℝ) (G : Matrix Y X ℝ) :
    blockMatrixOfPair F G ∈ biMappingPolytope X Y ↔
      (∀ x y, 0 ≤ F x y) ∧ (∀ y x, 0 ≤ G y x) ∧
      (∀ x, ∑ y, F x y = 1) ∧ (∀ y, ∑ x, G y x = 1) := by
  simp only [mem_biMappingPolytope_iff, blockMatrixOfPair_inl_inr, blockMatrixOfPair_inr_inl,
    implies_true, true_and]
  constructor
  · rintro ⟨hnn, hrow⟩
    refine ⟨fun x y ↦ hnn (Sum.inl x) (Sum.inl y), fun y x ↦ hnn (Sum.inr y) (Sum.inr x),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · have h := hrow (Sum.inl x)
      rw [Fintype.sum_sum_type] at h
      simpa using h
    · have h := hrow (Sum.inr y)
      rw [Fintype.sum_sum_type] at h
      simpa using h
  · rintro ⟨hF, hG, hrowF, hrowG⟩
    refine ⟨?_, ?_⟩
    · rintro (x | y) (y' | x')
      · exact hF x y'
      · exact le_rfl
      · exact le_rfl
      · exact hG y x'
    · rintro (x | y)
      · rw [Fintype.sum_sum_type]; simpa using hrowF x
      · rw [Fintype.sum_sum_type]; simpa using hrowG y

/-- The bi-mapping polytope $\mathcal{S}$ is convex. -/
theorem convex_biMappingPolytope (X Y : Type*) [Fintype X] [Fintype Y] :
    Convex ℝ (biMappingPolytope X Y) := by
  rintro S₁ hS₁ S₂ hS₂ a b ha hb hab
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hS₁.1 i j)) (mul_nonneg hb (hS₂.1 i j)),
    fun x x' ↦ by simp [hS₁.2.1 x x', hS₂.2.1 x x'],
    fun y y' ↦ by simp [hS₁.2.2.1 y y', hS₂.2.2.1 y y'],
    fun i ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hS₁.2.2.2 i, hS₂.2.2.2 i, mul_one]
  exact hab

/-- The bi-mapping polytope $\mathcal{S}$ is closed. -/
theorem isClosed_biMappingPolytope (X Y : Type*) [Fintype X] [Fintype Y] :
    IsClosed (biMappingPolytope X Y) := by
  classical
  have hentry : ∀ i j, Continuous fun S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ S i j := fun i j ↦
    (continuous_apply_apply i j : Continuous fun f : (X ⊕ Y) → (Y ⊕ X) → ℝ ↦ f i j)
  have h1 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ | ∀ i j, 0 ≤ S i j} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (hentry i j)
  have h2 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ |
      ∀ x x', S (Sum.inl x) (Sum.inr x') = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦
      isClosed_eq (hentry _ _) continuous_const
  have h3 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ |
      ∀ y y', S (Sum.inr y) (Sum.inl y') = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun y' ↦
      isClosed_eq (hentry _ _) continuous_const
  have h4 : IsClosed {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ | ∀ i, ∑ j, S i j = 1} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    induction (Finset.univ : Finset (Y ⊕ X)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hentry i a).add ih
  exact h1.inter (h2.inter (h3.inter h4))

/-- The bi-mapping polytope $\mathcal{S}$ is compact. -/
theorem isCompact_biMappingPolytope (X Y : Type*) [Fintype X] [Fintype Y] :
    IsCompact (biMappingPolytope X Y) := by
  let e : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ≃ₜ ((X ⊕ Y) → (Y ⊕ X) → ℝ) :=
    { toFun := fun M ↦ M
      invFun := fun M ↦ Matrix.of M
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have hbox : IsCompact (e ⁻¹' Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) :=
    e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_biMappingPolytope X Y) fun S hS i _ j _ ↦ ?_
  exact mem_Icc_of_mem_biMappingPolytope hS i j

/-- The binary vertex set $\mathcal{R} \subset \{0, 1\}^{(X \oplus Y) \times (Y \oplus X)}$ of the
bi-mapping polytope $\mathcal{S}$. -/
@[nolint defsWithUnderscore, expose]
def biMappingVertices (X Y : Type*) [Fintype X] [Fintype Y] :
    Set (Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :=
  {R ∈ biMappingPolytope X Y | ∀ i j, R i j = 0 ∨ R i j = 1}

/-- Definitional formula for `biMappingVertices`. -/
theorem biMappingVertices_def (X Y : Type*) [Fintype X] [Fintype Y] :
    biMappingVertices X Y =
      {R ∈ biMappingPolytope X Y | ∀ i j, R i j = 0 ∨ R i j = 1} :=
  rfl

/-- Membership characterization for `biMappingVertices`. -/
@[simp]
theorem mem_biMappingVertices_iff [Fintype X] [Fintype Y]
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} :
    R ∈ biMappingVertices X Y ↔
      R ∈ biMappingPolytope X Y ∧ ∀ i j, R i j = 0 ∨ R i j = 1 :=
  Iff.rfl

/-- Every binary vertex in $\mathcal{R}$ belongs to the bi-mapping polytope $\mathcal{S}$. -/
theorem biMappingVertices_subset_biMappingPolytope (X Y : Type*) [Fintype X] [Fintype Y] :
    biMappingVertices X Y ⊆ biMappingPolytope X Y :=
  fun _ hR ↦ hR.1

/-- Matrix representation $\mathbf{R} = \mathrm{diag}(\mathbf{F}, \mathbf{G}) \in \mathcal{R}$
of a bidirectional mapping pair $(f, g) \in (X \to Y) \times (Y \to X)$. -/
@[nolint defsWithUnderscore, expose]
def mappingPairToMatrix [DecidableEq X] [DecidableEq Y] (fg : (X → Y) × (Y → X)) :
    Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  blockMatrixOfPair (oneHotMatrix fg.1) (oneHotMatrix fg.2)

/-- Definitional formula for `mappingPairToMatrix`. -/
theorem mappingPairToMatrix_def [DecidableEq X] [DecidableEq Y] (fg : (X → Y) × (Y → X)) :
    mappingPairToMatrix fg = blockMatrixOfPair (oneHotMatrix fg.1) (oneHotMatrix fg.2) :=
  rfl

/-- Every mapping pair produces a matrix in `biMappingVertices X Y`. -/
theorem mappingPairToMatrix_mem_biMappingVertices [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (fg : (X → Y) × (Y → X)) :
    mappingPairToMatrix fg ∈ biMappingVertices X Y := by
  refine ⟨(blockMatrixOfPair_mem_biMappingPolytope_iff _ _).mpr ?_, ?_⟩
  · refine ⟨fun x y ↦ by dsimp [oneHotMatrix]; split_ifs <;> norm_num,
      fun y x ↦ by dsimp [oneHotMatrix]; split_ifs <;> norm_num,
      fun x ↦ by simp [oneHotMatrix], fun y ↦ by simp [oneHotMatrix]⟩
  · rintro (x | y) (y' | x')
    · dsimp [mappingPairToMatrix, blockMatrixOfPair, oneHotMatrix]
      split_ifs <;> simp
    · exact Or.inl rfl
    · exact Or.inl rfl
    · dsimp [mappingPairToMatrix, blockMatrixOfPair, oneHotMatrix]
      split_ifs <;> simp

private theorem biMappingVertices_fst_spec [Fintype X] [Fintype Y]
    (R : biMappingVertices X Y) (x : X) :
    R.1 (Sum.inl x) (Sum.inl (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (by rw [sum_inl_inl_eq_one_of_mem_biMappingPolytope R.2.1 x]; exact one_ne_zero)).choose) =
      1 := by
  have hne := (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (by rw [sum_inl_inl_eq_one_of_mem_biMappingPolytope R.2.1 x]; exact one_ne_zero)).choose_spec.2
  rcases R.2.2 (Sum.inl x) (Sum.inl _) with h0 | h1
  · exact absurd h0 hne
  · exact h1

private theorem biMappingVertices_snd_spec [Fintype X] [Fintype Y]
    (R : biMappingVertices X Y) (y : Y) :
    R.1 (Sum.inr y) (Sum.inr (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (by rw [sum_inr_inr_eq_one_of_mem_biMappingPolytope R.2.1 y]; exact one_ne_zero)).choose) =
      1 := by
  have hne := (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (by rw [sum_inr_inr_eq_one_of_mem_biMappingPolytope R.2.1 y]; exact one_ne_zero)).choose_spec.2
  rcases R.2.2 (Sum.inr y) (Sum.inr _) with h0 | h1
  · exact absurd h0 hne
  · exact h1

/-- Chosen bidirectional mapping pair `(f, g)` associated to a binary vertex $\mathbf{R} \in
\mathcal{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def matrixToMappingPair [Fintype X] [Fintype Y]
    (R : biMappingVertices X Y) : (X → Y) × (Y → X) :=
  (fun x ↦ (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (by rw [sum_inl_inl_eq_one_of_mem_biMappingPolytope R.2.1 x]; exact one_ne_zero)).choose,
   fun y ↦ (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (by rw [sum_inr_inr_eq_one_of_mem_biMappingPolytope R.2.1 y]; exact one_ne_zero)).choose)

/-- Explicit 1-to-1 correspondence between bidirectional mapping pairs
$(X \to Y) \times (Y \to X)$ and binary vertices $\mathcal{R}$ of the bi-mapping polytope. -/
@[nolint defsWithUnderscore, expose]
noncomputable def mappingPairEquivBiMappingVertices (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] :
    (X → Y) × (Y → X) ≃ biMappingVertices X Y where
  toFun fg := ⟨mappingPairToMatrix fg, mappingPairToMatrix_mem_biMappingVertices fg⟩
  invFun := matrixToMappingPair
  left_inv fg := by
    ext x
    · have h1 := biMappingVertices_fst_spec
        ⟨mappingPairToMatrix fg, mappingPairToMatrix_mem_biMappingVertices fg⟩ x
      simp only [mappingPairToMatrix_def, blockMatrixOfPair_inl_inl, oneHotMatrix_apply] at h1
      split_ifs at h1 with h
      · dsimp [matrixToMappingPair]; exact h.symm
      · norm_num at h1
    · have h2 := biMappingVertices_snd_spec
        ⟨mappingPairToMatrix fg, mappingPairToMatrix_mem_biMappingVertices fg⟩ x
      simp only [mappingPairToMatrix_def, blockMatrixOfPair_inr_inr, oneHotMatrix_apply] at h2
      split_ifs at h2 with h
      · dsimp [matrixToMappingPair]; exact h.symm
      · norm_num at h2
  right_inv R := by
    rcases R with ⟨M, hM⟩
    apply Subtype.ext
    ext (x | y) (y' | x')
    · simp only [matrixToMappingPair, mappingPairToMatrix_def, blockMatrixOfPair_inl_inl,
        oneHotMatrix_apply]
      have h1 := biMappingVertices_fst_spec ⟨M, hM⟩ x
      split_ifs with h
      · rw [← h]; exact h1.symm
      · by_contra hne
        rcases hM.2 (Sum.inl x) (Sum.inl y') with h0 | h1'
        · exact hne h0.symm
        · have hsum := sum_inl_inl_eq_one_of_mem_biMappingPolytope hM.1 x
          let y₀ := (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
            (by rw [sum_inl_inl_eq_one_of_mem_biMappingPolytope hM.1 x];
                exact one_ne_zero)).choose
          have hle : M (Sum.inl x) (Sum.inl y₀) + M (Sum.inl x) (Sum.inl y') ≤
              ∑ y₁ : Y, M (Sum.inl x) (Sum.inl y₁) :=
            Finset.add_le_sum (f := fun y₁ : Y ↦ M (Sum.inl x) (Sum.inl y₁))
              (fun y₁ _ ↦ hM.1.1 _ _)
              (Finset.mem_univ y₀) (Finset.mem_univ y') h
          linarith
    · exact (hM.1.2.1 x x').symm
    · exact (hM.1.2.2.1 y y').symm
    · simp only [matrixToMappingPair, mappingPairToMatrix_def, blockMatrixOfPair_inr_inr,
        oneHotMatrix_apply]
      have h2 := biMappingVertices_snd_spec ⟨M, hM⟩ y
      split_ifs with h
      · rw [← h]; exact h2.symm
      · by_contra hne
        rcases hM.2 (Sum.inr y) (Sum.inr x') with h0 | h1'
        · exact hne h0.symm
        · have hsum := sum_inr_inr_eq_one_of_mem_biMappingPolytope hM.1 y
          let x₀ := (Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
            (by rw [sum_inr_inr_eq_one_of_mem_biMappingPolytope hM.1 y];
                exact one_ne_zero)).choose
          have hle : M (Sum.inr y) (Sum.inr x₀) + M (Sum.inr y) (Sum.inr x') ≤
              ∑ x₁ : X, M (Sum.inr y) (Sum.inr x₁) :=
            Finset.add_le_sum (f := fun x₁ : X ↦ M (Sum.inr y) (Sum.inr x₁))
              (fun x₁ _ ↦ hM.1.1 _ _)
              (Finset.mem_univ x₀) (Finset.mem_univ x') h
          linarith

@[simp]
theorem mappingPairEquivBiMappingVertices_apply [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (fg : (X → Y) × (Y → X)) :
    (mappingPairEquivBiMappingVertices X Y fg).1 = mappingPairToMatrix fg := by
  dsimp [mappingPairEquivBiMappingVertices]

/-- Every vertex $\mathbf{R} \in \mathcal{R}$ has squared Frobenius norm $n + m$. -/
theorem entrywiseFrobNormSq_eq_card_of_mem_biMappingVertices [Fintype X] [Fintype Y]
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y) :
    entrywiseFrobNormSq R = (Fintype.card (X ⊕ Y) : ℝ) := by
  simp only [entrywiseFrobNormSq_def]
  have hsq : ∀ i j, R i j ^ 2 = R i j := fun i j ↦ by
    rcases hR.2 i j with h0 | h1
    · simp [h0]
    · simp [h1]
  simp only [hsq, hR.1.2.2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The vertex set $\mathcal{R}$ is finite. -/
theorem finite_biMappingVertices (X Y : Type*) [Fintype X] [Fintype Y] :
    (biMappingVertices X Y).Finite := by
  classical
  have hsub : biMappingVertices X Y ⊆
      Set.range (fun fg : (X → Y) × (Y → X) ↦ (mappingPairEquivBiMappingVertices X Y fg).1) := by
    intro R hR
    exact ⟨(mappingPairEquivBiMappingVertices X Y).symm ⟨R, hR⟩,
      congrArg Subtype.val ((mappingPairEquivBiMappingVertices X Y).apply_symm_apply ⟨R, hR⟩)⟩
  exact (Set.finite_range _).subset hsub

/-- When $X$ and $Y$ are nonempty, $\mathcal{R}$ is nonempty. -/
theorem nonempty_biMappingVertices (X Y : Type*) [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] : (biMappingVertices X Y).Nonempty := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨mappingPairToMatrix (fun _ ↦ y₀, fun _ ↦ x₀),
    mappingPairToMatrix_mem_biMappingVertices _⟩

/-- When $X$ and $Y$ are nonempty, the bi-mapping polytope $\mathcal{S}$ is nonempty. -/
theorem nonempty_biMappingPolytope (X Y : Type*) [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] : (biMappingPolytope X Y).Nonempty :=
  (nonempty_biMappingVertices X Y).mono (biMappingVertices_subset_biMappingPolytope X Y)

/-- Convex hull characterization: the bi-mapping polytope $\mathcal{S}$ is the convex hull of
its binary vertices $\mathcal{R}$ (generalized Birkhoff--von Neumann theorem for row-stochastic
block matrices). -/
theorem convexHull_biMappingVertices_eq (X Y : Type*) [Fintype X] [Fintype Y] :
    convexHull ℝ (biMappingVertices X Y) = biMappingPolytope X Y := by
  classical
  refine le_antisymm
    ((convex_biMappingPolytope X Y).convexHull_subset_iff.mpr
      (biMappingVertices_subset_biMappingPolytope X Y)) ?_
  intro S hS
  let fracSet : Matrix (X ⊕ Y) (Y ⊕ X) ℝ → Finset ((X ⊕ Y) × (Y ⊕ X)) :=
    fun M ↦ Finset.univ.filter fun p : (X ⊕ Y) × (Y ⊕ X) ↦ 0 < M p.1 p.2 ∧ M p.1 p.2 < 1
  suffices hgen : ∀ k : ℕ, ∀ M ∈ biMappingPolytope X Y, (fracSet M).card ≤ k →
      M ∈ convexHull ℝ (biMappingVertices X Y) from hgen _ S hS le_rfl
  intro k
  induction k with
  | zero =>
    intro M hM hcard
    have hempty : fracSet M = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine subset_convexHull ℝ _ ⟨hM, fun i j ↦ ?_⟩
    have hmem : (i, j) ∉ fracSet M := by rw [hempty]; exact Finset.notMem_empty _
    simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hmem
    have hcc := mem_Icc_of_mem_biMappingPolytope hM i j
    rcases hmem with hle0 | hge1
    · exact Or.inl (le_antisymm hle0 hcc.1)
    · exact Or.inr (le_antisymm hcc.2 hge1)
  | succ k ih =>
    intro M hM hcard
    by_cases hzero : fracSet M = ∅
    · exact ih M hM (by rw [hzero]; simp)
    · obtain ⟨⟨h, j₁⟩, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
      simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hex₂ : ∃ j₂ : Y ⊕ X, j₂ ≠ j₁ ∧ 0 < M h j₂ ∧ M h j₂ < 1 := by
        by_contra hall
        push Not at hall
        have hsum1 : ∑ j : Y ⊕ X, M h j = 1 := hM.2.2.2 h
        have hother : ∀ j ∈ Finset.univ.erase j₁, M h j = 0 := by
          intro j hj
          have hne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
          have hcc := mem_Icc_of_mem_biMappingPolytope hM h j
          by_cases hpos : 0 < M h j
          · have hge1 : 1 ≤ M h j := hall j hne hpos
            have hle : M h j₁ + M h j ≤ ∑ j₀ : Y ⊕ X, M h j₀ :=
              Finset.add_le_sum (fun j₀ _ ↦ hM.1 h j₀)
                (Finset.mem_univ j₁) (Finset.mem_univ j) (Ne.symm hne)
            linarith
          · exact le_antisymm (not_lt.mp hpos) hcc.1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
          Finset.sum_eq_zero hother, add_zero] at hsum1
        linarith
      obtain ⟨j₂, hjne, hj₂_pos, hj₂_lt⟩ := hex₂
      let s := M h j₁ + M h j₂
      have hs_pos : 0 < s := by linarith
      have hs_le : s ≤ 1 := by
        have hle : M h j₁ + M h j₂ ≤ ∑ j₀ : Y ⊕ X, M h j₀ :=
          Finset.add_le_sum (fun j₀ _ ↦ hM.1 h j₀)
            (Finset.mem_univ j₁) (Finset.mem_univ j₂) (Ne.symm hjne)
        linarith [hM.2.2.2 h]
      let M₁ : Matrix (X ⊕ Y) (Y ⊕ X) ℝ := Matrix.of fun i j ↦
        if i = h ∧ j = j₁ then s else if i = h ∧ j = j₂ then 0 else M i j
      let M₂ : Matrix (X ⊕ Y) (Y ⊕ X) ℝ := Matrix.of fun i j ↦
        if i = h ∧ j = j₁ then 0 else if i = h ∧ j = j₂ then s else M i j
      have hM₁_mem : M₁ ∈ biMappingPolytope X Y := by
        refine ⟨fun i j ↦ ?_, fun x x' ↦ ?_, fun y y' ↦ ?_, fun i ↦ ?_⟩
        · dsimp [M₁]; split_ifs <;> linarith [hM.1 i j]
        · dsimp [M₁]
          have h0 := hM.2.1 x x'
          split_ifs with c1 c2
          · exfalso; rw [c1.1, c1.2] at h0; linarith
          · rfl
          · exact h0
        · dsimp [M₁]
          have h0 := hM.2.2.1 y y'
          split_ifs with c1 c2
          · exfalso; rw [c1.1, c1.2] at h0; linarith
          · rfl
          · exact h0
        · by_cases hih : i = h
          · subst hih
            have hrow : ∑ j : Y ⊕ X, M₁ i j = ∑ j : Y ⊕ X, M i j := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
                ← Finset.add_sum_erase (Finset.univ.erase j₁) _
                  (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₂⟩),
                ← Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ j₁),
                ← Finset.add_sum_erase (Finset.univ.erase j₁) (fun j ↦ M i j)
                  (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₂⟩)]
              have h1 : M₁ i j₁ = s := by simp [M₁]
              have h2 : M₁ i j₂ = 0 := by simp [M₁, hjne]
              have hrest : ∀ j ∈ (Finset.univ.erase j₁).erase j₂, M₁ i j = M i j := by
                intro j hj
                have hne₂ : j ≠ j₂ := (Finset.mem_erase.mp hj).1
                have hne₁ : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [M₁, hne₁, hne₂]
              rw [h1, h2, Finset.sum_congr rfl hrest]
              dsimp [s]; ring
            rw [hrow, hM.2.2.2 i]
          · have hrow : ∀ j : Y ⊕ X, M₁ i j = M i j := fun j ↦ by simp [M₁, hih]
            simp only [hrow, hM.2.2.2 i]
      have hM₂_mem : M₂ ∈ biMappingPolytope X Y := by
        refine ⟨fun i j ↦ ?_, fun x x' ↦ ?_, fun y y' ↦ ?_, fun i ↦ ?_⟩
        · dsimp [M₂]; split_ifs <;> linarith [hM.1 i j]
        · dsimp [M₂]
          have h0 := hM.2.1 x x'
          split_ifs with c1 c2
          · rfl
          · exfalso; rw [c2.1, c2.2] at h0; linarith
          · exact h0
        · dsimp [M₂]
          have h0 := hM.2.2.1 y y'
          split_ifs with c1 c2
          · rfl
          · exfalso; rw [c2.1, c2.2] at h0; linarith
          · exact h0
        · by_cases hih : i = h
          · subst hih
            have hrow : ∑ j : Y ⊕ X, M₂ i j = ∑ j : Y ⊕ X, M i j := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
                ← Finset.add_sum_erase (Finset.univ.erase j₁) _
                  (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₂⟩),
                ← Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ j₁),
                ← Finset.add_sum_erase (Finset.univ.erase j₁) (fun j ↦ M i j)
                  (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₂⟩)]
              have h1 : M₂ i j₁ = 0 := by simp [M₂]
              have h2 : M₂ i j₂ = s := by simp [M₂, hjne]
              have hrest : ∀ j ∈ (Finset.univ.erase j₁).erase j₂, M₂ i j = M i j := by
                intro j hj
                have hne₂ : j ≠ j₂ := (Finset.mem_erase.mp hj).1
                have hne₁ : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [M₂, hne₁, hne₂]
              rw [h1, h2, Finset.sum_congr rfl hrest]
              dsimp [s]; ring
            rw [hrow, hM.2.2.2 i]
          · have hrow : ∀ j : Y ⊕ X, M₂ i j = M i j := fun j ↦ by simp [M₂, hih]
            simp only [hrow, hM.2.2.2 i]
      have hsub₁ : fracSet M₁ ⊆ (fracSet M).erase (h, j₂) := by
        intro p hp'
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq; subst heq; simp [M₁, hjne] at hp'
        · simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hc1 : p.1 = h ∧ p.2 = j₁
          · rw [hc1.1, hc1.2]
            exact ⟨hp.1, hp.2⟩
          · have hc2 : ¬ (p.1 = h ∧ p.2 = j₂) := by
              rintro ⟨h1, h2⟩; subst h1 h2; simp [M₁, hjne] at hp'
            have heq : M₁ p.1 p.2 = M p.1 p.2 := by simp [M₁, hc1, hc2]
            rwa [heq] at hp'
      have hsub₂ : fracSet M₂ ⊆ (fracSet M).erase (h, j₁) := by
        intro p hp'
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq; subst heq; simp [M₂] at hp'
        · simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hc2 : p.1 = h ∧ p.2 = j₂
          · rw [hc2.1, hc2.2]
            exact ⟨hj₂_pos, hj₂_lt⟩
          · have hc1 : ¬ (p.1 = h ∧ p.2 = j₁) := by
              rintro ⟨h1, h2⟩; subst h1 h2; simp [M₂] at hp'
            have heq : M₂ p.1 p.2 = M p.1 p.2 := by simp [M₂, hc1, hc2]
            rwa [heq] at hp'
      have hmem_j₂ : (h, j₂) ∈ fracSet M := by
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj₂_pos, hj₂_lt⟩
      have hmem_j₁ : (h, j₁) ∈ fracSet M := by
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      have hcard₁ : (fracSet M₁).card ≤ k := by
        have hlt : (fracSet M₁).card < (fracSet M).card :=
          (Finset.card_le_card hsub₁).trans_lt (Finset.card_erase_lt_of_mem hmem_j₂)
        omega
      have hcard₂ : (fracSet M₂).card ≤ k := by
        have hlt : (fracSet M₂).card < (fracSet M).card :=
          (Finset.card_le_card hsub₂).trans_lt (Finset.card_erase_lt_of_mem hmem_j₁)
        omega
      let α := M h j₁ / s
      have hα_nonneg : 0 ≤ α := div_nonneg hp.1.le hs_pos.le
      have h1α_nonneg : 0 ≤ 1 - α := by
        dsimp [α]; rw [sub_nonneg, div_le_one hs_pos]; linarith
      have hcomb : α • M₁ + (1 - α) • M₂ = M := by
        ext i j
        change α * (if i = h ∧ j = j₁ then s else if i = h ∧ j = j₂ then 0 else M i j) +
          (1 - α) * (if i = h ∧ j = j₁ then 0 else if i = h ∧ j = j₂ then s else M i j) = M i j
        by_cases hc1 : i = h ∧ j = j₁
        · split_ifs
          dsimp [α]
          rw [div_mul_cancel₀ _ hs_pos.ne', mul_zero, add_zero, hc1.1, hc1.2]
        · by_cases hc2 : i = h ∧ j = j₂
          · split_ifs
            dsimp [α]
            rw [mul_zero, zero_add, sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne', hc2.1, hc2.2]
            dsimp [s]
            ring
          · split_ifs
            ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (biMappingVertices X Y))
        (ih M₁ hM₁_mem hcard₁) (ih M₂ hM₂_mem hcard₂) hα_nonneg h1α_nonneg (add_sub_cancel _ _)

end BiMappingPolytope

/-! ### Block Distance Matrices, Matrix Distortion, and Quadratic Relaxation -/

section RelaxationDefinitions

variable {X : Type*} {Y : Type*}

/-- Block distance matrix $\mathbf{V} = \mathrm{diag}(\mathbf{X}, \mathbf{Y}) \in
\mathbb{R}^{(X \oplus Y) \times (X \oplus Y)}$. -/
@[nolint defsWithUnderscore, expose]
def blockV (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  Matrix.fromBlocks (distMatrix X) 0 0 (distMatrix Y)

/-- Definitional formula for `blockV`. -/
theorem blockV_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    blockV X Y = Matrix.fromBlocks (distMatrix X) 0 0 (distMatrix Y) :=
  rfl

@[simp]
theorem blockV_inl_inl [PseudoMetricSpace X] [PseudoMetricSpace Y] (x x' : X) :
    blockV X Y (Sum.inl x) (Sum.inl x') = dist x x' :=
  rfl

@[simp]
theorem blockV_inl_inr [PseudoMetricSpace X] [PseudoMetricSpace Y] (x : X) (y : Y) :
    blockV X Y (Sum.inl x) (Sum.inr y) = 0 :=
  rfl

@[simp]
theorem blockV_inr_inl [PseudoMetricSpace X] [PseudoMetricSpace Y] (y : Y) (x : X) :
    blockV X Y (Sum.inr y) (Sum.inl x) = 0 :=
  rfl

@[simp]
theorem blockV_inr_inr [PseudoMetricSpace X] [PseudoMetricSpace Y] (y y' : Y) :
    blockV X Y (Sum.inr y) (Sum.inr y') = dist y y' :=
  rfl

/-- Symmetry of `blockV`. -/
@[simp]
theorem blockV_transpose (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    (blockV X Y)ᵀ = blockV X Y := by
  ext (x | y) (x' | y') <;> simp [dist_comm]

/-- Block distance matrix $\mathbf{U} = \mathrm{diag}(\mathbf{Y}, \mathbf{X}) \in
\mathbb{R}^{(Y \oplus X) \times (Y \oplus X)}$. -/
@[nolint defsWithUnderscore, expose]
def blockU (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Matrix (Y ⊕ X) (Y ⊕ X) ℝ :=
  Matrix.fromBlocks (distMatrix Y) 0 0 (distMatrix X)

/-- Definitional formula for `blockU`. -/
theorem blockU_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    blockU X Y = Matrix.fromBlocks (distMatrix Y) 0 0 (distMatrix X) :=
  rfl

@[simp]
theorem blockU_inl_inl [PseudoMetricSpace X] [PseudoMetricSpace Y] (y y' : Y) :
    blockU X Y (Sum.inl y) (Sum.inl y') = dist y y' :=
  rfl

@[simp]
theorem blockU_inl_inr [PseudoMetricSpace X] [PseudoMetricSpace Y] (y : Y) (x : X) :
    blockU X Y (Sum.inl y) (Sum.inr x) = 0 :=
  rfl

@[simp]
theorem blockU_inr_inl [PseudoMetricSpace X] [PseudoMetricSpace Y] (x : X) (y : Y) :
    blockU X Y (Sum.inr x) (Sum.inl y) = 0 :=
  rfl

@[simp]
theorem blockU_inr_inr [PseudoMetricSpace X] [PseudoMetricSpace Y] (x x' : X) :
    blockU X Y (Sum.inr x) (Sum.inr x') = dist x x' :=
  rfl

/-- Symmetry of `blockU`. -/
@[simp]
theorem blockU_transpose (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    (blockU X Y)ᵀ = blockU X Y := by
  ext (y | x) (y' | x') <;> simp [dist_comm]

/-- Off-diagonal block distance matrix $\mathbf{W} = \begin{bmatrix} 0 & \mathbf{Y} \\
\mathbf{X} & 0 \end{bmatrix} \in \mathbb{R}^{(Y \oplus X) \times (X \oplus Y)}$. -/
@[nolint defsWithUnderscore, expose]
def blockW (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Matrix (Y ⊕ X) (X ⊕ Y) ℝ :=
  Matrix.fromBlocks 0 (distMatrix Y) (distMatrix X) 0

/-- Definitional formula for `blockW`. -/
theorem blockW_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    blockW X Y = Matrix.fromBlocks 0 (distMatrix Y) (distMatrix X) 0 :=
  rfl

@[simp]
theorem blockW_inl_inl [PseudoMetricSpace X] [PseudoMetricSpace Y] (y : Y) (x : X) :
    blockW X Y (Sum.inl y) (Sum.inl x) = 0 :=
  rfl

@[simp]
theorem blockW_inl_inr [PseudoMetricSpace X] [PseudoMetricSpace Y] (y y' : Y) :
    blockW X Y (Sum.inl y) (Sum.inr y') = dist y y' :=
  rfl

@[simp]
theorem blockW_inr_inl [PseudoMetricSpace X] [PseudoMetricSpace Y] (x x' : X) :
    blockW X Y (Sum.inr x) (Sum.inl x') = dist x x' :=
  rfl

@[simp]
theorem blockW_inr_inr [PseudoMetricSpace X] [PseudoMetricSpace Y] (x : X) (y : Y) :
    blockW X Y (Sum.inr x) (Sum.inr y) = 0 :=
  rfl

/-- Distance difference matrix
$\mathbf{D}(\mathbf{R}) = \mathbf{V} - \mathbf{R}\mathbf{U}\mathbf{R}^T + \mathbf{R}\mathbf{W} -
\mathbf{W}^T\mathbf{R}^T$. -/
@[nolint defsWithUnderscore, expose]
def diffMatrix (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  blockV X Y - R * blockU X Y * Rᵀ + R * blockW X Y - (blockW X Y)ᵀ * Rᵀ

/-- Definitional formula for `diffMatrix`. -/
theorem diffMatrix_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    diffMatrix X Y R =
      blockV X Y - R * blockU X Y * Rᵀ + R * blockW X Y - (blockW X Y)ᵀ * Rᵀ :=
  rfl

/-- Entrywise absolute symmetry of `diffMatrix X Y R` for every matrix $\mathbf{R}$ in the
bi-mapping polytope $\mathcal{S}$: `diffMatrix X Y R` is symmetric on the diagonal blocks and
skew-symmetric on the off-diagonal blocks. -/
theorem abs_diffMatrix_transpose {X Y : Type*} [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingPolytope X Y) (i j : X ⊕ Y) :
    |diffMatrix X Y R j i| = |diffMatrix X Y R i j| := by
  rcases i with x | y <;> rcases j with x' | y'
  · have heq : diffMatrix X Y R (Sum.inl x') (Sum.inl x) =
        diffMatrix X Y R (Sum.inl x) (Sum.inl x') := by
      simp only [diffMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_sum_type, blockV_inl_inl, blockU_inl_inl,
        blockU_inl_inr, blockW_inl_inl, blockW_inr_inl, hR.2.1, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, sub_zero, dist_comm x' x, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm (f := fun a₁ a₁_1 ↦
        R (Sum.inl x') (Sum.inl a₁_1) * dist a₁_1 a₁ * R (Sum.inl x) (Sum.inl a₁))]
      refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [dist_comm y₂ y₁]
      ring
    rw [heq]
  · have hneg : diffMatrix X Y R (Sum.inr y') (Sum.inl x) =
        -diffMatrix X Y R (Sum.inl x) (Sum.inr y') := by
      simp only [diffMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_sum_type, blockV_inl_inr, blockV_inr_inl,
        blockU_inl_inl, blockU_inl_inr, blockU_inr_inl, blockU_inr_inr, blockW_inl_inl,
        blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, hR.2.1, hR.2.2.1, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, sub_zero]
      simp only [dist_comm _ x, mul_comm]
      ring
    rw [hneg, abs_neg]
  · have hneg : diffMatrix X Y R (Sum.inl x') (Sum.inr y) =
        -diffMatrix X Y R (Sum.inr y) (Sum.inl x') := by
      simp only [diffMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_sum_type, blockV_inl_inr, blockV_inr_inl,
        blockU_inl_inl, blockU_inl_inr, blockU_inr_inl, blockU_inr_inr, blockW_inl_inl,
        blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, hR.2.1, hR.2.2.1, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, sub_zero]
      simp only [dist_comm _ y, mul_comm]
      ring
    rw [hneg, abs_neg]
  · have heq : diffMatrix X Y R (Sum.inr y') (Sum.inr y) =
        diffMatrix X Y R (Sum.inr y) (Sum.inr y') := by
      simp only [diffMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_sum_type, blockV_inr_inr, blockU_inr_inl,
        blockU_inr_inr, blockW_inl_inr, blockW_inr_inr, hR.2.2.1, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero, sub_zero, dist_comm y' y, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm (f := fun a₂ a₂_1 ↦
        R (Sum.inr y') (Sum.inr a₂_1) * dist a₂_1 a₂ * R (Sum.inr y) (Sum.inr a₂))]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [dist_comm x₂ x₁]
      ring
    rw [heq]

/-- Entry evaluation of `diffMatrix X Y (mappingPairToMatrix (f, g))` across all four blocks. -/
theorem diffMatrix_mappingPairToMatrix [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) (g : Y → X) :
    (∀ x x', diffMatrix X Y (mappingPairToMatrix (f, g)) (Sum.inl x) (Sum.inl x') =
      dist x x' - dist (f x) (f x')) ∧
    (∀ x y, diffMatrix X Y (mappingPairToMatrix (f, g)) (Sum.inl x) (Sum.inr y) =
      dist (f x) y - dist x (g y)) ∧
    (∀ y x, diffMatrix X Y (mappingPairToMatrix (f, g)) (Sum.inr y) (Sum.inl x) =
      dist (g y) x - dist y (f x)) ∧
    (∀ y y', diffMatrix X Y (mappingPairToMatrix (f, g)) (Sum.inr y) (Sum.inr y') =
      dist y y' - dist (g y) (g y')) := by
  refine ⟨fun x x' ↦ ?_, fun x y ↦ ?_, fun y x ↦ ?_, fun y y' ↦ ?_⟩
  · simp [diffMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, mappingPairToMatrix,
      oneHotMatrix]
  · simp [diffMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, mappingPairToMatrix,
      oneHotMatrix, dist_comm]
  · simp [diffMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, mappingPairToMatrix,
      oneHotMatrix, dist_comm]
  · simp [diffMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, mappingPairToMatrix,
      oneHotMatrix]

/-- Matrix distortion $\mathrm{dis}(\mathbf{R}) = \|\mathbf{V} - \mathbf{R}\mathbf{U}\mathbf{R}^T
+ \mathbf{R}\mathbf{W} - \mathbf{W}^T\mathbf{R}^T\|_\infty$. -/
@[nolint defsWithUnderscore, expose]
def matrixDistortion (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : ℝ :=
  entrywiseSupNorm (diffMatrix X Y R)

/-- Definitional formula for `matrixDistortion`. -/
theorem matrixDistortion_def (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    matrixDistortion X Y R = entrywiseSupNorm (diffMatrix X Y R) :=
  rfl

/-- Matrix distortion of `mappingPairToMatrix (f, g)` coincides with the relational distortion
$\mathrm{dis}(R(f, g))$. -/
theorem matrixDistortion_mappingPairToMatrix [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (g : Y → X) :
    matrixDistortion X Y (mappingPairToMatrix (f, g)) = Metric.distortion (mappingPairRel f g) := by
  have hfin : Metric.edistortion (mappingPairRel f g) ≠ ⊤ :=
    Metric.edistortion_ne_top_of_boundedSpace (mappingPairRel f g)
  have hblk := diffMatrix_mappingPairToMatrix f g
  refine le_antisymm ?_ ?_
  · rw [matrixDistortion_def, entrywiseSupNorm_le_iff]
    rintro (x | y) (x' | y')
    · rw [hblk.1 x x']
      exact Metric.abs_dist_sub_le_distortion hfin
        (p := (x, f x)) (q := (x', f x'))
        (mem_mappingPairRel_iff.mpr (Or.inl rfl)) (mem_mappingPairRel_iff.mpr (Or.inl rfl))
    · rw [hblk.2.1 x y', abs_sub_comm]
      exact Metric.abs_dist_sub_le_distortion hfin
        (p := (x, f x)) (q := (g y', y'))
        (mem_mappingPairRel_iff.mpr (Or.inl rfl)) (mem_mappingPairRel_iff.mpr (Or.inr rfl))
    · rw [hblk.2.2.1 y x']
      exact Metric.abs_dist_sub_le_distortion hfin
        (p := (g y, y)) (q := (x', f x'))
        (mem_mappingPairRel_iff.mpr (Or.inr rfl)) (mem_mappingPairRel_iff.mpr (Or.inl rfl))
    · rw [hblk.2.2.2 y y', abs_sub_comm]
      exact Metric.abs_dist_sub_le_distortion hfin
        (p := (g y, y)) (q := (g y', y'))
        (mem_mappingPairRel_iff.mpr (Or.inr rfl)) (mem_mappingPairRel_iff.mpr (Or.inr rfl))
  · have hed : Metric.edistortion (mappingPairRel f g) ≤
        ENNReal.ofReal (matrixDistortion X Y (mappingPairToMatrix (f, g))) := by
      rw [Metric.edistortion_le_iff]
      rintro p hp q hq
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      rw [mem_mappingPairRel_iff] at hp hq
      rcases hp with hfp | hgp <;> rcases hq with hfq | hgq
      · rw [← hfp, ← hfq, ← hblk.1 p.1 q.1]
        exact abs_apply_le_entrywiseSupNorm _ _ _
      · rw [← hfp, ← hgq, abs_sub_comm, ← hblk.2.1 p.1 q.2]
        exact abs_apply_le_entrywiseSupNorm _ _ _
      · rw [← hgp, ← hfq, ← hblk.2.2.1 p.2 q.1]
        exact abs_apply_le_entrywiseSupNorm _ _ _
      · rw [← hgp, ← hgq, abs_sub_comm, ← hblk.2.2.2 p.2 q.2]
        exact abs_apply_le_entrywiseSupNorm _ _ _
    rw [Metric.distortion_def]
    calc (Metric.edistortion (mappingPairRel f g)).toReal
        ≤ (ENNReal.ofReal (matrixDistortion X Y (mappingPairToMatrix (f, g)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      _ = matrixDistortion X Y (mappingPairToMatrix (f, g)) :=
          ENNReal.toReal_ofReal (entrywiseSupNorm_nonneg _)

/-- Equation ($\star$): for finite nonempty metric spaces $X$ and $Y$, the Gromov--Hausdorff
distance equals half the minimum of $\mathrm{dis}(\mathbf{R})$ over $\mathbf{R} \in \mathcal{R}$. -/
theorem ghDist_eq_half_sInf_matrixDistortion (X Y : Type*) [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [MetricSpace X] [MetricSpace Y] :
    GromovHausdorff.ghDist X Y =
      (1 / 2) * sInf (matrixDistortion X Y '' biMappingVertices X Y) := by
  classical
  have himg : matrixDistortion X Y '' biMappingVertices X Y =
      Set.range (fun fg : (X → Y) × (Y → X) ↦ Metric.distortion (mappingPairRel fg.1 fg.2)) := by
    ext d
    simp only [mem_image, mem_range, Prod.exists]
    constructor
    · rintro ⟨R, hR, rfl⟩
      let fg := (mappingPairEquivBiMappingVertices X Y).symm ⟨R, hR⟩
      have hfg : mappingPairToMatrix fg = R := by
        rw [← mappingPairEquivBiMappingVertices_apply]
        exact congrArg Subtype.val
          ((mappingPairEquivBiMappingVertices X Y).apply_symm_apply ⟨R, hR⟩)
      exact ⟨fg.1, fg.2, by rw [← matrixDistortion_mappingPairToMatrix, hfg]⟩
    · rintro ⟨f, g, rfl⟩
      exact ⟨mappingPairToMatrix (f, g), mappingPairToMatrix_mem_biMappingVertices (f, g),
        matrixDistortion_mappingPairToMatrix f g⟩
  rw [himg, GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    ← Metric.kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist,
    Metric.kaltonOstrovskiiEGHDist_def, ENNReal.toReal_div]
  simp only [ENNReal.toReal_ofNat]
  rw [div_eq_mul_inv, mul_comm, one_div]
  congr 1
  let S : Set ℝ :=
    Set.range (fun fg : (X → Y) × (Y → X) ↦ Metric.distortion (mappingPairRel fg.1 fg.2))
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨fg, rfl⟩; exact Metric.distortion_nonneg (mappingPairRel fg.1 fg.2)⟩
  obtain ⟨fg₀, -, hfg₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun fg : (X → Y) × (Y → X) ↦ Metric.distortion (mappingPairRel fg.1 fg.2))
    Finset.univ_nonempty
  have hfg₀ : Metric.distortion (mappingPairRel fg₀.1 fg₀.2) = sInf S :=
    le_antisymm (le_csInf hS_ne (by rintro _ ⟨fg, rfl⟩; exact hfg₀_min fg (Finset.mem_univ fg)))
      (csInf_le hS_bdd ⟨fg₀, rfl⟩)
  have hfin_all : ∀ (f : X → Y) (g : Y → X), Metric.edistortion (mappingPairRel f g) ≠ ⊤ :=
    fun f g ↦ Metric.edistortion_ne_top_of_boundedSpace (mappingPairRel f g)
  have hiInf_eq : (⨅ (f : X → Y) (g : Y → X),
      max (max (Metric.mapEDistortion f) (Metric.mapEDistortion g))
        (Metric.pairECodistortion f g)) =
      Metric.edistortion (mappingPairRel fg₀.1 fg₀.2) := by
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le fg₀.1 fg₀.2 (max_le (max_le ?_ ?_) ?_)
      · exact Metric.mapEDistortion_le_iff.mpr fun x x' ↦
          Metric.edist_dist_le_edistortion
            (p := (x, fg₀.1 x)) (q := (x', fg₀.1 x'))
            (mem_mappingPairRel_iff.mpr (Or.inl rfl)) (mem_mappingPairRel_iff.mpr (Or.inl rfl))
      · exact Metric.mapEDistortion_le_iff.mpr fun y y' ↦ by
          rw [edist_comm]
          exact Metric.edist_dist_le_edistortion
            (p := (fg₀.2 y, y)) (q := (fg₀.2 y', y'))
            (mem_mappingPairRel_iff.mpr (Or.inr rfl)) (mem_mappingPairRel_iff.mpr (Or.inr rfl))
      · exact Metric.pairECodistortion_le_iff.mpr fun x y ↦
          Metric.edist_dist_le_edistortion
            (p := (x, fg₀.1 x)) (q := (fg₀.2 y, y))
            (mem_mappingPairRel_iff.mpr (Or.inl rfl)) (mem_mappingPairRel_iff.mpr (Or.inr rfl))
    · refine le_iInf₂ fun f g ↦ ?_
      have hle : Metric.edistortion (mappingPairRel f g) ≤
          max (max (Metric.mapEDistortion f) (Metric.mapEDistortion g))
            (Metric.pairECodistortion f g) := by
        rw [Metric.edistortion_le_iff]
        rintro p hp q hq
        rw [mem_mappingPairRel_iff] at hp hq
        rcases hp with hfp | hgp <;> rcases hq with hfq | hgq
        · rw [← hfp, ← hfq]
          exact (Metric.edist_dist_le_mapEDistortion f p.1 q.1).trans
            (le_max_of_le_left (le_max_left _ _))
        · rw [← hfp, ← hgq]
          exact (Metric.edist_dist_le_pairECodistortion f g p.1 q.2).trans (le_max_right _ _)
        · rw [← hgp, ← hfq, dist_comm (g p.2) q.1, dist_comm p.2 (f q.1)]
          exact (Metric.edist_dist_le_pairECodistortion f g q.1 p.2).trans (le_max_right _ _)
        · rw [← hgp, ← hgq, edist_comm]
          exact (Metric.edist_dist_le_mapEDistortion g p.2 q.2).trans
            (le_max_of_le_left (le_max_right _ _))
      have hreal : Metric.distortion (mappingPairRel fg₀.1 fg₀.2) ≤
          Metric.distortion (mappingPairRel f g) := by
        rw [hfg₀]; exact csInf_le hS_bdd ⟨(f, g), rfl⟩
      have hed_le : Metric.edistortion (mappingPairRel fg₀.1 fg₀.2) ≤
          Metric.edistortion (mappingPairRel f g) := by
        rw [← Metric.ofReal_distortion (hfin_all fg₀.1 fg₀.2),
          ← Metric.ofReal_distortion (hfin_all f g),
          ENNReal.ofReal_le_ofReal_iff (Metric.distortion_nonneg _)]
        exact hreal
      exact hed_le.trans hle
  rw [hiInf_eq, ← Metric.distortion_def (mappingPairRel fg₀.1 fg₀.2), hfg₀]

/-- The finite set $\Delta = \{|d_X(x, x') - d_Y(y, y')| : x, x' \in X, y, y' \in Y\}$ of
candidate distance differences between $X$ and $Y$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def distortionDiffSet (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] : Finset ℝ :=
  ((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)).image
    fun p : (X × X) × (Y × Y) ↦ |dist p.1.1 p.1.2 - dist p.2.1 p.2.2|

/-- Definitional formula for `distortionDiffSet`. -/
theorem distortionDiffSet_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    distortionDiffSet X Y =
      ((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)).image
        fun p : (X × X) × (Y × Y) ↦ |dist p.1.1 p.1.2 - dist p.2.1 p.2.2| :=
  rfl

/-- Every matrix distortion $\mathrm{dis}(\mathbf{R})$ for $\mathbf{R} \in \mathcal{R}$ lies
in $\Delta = \mathrm{distortionDiffSet}\ X\ Y$. -/
theorem matrixDistortion_mem_distortionDiffSet [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) :
    matrixDistortion X Y R ∈ distortionDiffSet X Y := by
  classical
  let fg := (mappingPairEquivBiMappingVertices X Y).symm ⟨R, hR⟩
  have hfg : mappingPairToMatrix fg = R := by
    rw [← mappingPairEquivBiMappingVertices_apply]
    exact congrArg Subtype.val
      ((mappingPairEquivBiMappingVertices X Y).apply_symm_apply ⟨R, hR⟩)
  rw [← hfg, matrixDistortion_def]
  obtain ⟨i, j, hij⟩ := exists_abs_apply_eq_entrywiseSupNorm
    (diffMatrix X Y (mappingPairToMatrix fg))
  rw [← hij]
  have hblk := diffMatrix_mappingPairToMatrix fg.1 fg.2
  simp only [distortionDiffSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  rcases i with x | y <;> rcases j with x' | y'
  · exact ⟨x, x', fg.1 x, fg.1 x', by rw [hblk.1]⟩
  · exact ⟨x, fg.2 y', fg.1 x, y', by rw [abs_sub_comm, hblk.2.1]⟩
  · exact ⟨fg.2 y, x', y, fg.1 x', by rw [hblk.2.2.1]⟩
  · exact ⟨fg.2 y, fg.2 y', y, y', by rw [abs_sub_comm, hblk.2.2.2]⟩

/-- The distortion gap $\rho(X, Y) = \min\{|\delta - \delta'| : \delta, \delta' \in \Delta,\
\delta \neq \delta'\}$ (defaulting to $0$ when $|\Delta| \le 1$). -/
@[nolint defsWithUnderscore, expose]
noncomputable def distortionGap (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] : ℝ :=
  let pairs := (distortionDiffSet X Y ×ˢ distortionDiffSet X Y).filter fun q : ℝ × ℝ ↦ q.1 ≠ q.2
  if h : pairs.Nonempty then
    (pairs.image fun q : ℝ × ℝ ↦ |q.1 - q.2|).min' (h.image _)
  else
    0

/-- Definitional formula for `distortionGap`. -/
theorem distortionGap_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    distortionGap X Y =
      let pairs := (distortionDiffSet X Y ×ˢ distortionDiffSet X Y).filter fun q : ℝ × ℝ ↦ q.1 ≠ q.2
      if h : pairs.Nonempty then
        (pairs.image fun q : ℝ × ℝ ↦ |q.1 - q.2|).min' (h.image _)
      else
        0 :=
  rfl

/-- Nonnegativity of `distortionGap`. -/
theorem distortionGap_nonneg (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] : 0 ≤ distortionGap X Y := by
  dsimp [distortionGap]
  split_ifs with h
  · rw [Finset.le_min'_iff]
    intro d hd
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hd
    exact abs_nonneg _
  · exact le_rfl

/-- Distinct distortions of vertices $\mathbf{R}, \mathbf{R}' \in \mathcal{R}$ are separated by at
least $\rho(X, Y)$, and $\rho(X, Y) > 0$. -/
theorem distortionGap_pos_and_le_abs_sub [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R R' : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) (hR' : R' ∈ biMappingVertices X Y)
    (hne : matrixDistortion X Y R ≠ matrixDistortion X Y R') :
    0 < distortionGap X Y ∧
      distortionGap X Y ≤ |matrixDistortion X Y R - matrixDistortion X Y R'| := by
  dsimp [distortionGap]
  have hmem : (matrixDistortion X Y R, matrixDistortion X Y R') ∈
      (distortionDiffSet X Y ×ˢ distortionDiffSet X Y).filter fun q : ℝ × ℝ ↦ q.1 ≠ q.2 :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨matrixDistortion_mem_distortionDiffSet hR, matrixDistortion_mem_distortionDiffSet hR'⟩,
       hne⟩
  have hne_set : ((distortionDiffSet X Y ×ˢ distortionDiffSet X Y).filter
      fun q : ℝ × ℝ ↦ q.1 ≠ q.2).Nonempty := ⟨_, hmem⟩
  simp only [hne_set, ↓reduceDIte]
  refine ⟨?_, Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)⟩
  rw [Finset.lt_min'_iff]
  intro d hd
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
  exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)

/-- The quadratic relaxation objective ($\star\star$) / ($\star\star\star$):
$\sigma_c(\mathbf{S}) = \langle \mathbf{S}, c^{\mathbf{V}}\mathbf{S}c^{-\mathbf{U}} +
c^{-\mathbf{V}}\mathbf{S}c^{\mathbf{U}} + (c^{\mathbf{W}}\mathbf{S}c^{-\mathbf{W}} +
c^{-\mathbf{W}}\mathbf{S}c^{\mathbf{W}})^T \rangle$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def relaxObj (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : ℝ :=
  frobInner S
    (entrywisePow c (blockV X Y) * S * entrywisePow c (-blockU X Y) +
     entrywisePow c (-blockV X Y) * S * entrywisePow c (blockU X Y) +
     (entrywisePow c (blockW X Y) * S * entrywisePow c (-blockW X Y) +
      entrywisePow c (-blockW X Y) * S * entrywisePow c (blockW X Y))ᵀ)

/-- Definitional formula for `relaxObj`. -/
theorem relaxObj_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    relaxObj X Y c S =
      frobInner S
        (entrywisePow c (blockV X Y) * S * entrywisePow c (-blockU X Y) +
         entrywisePow c (-blockV X Y) * S * entrywisePow c (blockU X Y) +
         (entrywisePow c (blockW X Y) * S * entrywisePow c (-blockW X Y) +
          entrywisePow c (-blockW X Y) * S * entrywisePow c (blockW X Y))ᵀ) :=
  rfl

/-- Gradient $\nabla\sigma_c(\mathbf{S}) = 2\big(c^{\mathbf{V}}\mathbf{S}c^{-\mathbf{U}} +
c^{-\mathbf{V}}\mathbf{S}c^{\mathbf{U}} + (c^{\mathbf{W}}\mathbf{S}c^{-\mathbf{W}} +
c^{-\mathbf{W}}\mathbf{S}c^{\mathbf{W}})^T\big)$ of the quadratic objective $\sigma_c$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def gradRelaxObj (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  (2 : ℝ) •
    (entrywisePow c (blockV X Y) * S * entrywisePow c (-blockU X Y) +
     entrywisePow c (-blockV X Y) * S * entrywisePow c (blockU X Y) +
     (entrywisePow c (blockW X Y) * S * entrywisePow c (-blockW X Y) +
      entrywisePow c (-blockW X Y) * S * entrywisePow c (blockW X Y))ᵀ)

/-- Definitional formula for `gradRelaxObj`. -/
theorem gradRelaxObj_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    gradRelaxObj X Y c S =
      (2 : ℝ) •
        (entrywisePow c (blockV X Y) * S * entrywisePow c (-blockU X Y) +
         entrywisePow c (-blockV X Y) * S * entrywisePow c (blockU X Y) +
         (entrywisePow c (blockW X Y) * S * entrywisePow c (-blockW X Y) +
          entrywisePow c (-blockW X Y) * S * entrywisePow c (blockW X Y))ᵀ) :=
  rfl

/-- Relation $\sigma_c(\mathbf{S}) = \frac{1}{2}\langle \mathbf{S}, \nabla\sigma_c(\mathbf{S})
\rangle$. -/
theorem relaxObj_eq_half_frobInner_grad (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    relaxObj X Y c S = (1 / 2) * frobInner S (gradRelaxObj X Y c S) := by
  rw [relaxObj_def, gradRelaxObj_def, frobInner_smul_right]
  ring

/-- The Frank--Wolfe gap $\max_{\mathbf{D} \in \mathcal{S}} \langle \mathbf{S} - \mathbf{D},
\nabla\sigma_c(\mathbf{S}) \rangle$ on the bi-mapping polytope $\mathcal{S}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def fwGap (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : ℝ :=
  sSup ((fun D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ frobInner (S - D) (gradRelaxObj X Y c S)) ''
    biMappingPolytope X Y)

/-- Definitional formula for `fwGap`. -/
theorem fwGap_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    fwGap X Y c S =
      sSup ((fun D : Matrix (X ⊕ Y) (Y ⊕ X) ℝ ↦ frobInner (S - D) (gradRelaxObj X Y c S)) ''
        biMappingPolytope X Y) :=
  rfl

/-- Predicate asserting that $\mathbf{R} \in \mathcal{R}$ is a nearest vertex to $\mathbf{S}$
in Frobenius norm: $\mathbf{R} \in \argmin_{\mathbf{R}' \in \mathcal{R}} \|\mathbf{S} -
\mathbf{R}'\|_2$. -/
@[nolint defsWithUnderscore, expose]
def IsVertexProj (X Y : Type*) [Fintype X] [Fintype Y]
    (S R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : Prop :=
  R ∈ biMappingVertices X Y ∧
    ∀ R' ∈ biMappingVertices X Y, entrywiseFrobNormSq (S - R) ≤ entrywiseFrobNormSq (S - R')

/-- Definitional formula for `IsVertexProj`. -/
theorem isVertexProj_def (X Y : Type*) [Fintype X] [Fintype Y]
    (S R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    IsVertexProj X Y S R =
      (R ∈ biMappingVertices X Y ∧
        ∀ R' ∈ biMappingVertices X Y,
          entrywiseFrobNormSq (S - R) ≤ entrywiseFrobNormSq (S - R')) :=
  rfl

/-- Existence of a nearest vertex in $\mathcal{R}$ for every matrix $\mathbf{S}$ when $X$ and $Y$
are nonempty. -/
theorem exists_isVertexProj (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    ∃ R, IsVertexProj X Y S R := by
  have hfin := finite_biMappingVertices X Y
  have hne := nonempty_biMappingVertices X Y
  let fs := hfin.toFinset
  have hfs_ne : fs.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨R, hRfs, hmin⟩ := Finset.exists_min_image fs
    (fun R' ↦ entrywiseFrobNormSq (S - R')) hfs_ne
  exact ⟨R, hfin.mem_toFinset.mp hRfs, fun R' hR' ↦ hmin R' (hfin.mem_toFinset.mpr hR')⟩

/-- Chosen nearest-vertex projection $\mathrm{proj}_{\mathcal{R}} : \mathbb{R}^{(X \oplus Y) \times
(Y \oplus X)} \to \mathcal{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def vertexProj (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  (exists_isVertexProj X Y S).choose

/-- Specification of `vertexProj`: `vertexProj X Y S` is a nearest vertex in $\mathcal{R}$. -/
theorem vertexProj_isVertexProj (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    IsVertexProj X Y S (vertexProj X Y S) :=
  (exists_isVertexProj X Y S).choose_spec

end RelaxationDefinitions

end Papers.arxiv_2307_13660

end
