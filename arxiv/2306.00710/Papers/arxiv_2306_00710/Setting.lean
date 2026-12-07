module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, "Set-Valued Analysis of
Generalized Barycentric Coordinates and Their Geometric Properties", arXiv:2306.00710 (v2),
https://arxiv.org/abs/2306.00710. Original paper copyright (c) 2023 Fabio V. Difonzo, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Setting for Set-Valued Generalized Barycentric Coordinates

This module formalizes Section 2 (`Setting`) of Fabio V. Difonzo, *Set-Valued Analysis of
Generalized Barycentric Coordinates and Their Geometric Properties* (`arXiv:2306.00710v2`).

Given $n$ vertices $v_1, \dots, v_n \in \mathbb{R}^d$ arranged as the columns of a $d \times n$
matrix $V : \mathrm{Matrix}\;(\mathrm{Fin}\;d)\;(\mathrm{Fin}\;n)\;\mathbb{R}$, we construct:

- The stacked linear system matrix $\begin{bmatrix} V \\ \mathbf{1}^\top \end{bmatrix}$
  (`Papers.arxiv_2306_00710.gbcMatrix`) and right-hand side $\begin{bmatrix} p \\ 1 \end{bmatrix}$
  (`Papers.arxiv_2306_00710.gbcRhs`), together with the generated convex polytope $P :=
  \mathrm{conv}\,V$
  (`Papers.arxiv_2306_00710.vertexPolytope`).
- Rank-nullity and affine-span characterizations of the full-rank hypothesis
  $\dim \ker \begin{bmatrix} V \\ \mathbf{1}^\top \end{bmatrix} = n - d - 1$ for $d < n$, interior
  nonemptiness of $P$, existence of a nullspace basis matrix
  $N \in \mathbb{R}^{n \times (n - d - 1)}$, and injectivity / closed-embedding properties of
  $c \mapsto \tau(p) + N c$.
- Feasible generalized barycentric coordinates (`Papers.arxiv_2306_00710.IsFeasibleGbc`), the full
  feasible
  coordinate set $\Lambda(p) \subseteq [0, 1]^n$ (`Papers.arxiv_2306_00710.gbcSet`), the reduced
  coordinate set
  $\Gamma(p) \subseteq \mathbb{R}^m$ (`Papers.arxiv_2306_00710.reducedGbcSet`), and the affinely
  parameterized set
  $\tau(p) + N \Gamma(p)$ (`Papers.arxiv_2306_00710.affineGbcSet`), together with
  $\tau$-invariance of $\Lambda(p)$,
  the bijection $\Gamma(p) \simeq \Lambda(p)$, compactness and boundedness of both sets, the exact
  translation law $\Gamma_{\tau'}(p) = c' + \Gamma_\tau(p)$ under change of feasible coordinate map,
  and the canonical unit square $[0, 1]^2 \subseteq \mathbb{R}^2$.

## Main declarations

- **Stacked Barycentric System & Vertex Polytope**:
  - `Papers.arxiv_2306_00710.onesVec`, `Papers.arxiv_2306_00710.gbcMatrix`,
    `Papers.arxiv_2306_00710.gbcRhs`: all-ones vector, stacked system matrix
    $\begin{bmatrix} V \\ \mathbf{1}^\top \end{bmatrix}$, and right-hand side
    $\begin{bmatrix} p \\ 1 \end{bmatrix}$.
  - `Papers.arxiv_2306_00710.vertexPolytope`,
    `Papers.arxiv_2306_00710.isPolytope_vertexPolytope`,
    `Papers.arxiv_2306_00710.convex_vertexPolytope`,
    `Papers.arxiv_2306_00710.isCompact_vertexPolytope`,
    `Papers.arxiv_2306_00710.isClosed_vertexPolytope`,
    `Papers.arxiv_2306_00710.isBounded_vertexPolytope`: the convex polytope $P :=
    \mathrm{conv}\,V$ and its basic
    convex-geometric and topological properties.
- **Full-Rank Equivalences & Nullspace Basis Matrix**:
  - `Papers.arxiv_2306_00710.finrank_ker_gbcMatrix_eq_iff_surjective`,
    `Papers.arxiv_2306_00710.surjective_gbcMatrix_iff_affineSpan_eq_top`,
    `Papers.arxiv_2306_00710.finrank_ker_gbcMatrix_eq_iff_affineSpan_eq_top`,
    `Papers.arxiv_2306_00710.interior_vertexPolytope_nonempty`: equivalence between
    $\dim \ker \begin{bmatrix} V \\ \mathbf{1}^\top \end{bmatrix} = n - d - 1$, surjectivity of the
    stacked system, full affine span $\mathrm{aff}\,V = \mathbb{R}^d$, and nonempty interior of $P$.
  - `Papers.arxiv_2306_00710.exists_nullspace_matrix`,
    `Papers.arxiv_2306_00710.injective_mulVecLin_of_range_eq_ker`: existence and
    injectivity of $N \in \mathbb{R}^{n \times (n - d - 1)}$ spanning
    $\ker \begin{bmatrix} V \\ \mathbf{1}^\top \end{bmatrix}$.
- **Feasible, Full, and Reduced Generalized Barycentric Coordinate Sets**:
  - `Papers.arxiv_2306_00710.IsFeasibleGbc`, `Papers.arxiv_2306_00710.gbcSet`,
    `Papers.arxiv_2306_00710.mem_vertexPolytope_iff_gbcSet_nonempty`:
    componentwise nonnegative solutions to $\begin{bmatrix} V \\ \mathbf{1}^\top \end{bmatrix} w =
    \begin{bmatrix} p \\ 1 \end{bmatrix}$, unit-cube containment $\Lambda(p) \subseteq [0, 1]^n$,
    nonemptiness iff $p \in P$, convexity, closedness, boundedness, and compactness.
  - `Papers.arxiv_2306_00710.reducedGbcSet`, `Papers.arxiv_2306_00710.affineGbcSet`,
    `Papers.arxiv_2306_00710.affineGbcSet_eq_gbcSet`,
    `Papers.arxiv_2306_00710.affineGbcSet_congr_tau`,
    `Papers.arxiv_2306_00710.bijOn_affineParam_reducedGbcSet_gbcSet`,
    `Papers.arxiv_2306_00710.reducedGbcEquiv`, `Papers.arxiv_2306_00710.reducedGbcHomeomorph`,
    `Papers.arxiv_2306_00710.isBounded_reducedGbcSet`,
    `Papers.arxiv_2306_00710.isCompact_reducedGbcSet`: reduced set $\Gamma(p)$, affine
    parameterization identity
    $\tau(p) + N \Gamma(p) = \Lambda(p)$, $\tau$-invariance of $\Lambda(p)$, and topological
    identification $\Gamma(p) \simeqₜ \Lambda(p)$.
- **Nullspace Translation Law & Canonical Unit Square**:
  - `Papers.arxiv_2306_00710.existsUnique_nullspace_shift`,
    `Papers.arxiv_2306_00710.reducedGbcSet_eq_image_add_of_shift`,
    `Papers.arxiv_2306_00710.reducedGbcSet_eq_iff_eq`: unique shift $c'$ with $\tau(p) = \tau'(p)
    + N c'$, exact
    translation law $\Gamma_{\tau'}(p) = c' + \Gamma_\tau(p)$, and characterization
    $\Gamma_\tau(p) = \Gamma_{\tau'}(p) \iff \tau(p) = \tau'(p)$.
  - `Papers.arxiv_2306_00710.unitSquareMatrix`, `Papers.arxiv_2306_00710.unitSquareNullMatrix`,
    `Papers.arxiv_2306_00710.unitSquareCenter`,
    `Papers.arxiv_2306_00710.unitSquareBilinearCoords`,
    `Papers.arxiv_2306_00710.unitSquareShiftedCoords`,
    `Papers.arxiv_2306_00710.reducedGbcSet_unitSquare_ne`: canonical unit square in $\mathbb{R}^2$
    ($d = 2, n = 4$),
    its general-position and extreme-point properties, and explicit polynomial feasible coordinate
    maps witnessing $\Gamma_\tau(p) \ne \Gamma_{\tau'}(p)$ at $p = (1/2, 1/2)$.

## Source correspondence

Source: `setValuedAnalysisBC_3.tex` (`arXiv:2306.00710v2`,
Section 2, lines 122–171).

- Section 2, lines 124–132 and `\label{eq:N}`: `Papers.arxiv_2306_00710.onesVec`,
  `Papers.arxiv_2306_00710.gbcMatrix`,
  `Papers.arxiv_2306_00710.gbcRhs`, `Papers.arxiv_2306_00710.vertexPolytope`,
  `Papers.arxiv_2306_00710.isPolytope_vertexPolytope`,
  `Papers.arxiv_2306_00710.finrank_ker_gbcMatrix_eq_iff_surjective`,
  `Papers.arxiv_2306_00710.surjective_gbcMatrix_iff_affineSpan_eq_top`,
  `Papers.arxiv_2306_00710.finrank_ker_gbcMatrix_eq_iff_affineSpan_eq_top`,
  `Papers.arxiv_2306_00710.interior_vertexPolytope_nonempty`,
  `Papers.arxiv_2306_00710.exists_nullspace_matrix`,
  `Papers.arxiv_2306_00710.injective_mulVecLin_of_range_eq_ker`.
- Section 2, `\label{def:gbc}` and `\label{eq:gbc}` (lines 133–139, 163–167):
  `Papers.arxiv_2306_00710.IsFeasibleGbc`, `Papers.arxiv_2306_00710.gbcSet`,
  `Papers.arxiv_2306_00710.gbcSet_subset_unitCube`,
  `Papers.arxiv_2306_00710.mem_vertexPolytope_iff_gbcSet_nonempty`,
  `Papers.arxiv_2306_00710.convex_gbcSet`,
  `Papers.arxiv_2306_00710.isClosed_gbcSet`, `Papers.arxiv_2306_00710.isBounded_gbcSet`,
  `Papers.arxiv_2306_00710.isCompact_gbcSet`.
- Section 2, `\label{eq:Gamma}` and `\label{eq:Lambda}` (lines 140–162):
  `Papers.arxiv_2306_00710.reducedGbcSet`,
  `Papers.arxiv_2306_00710.affineGbcSet`, `Papers.arxiv_2306_00710.affineGbcSet_eq_gbcSet`,
  `Papers.arxiv_2306_00710.affineGbcSet_congr_tau`,
  `Papers.arxiv_2306_00710.bijOn_affineParam_reducedGbcSet_gbcSet`,
  `Papers.arxiv_2306_00710.reducedGbcEquiv`,
  `Papers.arxiv_2306_00710.reducedGbcHomeomorph`,
  `Papers.arxiv_2306_00710.isBounded_reducedGbcSet`,
  `Papers.arxiv_2306_00710.isCompact_reducedGbcSet`.
- Section 2, lines 156–160 (dependence of $\Gamma(p)$ on $\tau(p)$):
  `Papers.arxiv_2306_00710.existsUnique_nullspace_shift`,
  `Papers.arxiv_2306_00710.reducedGbcSet_eq_image_add_of_shift`,
  `Papers.arxiv_2306_00710.reducedGbcSet_eq_iff_eq`, `Papers.arxiv_2306_00710.unitSquareMatrix`,
  `Papers.arxiv_2306_00710.unitSquareNullMatrix`,
  `Papers.arxiv_2306_00710.unitSquareBilinearCoords`,
  `Papers.arxiv_2306_00710.unitSquareShiftedCoords`,
  `Papers.arxiv_2306_00710.reducedGbcSet_unitSquareBilinearCoords_center`,
  `Papers.arxiv_2306_00710.reducedGbcSet_unitSquareShiftedCoords_center`,
  `Papers.arxiv_2306_00710.reducedGbcSet_unitSquare_ne`,
  `Papers.arxiv_2306_00710.affineGbcSet_unitSquare_eq_gbcSet`.

## Formalization Notes

- **Section 2, line 126 (`arXiv:2306.00710v2`)**: The matrix $V := \begin{bmatrix} v_1 & \cdots &
  v_n \end{bmatrix}$ assembled from $n$ column vectors $v_i \in \mathbb{R}^d$ is written as an
  element of $\mathbb{R}^{n \times d}$ instead of $\mathbb{R}^{d \times n}$ (as confirmed by the
  block system $\begin{bmatrix} V \\ \mathbf{1}^\top \end{bmatrix} \lambda = \begin{bmatrix} p \\
  1 \end{bmatrix}$ for $\lambda \in \mathbb{R}^n$ and $p \in \mathbb{R}^d$ in `\label{eq:gbc}`);
  `Papers.arxiv_2306_00710.gbcMatrix` models $V$ with type `Matrix (Fin d) (Fin n) ℝ`.
- **Section 2, lines 156–160 (`arXiv:2306.00710v2`)**: The text claims that both $\Lambda(p)$ and
  $\Gamma(p)$ are independent of the chosen feasible coordinate vector $\tau(p)$, writing
  $\tau'(p) + N c' + N \Gamma(p) = \tau'(p) + N \Gamma(p)$ when $\tau(p) = \tau'(p) + N c'$.
  While $\Lambda(p) = \tau(p) + N \Gamma_\tau(p) = \tau'(p) + N \Gamma_{\tau'}(p)$ is independent
  of the choice of feasible $\tau(p)$ (`Papers.arxiv_2306_00710.affineGbcSet_congr_tau`), the
  reduced coordinate set
  $\Gamma_\tau(p) = \{c : \tau(p) + N c \ge 0\}$ shifts by $c' \in \Gamma_{\tau'}(p)$ via
  $\Gamma_{\tau'}(p) = c' + \Gamma_\tau(p)$
  (`Papers.arxiv_2306_00710.existsUnique_nullspace_shift`,
  `Papers.arxiv_2306_00710.reducedGbcSet_eq_image_add_of_shift`), so boundedness of
  $\Gamma_\tau(p)$ forces
  $\Gamma_\tau(p) = \Gamma_{\tau'}(p) \iff \tau(p) = \tau'(p)$
  (`Papers.arxiv_2306_00710.reducedGbcSet_eq_iff_eq`).
  On the canonical unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ ($d = 2, n = 4$),
  `Papers.arxiv_2306_00710.reducedGbcSet_unitSquare_ne` exhibits two smooth feasible coordinate
  maps $\tau, \tau'$ at
  $p = (1/2, 1/2) \in \mathrm{int}(P)$ with $\Gamma_\tau(p) = [-1/4, 1/4] \ne [-5/16, 3/16] =
  \Gamma_{\tau'}(p)$.
-/

public section

open Function Matrix Set Finset
open scoped Affine BigOperators

namespace Papers.arxiv_2306_00710

open Convex

/-! ### 1. Vertex matrix, stacked linear system, and convex polytope -/

section LinearSystem

/-- The all-ones vector `(1, …, 1)` in `Fin n → ℝ`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply {n : ℕ} (i : Fin n) : onesVec n i = 1 := by rfl

@[simp]
theorem onesVec_dotProduct {n : ℕ} (w : Fin n → ℝ) : onesVec n ⬝ᵥ w = ∑ i, w i := by
  simp [dotProduct]

@[simp]
theorem dotProduct_onesVec {n : ℕ} (w : Fin n → ℝ) : w ⬝ᵥ onesVec n = ∑ i, w i := by
  simp [dotProduct]

/-- Matrix-vector product `V *ᵥ w` expressed as the linear combination of the columns `Vᵀ i` of `V`
with weights `w i`. -/
theorem mulVec_eq_sum_transpose {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℝ) :
    V *ᵥ w = ∑ i, w i • V.transpose i := by
  ext k
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The stacked `(d + 1) × n` system matrix `[V; 1ᵀ]` indexed by `Fin d ⊕ Unit` and `Fin n`,
mapping `Sum.inl k` to row `k` of `V` and `Sum.inr u` to `1`. -/
def gbcMatrix {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d ⊕ Unit) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun k ↦ V k j) (fun _ ↦ 1) i

theorem gbcMatrix_def {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    gbcMatrix V = Matrix.of fun i j ↦ Sum.elim (fun k ↦ V k j) (fun _ ↦ 1) i := by rfl

@[simp, grind =]
theorem gbcMatrix_apply_inl {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (k : Fin d) (j : Fin n) :
    gbcMatrix V (Sum.inl k) j = V k j := by rfl

@[simp, grind =]
theorem gbcMatrix_apply_inr {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (u : Unit) (j : Fin n) :
    gbcMatrix V (Sum.inr u) j = 1 := by rfl

/-- The stacked right-hand side `[p; 1]` in `Fin d ⊕ Unit → ℝ` for the barycentric-coordinate
linear system at `p : Fin d → ℝ`. -/
def gbcRhs {d : ℕ} (p : Fin d → ℝ) : Fin d ⊕ Unit → ℝ :=
  Sum.elim p (fun _ ↦ 1)

theorem gbcRhs_def {d : ℕ} (p : Fin d → ℝ) : gbcRhs p = Sum.elim p (fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem gbcRhs_inl {d : ℕ} (p : Fin d → ℝ) (k : Fin d) : gbcRhs p (Sum.inl k) = p k := by rfl

@[simp, grind =]
theorem gbcRhs_inr {d : ℕ} (p : Fin d → ℝ) (u : Unit) : gbcRhs p (Sum.inr u) = 1 := by rfl

@[simp, grind =]
theorem gbcMatrix_mulVec_inl {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℝ)
    (k : Fin d) : (gbcMatrix V *ᵥ w) (Sum.inl k) = (V *ᵥ w) k := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem gbcMatrix_mulVec_inr {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℝ)
    (u : Unit) : (gbcMatrix V *ᵥ w) (Sum.inr u) = ∑ i, w i := by
  simp [Matrix.mulVec, dotProduct]

/-- The stacked linear system `[V; 1ᵀ] w = [p; 1]` holds if and only if `V *ᵥ w = p` and
`∑ i, w i = 1`. -/
@[simp, grind =]
theorem gbcMatrix_mulVec_eq_gbcRhs_iff {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (p : Fin d → ℝ) (w : Fin n → ℝ) :
    gbcMatrix V *ᵥ w = gbcRhs p ↔ V *ᵥ w = p ∧ ∑ i, w i = 1 := by
  rw [funext_iff, Sum.forall, funext_iff]
  simp

/-- A vector `z` is killed by `gbcMatrix V` if and only if `V *ᵥ z = 0` and `∑ i, z i = 0`. -/
@[simp, grind =]
theorem gbcMatrix_mulVec_eq_zero_iff {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (z : Fin n → ℝ) :
    gbcMatrix V *ᵥ z = 0 ↔ V *ᵥ z = 0 ∧ ∑ i, z i = 0 := by
  rw [funext_iff, Sum.forall, funext_iff]
  simp

/-- Membership in the kernel of `(gbcMatrix V).mulVecLin` is equivalent to `V *ᵥ z = 0` and
`∑ i, z i = 0`. -/
@[grind =]
theorem mem_ker_gbcMatrix_mulVecLin_iff {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (z : Fin n → ℝ) :
    z ∈ LinearMap.ker (gbcMatrix V).mulVecLin ↔ V *ᵥ z = 0 ∧ ∑ i, z i = 0 := by
  simp

/-- The convex polytope `P := conv V ⊆ ℝ^d` generated by the columns `Vᵀ i` of `V`. -/
def vertexPolytope {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range V.transpose)

theorem vertexPolytope_def {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    vertexPolytope V = convexHull ℝ (Set.range V.transpose) := by rfl

/-- Every column `Vᵀ i` of `V` belongs to `vertexPolytope V`. -/
theorem column_mem_vertexPolytope {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    V.transpose i ∈ vertexPolytope V :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- When `0 < n`, the vertex polytope `vertexPolytope V` is nonempty. -/
theorem vertexPolytope_nonempty {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (hn : 0 < n) :
    (vertexPolytope V).Nonempty :=
  ⟨V.transpose ⟨0, hn⟩, column_mem_vertexPolytope V ⟨0, hn⟩⟩

/-- The convex hull `vertexPolytope V` of the `n` columns of `V` is a convex polytope. -/
theorem isPolytope_vertexPolytope {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    IsPolytope (vertexPolytope V) := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin n ↦ V.transpose i), ?_⟩
  rw [vertexPolytope_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- The vertex polytope `vertexPolytope V` is convex. -/
theorem convex_vertexPolytope {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    Convex ℝ (vertexPolytope V) :=
  (isPolytope_vertexPolytope V).convex

/-- The vertex polytope `vertexPolytope V` is compact in `Fin d → ℝ`. -/
theorem isCompact_vertexPolytope {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    IsCompact (vertexPolytope V) :=
  (isPolytope_vertexPolytope V).isCompact

/-- The vertex polytope `vertexPolytope V` is closed in `Fin d → ℝ`. -/
theorem isClosed_vertexPolytope {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    IsClosed (vertexPolytope V) :=
  (isCompact_vertexPolytope V).isClosed

/-- The vertex polytope `vertexPolytope V` is metrically bounded in `Fin d → ℝ`. -/
theorem isBounded_vertexPolytope {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    Bornology.IsBounded (vertexPolytope V) :=
  (isPolytope_vertexPolytope V).isBounded

end LinearSystem

/-! ### 2. Full-rank equivalences and nullspace basis matrix -/

section Nullspace

/-- When `d < n`, the kernel of `(gbcMatrix V).mulVecLin` has dimension `n - d - 1` if and only if
`(gbcMatrix V).mulVecLin` is surjective. -/
theorem finrank_ker_gbcMatrix_eq_iff_surjective {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (hnd : d < n) :
    Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1 ↔
      Function.Surjective (gbcMatrix V).mulVecLin := by
  have hrn :
      Module.finrank ℝ (LinearMap.range (gbcMatrix V).mulVecLin) +
        Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n := by
    simpa using LinearMap.finrank_range_add_finrank_ker (gbcMatrix V).mulVecLin
  have hcod : Module.finrank ℝ (Fin d ⊕ Unit → ℝ) = d + 1 := by simp
  constructor
  · intro hker
    have hrange :
        Module.finrank ℝ (LinearMap.range (gbcMatrix V).mulVecLin) =
          Module.finrank ℝ (Fin d ⊕ Unit → ℝ) := by
      rw [hcod]
      omega
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange)
  · intro hsurj
    have htop : LinearMap.range (gbcMatrix V).mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hrange : Module.finrank ℝ (LinearMap.range (gbcMatrix V).mulVecLin) = d + 1 := by
      rw [htop, finrank_top, hcod]
    omega

/-- The stacked linear map `(gbcMatrix V).mulVecLin` is surjective if and only if the columns of
`V` affinely span `Fin d → ℝ`. -/
theorem surjective_gbcMatrix_iff_affineSpan_eq_top {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    Function.Surjective (gbcMatrix V).mulVecLin ↔
      affineSpan ℝ (Set.range V.transpose) = ⊤ := by
  let cols : Fin n → Fin d → ℝ := fun i ↦ V.transpose i
  change Function.Surjective (gbcMatrix V).mulVecLin ↔ affineSpan ℝ (Set.range cols) = ⊤
  constructor
  · intro hsurj
    rw [eq_top_iff]
    intro p _
    obtain ⟨w, hw⟩ := hsurj (gbcRhs p)
    rw [Matrix.mulVecLin_apply, gbcMatrix_mulVec_eq_gbcRhs_iff] at hw
    rcases hw with ⟨hVw, hsum⟩
    have hcomb : Finset.univ.affineCombination ℝ cols w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      simpa [cols, mulVec_eq_sum_transpose] using hVw
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hsum cols
  · intro hspan y
    have hmem : ∀ q : Fin d → ℝ, ∃ u : Fin n → ℝ, ∑ i, u i = 1 ∧ V *ᵥ u = q := fun q ↦ by
      have hq : q ∈ affineSpan ℝ (Set.range cols) := by
        rw [hspan]
        trivial
      obtain ⟨u, hu_sum, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hq
      refine ⟨u, hu_sum, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu_sum, mulVec_eq_sum_transpose]
    obtain ⟨w₁, hw₁_sum, hw₁_mul⟩ := hmem (fun k ↦ y (Sum.inl k))
    obtain ⟨w₀, hw₀_sum, hw₀_mul⟩ := hmem 0
    let s : ℝ := y (Sum.inr ())
    refine ⟨w₁ + (s - 1) • w₀, ?_⟩
    rw [Matrix.mulVecLin_apply, funext_iff, Sum.forall]
    constructor
    · intro k
      have hmul : V *ᵥ (w₁ + (s - 1) • w₀) = fun k ↦ y (Sum.inl k) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw₁_mul, hw₀_mul, smul_zero, add_zero]
      simp [hmul]
    · rintro ⟨⟩
      simp [Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₀_sum, s]

/-- When `d < n`, the kernel of `(gbcMatrix V).mulVecLin` has dimension `n - d - 1` if and only if
the columns of `V` affinely span `Fin d → ℝ`. -/
theorem finrank_ker_gbcMatrix_eq_iff_affineSpan_eq_top {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (hnd : d < n) :
    Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1 ↔
      affineSpan ℝ (Set.range V.transpose) = ⊤ :=
  (finrank_ker_gbcMatrix_eq_iff_surjective V hnd).trans
    (surjective_gbcMatrix_iff_affineSpan_eq_top V)

/-- The interior of `vertexPolytope V` is nonempty if and only if the columns of `V` affinely span
`Fin d → ℝ`. -/
theorem interior_vertexPolytope_nonempty_iff {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    (interior (vertexPolytope V)).Nonempty ↔ affineSpan ℝ (Set.range V.transpose) = ⊤ := by
  rw [vertexPolytope_def]
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top

/-- When `d < n` and `Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1`, the
interior of `vertexPolytope V` is nonempty. -/
theorem interior_vertexPolytope_nonempty {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (hnd : d < n)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1) :
    (interior (vertexPolytope V)).Nonempty :=
  (interior_vertexPolytope_nonempty_iff V).mpr
    ((finrank_ker_gbcMatrix_eq_iff_affineSpan_eq_top V hnd).mp hker)

/-- If `LinearMap.ker (gbcMatrix V).mulVecLin` has dimension `n - d - 1`, there exists a matrix
`N : Matrix (Fin n) (Fin (n - d - 1)) ℝ` whose column span `LinearMap.range N.mulVecLin` equals
`LinearMap.ker (gbcMatrix V).mulVecLin`. -/
theorem exists_nullspace_matrix {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = n - d - 1) :
    ∃ N : Matrix (Fin n) (Fin (n - d - 1)) ℝ,
      LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin := by
  let K := LinearMap.ker (gbcMatrix V).mulVecLin
  let b : Module.Basis (Fin (n - d - 1)) ℝ K := Module.finBasisOfFinrankEq ℝ K hker
  refine ⟨Matrix.of fun i j ↦ (b j : Fin n → ℝ) i, ?_⟩
  ext z
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨c, rfl⟩
    have hsum :
        (Matrix.of fun i j ↦ (b j : Fin n → ℝ) i) *ᵥ c = ∑ j, c j • (b j : Fin n → ℝ) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem K fun j _ ↦ K.smul_mem (c j) (b j).2
  · intro hz
    let c : Fin (n - d - 1) → ℝ := b.repr ⟨z, hz⟩
    refine ⟨c, ?_⟩
    have hrepr : ∑ j, c j • (b j : Fin n → ℝ) = z := by
      simpa only [c, Submodule.coe_sum, SetLike.val_smul] using
        congr_arg Subtype.val (b.sum_repr ⟨z, hz⟩)
    rw [← hrepr]
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Whenever `LinearMap.ker (gbcMatrix V).mulVecLin` has dimension `m` and
`LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin` for an `n × m` matrix `N`,
the linear map `N.mulVecLin` is injective. -/
theorem injective_mulVecLin_of_range_eq_ker {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin) :
    Function.Injective N.mulVecLin := by
  have hrn :
      Module.finrank ℝ (LinearMap.range N.mulVecLin) +
        Module.finrank ℝ (LinearMap.ker N.mulVecLin) = m := by
    simpa using LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [hN, hker] at hrn
  have hkerN : Module.finrank ℝ (LinearMap.ker N.mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hkerN)

end Nullspace

/-! ### 3. Feasible, full, and reduced generalized barycentric coordinate sets -/

section GbcSets

/-- A vector `w : Fin n → ℝ` is a feasible generalized barycentric coordinate vector for
`p : Fin d → ℝ` relative to `V` if `[V; 1ᵀ] w = [p; 1]` and `0 ≤ w` componentwise. -/
def IsFeasibleGbc {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ)
    (w : Fin n → ℝ) : Prop :=
  gbcMatrix V *ᵥ w = gbcRhs p ∧ 0 ≤ w

theorem isFeasibleGbc_def {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ)
    (w : Fin n → ℝ) :
    IsFeasibleGbc V p w = (gbcMatrix V *ᵥ w = gbcRhs p ∧ 0 ≤ w) := by rfl

@[simp, grind =]
theorem isFeasibleGbc_iff {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} :
    IsFeasibleGbc V p w ↔ (V *ᵥ w = p ∧ ∑ i, w i = 1) ∧ 0 ≤ w := by
  rw [isFeasibleGbc_def, gbcMatrix_mulVec_eq_gbcRhs_iff]

theorem isFeasibleGbc_iff_gbcMatrix {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} :
    IsFeasibleGbc V p w ↔ gbcMatrix V *ᵥ w = gbcRhs p ∧ 0 ≤ w := by rfl

/-- Every feasible coordinate vector solves the stacked system `gbcMatrix V *ᵥ w = gbcRhs p`. -/
theorem IsFeasibleGbc.gbcMatrix_mulVec_eq {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {p : Fin d → ℝ} {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) :
    gbcMatrix V *ᵥ w = gbcRhs p := hw.1

/-- Every feasible coordinate vector reproduces `p` via `V *ᵥ w = p`. -/
theorem IsFeasibleGbc.mulVec_eq {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) : V *ᵥ w = p :=
  ((gbcMatrix_mulVec_eq_gbcRhs_iff V p w).mp hw.1).1

/-- Every feasible coordinate vector has coordinate sum equal to `1`. -/
theorem IsFeasibleGbc.sum_eq_one {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) : ∑ i, w i = 1 :=
  ((gbcMatrix_mulVec_eq_gbcRhs_iff V p w).mp hw.1).2

/-- Every feasible coordinate vector is componentwise nonnegative. -/
theorem IsFeasibleGbc.nonneg {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) : 0 ≤ w := hw.2

/-- Each coordinate `w i` of a feasible coordinate vector is nonnegative. -/
theorem IsFeasibleGbc.apply_nonneg {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) (i : Fin n) : 0 ≤ w i := hw.2 i

/-- Each coordinate `w i` of a feasible coordinate vector is bounded above by `1`. -/
theorem IsFeasibleGbc.apply_le_one {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) (i : Fin n) : w i ≤ 1 := by
  rw [← hw.sum_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ hw.2 j) (Finset.mem_univ i)

/-- Every feasible coordinate vector satisfies `w ≤ 1` componentwise. -/
theorem IsFeasibleGbc.le_one {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) : w ≤ 1 :=
  fun i ↦ hw.apply_le_one i

/-- Every feasible coordinate vector belongs to the unit cube `[0, 1]^n`. -/
theorem IsFeasibleGbc.mem_unitCube {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) : w ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
  ⟨hw.nonneg, hw.le_one⟩

/-- Any point `p` admitting a feasible coordinate vector belongs to `vertexPolytope V`. -/
theorem IsFeasibleGbc.mem_vertexPolytope {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} (hw : IsFeasibleGbc V p w) : p ∈ vertexPolytope V := by
  let cols : Fin n → Fin d → ℝ := fun i ↦ V.transpose i
  change p ∈ convexHull ℝ (Set.range cols)
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun i _ ↦ hw.apply_nonneg i, hw.sum_eq_one, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.sum_eq_one]
  simpa [cols, mulVec_eq_sum_transpose] using hw.mulVec_eq

/-- The set `Λ(p) ⊆ ℝ^n` of all feasible generalized barycentric coordinate vectors for
`p : Fin d → ℝ` relative to `V`. -/
def gbcSet {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) : Set (Fin n → ℝ) :=
  {w | IsFeasibleGbc V p w}

theorem gbcSet_def {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    gbcSet V p = {w | IsFeasibleGbc V p w} := by rfl

@[simp, grind =]
theorem mem_gbcSet_iff {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} {p : Fin d → ℝ}
    {w : Fin n → ℝ} : w ∈ gbcSet V p ↔ IsFeasibleGbc V p w := by rfl

/-- The set `gbcSet V p` is contained in the unit cube `[0, 1]^n`. -/
theorem gbcSet_subset_unitCube {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    gbcSet V p ⊆ Set.Icc (0 : Fin n → ℝ) 1 :=
  fun _ hw ↦ hw.mem_unitCube

/-- A point `p : Fin d → ℝ` lies in `vertexPolytope V` if and only if `gbcSet V p` is nonempty. -/
theorem mem_vertexPolytope_iff_gbcSet_nonempty {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (p : Fin d → ℝ) : p ∈ vertexPolytope V ↔ (gbcSet V p).Nonempty := by
  constructor
  · intro hp
    let cols : Fin n → Fin d → ℝ := fun i ↦ V.transpose i
    change p ∈ convexHull ℝ (Set.range cols) at hp
    rw [convexHull_range_eq_exists_affineCombination] at hp
    rcases hp with ⟨s, w, hw₀, hw₁, rfl⟩
    classical
    let w' : Fin n → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'_sum : ∑ i, w' i = 1 := by
      simpa [w'] using hw₁
    refine ⟨w', ?_⟩
    rw [mem_gbcSet_iff, isFeasibleGbc_iff]
    refine ⟨⟨?_, hw'_sum⟩, fun i ↦ ?_⟩
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁, mulVec_eq_sum_transpose]
      simp [cols, w', ite_smul]
    · dsimp only [w']
      split_ifs with hi
      · exact hw₀ i hi
      · exact le_rfl
  · rintro ⟨w, hw⟩
    exact hw.mem_vertexPolytope

/-- The set `gbcSet V p` of feasible generalized barycentric coordinates at `p` is convex. -/
theorem convex_gbcSet {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    Convex ℝ (gbcSet V p) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_gbcSet_iff, isFeasibleGbc_iff_gbcMatrix] at hw₁ hw₂ ⊢
  refine ⟨?_, add_nonneg (smul_nonneg ha hw₁.2) (smul_nonneg hb hw₂.2)⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw₁.1, hw₂.1, ← add_smul, hab,
    one_smul]

/-- The set `gbcSet V p` of feasible generalized barycentric coordinates at `p` is closed. -/
theorem isClosed_gbcSet {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    IsClosed (gbcSet V p) := by
  have heq : gbcSet V p = {w | (gbcMatrix V).mulVecLin w = gbcRhs p} ∩ Set.Ici 0 := by
    ext w
    simp
  rw [heq]
  exact (isClosed_eq (gbcMatrix V).mulVecLin.continuous_of_finiteDimensional continuous_const).inter
    isClosed_Ici

/-- The set `gbcSet V p` of feasible generalized barycentric coordinates at `p` is bounded. -/
theorem isBounded_gbcSet {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    Bornology.IsBounded (gbcSet V p) :=
  (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).isBounded.subset (gbcSet_subset_unitCube V p)

/-- The set `gbcSet V p` of feasible generalized barycentric coordinates at `p` is compact. -/
theorem isCompact_gbcSet {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (p : Fin d → ℝ) :
    IsCompact (gbcSet V p) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_gbcSet V p) (gbcSet_subset_unitCube V p)

/-- The reduced generalized barycentric coordinate set
`Γ(p) := {c ∈ ℝ^m : 0 ≤ τ(p) + N *ᵥ c}` relative to a nullspace matrix `N` and coordinate map
`τ`. -/
def reducedGbcSet {d n m : ℕ} (N : Matrix (Fin n) (Fin m) ℝ)
    (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ) : Set (Fin m → ℝ) :=
  {c | 0 ≤ τ p + N *ᵥ c}

theorem reducedGbcSet_def {d n m : ℕ} (N : Matrix (Fin n) (Fin m) ℝ)
    (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ) :
    reducedGbcSet N τ p = {c | 0 ≤ τ p + N *ᵥ c} := by rfl

@[simp, grind =]
theorem mem_reducedGbcSet_iff {d n m : ℕ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} {c : Fin m → ℝ} :
    c ∈ reducedGbcSet N τ p ↔ 0 ≤ τ p + N *ᵥ c := by rfl

/-- Whenever `0 ≤ τ p`, the origin `0` belongs to `reducedGbcSet N τ p`. -/
theorem zero_mem_reducedGbcSet_of_nonneg {d n m : ℕ} (N : Matrix (Fin n) (Fin m) ℝ)
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} (hτ : 0 ≤ τ p) :
    (0 : Fin m → ℝ) ∈ reducedGbcSet N τ p := by
  simpa [mem_reducedGbcSet_iff] using hτ

/-- Whenever `τ p` is feasible for `p`, the origin `0` belongs to `reducedGbcSet N τ p`. -/
theorem zero_mem_reducedGbcSet_of_isFeasibleGbc {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    (N : Matrix (Fin n) (Fin m) ℝ) {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hτ : IsFeasibleGbc V p (τ p)) : (0 : Fin m → ℝ) ∈ reducedGbcSet N τ p :=
  zero_mem_reducedGbcSet_of_nonneg N hτ.nonneg

/-- The reduced coordinate set `reducedGbcSet N τ p` is convex. -/
theorem convex_reducedGbcSet {d n m : ℕ} (N : Matrix (Fin n) (Fin m) ℝ)
    (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ) :
    Convex ℝ (reducedGbcSet N τ p) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [mem_reducedGbcSet_iff] at hc₁ hc₂ ⊢
  have hlin :
      τ p + N *ᵥ (a • c₁ + b • c₂) = a • (τ p + N *ᵥ c₁) + b • (τ p + N *ᵥ c₂) := by
    calc
      τ p + N *ᵥ (a • c₁ + b • c₂)
          = (a + b) • τ p + (a • (N *ᵥ c₁) + b • (N *ᵥ c₂)) := by
            rw [hab, one_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = a • (τ p + N *ᵥ c₁) + b • (τ p + N *ᵥ c₂) := by
            rw [add_smul, smul_add, smul_add]
            abel
  rw [hlin]
  exact add_nonneg (smul_nonneg ha hc₁) (smul_nonneg hb hc₂)

/-- The reduced coordinate set `reducedGbcSet N τ p` is closed. -/
theorem isClosed_reducedGbcSet {d n m : ℕ} (N : Matrix (Fin n) (Fin m) ℝ)
    (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ) :
    IsClosed (reducedGbcSet N τ p) := by
  have hcont : Continuous (fun c : Fin m → ℝ ↦ τ p + N.mulVecLin c) :=
    continuous_const.add N.mulVecLin.continuous_of_finiteDimensional
  exact isClosed_Ici.preimage hcont

/-- The affinely parameterized coordinate set `(fun c ↦ τ p + N *ᵥ c) '' reducedGbcSet N τ p`. -/
def affineGbcSet {d n m : ℕ} (N : Matrix (Fin n) (Fin m) ℝ)
    (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ) : Set (Fin n → ℝ) :=
  (fun c ↦ τ p + N *ᵥ c) '' reducedGbcSet N τ p

theorem affineGbcSet_def {d n m : ℕ} (N : Matrix (Fin n) (Fin m) ℝ)
    (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ) :
    affineGbcSet N τ p = (fun c ↦ τ p + N *ᵥ c) '' reducedGbcSet N τ p := by rfl

@[simp, grind =]
theorem mem_affineGbcSet_iff {d n m : ℕ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} {w : Fin n → ℝ} :
    w ∈ affineGbcSet N τ p ↔ ∃ c ∈ reducedGbcSet N τ p, τ p + N *ᵥ c = w := by rfl

end GbcSets

/-! ### 4. Parameterization identity, bijection, and nullspace translation law -/

section Parameterization

/-- If `LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin` and `τ p` is a
feasible generalized barycentric coordinate vector for `p`, then the affinely parameterized set
`affineGbcSet N τ p` equals `gbcSet V p`. -/
theorem affineGbcSet_eq_gbcSet {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    affineGbcSet N τ p = gbcSet V p := by
  ext w
  rw [mem_affineGbcSet_iff, mem_gbcSet_iff, isFeasibleGbc_iff_gbcMatrix]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hNc : N.mulVecLin c ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
      rw [← hN]
      exact LinearMap.mem_range_self _ c
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hNc
    refine ⟨?_, hc⟩
    rw [Matrix.mulVec_add, hτ.gbcMatrix_mulVec_eq, hNc, add_zero]
  · rintro ⟨hw_eq, hw_nonneg⟩
    have hdiff : w - τ p ∈ LinearMap.range N.mulVecLin := by
      rw [hN, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hw_eq,
        hτ.gbcMatrix_mulVec_eq, sub_self]
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hdiff
    rw [Matrix.mulVecLin_apply] at hc
    have hsum : τ p + N *ᵥ c = w := by
      rw [hc, add_sub_cancel]
    exact ⟨c, by simpa [mem_reducedGbcSet_iff, hsum] using hw_nonneg, hsum⟩

/-- The affinely parameterized coordinate set `affineGbcSet N τ p` is independent of the choice of
feasible coordinate map `τ` at `p`. -/
theorem affineGbcSet_congr_tau {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ τ' : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) (hτ' : IsFeasibleGbc V p (τ' p)) :
    affineGbcSet N τ p = affineGbcSet N τ' p :=
  (affineGbcSet_eq_gbcSet hN hτ).trans (affineGbcSet_eq_gbcSet hN hτ').symm

/-- Preimage of `gbcSet V p` under `c ↦ τ p + N *ᵥ c` equals `reducedGbcSet N τ p`. -/
theorem preimage_affineParam_gbcSet {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    (fun c ↦ τ p + N *ᵥ c) ⁻¹' gbcSet V p = reducedGbcSet N τ p := by
  ext c
  have hNc : N.mulVecLin c ∈ LinearMap.ker (gbcMatrix V).mulVecLin := by
    rw [← hN]
    exact LinearMap.mem_range_self _ c
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hNc
  rw [Set.mem_preimage, mem_gbcSet_iff, isFeasibleGbc_iff_gbcMatrix, mem_reducedGbcSet_iff,
    Matrix.mulVec_add, hτ.gbcMatrix_mulVec_eq, hNc, add_zero]
  simp

/-- Under `Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m` and
`LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin`, the affine parameterization
`c ↦ τ p + N *ᵥ c` is injective. -/
theorem injective_affineParam {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin) :
    Function.Injective (fun c ↦ τ p + N *ᵥ c) :=
  (add_right_injective (τ p)).comp (injective_mulVecLin_of_range_eq_ker hker hN)

/-- Under `Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m` and
`LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin`, the affine parameterization
`c ↦ τ p + N *ᵥ c` is a closed topological embedding. -/
theorem isClosedEmbedding_affineParam {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} (τ : (Fin d → ℝ) → (Fin n → ℝ)) (p : Fin d → ℝ)
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin) :
    Topology.IsClosedEmbedding (fun c ↦ τ p + N *ᵥ c) := by
  have hinj : LinearMap.ker N.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (injective_mulVecLin_of_range_eq_ker hker hN)
  have hlin : Topology.IsClosedEmbedding N.mulVecLin :=
    LinearMap.isClosedEmbedding_of_injective hinj
  exact (Homeomorph.addLeft (τ p)).isClosedEmbedding.comp hlin

/-- The affine parameterization `c ↦ τ p + N *ᵥ c` restricts to a bijection from
`reducedGbcSet N τ p` onto `gbcSet V p`. -/
theorem bijOn_affineParam_reducedGbcSet_gbcSet {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    Set.BijOn (fun c ↦ τ p + N *ᵥ c) (reducedGbcSet N τ p) (gbcSet V p) := by
  rw [← affineGbcSet_eq_gbcSet hN hτ, affineGbcSet_def]
  exact (injective_affineParam τ p hker hN).injOn.bijOn_image

/-- Equivalence between `reducedGbcSet N τ p` and `gbcSet V p` induced by `c ↦ τ p + N *ᵥ c`. -/
noncomputable def reducedGbcEquiv {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    reducedGbcSet N τ p ≃ gbcSet V p :=
  (bijOn_affineParam_reducedGbcSet_gbcSet hker hN hτ).equiv

@[simp]
theorem reducedGbcEquiv_apply_coe {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) (c : reducedGbcSet N τ p) :
    (reducedGbcEquiv hker hN hτ c : Fin n → ℝ) = τ p + N *ᵥ (c : Fin m → ℝ) := by rfl

@[simp]
theorem affineParam_reducedGbcEquiv_symm {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) (w : gbcSet V p) :
    τ p + N *ᵥ ((reducedGbcEquiv hker hN hτ).symm w : Fin m → ℝ) = (w : Fin n → ℝ) :=
  congr_arg Subtype.val ((reducedGbcEquiv hker hN hτ).apply_symm_apply w)

/-- Homeomorphism between `reducedGbcSet N τ p` and `gbcSet V p` induced by `c ↦ τ p + N *ᵥ c`. -/
noncomputable def reducedGbcHomeomorph {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    reducedGbcSet N τ p ≃ₜ gbcSet V p :=
  ((isClosedEmbedding_affineParam τ p hker hN).isEmbedding.homeomorphImage
    (reducedGbcSet N τ p)).trans (Homeomorph.setCongr (affineGbcSet_eq_gbcSet hN hτ))

@[simp]
theorem reducedGbcHomeomorph_apply_coe {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) (c : reducedGbcSet N τ p) :
    (reducedGbcHomeomorph hker hN hτ c : Fin n → ℝ) = τ p + N *ᵥ (c : Fin m → ℝ) := by rfl

/-- Under full nullspace rank, `reducedGbcSet N τ p` is compact whenever `τ p` is feasible. -/
theorem isCompact_reducedGbcSet {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    IsCompact (reducedGbcSet N τ p) := by
  rw [← preimage_affineParam_gbcSet hN hτ]
  exact (isClosedEmbedding_affineParam τ p hker hN).isCompact_preimage (isCompact_gbcSet V p)

/-- Under full nullspace rank, `reducedGbcSet N τ p` is bounded whenever `τ p` is feasible. -/
theorem isBounded_reducedGbcSet {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) :
    Bornology.IsBounded (reducedGbcSet N τ p) :=
  (isCompact_reducedGbcSet hker hN hτ).isBounded

/-- Given two feasible coordinate vectors `τ p` and `τ' p` at `p`, there exists a unique shift
`c' : Fin m → ℝ` satisfying `τ p = τ' p + N *ᵥ c'`. -/
theorem existsUnique_nullspace_shift {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ τ' : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) (hτ' : IsFeasibleGbc V p (τ' p)) :
    ∃! c' : Fin m → ℝ, τ p = τ' p + N *ᵥ c' := by
  have hmem : τ p ∈ affineGbcSet N τ' p := by
    rw [affineGbcSet_eq_gbcSet hN hτ']
    exact hτ
  obtain ⟨c', -, hc'⟩ := hmem
  refine ⟨c', hc'.symm, fun c'' hc'' ↦ ?_⟩
  exact injective_affineParam τ' p hker hN (hc''.symm.trans hc'.symm)

/-- When `τ p = τ' p + N *ᵥ c'` with `0 ≤ τ p` and `0 ≤ τ' p`, the shift satisfies
`c' ∈ reducedGbcSet N τ' p`, `-c' ∈ reducedGbcSet N τ p`, and the exact translation identity
`reducedGbcSet N τ' p = (fun c ↦ c' + c) '' reducedGbcSet N τ p`. -/
theorem reducedGbcSet_eq_image_add_of_shift {d n m : ℕ} {N : Matrix (Fin n) (Fin m) ℝ}
    {τ τ' : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ} {c' : Fin m → ℝ}
    (hτ : 0 ≤ τ p) (hτ' : 0 ≤ τ' p) (hc' : τ p = τ' p + N *ᵥ c') :
    c' ∈ reducedGbcSet N τ' p ∧
      -c' ∈ reducedGbcSet N τ p ∧
      reducedGbcSet N τ' p = (fun c ↦ c' + c) '' reducedGbcSet N τ p := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mem_reducedGbcSet_iff, ← hc'] using hτ
  · rw [mem_reducedGbcSet_iff, hc', Matrix.mulVec_neg, add_neg_cancel_right]
    exact hτ'
  · ext d
    simp only [mem_reducedGbcSet_iff, Set.mem_image]
    constructor
    · intro hd
      refine ⟨d - c', ?_, add_sub_cancel c' d⟩
      have heq : τ p + N *ᵥ (d - c') = τ' p + N *ᵥ d := by
        rw [hc', Matrix.mulVec_sub]
        abel
      rwa [heq]
    · rintro ⟨c, hc, rfl⟩
      have heq : τ' p + N *ᵥ (c' + c) = τ p + N *ᵥ c := by
        rw [Matrix.mulVec_add, ← add_assoc, ← hc']
      rwa [heq]

private lemma eq_zero_of_image_add_eq_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {v : E} (h0 : (0 : E) ∈ S) (hbdd : Bornology.IsBounded S)
    (himg : (fun x ↦ v + x) '' S = S) : ‖v‖ = 0 := by
  have hiter : ∀ k : ℕ, (k : ℝ) • v ∈ S := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hmem : v + (k : ℝ) • v ∈ S := by
        rw [← himg]
        exact ⟨(k : ℝ) • v, ih, rfl⟩
      have hcast : ((k + 1 : ℕ) : ℝ) • v = v + (k : ℝ) • v := by
        push_cast
        rw [add_smul, one_smul, add_comm]
      rwa [hcast]
  by_contra hv
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hbdd
  obtain ⟨k, hk⟩ := exists_nat_gt ((max R 0 + 1) / ‖v‖)
  have hmem : ‖(k : ℝ) • v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (hiter k)
  rw [norm_smul, Real.norm_natCast] at hmem
  have hgt : max R 0 + 1 < (k : ℝ) * ‖v‖ := (div_lt_iff₀ hv_pos).mp hk
  linarith [le_max_left R 0]

/-- For feasible coordinate vectors `τ p` and `τ' p` under full nullspace rank, the reduced
coordinate sets `reducedGbcSet N τ p` and `reducedGbcSet N τ' p` coincide if and only if
`τ p = τ' p`. -/
theorem reducedGbcSet_eq_iff_eq {d n m : ℕ} {V : Matrix (Fin d) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin m) ℝ} {τ τ' : (Fin d → ℝ) → (Fin n → ℝ)} {p : Fin d → ℝ}
    (hker : Module.finrank ℝ (LinearMap.ker (gbcMatrix V).mulVecLin) = m)
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker (gbcMatrix V).mulVecLin)
    (hτ : IsFeasibleGbc V p (τ p)) (hτ' : IsFeasibleGbc V p (τ' p)) :
    reducedGbcSet N τ p = reducedGbcSet N τ' p ↔ τ p = τ' p := by
  constructor
  · intro hS
    obtain ⟨c', hc', -⟩ := existsUnique_nullspace_shift hker hN hτ hτ'
    have hshift := (reducedGbcSet_eq_image_add_of_shift hτ.nonneg hτ'.nonneg hc').2.2
    rw [← hS] at hshift
    have hc'0 : c' = 0 := norm_eq_zero.mp (eq_zero_of_image_add_eq_of_isBounded
      (zero_mem_reducedGbcSet_of_isFeasibleGbc N hτ)
      (isBounded_reducedGbcSet hker hN hτ) hshift.symm)
    simp [hc', hc'0]
  · intro heq
    simp [reducedGbcSet_def, heq]

end Parameterization

/-! ### 5. Canonical unit square in `ℝ²` and reduced-set translation witness -/

section UnitSquare

/-- The `2 × 4` vertex matrix of the canonical unit square `[0, 1]^2 ⊆ ℝ^2`, with columns
`v₀ = (0, 0)`, `v₁ = (1, 0)`, `v₂ = (1, 1)`, and `v₃ = (0, 1)`. -/
def unitSquareMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨0, _⟩, ⟨3, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨3, _⟩ => 1

theorem unitSquareMatrix_def :
    unitSquareMatrix = Matrix.of fun
      | (⟨0, _⟩ : Fin 2), (⟨0, _⟩ : Fin 4) => (0 : ℝ)
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨0, _⟩, ⟨3, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨3, _⟩ => 1 := by rfl

@[simp, grind =] theorem unitSquareMatrix_zero_zero : unitSquareMatrix 0 0 = 0 := by rfl
@[simp, grind =] theorem unitSquareMatrix_zero_one : unitSquareMatrix 0 1 = 1 := by rfl
@[simp, grind =] theorem unitSquareMatrix_zero_two : unitSquareMatrix 0 2 = 1 := by rfl
@[simp, grind =] theorem unitSquareMatrix_zero_three : unitSquareMatrix 0 3 = 0 := by rfl
@[simp, grind =] theorem unitSquareMatrix_one_zero : unitSquareMatrix 1 0 = 0 := by rfl
@[simp, grind =] theorem unitSquareMatrix_one_one : unitSquareMatrix 1 1 = 0 := by rfl
@[simp, grind =] theorem unitSquareMatrix_one_two : unitSquareMatrix 1 2 = 1 := by rfl
@[simp, grind =] theorem unitSquareMatrix_one_three : unitSquareMatrix 1 3 = 1 := by rfl

@[simp, grind =]
theorem unitSquareMatrix_mulVec_zero (w : Fin 4 → ℝ) :
    (unitSquareMatrix *ᵥ w) 0 = w 1 + w 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =]
theorem unitSquareMatrix_mulVec_one (w : Fin 4 → ℝ) :
    (unitSquareMatrix *ᵥ w) 1 = w 2 + w 3 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Nullspace basis matrix `(1, -1, 1, -1)ᵀ ∈ ℝ^{4 × 1}` for `gbcMatrix unitSquareMatrix`. -/
def unitSquareNullMatrix : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -1
    | ⟨2, _⟩, ⟨0, _⟩ => 1
    | ⟨3, _⟩, ⟨0, _⟩ => -1

theorem unitSquareNullMatrix_def :
    unitSquareNullMatrix = Matrix.of fun
      | (⟨0, _⟩ : Fin 4), (⟨0, _⟩ : Fin 1) => (1 : ℝ)
      | ⟨1, _⟩, ⟨0, _⟩ => -1
      | ⟨2, _⟩, ⟨0, _⟩ => 1
      | ⟨3, _⟩, ⟨0, _⟩ => -1 := by rfl

@[simp, grind =] theorem unitSquareNullMatrix_zero : unitSquareNullMatrix 0 0 = 1 := by rfl
@[simp, grind =] theorem unitSquareNullMatrix_one : unitSquareNullMatrix 1 0 = -1 := by rfl
@[simp, grind =] theorem unitSquareNullMatrix_two : unitSquareNullMatrix 2 0 = 1 := by rfl
@[simp, grind =] theorem unitSquareNullMatrix_three : unitSquareNullMatrix 3 0 = -1 := by rfl

@[simp, grind =]
theorem unitSquareNullMatrix_mulVec_zero (c : Fin 1 → ℝ) :
    (unitSquareNullMatrix *ᵥ c) 0 = c 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem unitSquareNullMatrix_mulVec_one (c : Fin 1 → ℝ) :
    (unitSquareNullMatrix *ᵥ c) 1 = -c 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem unitSquareNullMatrix_mulVec_two (c : Fin 1 → ℝ) :
    (unitSquareNullMatrix *ᵥ c) 2 = c 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem unitSquareNullMatrix_mulVec_three (c : Fin 1 → ℝ) :
    (unitSquareNullMatrix *ᵥ c) 3 = -c 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Bilinear generalized barycentric coordinate map
`q ↦ ((1 - q₀)(1 - q₁), q₀(1 - q₁), q₀ q₁, (1 - q₀) q₁)` on the unit square. -/
def unitSquareBilinearCoords (q : Fin 2 → ℝ) : Fin 4 → ℝ :=
  fun
    | ⟨0, _⟩ => (1 - q 0) * (1 - q 1)
    | ⟨1, _⟩ => q 0 * (1 - q 1)
    | ⟨2, _⟩ => q 0 * q 1
    | ⟨3, _⟩ => (1 - q 0) * q 1

theorem unitSquareBilinearCoords_def (q : Fin 2 → ℝ) :
    unitSquareBilinearCoords q = fun
      | ⟨0, _⟩ => (1 - q 0) * (1 - q 1)
      | ⟨1, _⟩ => q 0 * (1 - q 1)
      | ⟨2, _⟩ => q 0 * q 1
      | ⟨3, _⟩ => (1 - q 0) * q 1 := by rfl

@[simp, grind =]
theorem unitSquareBilinearCoords_zero (q : Fin 2 → ℝ) :
    unitSquareBilinearCoords q 0 = (1 - q 0) * (1 - q 1) := by rfl

@[simp, grind =]
theorem unitSquareBilinearCoords_one (q : Fin 2 → ℝ) :
    unitSquareBilinearCoords q 1 = q 0 * (1 - q 1) := by rfl

@[simp, grind =]
theorem unitSquareBilinearCoords_two (q : Fin 2 → ℝ) :
    unitSquareBilinearCoords q 2 = q 0 * q 1 := by rfl

@[simp, grind =]
theorem unitSquareBilinearCoords_three (q : Fin 2 → ℝ) :
    unitSquareBilinearCoords q 3 = (1 - q 0) * q 1 := by rfl

/-- The bilinear coordinate map `unitSquareBilinearCoords` is feasible for every point
`q ∈ Set.Icc (0 : Fin 2 → ℝ) 1`. -/
theorem isFeasibleGbc_unitSquareBilinearCoords_of_mem_Icc {q : Fin 2 → ℝ}
    (hq : q ∈ Set.Icc (0 : Fin 2 → ℝ) 1) :
    IsFeasibleGbc unitSquareMatrix q (unitSquareBilinearCoords q) := by
  have hq0_lo : 0 ≤ q 0 := hq.1 0
  have hq1_lo : 0 ≤ q 1 := hq.1 1
  have hq0_hi : q 0 ≤ 1 := hq.2 0
  have hq1_hi : q 1 ≤ 1 := hq.2 1
  rw [isFeasibleGbc_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp <;> ring
  · simp [Fin.sum_univ_four]
    ring
  · intro j
    fin_cases j <;> simp <;> nlinarith

/-- The vertex polytope of `unitSquareMatrix` is the unit square `Set.Icc (0 : Fin 2 → ℝ) 1`. -/
theorem vertexPolytope_unitSquareMatrix :
    vertexPolytope unitSquareMatrix = Set.Icc (0 : Fin 2 → ℝ) 1 := by
  refine Subset.antisymm (convexHull_min ?_ (convex_Icc 0 1)) fun q hq ↦
    (isFeasibleGbc_unitSquareBilinearCoords_of_mem_Icc hq).mem_vertexPolytope
  rintro _ ⟨j, rfl⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> fin_cases i <;> simp
  · fin_cases j <;> fin_cases i <;> simp

/-- The bilinear coordinate map `unitSquareBilinearCoords` is feasible at every point of
`vertexPolytope unitSquareMatrix`. -/
theorem isFeasibleGbc_unitSquareBilinearCoords {q : Fin 2 → ℝ}
    (hq : q ∈ vertexPolytope unitSquareMatrix) :
    IsFeasibleGbc unitSquareMatrix q (unitSquareBilinearCoords q) := by
  rw [vertexPolytope_unitSquareMatrix] at hq
  exact isFeasibleGbc_unitSquareBilinearCoords_of_mem_Icc hq

/-- The column space of `unitSquareNullMatrix` equals the kernel of
`(gbcMatrix unitSquareMatrix).mulVecLin`. -/
theorem range_unitSquareNullMatrix_eq_ker :
    LinearMap.range unitSquareNullMatrix.mulVecLin =
      LinearMap.ker (gbcMatrix unitSquareMatrix).mulVecLin := by
  ext z
  rw [LinearMap.mem_range, mem_ker_gbcMatrix_mulVecLin_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_four]
  · rintro ⟨hVz, hsum⟩
    have h0 := congr_fun hVz 0
    have h1 := congr_fun hVz 1
    simp only [unitSquareMatrix_mulVec_zero, unitSquareMatrix_mulVec_one, Pi.zero_apply] at h0 h1
    rw [Fin.sum_univ_four] at hsum
    refine ⟨fun _ ↦ z 0, ?_⟩
    ext j
    fin_cases j <;> simp <;> linarith

/-- The kernel of `(gbcMatrix unitSquareMatrix).mulVecLin` has dimension `1` (`= 4 - 2 - 1`). -/
theorem finrank_ker_gbcMatrix_unitSquareMatrix :
    Module.finrank ℝ (LinearMap.ker (gbcMatrix unitSquareMatrix).mulVecLin) = 1 := by
  have hinj : Function.Injective unitSquareNullMatrix.mulVecLin := by
    intro c₁ c₂ h
    ext k
    fin_cases k
    simpa [Matrix.mulVecLin_apply] using congr_fun h 0
  rw [← range_unitSquareNullMatrix_eq_ker, LinearMap.finrank_range_of_inj hinj]
  simp

/-- All `4` columns of `unitSquareMatrix` are pairwise distinct. -/
theorem injective_transpose_unitSquareMatrix :
    Function.Injective unitSquareMatrix.transpose := by
  intro i j h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  fin_cases i <;> fin_cases j <;> simp_all

/-- Omitting any single vertex `j : Fin 4` of `unitSquareMatrix` leaves `3` affinely independent
vertices in `ℝ²`. -/
theorem affineIndependent_unitSquareMatrix_succAbove (j : Fin 4) :
    AffineIndependent ℝ (unitSquareMatrix.transpose ∘ j.succAbove) := by
  let cols : Fin 3 → Fin 2 → ℝ := fun k ↦ unitSquareMatrix.transpose (j.succAbove k)
  change AffineIndependent ℝ cols
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_vsub
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hw_vsub
  have h0 := congr_fun hw_vsub 0
  have h1 := congr_fun hw_vsub 1
  simp only [cols, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.transpose_apply] at hw_sum h0 h1
  fin_cases j <;> norm_num [Fin.succAbove] at h0 h1 <;> intro k <;> fin_cases k <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

/-- Any `3` distinct columns of `unitSquareMatrix` indexed via an injection `f : Fin 3 → Fin 4`
are affinely independent in `ℝ²`. -/
theorem affineIndependent_unitSquareMatrix_of_injective {f : Fin 3 → Fin 4}
    (hf : Function.Injective f) :
    AffineIndependent ℝ (unitSquareMatrix.transpose ∘ f) := by
  have hnot_surj : ¬ Function.Surjective f := by
    intro hsurj
    have hcard := Fintype.card_le_of_surjective f hsurj
    norm_num at hcard
  obtain ⟨j, hj⟩ := not_forall.mp hnot_surj
  push Not at hj
  have hmem : ∀ k : Fin 3, ∃ m : Fin 3, j.succAbove m = f k :=
    fun k ↦ Fin.exists_succAbove_eq (hj k)
  choose g hg using hmem
  have hginj : Function.Injective g := fun k₁ k₂ hgk ↦
    hf (by rw [← hg k₁, ← hg k₂, hgk])
  have hcomp :
      unitSquareMatrix.transpose ∘ f = (unitSquareMatrix.transpose ∘ j.succAbove) ∘ g := by
    funext k
    change unitSquareMatrix.transpose (f k) = unitSquareMatrix.transpose (j.succAbove (g k))
    rw [hg k]
  rw [hcomp]
  exact (affineIndependent_unitSquareMatrix_succAbove j).comp_embedding ⟨g, hginj⟩

/-- Every `3`-element subset `s : Finset (Fin 4)` of column indices of `unitSquareMatrix` is
affinely independent in `ℝ²`. -/
theorem affineIndependent_unitSquareMatrix_of_card_eq_three {s : Finset (Fin 4)}
    (hs : s.card = 3) :
    AffineIndependent ℝ (fun i : s ↦ unitSquareMatrix.transpose i) := by
  let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq (by simp [hs])).symm
  have hinj : Function.Injective (Subtype.val ∘ e) := Subtype.val_injective.comp e.injective
  have hai := (affineIndependent_unitSquareMatrix_of_injective hinj).comp_embedding
    e.symm.toEmbedding
  convert hai using 1
  funext ⟨i, hi⟩
  change
    unitSquareMatrix.transpose i = unitSquareMatrix.transpose ((e (e.symm ⟨i, hi⟩) : s) : Fin 4)
  simp

/-- All `4` columns of `unitSquareMatrix` are extreme points of `vertexPolytope unitSquareMatrix`.
-/
theorem column_mem_extremePoints_unitSquareMatrix (j : Fin 4) :
    unitSquareMatrix.transpose j ∈ (vertexPolytope unitSquareMatrix).extremePoints ℝ := by
  rw [vertexPolytope_unitSquareMatrix, mem_extremePoints_iff_left]
  refine ⟨?_, fun x hx y hy hseg ↦ ?_⟩
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases j <;> fin_cases i <;> simp
  · rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
    ext i
    have hi := congr_fun heq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply] at hi
    have hx0 : 0 ≤ x i := hx.1 i
    have hx1 : x i ≤ 1 := hx.2 i
    have hy0 : 0 ≤ y i := hy.1 i
    have hy1 : y i ≤ 1 := hy.2 i
    fin_cases j <;> fin_cases i <;> simp_all <;> nlinarith

/-- The extreme points of `vertexPolytope unitSquareMatrix` are precisely the `4` columns of
`unitSquareMatrix`. -/
theorem extremePoints_vertexPolytope_unitSquareMatrix :
    (vertexPolytope unitSquareMatrix).extremePoints ℝ = Set.range unitSquareMatrix.transpose := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨j, rfl⟩
  exact column_mem_extremePoints_unitSquareMatrix j

/-- The center point `(1/2, 1/2)` of the canonical unit square `[0, 1]^2`. -/
noncomputable def unitSquareCenter : Fin 2 → ℝ := fun _ ↦ 1 / 2

theorem unitSquareCenter_def : unitSquareCenter = fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem unitSquareCenter_apply (i : Fin 2) : unitSquareCenter i = 1 / 2 := by rfl

/-- The center point `unitSquareCenter = (1/2, 1/2)` lies in the interior of
`vertexPolytope unitSquareMatrix`. -/
theorem unitSquareCenter_mem_interior_vertexPolytope :
    unitSquareCenter ∈ interior (vertexPolytope unitSquareMatrix) := by
  rw [vertexPolytope_unitSquareMatrix, mem_interior]
  refine ⟨Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1), ?_,
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo, ?_⟩
  · intro q hq
    exact ⟨fun i ↦ (hq i trivial).1.le, fun i ↦ (hq i trivial).2.le⟩
  · intro i _
    simp
    norm_num

/-- Polynomial perturbation of `unitSquareBilinearCoords` along `unitSquareNullMatrix` by
`q₀ (1 - q₀) q₁ (1 - q₁) (1, -1, 1, -1)`. -/
def unitSquareShiftedCoords (q : Fin 2 → ℝ) : Fin 4 → ℝ :=
  unitSquareBilinearCoords q +
    unitSquareNullMatrix *ᵥ fun _ ↦ q 0 * (1 - q 0) * q 1 * (1 - q 1)

theorem unitSquareShiftedCoords_def (q : Fin 2 → ℝ) :
    unitSquareShiftedCoords q =
      unitSquareBilinearCoords q +
        unitSquareNullMatrix *ᵥ fun _ ↦ q 0 * (1 - q 0) * q 1 * (1 - q 1) := by rfl

/-- The perturbed polynomial coordinate map `unitSquareShiftedCoords` is feasible at every point of
`vertexPolytope unitSquareMatrix`. -/
theorem isFeasibleGbc_unitSquareShiftedCoords {q : Fin 2 → ℝ}
    (hq : q ∈ vertexPolytope unitSquareMatrix) :
    IsFeasibleGbc unitSquareMatrix q (unitSquareShiftedCoords q) := by
  have hbil := isFeasibleGbc_unitSquareBilinearCoords hq
  rw [vertexPolytope_unitSquareMatrix] at hq
  have hq0_lo : 0 ≤ q 0 := hq.1 0
  have hq1_lo : 0 ≤ q 1 := hq.1 1
  have hq0_hi : q 0 ≤ 1 := hq.2 0
  have hq1_hi : q 1 ≤ 1 := hq.2 1
  have hδ_nonneg : 0 ≤ q 0 * (1 - q 0) * q 1 * (1 - q 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hq0_lo (sub_nonneg.mpr hq0_hi)) hq1_lo)
      (sub_nonneg.mpr hq1_hi)
  have hker_mem :
      unitSquareNullMatrix *ᵥ (fun _ ↦ q 0 * (1 - q 0) * q 1 * (1 - q 1)) ∈
        LinearMap.ker (gbcMatrix unitSquareMatrix).mulVecLin := by
    rw [← range_unitSquareNullMatrix_eq_ker]
    exact ⟨fun _ ↦ q 0 * (1 - q 0) * q 1 * (1 - q 1), rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker_mem
  rw [isFeasibleGbc_iff_gbcMatrix, unitSquareShiftedCoords_def, Matrix.mulVec_add,
    hbil.gbcMatrix_mulVec_eq, hker_mem, add_zero]
  refine ⟨rfl, fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, Pi.zero_apply, Pi.add_apply, unitSquareBilinearCoords_zero,
      unitSquareNullMatrix_mulVec_zero]
    exact add_nonneg (hbil.apply_nonneg 0) hδ_nonneg
  · simp only [Fin.mk_one, Pi.zero_apply, Pi.add_apply, unitSquareBilinearCoords_one,
      unitSquareNullMatrix_mulVec_one]
    have hle : (1 - q 0) * q 1 ≤ 1 := by nlinarith
    have hfac :
        q 0 * (1 - q 1) + -(q 0 * (1 - q 0) * q 1 * (1 - q 1)) =
          q 0 * (1 - q 1) * (1 - (1 - q 0) * q 1) := by ring
    rw [hfac]
    exact mul_nonneg (hbil.apply_nonneg 1) (sub_nonneg.mpr hle)
  · simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.add_apply, unitSquareBilinearCoords_two,
      unitSquareNullMatrix_mulVec_two]
    exact add_nonneg (hbil.apply_nonneg 2) hδ_nonneg
  · simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.add_apply, unitSquareBilinearCoords_three,
      unitSquareNullMatrix_mulVec_three]
    have hle : q 0 * (1 - q 1) ≤ 1 := by nlinarith
    have hfac :
        (1 - q 0) * q 1 + -(q 0 * (1 - q 0) * q 1 * (1 - q 1)) =
          (1 - q 0) * q 1 * (1 - q 0 * (1 - q 1)) := by ring
    rw [hfac]
    exact mul_nonneg (hbil.apply_nonneg 3) (sub_nonneg.mpr hle)

/-- At `unitSquareCenter = (1/2, 1/2)`, the reduced coordinate set for `unitSquareBilinearCoords`
equals the closed interval `[-1/4, 1/4]` in `Fin 1 → ℝ`. -/
theorem reducedGbcSet_unitSquareBilinearCoords_center :
    reducedGbcSet unitSquareNullMatrix unitSquareBilinearCoords unitSquareCenter =
      Set.Icc (fun _ ↦ (-1 / 4 : ℝ)) (fun _ ↦ (1 / 4 : ℝ)) := by
  ext c
  simp only [mem_reducedGbcSet_iff, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Pi.zero_apply, Pi.add_apply, unitSquareBilinearCoords_zero,
      unitSquareBilinearCoords_one, unitSquareCenter_apply, unitSquareNullMatrix_mulVec_zero,
      unitSquareNullMatrix_mulVec_one] at h0 h1
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩ j
    fin_cases j <;> simp <;> linarith

/-- At `unitSquareCenter = (1/2, 1/2)`, the reduced coordinate set for `unitSquareShiftedCoords`
equals the closed interval `[-5/16, 3/16]` in `Fin 1 → ℝ`. -/
theorem reducedGbcSet_unitSquareShiftedCoords_center :
    reducedGbcSet unitSquareNullMatrix unitSquareShiftedCoords unitSquareCenter =
      Set.Icc (fun _ ↦ (-5 / 16 : ℝ)) (fun _ ↦ (3 / 16 : ℝ)) := by
  ext c
  simp only [mem_reducedGbcSet_iff, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one,
    unitSquareShiftedCoords_def]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Pi.zero_apply, Pi.add_apply, unitSquareBilinearCoords_zero,
      unitSquareBilinearCoords_one, unitSquareCenter_apply, unitSquareNullMatrix_mulVec_zero,
      unitSquareNullMatrix_mulVec_one] at h0 h1
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩ j
    fin_cases j <;> simp <;> linarith

/-- At `unitSquareCenter = (1/2, 1/2)`, `unitSquareBilinearCoords` and `unitSquareShiftedCoords`
take distinct values, so their reduced coordinate sets `reducedGbcSet` are distinct even though
their affinely parameterized sets `affineGbcSet` both equal
`gbcSet unitSquareMatrix unitSquareCenter`. -/
theorem reducedGbcSet_unitSquare_ne :
    reducedGbcSet unitSquareNullMatrix unitSquareBilinearCoords unitSquareCenter ≠
      reducedGbcSet unitSquareNullMatrix unitSquareShiftedCoords unitSquareCenter := by
  have hp : unitSquareCenter ∈ vertexPolytope unitSquareMatrix :=
    interior_subset unitSquareCenter_mem_interior_vertexPolytope
  intro heq
  rw [reducedGbcSet_eq_iff_eq finrank_ker_gbcMatrix_unitSquareMatrix
    range_unitSquareNullMatrix_eq_ker (isFeasibleGbc_unitSquareBilinearCoords hp)
    (isFeasibleGbc_unitSquareShiftedCoords hp)] at heq
  have h0 := congr_fun heq 0
  simp [unitSquareShiftedCoords_def] at h0
  norm_num at h0

/-- At `unitSquareCenter = (1/2, 1/2)`, both `unitSquareBilinearCoords` and
`unitSquareShiftedCoords` produce the exact same full coordinate set
`gbcSet unitSquareMatrix unitSquareCenter` via `affineGbcSet`. -/
theorem affineGbcSet_unitSquare_eq_gbcSet :
    affineGbcSet unitSquareNullMatrix unitSquareBilinearCoords unitSquareCenter =
        gbcSet unitSquareMatrix unitSquareCenter ∧
      affineGbcSet unitSquareNullMatrix unitSquareShiftedCoords unitSquareCenter =
        gbcSet unitSquareMatrix unitSquareCenter := by
  have hp : unitSquareCenter ∈ vertexPolytope unitSquareMatrix :=
    interior_subset unitSquareCenter_mem_interior_vertexPolytope
  exact ⟨affineGbcSet_eq_gbcSet range_unitSquareNullMatrix_eq_ker
      (isFeasibleGbc_unitSquareBilinearCoords hp),
    affineGbcSet_eq_gbcSet range_unitSquareNullMatrix_eq_ker
      (isFeasibleGbc_unitSquareShiftedCoords hp)⟩

end UnitSquare

end Papers.arxiv_2306_00710
