module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Trotti, "A domain splitting strategy
   for solving PDEs", arXiv:2303.01163v1, https://arxiv.org/abs/2303.01163. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional and Three-Dimensional ASDSM Mesh Hierarchy

This module formalizes the uniform fine, anisotropic, coarse, and hole submeshes of the
unit square `[0, 1] × [0, 1]` and unit cube `[0, 1]³` for the Anisotropic Submeshes Domain
Splitting Method (ASDSM).

## Main declarations

* `MeshParams2D`: grid point counts `(ncx, nfx, ncy, nfy)` and refinement ratios `(nx, ny)`
  satisfying `nfx + 1 = nx * (ncx + 1)` and `nfy + 1 = ny * (ncy + 1)`.
* `MeshParams2D.hx`, `MeshParams2D.hy`, `MeshParams2D.Hx`, `MeshParams2D.Hy`: fine and coarse
  grid spacings in `x` and `y`.
* `MeshParams2D.fineMesh`, `MeshParams2D.denseXMesh`, `MeshParams2D.denseYMesh`,
  `MeshParams2D.coarseMesh`, `MeshParams2D.holeMesh`, `MeshParams2D.holesUnionMesh`,
  `MeshParams2D.skeletonMesh`: the 2D fine, anisotropic, coarse, hole, and skeleton point sets
  in `ℝ × ℝ`, together with the coordinate embedding `gridPoint`.
* `MeshParams2D.denseXMesh_subset_fineMesh`, `MeshParams2D.denseYMesh_subset_fineMesh`,
  `MeshParams2D.coarseMesh_subset_fineMesh`, `MeshParams2D.coarseMesh_subset_denseYMesh`,
  `MeshParams2D.coarseMesh_subset_denseXMesh`, `MeshParams2D.holeMesh_disjoint`,
  `MeshParams2D.holesUnionMesh_eq_sdiff`, `MeshParams2D.fineMesh_eq_holes_union_skeleton`:
  nestedness, pairwise hole disjointness, and skeleton-hole partition of the 2D fine mesh.
* `MeshParams3D`: 3D mesh parameters and the anisotropic plane-mesh vs line-mesh intersection
  identity.

## Source correspondence

* `asdsm.tex`:
  * Section 2.1, eq. `(3)`, eq. `(4)`,
    and eq. `(5)`: `MeshParams2D`, step lengths, and 2D submeshes.
  * Proposition 2.1: items (a)–(d) and the partition
    identity `Ω^{h_x,h_y} = Ω^{h_x,h_y}_{holes} ∪ Ω^{h_x,H_y} ∪ Ω^{H_x,h_y}`.
  * Section 3.4: `MeshParams3D` and 3D submesh intersection.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for discrepancies in later sections).
-/

public section

namespace Papers.arxiv_2303_01163

/-! ### 1. Two-Dimensional Mesh Parameters and Spacings -/

/-- Two-dimensional ASDSM mesh parameters `(N_c^{(x)}, N_f^{(x)}, N_c^{(y)}, N_f^{(y)}, n_x, n_y)`
satisfying the refinement compatibility equations `N_f^{(x)} + 1 = n_x (N_c^{(x)} + 1)` and
`N_f^{(y)} + 1 = n_y (N_c^{(y)} + 1)`. -/
@[ext]
structure MeshParams2D where
  /-- Number of interior coarse grid points along `x`. -/
  ncx : ℕ
  /-- Number of interior fine grid points along `x`. -/
  nfx : ℕ
  /-- Number of interior coarse grid points along `y`. -/
  ncy : ℕ
  /-- Number of interior fine grid points along `y`. -/
  nfy : ℕ
  /-- Fine-to-coarse refinement ratio along `x`. -/
  nx : ℕ
  /-- Fine-to-coarse refinement ratio along `y`. -/
  ny : ℕ
  /-- Refinement compatibility in `x`: `nfx + 1 = nx * (ncx + 1)`. -/
  hx_compat : nfx + 1 = nx * (ncx + 1)
  /-- Refinement compatibility in `y`: `nfy + 1 = ny * (ncy + 1)`. -/
  hy_compat : nfy + 1 = ny * (ncy + 1)

namespace MeshParams2D

variable (p : MeshParams2D)

/-- The `x`-refinement ratio `n_x` is strictly positive. -/
theorem nx_pos : 0 < p.nx := by
  by_contra h
  have h0 : p.nx = 0 := Nat.eq_zero_of_not_pos h
  have := p.hx_compat
  rw [h0, zero_mul] at this
  omega

/-- The `y`-refinement ratio `n_y` is strictly positive. -/
theorem ny_pos : 0 < p.ny := by
  by_contra h
  have h0 : p.ny = 0 := Nat.eq_zero_of_not_pos h
  have := p.hy_compat
  rw [h0, zero_mul] at this
  omega

/-- Every coarse `x`-index `i ≤ ncx` scales to `i * nx ≤ nfx`. -/
theorem mul_nx_le_nfx {i : ℕ} (hi : i ≤ p.ncx) : i * p.nx ≤ p.nfx := by
  have h1 : (i + 1) * p.nx ≤ (p.ncx + 1) * p.nx :=
    Nat.mul_le_mul_right p.nx (Nat.succ_le_succ hi)
  have h2 : (p.ncx + 1) * p.nx = p.nfx + 1 := by
    linarith [p.hx_compat, mul_comm p.nx (p.ncx + 1)]
  rw [Nat.add_one_mul] at h1
  have hnx : 1 ≤ p.nx := p.nx_pos
  omega

/-- Every coarse `y`-index `j ≤ ncy` scales to `j * ny ≤ nfy`. -/
theorem mul_ny_le_nfy {j : ℕ} (hj : j ≤ p.ncy) : j * p.ny ≤ p.nfy := by
  have h1 : (j + 1) * p.ny ≤ (p.ncy + 1) * p.ny :=
    Nat.mul_le_mul_right p.ny (Nat.succ_le_succ hj)
  have h2 : (p.ncy + 1) * p.ny = p.nfy + 1 := by
    linarith [p.hy_compat, mul_comm p.ny (p.ncy + 1)]
  rw [Nat.add_one_mul] at h1
  have hny : 1 ≤ p.ny := p.ny_pos
  omega

/-- Every hole `x`-index `i * nx + k` with `i ≤ ncx` and `k < nx` lies at most `nfx`. -/
theorem hole_x_le_nfx {i k : ℕ} (hi : i ≤ p.ncx) (hk : k < p.nx) : i * p.nx + k ≤ p.nfx := by
  have h1 : (i + 1) * p.nx ≤ p.nfx + 1 := by
    calc (i + 1) * p.nx ≤ (p.ncx + 1) * p.nx := Nat.mul_le_mul_right p.nx (Nat.succ_le_succ hi)
    _ = p.nx * (p.ncx + 1) := mul_comm _ _
    _ = p.nfx + 1 := p.hx_compat.symm
  rw [Nat.add_one_mul] at h1
  omega

/-- Every hole `y`-index `j * ny + l` with `j ≤ ncy` and `l < ny` lies at most `nfy`. -/
theorem hole_y_le_nfy {j l : ℕ} (hj : j ≤ p.ncy) (hl : l < p.ny) : j * p.ny + l ≤ p.nfy := by
  have h1 : (j + 1) * p.ny ≤ p.nfy + 1 := by
    calc (j + 1) * p.ny ≤ (p.ncy + 1) * p.ny := Nat.mul_le_mul_right p.ny (Nat.succ_le_succ hj)
    _ = p.ny * (p.ncy + 1) := mul_comm _ _
    _ = p.nfy + 1 := p.hy_compat.symm
  rw [Nat.add_one_mul] at h1
  omega

/-- Fine step length along `x`: `h_x = 1 / (N_f^{(x)} + 1)`. -/
noncomputable def hx : ℝ := 1 / ((p.nfx : ℝ) + 1)

/-- Fine step length along `y`: `h_y = 1 / (N_f^{(y)} + 1)`. -/
noncomputable def hy : ℝ := 1 / ((p.nfy : ℝ) + 1)

/-- Coarse step length along `x`: `H_x = 1 / (N_c^{(x)} + 1)`. -/
noncomputable def Hx : ℝ := 1 / ((p.ncx : ℝ) + 1)

/-- Coarse step length along `y`: `H_y = 1 / (N_c^{(y)} + 1)`. -/
noncomputable def Hy : ℝ := 1 / ((p.ncy : ℝ) + 1)

/-- Positivity of `h_x`. -/
theorem hx_pos : 0 < p.hx := by
  simp only [hx]
  positivity

/-- Positivity of `h_y`. -/
theorem hy_pos : 0 < p.hy := by
  simp only [hy]
  positivity

/-- Positivity of `H_x`. -/
theorem Hx_pos : 0 < p.Hx := by
  simp only [Hx]
  positivity

/-- Positivity of `H_y`. -/
theorem Hy_pos : 0 < p.Hy := by
  simp only [Hy]
  positivity

/-- Relation `H_x = n_x * h_x`. -/
theorem Hx_eq_nx_mul_hx : p.Hx = (p.nx : ℝ) * p.hx := by
  simp only [Hx, hx]
  have hcast : (p.nfx : ℝ) + 1 = (p.nx : ℝ) * ((p.ncx : ℝ) + 1) := by
    exact_mod_cast p.hx_compat
  have hnx : (p.nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.nx_pos)
  have hnc : (p.ncx : ℝ) + 1 ≠ 0 := by positivity
  rw [hcast]
  field_simp [hnx, hnc]

/-- Relation `H_y = n_y * h_y`. -/
theorem Hy_eq_ny_mul_hy : p.Hy = (p.ny : ℝ) * p.hy := by
  simp only [Hy, hy]
  have hcast : (p.nfy : ℝ) + 1 = (p.ny : ℝ) * ((p.ncy : ℝ) + 1) := by
    exact_mod_cast p.hy_compat
  have hny : (p.ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p.ny_pos)
  have hnc : (p.ncy : ℝ) + 1 ≠ 0 := by positivity
  rw [hcast]
  field_simp [hny, hnc]

/-! ### 2. Geometric Submeshes in `[0, 1] × [0, 1]` and Coordinate Embedding -/

/-- Fine uniform mesh `Ω^{h_x, h_y}` in `ℝ × ℝ`. -/
def fineMesh : Set (ℝ × ℝ) :=
  {q | ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.nfy ∧
    q = ((i : ℝ) * p.hx, (j : ℝ) * p.hy)}

/-- Anisotropic mesh `Ω^{h_x, H_y}` dense along `x` and coarse along `y`. -/
def denseXMesh : Set (ℝ × ℝ) :=
  {q | ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.ncy ∧
    q = ((i : ℝ) * p.hx, (j : ℝ) * p.Hy)}

/-- Anisotropic mesh `Ω^{H_x, h_y}` coarse along `x` and dense along `y`. -/
def denseYMesh : Set (ℝ × ℝ) :=
  {q | ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.ncx ∧ 1 ≤ j ∧ j ≤ p.nfy ∧
    q = ((i : ℝ) * p.Hx, (j : ℝ) * p.hy)}

/-- Coarse isotropic mesh `Ω^{H_x, H_y}`. -/
def coarseMesh : Set (ℝ × ℝ) :=
  {q | ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.ncx ∧ 1 ≤ j ∧ j ≤ p.ncy ∧
    q = ((i : ℝ) * p.Hx, (j : ℝ) * p.Hy)}

/-- Hole submesh `Ω^{h_x, h_y}_{i, j}` for `0 ≤ i ≤ N_c^{(x)}` and `0 ≤ j ≤ N_c^{(y)}`. -/
def holeMesh (i j : ℕ) : Set (ℝ × ℝ) :=
  {q | ∃ (k l : ℕ), 1 ≤ k ∧ k < p.nx ∧ 1 ≤ l ∧ l < p.ny ∧
    q = ((i : ℝ) * p.Hx + (k : ℝ) * p.hx, (j : ℝ) * p.Hy + (l : ℝ) * p.hy)}

/-- Union of all hole submeshes `Ω^{h_x, h_y}_{holes}`. -/
def holesUnionMesh : Set (ℝ × ℝ) :=
  ⋃ (i : ℕ) (_ : i ≤ p.ncx) (j : ℕ) (_ : j ≤ p.ncy), p.holeMesh i j

/-- Skeleton (coarse structure) `Ω^{h_x, H_y} ∪ Ω^{H_x, h_y}`. -/
def skeletonMesh : Set (ℝ × ℝ) :=
  p.denseXMesh ∪ p.denseYMesh

/-- Membership characterization for `fineMesh`. -/
@[simp]
theorem mem_fineMesh_iff (q : ℝ × ℝ) :
    q ∈ p.fineMesh ↔ ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.nfy ∧
      q = ((i : ℝ) * p.hx, (j : ℝ) * p.hy) :=
  Iff.rfl

/-- Membership characterization for `denseXMesh`. -/
@[simp]
theorem mem_denseXMesh_iff (q : ℝ × ℝ) :
    q ∈ p.denseXMesh ↔ ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.ncy ∧
      q = ((i : ℝ) * p.hx, (j : ℝ) * p.Hy) :=
  Iff.rfl

/-- Membership characterization for `denseYMesh`. -/
@[simp]
theorem mem_denseYMesh_iff (q : ℝ × ℝ) :
    q ∈ p.denseYMesh ↔ ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.ncx ∧ 1 ≤ j ∧ j ≤ p.nfy ∧
      q = ((i : ℝ) * p.Hx, (j : ℝ) * p.hy) :=
  Iff.rfl

/-- Membership characterization for `coarseMesh`. -/
@[simp]
theorem mem_coarseMesh_iff (q : ℝ × ℝ) :
    q ∈ p.coarseMesh ↔ ∃ (i j : ℕ), 1 ≤ i ∧ i ≤ p.ncx ∧ 1 ≤ j ∧ j ≤ p.ncy ∧
      q = ((i : ℝ) * p.Hx, (j : ℝ) * p.Hy) :=
  Iff.rfl

/-- Membership characterization for `holeMesh i j`. -/
@[simp]
theorem mem_holeMesh_iff (i j : ℕ) (q : ℝ × ℝ) :
    q ∈ p.holeMesh i j ↔ ∃ (k l : ℕ), 1 ≤ k ∧ k < p.nx ∧ 1 ≤ l ∧ l < p.ny ∧
      q = ((i : ℝ) * p.Hx + (k : ℝ) * p.hx, (j : ℝ) * p.Hy + (l : ℝ) * p.hy) :=
  Iff.rfl

/-- Membership characterization for `holesUnionMesh`. -/
@[simp]
theorem mem_holesUnionMesh_iff (q : ℝ × ℝ) :
    q ∈ p.holesUnionMesh ↔ ∃ (i : ℕ), i ≤ p.ncx ∧ ∃ (j : ℕ), j ≤ p.ncy ∧ q ∈ p.holeMesh i j := by
  simp only [holesUnionMesh, Set.mem_iUnion, exists_prop]

/-- Membership characterization for `skeletonMesh`. -/
@[simp]
theorem mem_skeletonMesh_iff (q : ℝ × ℝ) :
    q ∈ p.skeletonMesh ↔ q ∈ p.denseXMesh ∨ q ∈ p.denseYMesh :=
  Iff.rfl

/-- Coordinate map from 0-based fine grid indices `Fin nfx × Fin nfy` to `ℝ × ℝ`. -/
noncomputable def gridPoint (idx : Fin p.nfx × Fin p.nfy) : ℝ × ℝ :=
  (((idx.1.1 + 1 : ℕ) : ℝ) * p.hx, ((idx.2.1 + 1 : ℕ) : ℝ) * p.hy)

/-- `gridPoint` is injective because `h_x > 0` and `h_y > 0`. -/
theorem gridPoint_injective : Function.Injective p.gridPoint := by
  intro a b hab
  simp only [gridPoint, Prod.mk.injEq] at hab
  have h1 : ((a.1.1 + 1 : ℕ) : ℝ) = ((b.1.1 + 1 : ℕ) : ℝ) :=
    mul_right_cancel₀ (ne_of_gt p.hx_pos) hab.1
  have h2 : ((a.2.1 + 1 : ℕ) : ℝ) = ((b.2.1 + 1 : ℕ) : ℝ) :=
    mul_right_cancel₀ (ne_of_gt p.hy_pos) hab.2
  have ha1 : a.1.1 + 1 = b.1.1 + 1 := by exact_mod_cast h1
  have ha2 : a.2.1 + 1 = b.2.1 + 1 := by exact_mod_cast h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Image of `Set.univ` under `gridPoint` is `fineMesh`. -/
theorem range_gridPoint_eq_fineMesh : Set.range p.gridPoint = p.fineMesh := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, gridPoint, fineMesh, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, rfl, rfl⟩
    exact ⟨i + 1, j + 1, Nat.succ_pos _, hi, Nat.succ_pos _, hj, rfl, rfl⟩
  · rintro ⟨i, j, hi1, hif, hj1, hjf, rfl, rfl⟩
    refine ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩), ?_, ?_⟩
    · have : i - 1 + 1 = i := by omega
      rw [this]
    · have : j - 1 + 1 = j := by omega
      rw [this]

/-! ### 3. Proposition 2.1: Mesh Inclusions, Disjoint Holes, and Partition -/

/-- Proposition 2.1(a), first part: `Ω^{h_x, H_y} ⊆ Ω^{h_x, h_y}`. -/
theorem denseXMesh_subset_fineMesh : p.denseXMesh ⊆ p.fineMesh := by
  rintro q ⟨i, j, hi1, hif, hj1, hjc, rfl⟩
  refine ⟨i, j * p.ny, hi1, hif, Nat.mul_pos hj1 p.ny_pos, p.mul_ny_le_nfy hjc, ?_⟩
  rw [p.Hy_eq_ny_mul_hy, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  push_cast
  ring

/-- Proposition 2.1(a), second part: `Ω^{H_x, h_y} ⊆ Ω^{h_x, h_y}`. -/
theorem denseYMesh_subset_fineMesh : p.denseYMesh ⊆ p.fineMesh := by
  rintro q ⟨i, j, hi1, hic, hj1, hjf, rfl⟩
  refine ⟨i * p.nx, j, Nat.mul_pos hi1 p.nx_pos, p.mul_nx_le_nfx hic, hj1, hjf, ?_⟩
  rw [p.Hx_eq_nx_mul_hx, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  push_cast
  ring

/-- Proposition 2.1(b), first part: `Ω^{H_x, H_y} ⊆ Ω^{h_x, h_y}`. -/
theorem coarseMesh_subset_fineMesh : p.coarseMesh ⊆ p.fineMesh := by
  rintro q ⟨i, j, hi1, hic, hj1, hjc, rfl⟩
  refine ⟨i * p.nx, j * p.ny, Nat.mul_pos hi1 p.nx_pos, p.mul_nx_le_nfx hic,
    Nat.mul_pos hj1 p.ny_pos, p.mul_ny_le_nfy hjc, ?_⟩
  rw [p.Hx_eq_nx_mul_hx, p.Hy_eq_ny_mul_hy, Prod.mk.injEq]
  constructor <;> (push_cast; ring)

/-- Proposition 2.1(b), second part: `Ω^{H_x, H_y} ⊆ Ω^{H_x, h_y}`. -/
theorem coarseMesh_subset_denseYMesh : p.coarseMesh ⊆ p.denseYMesh := by
  rintro q ⟨i, j, hi1, hic, hj1, hjc, rfl⟩
  refine ⟨i, j * p.ny, hi1, hic, Nat.mul_pos hj1 p.ny_pos, p.mul_ny_le_nfy hjc, ?_⟩
  rw [p.Hy_eq_ny_mul_hy, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  push_cast
  ring

/-- Proposition 2.1(b), third part: `Ω^{H_x, H_y} ⊆ Ω^{h_x, H_y}`. -/
theorem coarseMesh_subset_denseXMesh : p.coarseMesh ⊆ p.denseXMesh := by
  rintro q ⟨i, j, hi1, hic, hj1, hjc, rfl⟩
  refine ⟨i * p.nx, j, Nat.mul_pos hi1 p.nx_pos, p.mul_nx_le_nfx hic, hj1, hjc, ?_⟩
  rw [p.Hx_eq_nx_mul_hx, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  push_cast
  ring

/-- Intersection of the two anisotropic meshes equals the coarse mesh:
`Ω^{h_x, H_y} ∩ Ω^{H_x, h_y} = Ω^{H_x, H_y}`. -/
theorem denseXMesh_inter_denseYMesh : p.denseXMesh ∩ p.denseYMesh = p.coarseMesh := by
  ext q
  constructor
  · rintro ⟨⟨i₁, j₁, hi1, _, hj1, hjc, rfl⟩, ⟨i₂, j₂, hi2, hic, hj2, _, hq⟩⟩
    rw [Prod.mk.injEq, p.Hx_eq_nx_mul_hx, p.Hy_eq_ny_mul_hy] at hq
    have hq1 : (i₁ : ℝ) * p.hx = ((i₂ * p.nx : ℕ) : ℝ) * p.hx := by
      push_cast
      linarith [hq.1]
    have hx_eq : (i₁ : ℝ) = ((i₂ * p.nx : ℕ) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt p.hx_pos) hq1
    have hi_eq : i₁ = i₂ * p.nx := by exact_mod_cast hx_eq
    refine ⟨i₂, j₁, hi2, hic, hj1, hjc, ?_⟩
    rw [hi_eq, Prod.mk.injEq, p.Hx_eq_nx_mul_hx]
    refine ⟨?_, rfl⟩
    push_cast
    ring
  · intro hq
    exact ⟨p.coarseMesh_subset_denseXMesh hq, p.coarseMesh_subset_denseYMesh hq⟩

/-- Proposition 2.1(c): distinct holes `Ω^{h_x, h_y}_{i,j}` and `Ω^{h_x, h_y}_{k,l}` are
disjoint whenever `(i, j) ≠ (k, l)`. -/
theorem holeMesh_disjoint {i j k l : ℕ} (hne : (i, j) ≠ (k, l)) :
    Disjoint (p.holeMesh i j) (p.holeMesh k l) := by
  rw [Set.disjoint_left]
  rintro q ⟨a₁, b₁, ha1, han, hb1, hbn, rfl⟩ ⟨a₂, b₂, ha2, han2, hb2, hbn2, hq⟩
  rw [Prod.mk.injEq, p.Hx_eq_nx_mul_hx, p.Hy_eq_ny_mul_hy] at hq
  have hx1 : ((i * p.nx + a₁ : ℕ) : ℝ) * p.hx = ((k * p.nx + a₂ : ℕ) : ℝ) * p.hx := by
    push_cast
    linarith [hq.1]
  have hy1 : ((j * p.ny + b₁ : ℕ) : ℝ) * p.hy = ((l * p.ny + b₂ : ℕ) : ℝ) * p.hy := by
    push_cast
    linarith [hq.2]
  have hx_real : ((i * p.nx + a₁ : ℕ) : ℝ) = ((k * p.nx + a₂ : ℕ) : ℝ) :=
    mul_right_cancel₀ (ne_of_gt p.hx_pos) hx1
  have hy_real : ((j * p.ny + b₁ : ℕ) : ℝ) = ((l * p.ny + b₂ : ℕ) : ℝ) :=
    mul_right_cancel₀ (ne_of_gt p.hy_pos) hy1
  have hx_nat : i * p.nx + a₁ = k * p.nx + a₂ := by exact_mod_cast hx_real
  have hy_nat : j * p.ny + b₁ = l * p.ny + b₂ := by exact_mod_cast hy_real
  have hi_eq : i = k := by
    have hx_nat' : p.nx * i + a₁ = p.nx * k + a₂ := by
      linarith [hx_nat, mul_comm i p.nx, mul_comm k p.nx]
    have hdiv := congrArg (· / p.nx) hx_nat'
    rw [Nat.mul_add_div p.nx_pos, Nat.mul_add_div p.nx_pos,
      Nat.div_eq_of_lt han, Nat.div_eq_of_lt han2, add_zero, add_zero] at hdiv
    exact hdiv
  have hj_eq : j = l := by
    have hy_nat' : p.ny * j + b₁ = p.ny * l + b₂ := by
      linarith [hy_nat, mul_comm j p.ny, mul_comm l p.ny]
    have hdiv := congrArg (· / p.ny) hy_nat'
    rw [Nat.mul_add_div p.ny_pos, Nat.mul_add_div p.ny_pos,
      Nat.div_eq_of_lt hbn, Nat.div_eq_of_lt hbn2, add_zero, add_zero] at hdiv
    exact hdiv
  exact hne (Prod.ext hi_eq hj_eq)

/-- Every hole `Ω^{h_x, h_y}_{i,j}` (`i ≤ ncx, j ≤ ncy`) is contained in `Ω^{h_x, h_y}`. -/
theorem holeMesh_subset_fineMesh {i j : ℕ} (hi : i ≤ p.ncx) (hj : j ≤ p.ncy) :
    p.holeMesh i j ⊆ p.fineMesh := by
  rintro q ⟨k, l, hk1, hkn, hl1, hln, rfl⟩
  refine ⟨i * p.nx + k, j * p.ny + l, by omega, p.hole_x_le_nfx hi hkn,
    by omega, p.hole_y_le_nfy hj hln, ?_⟩
  rw [p.Hx_eq_nx_mul_hx, p.Hy_eq_ny_mul_hy, Prod.mk.injEq]
  constructor <;> (push_cast; ring)

/-- Proposition 2.1(d): `Ω^{h_x, h_y}_{holes} = Ω^{h_x, h_y} \ (Ω^{h_x, H_y} ∪ Ω^{H_x, h_y})`. -/
theorem holesUnionMesh_eq_sdiff :
    p.holesUnionMesh = p.fineMesh \ p.skeletonMesh := by
  ext q
  simp only [holesUnionMesh, Set.mem_iUnion, exists_prop, Set.mem_sdiff, skeletonMesh,
    Set.mem_union, not_or]
  constructor
  · rintro ⟨i, hi, j, hj, hq⟩
    refine ⟨p.holeMesh_subset_fineMesh hi hj hq, ?_, ?_⟩
    · rintro ⟨a, b, _, _, _, hbc, hq'⟩
      rcases hq with ⟨k, l, _, _, hl1, hln, hq''⟩
      rw [hq''] at hq'
      rw [Prod.mk.injEq, p.Hy_eq_ny_mul_hy] at hq'
      have hy1 : ((j * p.ny + l : ℕ) : ℝ) * p.hy = ((b * p.ny : ℕ) : ℝ) * p.hy := by
        push_cast
        linarith [hq'.2]
      have hy_r : ((j * p.ny + l : ℕ) : ℝ) = ((b * p.ny : ℕ) : ℝ) :=
        mul_right_cancel₀ (ne_of_gt p.hy_pos) hy1
      have hy_n : p.ny * j + l = p.ny * b := by
        have : j * p.ny + l = b * p.ny := by exact_mod_cast hy_r
        linarith [this, mul_comm j p.ny, mul_comm b p.ny]
      have hmod := congrArg (· % p.ny) hy_n
      rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hln] at hmod
      omega
    · rintro ⟨a, b, _, hac, _, _, hq'⟩
      rcases hq with ⟨k, l, hk1, hkn, _, _, hq''⟩
      rw [hq''] at hq'
      rw [Prod.mk.injEq, p.Hx_eq_nx_mul_hx] at hq'
      have hx1 : ((i * p.nx + k : ℕ) : ℝ) * p.hx = ((a * p.nx : ℕ) : ℝ) * p.hx := by
        push_cast
        linarith [hq'.1]
      have hx_r : ((i * p.nx + k : ℕ) : ℝ) = ((a * p.nx : ℕ) : ℝ) :=
        mul_right_cancel₀ (ne_of_gt p.hx_pos) hx1
      have hx_n : p.nx * i + k = p.nx * a := by
        have : i * p.nx + k = a * p.nx := by exact_mod_cast hx_r
        linarith [this, mul_comm i p.nx, mul_comm a p.nx]
      have hmod := congrArg (· % p.nx) hx_n
      rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hkn] at hmod
      omega
  · rintro ⟨⟨a, b, ha1, haf, hb1, hbf, rfl⟩, hnotX, hnotY⟩
    have ha_mod : a % p.nx ≠ 0 := by
      intro hm
      apply hnotY
      have ha_div : a / p.nx * p.nx = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
      have ha_pos : 1 ≤ a / p.nx := by
        by_contra h0
        have : a / p.nx = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, zero_mul] at ha_div
        omega
      have ha_le : a / p.nx ≤ p.ncx := by
        have hlt : a / p.nx * p.nx < (p.ncx + 1) * p.nx := by
          linarith [p.hx_compat, mul_comm p.nx (p.ncx + 1)]
        have hlt' : a / p.nx < p.ncx + 1 := Nat.lt_of_mul_lt_mul_right hlt
        exact Nat.le_of_lt_succ hlt'
      refine ⟨a / p.nx, b, ha_pos, ha_le, hb1, hbf, ?_⟩
      rw [p.Hx_eq_nx_mul_hx, Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      have hcast : ((a / p.nx * p.nx : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast ha_div
      push_cast at hcast
      calc (a : ℝ) * p.hx
          = (((a / p.nx : ℕ) : ℝ) * (p.nx : ℝ)) * p.hx := by rw [hcast]
        _ = ((a / p.nx : ℕ) : ℝ) * ((p.nx : ℝ) * p.hx) := by ring
    have hb_mod : b % p.ny ≠ 0 := by
      intro hm
      apply hnotX
      have hb_div : b / p.ny * p.ny = b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
      have hb_pos : 1 ≤ b / p.ny := by
        by_contra h0
        have : b / p.ny = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, zero_mul] at hb_div
        omega
      have hb_le : b / p.ny ≤ p.ncy := by
        have hlt : b / p.ny * p.ny < (p.ncy + 1) * p.ny := by
          linarith [p.hy_compat, mul_comm p.ny (p.ncy + 1)]
        have hlt' : b / p.ny < p.ncy + 1 := Nat.lt_of_mul_lt_mul_right hlt
        exact Nat.le_of_lt_succ hlt'
      refine ⟨a, b / p.ny, ha1, haf, hb_pos, hb_le, ?_⟩
      rw [p.Hy_eq_ny_mul_hy, Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      have hcast : ((b / p.ny * p.ny : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hb_div
      push_cast at hcast
      calc (b : ℝ) * p.hy
          = (((b / p.ny : ℕ) : ℝ) * (p.ny : ℝ)) * p.hy := by rw [hcast]
        _ = ((b / p.ny : ℕ) : ℝ) * ((p.ny : ℝ) * p.hy) := by ring
    have ha_idx : a / p.nx ≤ p.ncx := by
      have hmul : a / p.nx * p.nx ≤ a := Nat.div_mul_le_self a p.nx
      have hlt : a / p.nx * p.nx < (p.ncx + 1) * p.nx := by
        linarith [p.hx_compat, mul_comm p.nx (p.ncx + 1)]
      have hlt' : a / p.nx < p.ncx + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    have hb_idx : b / p.ny ≤ p.ncy := by
      have hmul : b / p.ny * p.ny ≤ b := Nat.div_mul_le_self b p.ny
      have hlt : b / p.ny * p.ny < (p.ncy + 1) * p.ny := by
        linarith [p.hy_compat, mul_comm p.ny (p.ncy + 1)]
      have hlt' : b / p.ny < p.ncy + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    refine ⟨a / p.nx, ha_idx, b / p.ny, hb_idx, a % p.nx, b % p.ny,
      Nat.pos_of_ne_zero ha_mod, Nat.mod_lt a p.nx_pos,
      Nat.pos_of_ne_zero hb_mod, Nat.mod_lt b p.ny_pos, ?_⟩
    rw [p.Hx_eq_nx_mul_hx, p.Hy_eq_ny_mul_hy, Prod.mk.injEq]
    have ha_eucl : a / p.nx * p.nx + a % p.nx = a := by
      linarith [Nat.div_add_mod a p.nx, mul_comm p.nx (a / p.nx)]
    have hb_eucl : b / p.ny * p.ny + b % p.ny = b := by
      linarith [Nat.div_add_mod b p.ny, mul_comm p.ny (b / p.ny)]
    constructor
    · have hcast : ((a / p.nx * p.nx + a % p.nx : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast ha_eucl
      push_cast at hcast
      calc (a : ℝ) * p.hx
          = (((a / p.nx : ℕ) : ℝ) * (p.nx : ℝ) + ((a % p.nx : ℕ) : ℝ)) * p.hx := by rw [hcast]
        _ = ((a / p.nx : ℕ) : ℝ) * ((p.nx : ℝ) * p.hx) + ((a % p.nx : ℕ) : ℝ) * p.hx := by ring
    · have hcast : ((b / p.ny * p.ny + b % p.ny : ℕ) : ℝ) = (b : ℝ) := by
        exact_mod_cast hb_eucl
      push_cast at hcast
      calc (b : ℝ) * p.hy
          = (((b / p.ny : ℕ) : ℝ) * (p.ny : ℝ) + ((b % p.ny : ℕ) : ℝ)) * p.hy := by rw [hcast]
        _ = ((b / p.ny : ℕ) : ℝ) * ((p.ny : ℝ) * p.hy) + ((b % p.ny : ℕ) : ℝ) * p.hy := by ring

/-- Partition of the fine mesh into the holes union and the skeleton:
`Ω^{h_x, h_y} = Ω^{h_x, h_y}_{holes} ∪ Ω^{h_x, H_y} ∪ Ω^{H_x, h_y}`. -/
theorem fineMesh_eq_holes_union_skeleton :
    p.fineMesh = p.holesUnionMesh ∪ p.skeletonMesh := by
  rw [p.holesUnionMesh_eq_sdiff, Set.sdiff_union_of_subset]
  exact Set.union_subset p.denseXMesh_subset_fineMesh p.denseYMesh_subset_fineMesh

end MeshParams2D

/-! ### 4. Three-Dimensional Submesh Extension (Section 3.4) -/

/-- Three-dimensional ASDSM mesh parameters satisfying `N_f^{(d)} + 1 = n_d (N_c^{(d)} + 1)`
for `d ∈ {x, y, z}`. -/
@[ext]
structure MeshParams3D where
  /-- Interior coarse count in `x`. -/
  ncx : ℕ
  /-- Interior fine count in `x`. -/
  nfx : ℕ
  /-- Interior coarse count in `y`. -/
  ncy : ℕ
  /-- Interior fine count in `y`. -/
  nfy : ℕ
  /-- Interior coarse count in `z`. -/
  ncz : ℕ
  /-- Interior fine count in `z`. -/
  nfz : ℕ
  /-- Refinement ratio in `x`. -/
  nx : ℕ
  /-- Refinement ratio in `y`. -/
  ny : ℕ
  /-- Refinement ratio in `z`. -/
  nz : ℕ
  /-- Refinement compatibility in `x`. -/
  hx_compat : nfx + 1 = nx * (ncx + 1)
  /-- Refinement compatibility in `y`. -/
  hy_compat : nfy + 1 = ny * (ncy + 1)
  /-- Refinement compatibility in `z`. -/
  hz_compat : nfz + 1 = nz * (ncz + 1)

namespace MeshParams3D

variable (p : MeshParams3D)

/-- Fine 3D mesh `Ω^{h_x, h_y, h_z}`. -/
def fineMesh3D : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ (i j k : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.nfy ∧ 1 ≤ k ∧ k ≤ p.nfz ∧
    q = ((i : ℝ) / (p.nfx + 1), (j : ℝ) / (p.nfy + 1), (k : ℝ) / (p.nfz + 1))}

/-- Plane-anisotropic 3D mesh `Ω^{h_x, h_y, H_z}` (dense in `x, y`, coarse in `z`). -/
def denseXYMesh3D : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ (i j k : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.nfy ∧ 1 ≤ k ∧ k ≤ p.ncz ∧
    q = ((i : ℝ) / (p.nfx + 1), (j : ℝ) / (p.nfy + 1), (k : ℝ) / (p.ncz + 1))}

/-- Plane-anisotropic 3D mesh `Ω^{h_x, H_y, h_z}` (dense in `x, z`, coarse in `y`). -/
def denseXZMesh3D : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ (i j k : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.ncy ∧ 1 ≤ k ∧ k ≤ p.nfz ∧
    q = ((i : ℝ) / (p.nfx + 1), (j : ℝ) / (p.ncy + 1), (k : ℝ) / (p.nfz + 1))}

/-- Line-anisotropic 3D mesh `Ω^{h_x, H_y, H_z}` (dense in `x`, coarse in `y, z`). -/
def denseXMesh3D : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ (i j k : ℕ), 1 ≤ i ∧ i ≤ p.nfx ∧ 1 ≤ j ∧ j ≤ p.ncy ∧ 1 ≤ k ∧ k ≤ p.ncz ∧
    q = ((i : ℝ) / (p.nfx + 1), (j : ℝ) / (p.ncy + 1), (k : ℝ) / (p.ncz + 1))}

/-- Intersection of two plane-anisotropic 3D meshes equals the line-anisotropic mesh
`Ω^{h_x, h_y, H_z} ∩ Ω^{h_x, H_y, h_z} = Ω^{h_x, H_y, H_z}` (Section 3.4). -/
theorem denseXYMesh3D_inter_denseXZMesh3D :
    p.denseXYMesh3D ∩ p.denseXZMesh3D = p.denseXMesh3D := by
  ext q
  have hny : 0 < p.ny := by
    by_contra h
    have h0 : p.ny = 0 := Nat.eq_zero_of_not_pos h
    have := p.hy_compat
    rw [h0, zero_mul] at this
    omega
  have hnz : 0 < p.nz := by
    by_contra h
    have h0 : p.nz = 0 := Nat.eq_zero_of_not_pos h
    have := p.hz_compat
    rw [h0, zero_mul] at this
    omega
  constructor
  · rintro ⟨⟨i₁, j₁, k₁, hi1, hif, hj1, _, hk1, hkc, rfl⟩,
      ⟨i₂, j₂, k₂, _, _, hj2, hjc, _, _, hq⟩⟩
    simp only [Prod.mk.injEq] at hq
    refine ⟨i₁, j₂, k₁, hi1, hif, hj2, hjc, hk1, hkc, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨trivial, hq.2.1, trivial⟩
  · rintro ⟨i, j, k, hi1, hif, hj1, hjc, hk1, hkc, rfl⟩
    have hj_bound : j * p.ny ≤ p.nfy := by
      have h1 : (j + 1) * p.ny ≤ (p.ncy + 1) * p.ny :=
        Nat.mul_le_mul_right p.ny (Nat.succ_le_succ hjc)
      have h2 : (p.ncy + 1) * p.ny = p.nfy + 1 := by
        linarith [p.hy_compat, mul_comm p.ny (p.ncy + 1)]
      rw [Nat.add_one_mul] at h1
      have h3 : 1 ≤ p.ny := hny
      omega
    have hk_bound : k * p.nz ≤ p.nfz := by
      have h1 : (k + 1) * p.nz ≤ (p.ncz + 1) * p.nz :=
        Nat.mul_le_mul_right p.nz (Nat.succ_le_succ hkc)
      have h2 : (p.ncz + 1) * p.nz = p.nfz + 1 := by
        linarith [p.hz_compat, mul_comm p.nz (p.ncz + 1)]
      rw [Nat.add_one_mul] at h1
      have h3 : 1 ≤ p.nz := hnz
      omega
    have hy_step : (j : ℝ) / ((p.ncy : ℝ) + 1) = ((j * p.ny : ℕ) : ℝ) / ((p.nfy : ℝ) + 1) := by
      have hcast : (p.nfy : ℝ) + 1 = (p.ny : ℝ) * ((p.ncy : ℝ) + 1) := by
        exact_mod_cast p.hy_compat
      have hny_r : (p.ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hny)
      have hnc_r : (p.ncy : ℝ) + 1 ≠ 0 := by positivity
      rw [hcast]
      push_cast
      field_simp [hny_r, hnc_r]
    have hz_step : (k : ℝ) / ((p.ncz : ℝ) + 1) = ((k * p.nz : ℕ) : ℝ) / ((p.nfz : ℝ) + 1) := by
      have hcast : (p.nfz : ℝ) + 1 = (p.nz : ℝ) * ((p.ncz : ℝ) + 1) := by
        exact_mod_cast p.hz_compat
      have hnz_r : (p.nz : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnz)
      have hnc_r : (p.ncz : ℝ) + 1 ≠ 0 := by positivity
      rw [hcast]
      push_cast
      field_simp [hnz_r, hnc_r]
    refine ⟨⟨i, j * p.ny, k, hi1, hif, Nat.mul_pos hj1 hny, hj_bound, hk1, hkc, ?_⟩,
      ⟨i, j, k * p.nz, hi1, hif, hj1, hjc, Nat.mul_pos hk1 hnz, hk_bound, ?_⟩⟩
    · simp only [Prod.mk.injEq]
      exact ⟨trivial, hy_step, trivial⟩
    · simp only [Prod.mk.injEq]
      exact ⟨trivial, trivial, hz_step⟩

end MeshParams3D

end Papers.arxiv_2303_01163
