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
public import Mathlib.Analysis.Matrix.Order
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Papers.arxiv_2303_01163.Meshes

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Difference Discretization, Hole Block Structure, and Third-Order Stencils

This module formalizes the second-order centered finite-difference discretization of the
two-dimensional advection-diffusion equation on the ASDSM mesh hierarchy, the block-diagonal
hole structure of the fine stiffness matrix, and the third-order second-derivative finite
difference stencils used near domain boundaries.

## Main declarations

* `advectionTridiag`: the `m × m` skew-symmetric tridiagonal centered first-derivative stencil
  `D_m = tridiag(-1, 0, 1)`.
* `advectionDiffusionOp2D`: the 2D Kronecker-sum advection-diffusion operator on `Fin ny × Fin nx`,
  together with its entrywise evaluation `advectionDiffusionOp2D_apply` and positive definiteness
  `posDef_advectionDiffusionOp2D` in the pure diffusion regime `β = 0, α > 0`.
* `MeshParams2D.matFF`, `MeshParams2D.matFC`, `MeshParams2D.matCF`, `MeshParams2D.matCC`,
  `MeshParams2D.matHole`: the five discrete linear system operators `A_{ff}`, `A_{fc}`,
  `A_{cf}`, `A_{cc}`, and `A_{(ij)}` on the fine, anisotropic, coarse, and hole submeshes.
* `MeshParams2D.holeFineCoord`, `MeshParams2D.holeSubblock_eq_matHole`,
  `MeshParams2D.off_hole_subblock_eq_zero`, `MeshParams2D.holesBlockDiagMat`,
  `MeshParams2D.holesBlockDiagMat_eq_submatrix`, `MeshParams2D.isUnit_holesBlockDiagMat_iff`:
  identification of the principal submatrix of `A_{ff}` on the union of holes with the
  block-diagonal operator `I ⊗ A_{(ij)}` and its explicit block-diagonal inverse.
* `centeredFD3`, `leftBoundaryFD3`, `rightBoundaryFD3`: the centered and one-sided third-order
  finite-difference second-derivative stencils and their exactness on polynomials through degree
  `4` (and degree `5`), certifying `O(h^3)` truncation accuracy.

## Source correspondence

* `asdsm.tex`:
  * Section 2.3 (`Discretization`), eq. `(6)`:
    `advectionTridiag`, `advectionDiffusionOp2D`, and `MeshParams2D.mat{FF,FC,CF,CC,Hole}`.
  * Remark 2.5: `MeshParams2D.holeFineCoord`,
    `MeshParams2D.holeSubblock_eq_matHole`, `MeshParams2D.off_hole_subblock_eq_zero`, and
    `MeshParams2D.holesBlockDiagMat`.
  * Section 3.3 (`Extension to different discretizations and PDEs`): `centeredFD3`,
    `leftBoundaryFD3`, `rightBoundaryFD3`, and polynomial exactness through degree `5`.

## Formalization Notes

None in this module (in eq. `(6)` of `asdsm.tex`, the displayed vector dimensions write
`N_f^{(x)} N_f^{(x)}` etc. where the intended `y`-counts are `N_f^{(y)}` and `N_c^{(y)}`; here
the operators are indexed directly over `Fin ny × Fin nx` for the respective `x`- and `y`-counts).
-/

public section

namespace Papers.arxiv_2303_01163

open scoped Kronecker Matrix

/-! ### 1. 1D Tridiagonal Operators and 2D Kronecker Advection-Diffusion Operator -/

/-- Unscaled `m × m` skew-symmetric tridiagonal centered first-derivative stencil `D_m`,
with `1` on the first super-diagonal, `-1` on the first sub-diagonal, and `0` elsewhere. -/
def advectionTridiag (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then 1
    else if j.1 + 1 = i.1 then -1
    else 0

/-- Definitional unfolding of `advectionTridiag`. -/
theorem advectionTridiag_def (m : ℕ) :
    advectionTridiag m =
      Matrix.of fun i j ↦
        if i.1 + 1 = j.1 then 1
        else if j.1 + 1 = i.1 then -1
        else 0 := by
  simp only [advectionTridiag]

/-- Entry formula for `advectionTridiag`. -/
@[simp]
theorem advectionTridiag_apply (m : ℕ) (i j : Fin m) :
    advectionTridiag m i j =
      if i.1 + 1 = j.1 then 1
      else if j.1 + 1 = i.1 then -1
      else 0 := by
  simp only [advectionTridiag, Matrix.of_apply]

/-- `advectionTridiag m` is skew-symmetric: `D_mᵀ = -D_m`. -/
theorem advectionTridiag_transpose (m : ℕ) :
    (advectionTridiag m)ᵀ = -advectionTridiag m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, advectionTridiag_apply]
  by_cases h1 : i.1 + 1 = j.1
  · have h2 : j.1 + 1 ≠ i.1 := by omega
    simp [h1, h2]
  · by_cases h2 : j.1 + 1 = i.1
    · simp [h1, h2]
    · simp [h1, h2]

/-- Two-dimensional second-order centered finite-difference advection-diffusion operator on
`Fin ny × Fin nx` with diffusion coefficient `α`, advection velocity `β`, and step sizes
`hx, hy`:
`I_{ny} ⊗ ((α / hx^2) L_{nx}) + ((α / hy^2) L_{ny}) ⊗ I_{nx} +`
`I_{ny} ⊗ ((β / (2 hx)) D_{nx}) + ((β / (2 hy)) D_{ny}) ⊗ I_{nx}`. -/
noncomputable def advectionDiffusionOp2D (α β hx hy : ℝ) (nx ny : ℕ) :
    Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) ℝ :=
  (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ ((α / hx ^ 2) • Matrix.poissonTridiag nx) +
    ((α / hy ^ 2) • Matrix.poissonTridiag ny) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ) +
    (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ ((β / (2 * hx)) • advectionTridiag nx) +
    ((β / (2 * hy)) • advectionTridiag ny) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)

/-- Definitional unfolding of `advectionDiffusionOp2D`. -/
theorem advectionDiffusionOp2D_def (α β hx hy : ℝ) (nx ny : ℕ) :
    advectionDiffusionOp2D α β hx hy nx ny =
      (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ ((α / hx ^ 2) • Matrix.poissonTridiag nx) +
        ((α / hy ^ 2) • Matrix.poissonTridiag ny) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ) +
        (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ ((β / (2 * hx)) • advectionTridiag nx) +
        ((β / (2 * hy)) • advectionTridiag ny) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ) := by
  simp only [advectionDiffusionOp2D]

/-- Entrywise evaluation of `advectionDiffusionOp2D`. -/
@[simp]
theorem advectionDiffusionOp2D_apply (α β hx hy : ℝ) (nx ny : ℕ) (a b : Fin ny × Fin nx) :
    advectionDiffusionOp2D α β hx hy nx ny a b =
      (if a.1 = b.1 then (α / hx ^ 2) * Matrix.poissonTridiag nx a.2 b.2 else 0) +
      (if a.2 = b.2 then (α / hy ^ 2) * Matrix.poissonTridiag ny a.1 b.1 else 0) +
      (if a.1 = b.1 then (β / (2 * hx)) * advectionTridiag nx a.2 b.2 else 0) +
      (if a.2 = b.2 then (β / (2 * hy)) * advectionTridiag ny a.1 b.1 else 0) := by
  simp only [advectionDiffusionOp2D_def, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]

/-- In the pure diffusion case `β = 0`, `advectionDiffusionOp2D` reduces to the Kronecker sum
of the scaled 1D Dirichlet Laplacian stiffness matrices. -/
theorem advectionDiffusionOp2D_zero_beta (α hx hy : ℝ) (nx ny : ℕ) :
    advectionDiffusionOp2D α 0 hx hy nx ny =
      Matrix.kroneckerSum ((α / hy ^ 2) • Matrix.poissonTridiag ny)
        ((α / hx ^ 2) • Matrix.poissonTridiag nx) := by
  ext a b
  simp only [advectionDiffusionOp2D_apply, Matrix.kroneckerSum_apply, Matrix.smul_apply,
    smul_eq_mul, zero_div, zero_mul, ite_self, add_zero]
  ring

/-- In the pure diffusion case `β = 0`, `advectionDiffusionOp2D` is symmetric. -/
theorem isSymm_advectionDiffusionOp2D_zero_beta (α hx hy : ℝ) (nx ny : ℕ) :
    (advectionDiffusionOp2D α 0 hx hy nx ny).IsSymm := by
  rw [advectionDiffusionOp2D_zero_beta]
  refine Matrix.IsSymm.kroneckerSum ?_ ?_
  · exact (Matrix.isSymm_poissonTridiag ny).smul _
  · exact (Matrix.isSymm_poissonTridiag nx).smul _

/-- In the pure diffusion regime `0 < α`, `β = 0` with positive grid spacings `0 < hx, hy`,
the 2D finite-difference operator `advectionDiffusionOp2D α 0 hx hy nx ny` is positive definite. -/
theorem posDef_advectionDiffusionOp2D {α hx hy : ℝ} (hα : 0 < α) (hhx : 0 < hx) (hhy : 0 < hy)
    (nx ny : ℕ) :
    (advectionDiffusionOp2D α 0 hx hy nx ny).PosDef := by
  have h1 :
      ((1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ ((α / hx ^ 2) • Matrix.poissonTridiag nx)).PosDef :=
    Matrix.PosDef.one.kronecker ((Matrix.posDef_poissonTridiag nx).smul (by positivity))
  have h2 :
      (((α / hy ^ 2) • Matrix.poissonTridiag ny) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)).PosDef :=
    ((Matrix.posDef_poissonTridiag ny).smul (by positivity)).kronecker Matrix.PosDef.one
  have heq :
      advectionDiffusionOp2D α 0 hx hy nx ny =
        (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ ((α / hx ^ 2) • Matrix.poissonTridiag nx) +
          ((α / hy ^ 2) • Matrix.poissonTridiag ny) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ) := by
    ext a b
    simp only [advectionDiffusionOp2D_apply, zero_div, zero_mul, ite_self, add_zero,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, ite_mul, one_mul, mul_ite, mul_one, mul_zero]
  rw [heq]
  exact h1.add h2

/-! ### 2. Discrete System Matrices on the ASDSM Mesh Hierarchy -/

namespace MeshParams2D

variable (p : MeshParams2D)

/-- Discrete advection-diffusion matrix `A_{ff}` on the fine mesh `Ω^{h_x, h_y}`. -/
noncomputable def matFF (α β : ℝ) :
    Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ :=
  advectionDiffusionOp2D α β p.hx p.hy p.nfx p.nfy

/-- Discrete advection-diffusion matrix `A_{fc}` on the `x`-dense anisotropic mesh
`Ω^{h_x, H_y}`. -/
noncomputable def matFC (α β : ℝ) :
    Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ :=
  advectionDiffusionOp2D α β p.hx p.Hy p.nfx p.ncy

/-- Discrete advection-diffusion matrix `A_{cf}` on the `y`-dense anisotropic mesh
`Ω^{H_x, h_y}`. -/
noncomputable def matCF (α β : ℝ) :
    Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ :=
  advectionDiffusionOp2D α β p.Hx p.hy p.ncx p.nfy

/-- Discrete advection-diffusion matrix `A_{cc}` on the coarse mesh `Ω^{H_x, H_y}`. -/
noncomputable def matCC (α β : ℝ) :
    Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ :=
  advectionDiffusionOp2D α β p.Hx p.Hy p.ncx p.ncy

/-- Discrete advection-diffusion matrix `A_{(ij)}` on a single hole submesh
`Ω^{h_x, h_y}_{i,j}`. -/
noncomputable def matHole (α β : ℝ) :
    Matrix (Fin (p.ny - 1) × Fin (p.nx - 1)) (Fin (p.ny - 1) × Fin (p.nx - 1)) ℝ :=
  advectionDiffusionOp2D α β p.hx p.hy (p.nx - 1) (p.ny - 1)

/-- Entry formula for `matFF`. -/
@[simp]
theorem matFF_apply (α β : ℝ) (a b : Fin p.nfy × Fin p.nfx) :
    p.matFF α β a b = advectionDiffusionOp2D α β p.hx p.hy p.nfx p.nfy a b := by
  simp only [matFF]

/-- Entry formula for `matFC`. -/
@[simp]
theorem matFC_apply (α β : ℝ) (a b : Fin p.ncy × Fin p.nfx) :
    p.matFC α β a b = advectionDiffusionOp2D α β p.hx p.Hy p.nfx p.ncy a b := by
  simp only [matFC]

/-- Entry formula for `matCF`. -/
@[simp]
theorem matCF_apply (α β : ℝ) (a b : Fin p.nfy × Fin p.ncx) :
    p.matCF α β a b = advectionDiffusionOp2D α β p.Hx p.hy p.ncx p.nfy a b := by
  simp only [matCF]

/-- Entry formula for `matCC`. -/
@[simp]
theorem matCC_apply (α β : ℝ) (a b : Fin p.ncy × Fin p.ncx) :
    p.matCC α β a b = advectionDiffusionOp2D α β p.Hx p.Hy p.ncx p.ncy a b := by
  simp only [matCC]

/-- Entry formula for `matHole`. -/
@[simp]
theorem matHole_apply (α β : ℝ) (a b : Fin (p.ny - 1) × Fin (p.nx - 1)) :
    p.matHole α β a b = advectionDiffusionOp2D α β p.hx p.hy (p.nx - 1) (p.ny - 1) a b := by
  simp only [matHole]

/-- `A_{ff}` is positive definite when `0 < α` and `β = 0`. -/
theorem posDef_matFF {α : ℝ} (hα : 0 < α) : (p.matFF α 0).PosDef :=
  posDef_advectionDiffusionOp2D hα p.hx_pos p.hy_pos p.nfx p.nfy

/-- `A_{fc}` is positive definite when `0 < α` and `β = 0`. -/
theorem posDef_matFC {α : ℝ} (hα : 0 < α) : (p.matFC α 0).PosDef :=
  posDef_advectionDiffusionOp2D hα p.hx_pos p.Hy_pos p.nfx p.ncy

/-- `A_{cf}` is positive definite when `0 < α` and `β = 0`. -/
theorem posDef_matCF {α : ℝ} (hα : 0 < α) : (p.matCF α 0).PosDef :=
  posDef_advectionDiffusionOp2D hα p.Hx_pos p.hy_pos p.ncx p.nfy

/-- `A_{cc}` is positive definite when `0 < α` and `β = 0`. -/
theorem posDef_matCC {α : ℝ} (hα : 0 < α) : (p.matCC α 0).PosDef :=
  posDef_advectionDiffusionOp2D hα p.Hx_pos p.Hy_pos p.ncx p.ncy

/-- `A_{(ij)}` is positive definite when `0 < α` and `β = 0`. -/
theorem posDef_matHole {α : ℝ} (hα : 0 < α) : (p.matHole α 0).PosDef :=
  posDef_advectionDiffusionOp2D hα p.hx_pos p.hy_pos (p.nx - 1) (p.ny - 1)

/-- `A_{ff}` is invertible when `0 < α` and `β = 0`. -/
theorem isUnit_matFF {α : ℝ} (hα : 0 < α) : IsUnit (p.matFF α 0) :=
  (p.posDef_matFF hα).isUnit

/-- `A_{fc}` is invertible when `0 < α` and `β = 0`. -/
theorem isUnit_matFC {α : ℝ} (hα : 0 < α) : IsUnit (p.matFC α 0) :=
  (p.posDef_matFC hα).isUnit

/-- `A_{cf}` is invertible when `0 < α` and `β = 0`. -/
theorem isUnit_matCF {α : ℝ} (hα : 0 < α) : IsUnit (p.matCF α 0) :=
  (p.posDef_matCF hα).isUnit

/-- `A_{cc}` is invertible when `0 < α` and `β = 0`. -/
theorem isUnit_matCC {α : ℝ} (hα : 0 < α) : IsUnit (p.matCC α 0) :=
  (p.posDef_matCC hα).isUnit

/-- `A_{(ij)}` is invertible when `0 < α` and `β = 0`. -/
theorem isUnit_matHole {α : ℝ} (hα : 0 < α) : IsUnit (p.matHole α 0) :=
  (p.posDef_matHole hα).isUnit

/-! ### 3. Remark 2.5: Main Diagonal Hole Sub-Blocks of `A_{ff}` -/

/-- Embedding of local 0-based hole coordinates `(l, k) ∈ Fin (ny - 1) × Fin (nx - 1)` inside hole
`(j, i) ∈ Fin (ncy + 1) × Fin (ncx + 1)` into global 0-based fine coordinates
`Fin nfy × Fin nfx`. -/
def holeFineCoord (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (lk : Fin (p.ny - 1) × Fin (p.nx - 1)) : Fin p.nfy × Fin p.nfx :=
  (⟨j.1 * p.ny + lk.1.1, by
      have hl : lk.1.1 + 1 < p.ny := by omega
      have hle := p.hole_y_le_nfy (Nat.lt_succ_iff.mp j.2) hl
      omega⟩,
   ⟨i.1 * p.nx + lk.2.1, by
      have hk : lk.2.1 + 1 < p.nx := by omega
      have hle := p.hole_x_le_nfx (Nat.lt_succ_iff.mp i.2) hk
      omega⟩)

/-- First coordinate value of `holeFineCoord`. -/
@[simp]
theorem holeFineCoord_fst_val (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (lk : Fin (p.ny - 1) × Fin (p.nx - 1)) :
    (p.holeFineCoord j i lk).1.1 = j.1 * p.ny + lk.1.1 := by
  simp only [holeFineCoord]

/-- Second coordinate value of `holeFineCoord`. -/
@[simp]
theorem holeFineCoord_snd_val (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (lk : Fin (p.ny - 1) × Fin (p.nx - 1)) :
    (p.holeFineCoord j i lk).2.1 = i.1 * p.nx + lk.2.1 := by
  simp only [holeFineCoord]

/-- `holeFineCoord j i` is injective on each hole `(j, i)`. -/
theorem holeFineCoord_injective (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1)) :
    Function.Injective (p.holeFineCoord j i) := by
  intro a b hab
  have h1 : j.1 * p.ny + a.1.1 = j.1 * p.ny + b.1.1 := congrArg (fun x ↦ x.1.1) hab
  have h2 : i.1 * p.nx + a.2.1 = i.1 * p.nx + b.2.1 := congrArg (fun x ↦ x.2.1) hab
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Geometric correspondence with `Meshes.lean`: `gridPoint (holeFineCoord j i lk).swap` lies in
the fine mesh `fineMesh`. -/
theorem gridPoint_holeFineCoord_swap_mem_fineMesh (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1))
    (lk : Fin (p.ny - 1) × Fin (p.nx - 1)) :
    p.gridPoint (p.holeFineCoord j i lk).swap ∈ p.fineMesh := by
  rw [← p.range_gridPoint_eq_fineMesh]
  exact Set.mem_range_self _

private lemma poissonTridiag_hole_eq {m nf c : ℕ} {l₁ l₂ : Fin (m - 1)} {a b : Fin nf}
    (ha : a.1 = c * m + l₁.1) (hb : b.1 = c * m + l₂.1) :
    Matrix.poissonTridiag nf a b = Matrix.poissonTridiag (m - 1) l₁ l₂ := by
  simp only [Matrix.poissonTridiag_apply]
  by_cases heq : l₁.1 = l₂.1
  · have heq' : a.1 = b.1 := by omega
    simp [heq, heq']
  · have heq' : a.1 ≠ b.1 := by omega
    by_cases hadj : l₁.1 + 1 = l₂.1 ∨ l₂.1 + 1 = l₁.1
    · have hadj' : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by omega
      simp [heq, heq', hadj, hadj']
    · have hadj' : ¬ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) := by omega
      simp [heq, heq', hadj, hadj']

private lemma advectionTridiag_hole_eq {m nf c : ℕ} {l₁ l₂ : Fin (m - 1)} {a b : Fin nf}
    (ha : a.1 = c * m + l₁.1) (hb : b.1 = c * m + l₂.1) :
    advectionTridiag nf a b = advectionTridiag (m - 1) l₁ l₂ := by
  simp only [advectionTridiag_apply]
  by_cases h12 : l₁.1 + 1 = l₂.1
  · have h12' : a.1 + 1 = b.1 := by omega
    simp [h12, h12']
  · have h12' : a.1 + 1 ≠ b.1 := by omega
    by_cases h21 : l₂.1 + 1 = l₁.1
    · have h21' : b.1 + 1 = a.1 := by omega
      simp [h12, h12', h21, h21']
    · have h21' : b.1 + 1 ≠ a.1 := by omega
      simp [h12, h12', h21, h21']

private lemma hole_index_gap {m c₁ c₂ k₁ k₂ : ℕ} (hc : c₁ ≠ c₂)
    (hk₁ : k₁ + 1 < m) (hk₂ : k₂ + 1 < m) :
    (c₁ * m + k₁) + 1 < c₂ * m + k₂ ∨ (c₂ * m + k₂) + 1 < c₁ * m + k₁ := by
  rcases Nat.lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · left
    have hmul : (c₁ + 1) * m ≤ c₂ * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
    nlinarith
  · exact absurd rfl hc
  · right
    have hmul : (c₂ + 1) * m ≤ c₁ * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hgt)
    nlinarith

private lemma poissonTridiag_hole_off_eq_zero {m nf c₁ c₂ : ℕ} (hc : c₁ ≠ c₂)
    {l₁ l₂ : Fin (m - 1)} {a b : Fin nf}
    (ha : a.1 = c₁ * m + l₁.1) (hb : b.1 = c₂ * m + l₂.1) :
    Matrix.poissonTridiag nf a b = 0 := by
  have hgap := hole_index_gap hc (by omega : l₁.1 + 1 < m) (by omega : l₂.1 + 1 < m)
  simp only [Matrix.poissonTridiag_apply]
  rcases hgap with h | h <;>
    (have hne : a.1 ≠ b.1 := by omega
     have hadj : ¬ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) := by omega
     simp [hne, hadj])

private lemma advectionTridiag_hole_off_eq_zero {m nf c₁ c₂ : ℕ} (hc : c₁ ≠ c₂)
    {l₁ l₂ : Fin (m - 1)} {a b : Fin nf}
    (ha : a.1 = c₁ * m + l₁.1) (hb : b.1 = c₂ * m + l₂.1) :
    advectionTridiag nf a b = 0 := by
  have hgap := hole_index_gap hc (by omega : l₁.1 + 1 < m) (by omega : l₂.1 + 1 < m)
  simp only [advectionTridiag_apply]
  rcases hgap with h | h <;>
    (have h12 : a.1 + 1 ≠ b.1 := by omega
     have h21 : b.1 + 1 ≠ a.1 := by omega
     simp [h12, h21])

/-- Remark 2.5 (diagonal block identity): restricting `A_{ff}` to any single hole submesh
`Ω^{h_x, h_y}_{i,j}` yields the local hole matrix `A_{(ij)}`. -/
theorem holeSubblock_eq_matHole (α β : ℝ) (j : Fin (p.ncy + 1)) (i : Fin (p.ncx + 1)) :
    (p.matFF α β).submatrix (p.holeFineCoord j i) (p.holeFineCoord j i) = p.matHole α β := by
  ext lk₁ lk₂
  simp only [Matrix.submatrix_apply, matFF_apply, matHole_apply, advectionDiffusionOp2D_apply]
  have hy_eq :
      (p.holeFineCoord j i lk₁).1 = (p.holeFineCoord j i lk₂).1 ↔ lk₁.1 = lk₂.1 := by
    simp only [Fin.ext_iff, holeFineCoord_fst_val]
    omega
  have hx_eq :
      (p.holeFineCoord j i lk₁).2 = (p.holeFineCoord j i lk₂).2 ↔ lk₁.2 = lk₂.2 := by
    simp only [Fin.ext_iff, holeFineCoord_snd_val]
    omega
  rw [poissonTridiag_hole_eq (holeFineCoord_snd_val p j i lk₁) (holeFineCoord_snd_val p j i lk₂),
    poissonTridiag_hole_eq (holeFineCoord_fst_val p j i lk₁) (holeFineCoord_fst_val p j i lk₂),
    advectionTridiag_hole_eq (holeFineCoord_snd_val p j i lk₁) (holeFineCoord_snd_val p j i lk₂),
    advectionTridiag_hole_eq (holeFineCoord_fst_val p j i lk₁) (holeFineCoord_fst_val p j i lk₂)]
  simp only [hy_eq, hx_eq]

/-- Remark 2.5 (off-diagonal decoupling): distinct holes `(j₁, i₁) ≠ (j₂, i₂)` are separated
by skeleton lines, so the 5-point finite-difference operator `A_{ff}` has zero cross-hole
coupling. -/
theorem off_hole_subblock_eq_zero (α β : ℝ) {j₁ j₂ : Fin (p.ncy + 1)} {i₁ i₂ : Fin (p.ncx + 1)}
    (hne : (j₁, i₁) ≠ (j₂, i₂)) :
    (p.matFF α β).submatrix (p.holeFineCoord j₁ i₁) (p.holeFineCoord j₂ i₂) = 0 := by
  ext lk₁ lk₂
  simp only [Matrix.submatrix_apply, matFF_apply, advectionDiffusionOp2D_apply, Matrix.zero_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    have hi : i₁.1 ≠ i₂.1 := fun h ↦ hne (Prod.ext rfl (Fin.ext h))
    have hgap := hole_index_gap hi (by omega : lk₁.2.1 + 1 < p.nx) (by omega : lk₂.2.1 + 1 < p.nx)
    have hx_ne : (p.holeFineCoord j₁ i₁ lk₁).2 ≠ (p.holeFineCoord j₁ i₂ lk₂).2 := by
      simp only [ne_eq, Fin.ext_iff, holeFineCoord_snd_val]
      omega
    rw [poissonTridiag_hole_off_eq_zero hi
        (holeFineCoord_snd_val p j₁ i₁ lk₁) (holeFineCoord_snd_val p j₁ i₂ lk₂),
      advectionTridiag_hole_off_eq_zero hi
        (holeFineCoord_snd_val p j₁ i₁ lk₁) (holeFineCoord_snd_val p j₁ i₂ lk₂)]
    simp [hx_ne]
  · have hj' : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
    have hgap := hole_index_gap hj' (by omega : lk₁.1.1 + 1 < p.ny) (by omega : lk₂.1.1 + 1 < p.ny)
    have hy_ne : (p.holeFineCoord j₁ i₁ lk₁).1 ≠ (p.holeFineCoord j₂ i₂ lk₂).1 := by
      simp only [ne_eq, Fin.ext_iff, holeFineCoord_fst_val]
      omega
    rw [poissonTridiag_hole_off_eq_zero hj'
        (holeFineCoord_fst_val p j₁ i₁ lk₁) (holeFineCoord_fst_val p j₂ i₂ lk₂),
      advectionTridiag_hole_off_eq_zero hj'
        (holeFineCoord_fst_val p j₁ i₁ lk₁) (holeFineCoord_fst_val p j₂ i₂ lk₂)]
    simp [hy_ne]

/-- Block-diagonal hole operator `P_{ff}^{holes} A_{ff} P_{holes}^{ff} = I ⊗ A_{(ij)}` on
`(Fin (ncy + 1) × Fin (ncx + 1)) × (Fin (ny - 1) × Fin (nx - 1))`. -/
noncomputable def holesBlockDiagMat (α β : ℝ) :
    Matrix ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
      ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) ℝ :=
  (1 : Matrix (Fin (p.ncy + 1) × Fin (p.ncx + 1))
    (Fin (p.ncy + 1) × Fin (p.ncx + 1)) ℝ) ⊗ₖ p.matHole α β

/-- Entrywise formula for `holesBlockDiagMat`. -/
@[simp]
theorem holesBlockDiagMat_apply (α β : ℝ)
    (h₁ h₂ : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) :
    p.holesBlockDiagMat α β h₁ h₂ =
      if h₁.1 = h₂.1 then p.matHole α β h₁.2 h₂.2 else 0 := by
  simp only [holesBlockDiagMat, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]

/-- Remark 2.5: the principal submatrix of `A_{ff}` restricted to `Ω^{h_x, h_y}_{holes}` coincides
with the block-diagonal hole operator `holesBlockDiagMat`. -/
theorem holesBlockDiagMat_eq_submatrix (α β : ℝ) :
    p.holesBlockDiagMat α β =
      (p.matFF α β).submatrix (fun h ↦ p.holeFineCoord h.1.1 h.1.2 h.2)
        (fun h ↦ p.holeFineCoord h.1.1 h.1.2 h.2) := by
  ext h₁ h₂
  simp only [holesBlockDiagMat_apply, Matrix.submatrix_apply]
  by_cases hb : h₁.1 = h₂.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h), ← hb]
    exact congrFun (congrFun (p.holeSubblock_eq_matHole α β h₁.1.1 h₁.1.2).symm h₁.2) h₂.2
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
    exact congrFun (congrFun (p.off_hole_subblock_eq_zero α β hb).symm h₁.2) h₂.2

/-- Explicit block-diagonal inverse `I ⊗ A_{(ij)}⁻¹` of `holesBlockDiagMat`. -/
noncomputable def holesBlockDiagInv (α β : ℝ) :
    Matrix ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
      ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) ℝ :=
  (1 : Matrix (Fin (p.ncy + 1) × Fin (p.ncx + 1))
    (Fin (p.ncy + 1) × Fin (p.ncx + 1)) ℝ) ⊗ₖ (p.matHole α β)⁻¹

/-- Entrywise formula for `holesBlockDiagInv`. -/
@[simp]
theorem holesBlockDiagInv_apply (α β : ℝ)
    (h₁ h₂ : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) :
    p.holesBlockDiagInv α β h₁ h₂ =
      if h₁.1 = h₂.1 then (p.matHole α β)⁻¹ h₁.2 h₂.2 else 0 := by
  simp only [holesBlockDiagInv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]

/-- Right inverse identity for `holesBlockDiagMat` and `holesBlockDiagInv` when `A_{(ij)}` is
invertible. -/
theorem holesBlockDiagMat_mul_holesBlockDiagInv {α β : ℝ} (hu : IsUnit (p.matHole α β)) :
    p.holesBlockDiagMat α β * p.holesBlockDiagInv α β = 1 := by
  have hdet : IsUnit (p.matHole α β).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  simp only [holesBlockDiagMat, holesBlockDiagInv, ← Matrix.mul_kronecker_mul, mul_one,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_kronecker_one]

/-- Left inverse identity for `holesBlockDiagMat` and `holesBlockDiagInv` when `A_{(ij)}` is
invertible. -/
theorem holesBlockDiagInv_mul_holesBlockDiagMat {α β : ℝ} (hu : IsUnit (p.matHole α β)) :
    p.holesBlockDiagInv α β * p.holesBlockDiagMat α β = 1 := by
  have hdet : IsUnit (p.matHole α β).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  simp only [holesBlockDiagMat, holesBlockDiagInv, ← Matrix.mul_kronecker_mul, mul_one,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_kronecker_one]

/-- When `A_{(ij)}` is invertible, `(holesBlockDiagMat α β)⁻¹ = holesBlockDiagInv α β`. -/
theorem holesBlockDiagMat_inv_of_isUnit {α β : ℝ} (hu : IsUnit (p.matHole α β)) :
    (p.holesBlockDiagMat α β)⁻¹ = p.holesBlockDiagInv α β :=
  Matrix.inv_eq_right_inv (p.holesBlockDiagMat_mul_holesBlockDiagInv hu)

/-- For `2 ≤ nx` and `2 ≤ ny`, the block-diagonal hole operator `holesBlockDiagMat α β` is
invertible if and only if the single-hole operator `matHole α β` is invertible. -/
theorem isUnit_holesBlockDiagMat_iff (α β : ℝ) (hnx : 2 ≤ p.nx) (hny : 2 ≤ p.ny) :
    IsUnit (p.holesBlockDiagMat α β) ↔ IsUnit (p.matHole α β) := by
  let lk₀ : Fin (p.ny - 1) × Fin (p.nx - 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  constructor
  · rintro ⟨u, hu⟩
    let b₀ : Fin (p.ncy + 1) × Fin (p.ncx + 1) := (0, 0)
    let uInv :
        Matrix ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1)))
          ((Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) ℝ :=
      ↑u⁻¹
    let V₀ : Matrix (Fin (p.ny - 1) × Fin (p.nx - 1)) (Fin (p.ny - 1) × Fin (p.nx - 1)) ℝ :=
      uInv.submatrix (fun lk ↦ (b₀, lk)) (fun lk ↦ (b₀, lk))
    have hmulR : p.matHole α β * V₀ = 1 := by
      ext lk₁ lk₂
      have h1 : (p.holesBlockDiagMat α β * uInv) (b₀, lk₁) (b₀, lk₂) =
          (1 : Matrix _ _ ℝ) (b₀, lk₁) (b₀, lk₂) := by
        simp only [uInv, ← hu, Units.mul_inv]
      simp only [Matrix.mul_apply, holesBlockDiagMat_apply, Matrix.one_apply, Prod.mk.injEq,
        true_and] at h1
      rw [Fintype.sum_prod_type] at h1
      have hcollapse :
          ∑ b : Fin (p.ncy + 1) × Fin (p.ncx + 1),
            ∑ lk : Fin (p.ny - 1) × Fin (p.nx - 1),
              (if b₀ = b then p.matHole α β lk₁ lk else 0) * uInv (b, lk) (b₀, lk₂) =
            ∑ lk : Fin (p.ny - 1) × Fin (p.nx - 1),
              p.matHole α β lk₁ lk * uInv (b₀, lk) (b₀, lk₂) := by
        rw [Finset.sum_eq_single b₀]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hb
          exact absurd (Finset.mem_univ b₀) hb
      rw [hcollapse] at h1
      simpa only [Matrix.mul_apply, V₀, Matrix.submatrix_apply, Matrix.one_apply] using h1
    have hmulL : V₀ * p.matHole α β = 1 := by
      ext lk₁ lk₂
      have h1 : (uInv * p.holesBlockDiagMat α β) (b₀, lk₁) (b₀, lk₂) =
          (1 : Matrix _ _ ℝ) (b₀, lk₁) (b₀, lk₂) := by
        simp only [uInv, ← hu, Units.inv_mul]
      simp only [Matrix.mul_apply, holesBlockDiagMat_apply, Matrix.one_apply, Prod.mk.injEq,
        true_and] at h1
      rw [Fintype.sum_prod_type] at h1
      have hcollapse :
          ∑ b : Fin (p.ncy + 1) × Fin (p.ncx + 1),
            ∑ lk : Fin (p.ny - 1) × Fin (p.nx - 1),
              uInv (b₀, lk₁) (b, lk) * (if b = b₀ then p.matHole α β lk lk₂ else 0) =
            ∑ lk : Fin (p.ny - 1) × Fin (p.nx - 1),
              uInv (b₀, lk₁) (b₀, lk) * p.matHole α β lk lk₂ := by
        rw [Finset.sum_eq_single b₀]
        · simp
        · intro b _ hb
          simp [hb]
        · intro hb
          exact absurd (Finset.mem_univ b₀) hb
      rw [hcollapse] at h1
      simpa only [Matrix.mul_apply, V₀, Matrix.submatrix_apply, Matrix.one_apply] using h1
    have hdiag0 : (p.matHole α β * V₀) lk₀ lk₀ = 1 := by
      simpa only [Matrix.one_apply_eq] using congrFun (congrFun hmulR lk₀) lk₀
    exact ⟨⟨p.matHole α β, V₀, hmulR, hmulL⟩, rfl⟩
  · intro hu
    exact ⟨⟨p.holesBlockDiagMat α β, p.holesBlockDiagInv α β,
      p.holesBlockDiagMat_mul_holesBlockDiagInv hu,
      p.holesBlockDiagInv_mul_holesBlockDiagMat hu⟩, rfl⟩

end MeshParams2D

/-! ### 4. Third-Order Finite-Difference Second-Derivative Stencils (Section 3.3) -/

/-- Centered 5-point finite-difference stencil for `u''(x)` at step size `h` (Section 3.3,
eq. 1): `(-u(x - 2h) + 16 u(x - h) - 30 u(x) + 16 u(x + h) - u(x + 2h)) / (12 h^2)`. -/
noncomputable def centeredFD3 (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (-f (x - 2 * h) + 16 * f (x - h) - 30 * f x + 16 * f (x + h) - f (x + 2 * h)) / (12 * h ^ 2)

/-- Left-boundary 6-point third-order finite-difference stencil for `u''(x)` at step size `h`
(Section 3.3, eq. 2):
`(10 u(x - h) - 15 u(x) - 4 u(x + h) + 14 u(x + 2h) - 6 u(x + 3h) + u(x + 4h)) / (12 h^2)`. -/
noncomputable def leftBoundaryFD3 (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (10 * f (x - h) - 15 * f x - 4 * f (x + h) + 14 * f (x + 2 * h) -
    6 * f (x + 3 * h) + f (x + 4 * h)) / (12 * h ^ 2)

/-- Right-boundary 6-point third-order finite-difference stencil for `u''(x)` at step size `h`
(Section 3.3, eq. 3):
`(u(x - 4h) - 6 u(x - 3h) + 14 u(x - 2h) - 4 u(x - h) - 15 u(x) + 10 u(x + h)) / (12 h^2)`. -/
noncomputable def rightBoundaryFD3 (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x - 4 * h) - 6 * f (x - 3 * h) + 14 * f (x - 2 * h) - 4 * f (x - h) -
    15 * f x + 10 * f (x + h)) / (12 * h ^ 2)

/-- `centeredFD3` reproduces the exact second derivative `2 c₂ + 6 c₃ x` on every cubic
polynomial `f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3` whenever `h ≠ 0`. -/
theorem centeredFD3_cubic (c₀ c₁ c₂ c₃ x h : ℝ) (hh : h ≠ 0) :
    centeredFD3 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) x h =
      2 * c₂ + 6 * c₃ * x := by
  simp only [centeredFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `leftBoundaryFD3` reproduces the exact second derivative `2 c₂ + 6 c₃ x` on every cubic
polynomial `f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3` whenever `h ≠ 0`. -/
theorem leftBoundaryFD3_cubic (c₀ c₁ c₂ c₃ x h : ℝ) (hh : h ≠ 0) :
    leftBoundaryFD3 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) x h =
      2 * c₂ + 6 * c₃ * x := by
  simp only [leftBoundaryFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `rightBoundaryFD3` reproduces the exact second derivative `2 c₂ + 6 c₃ x` on every cubic
polynomial `f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3` whenever `h ≠ 0`. -/
theorem rightBoundaryFD3_cubic (c₀ c₁ c₂ c₃ x h : ℝ) (hh : h ≠ 0) :
    rightBoundaryFD3 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) x h =
      2 * c₂ + 6 * c₃ * x := by
  simp only [rightBoundaryFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `centeredFD3` reproduces the exact second derivative `2 c₂ + 6 c₃ x + 12 c₄ x^2` on every
quartic polynomial `f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3 + c₄ t^4` whenever `h ≠ 0`, certifying
at least `O(h^3)` truncation accuracy. -/
theorem centeredFD3_quartic (c₀ c₁ c₂ c₃ c₄ x h : ℝ) (hh : h ≠ 0) :
    centeredFD3 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) x h =
      2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2 := by
  simp only [centeredFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `leftBoundaryFD3` reproduces the exact second derivative `2 c₂ + 6 c₃ x + 12 c₄ x^2` on
every quartic polynomial `f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3 + c₄ t^4` whenever `h ≠ 0`,
certifying at least `O(h^3)` truncation accuracy. -/
theorem leftBoundaryFD3_quartic (c₀ c₁ c₂ c₃ c₄ x h : ℝ) (hh : h ≠ 0) :
    leftBoundaryFD3 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) x h =
      2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2 := by
  simp only [leftBoundaryFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `rightBoundaryFD3` reproduces the exact second derivative `2 c₂ + 6 c₃ x + 12 c₄ x^2` on
every quartic polynomial `f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3 + c₄ t^4` whenever `h ≠ 0`,
certifying at least `O(h^3)` truncation accuracy. -/
theorem rightBoundaryFD3_quartic (c₀ c₁ c₂ c₃ c₄ x h : ℝ) (hh : h ≠ 0) :
    rightBoundaryFD3 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) x h =
      2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2 := by
  simp only [rightBoundaryFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `centeredFD3` reproduces the exact second derivative `2 c₂ + 6 c₃ x + 12 c₄ x^2 + 20 c₅ x^3`
on every quintic polynomial `f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3 + c₄ t^4 + c₅ t^5` whenever
`h ≠ 0`. -/
theorem centeredFD3_quintic (c₀ c₁ c₂ c₃ c₄ c₅ x h : ℝ) (hh : h ≠ 0) :
    centeredFD3
        (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5) x h =
      2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2 + 20 * c₅ * x ^ 3 := by
  simp only [centeredFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `leftBoundaryFD3` reproduces the exact second derivative
`2 c₂ + 6 c₃ x + 12 c₄ x^2 + 20 c₅ x^3` on every quintic polynomial
`f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3 + c₄ t^4 + c₅ t^5` whenever `h ≠ 0`. -/
theorem leftBoundaryFD3_quintic (c₀ c₁ c₂ c₃ c₄ c₅ x h : ℝ) (hh : h ≠ 0) :
    leftBoundaryFD3
        (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5) x h =
      2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2 + 20 * c₅ * x ^ 3 := by
  simp only [leftBoundaryFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

/-- `rightBoundaryFD3` reproduces the exact second derivative
`2 c₂ + 6 c₃ x + 12 c₄ x^2 + 20 c₅ x^3` on every quintic polynomial
`f(t) = c₀ + c₁ t + c₂ t^2 + c₃ t^3 + c₄ t^4 + c₅ t^5` whenever `h ≠ 0`. -/
theorem rightBoundaryFD3_quintic (c₀ c₁ c₂ c₃ c₄ c₅ x h : ℝ) (hh : h ≠ 0) :
    rightBoundaryFD3
        (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5) x h =
      2 * c₂ + 6 * c₃ * x + 12 * c₄ * x ^ 2 + 20 * c₅ * x ^ 3 := by
  simp only [rightBoundaryFD3]
  have hh2 : 12 * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  field_simp [hh2]
  ring

end Papers.arxiv_2303_01163
