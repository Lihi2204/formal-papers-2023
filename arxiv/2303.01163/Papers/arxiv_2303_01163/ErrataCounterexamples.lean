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

public import Papers.arxiv_2303_01163.Projectors
public import Papers.arxiv_2303_01163.Meshes
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Source Discrepancies in ASDSM

This module provides compiling, genuine-carrier counterexamples for three factual discrepancies
identified in `asdsm.tex`:

1. `remark_ordering_formula_counterexample`: in Remark 2.2, the 1-based
   index formula `(i - 1) N_f^{(y)} + j` disagrees with the `x`-fastest column-major ordering
   `[v_{1,1}, v_{2,1}, ..., v_{N_f^{(x)}, 1}, v_{1,2}, ...]^T` whenever `N_f^{(x)} ≠ N_f^{(y)}`
   and `i ≠ j`.
2. `linear_systems_nonsquare_and_hole_range_counterexample`: in eq. `(6)`, the four state-space
dimensions print `N_f^{(x)}` and
   `N_c^{(x)}` twice instead of `(x)`- and `(y)`-factors, and the hole index range
   `i = 1, ..., n_x - 1, j = 1, ..., n_y - 1` uses the refinement ratios `n_x, n_y` with
   1-based start instead of `i = 0, ..., N_c^{(x)}, j = 0, ..., N_c^{(y)}`.
3. `projFFToHoles_norm_zero_when_nx_eq_one` and `projFFToCC_norm_zero_when_ncx_eq_zero`: in
   Proposition 2.4(5), when `n_x = 1` (empty holes) or
   `N_c^{(x)} = 0` (empty coarse grid), the corresponding restriction projector is an empty-row
   matrix with `1`-norm and `∞`-norm equal to `0` rather than `1`.

## Source correspondence

* `asdsm.tex`:
  * Section 2.2, Remark 2.2: `remark_ordering_formula_counterexample`.
  * Section 2.3, eq. `(6)`:
    `linear_systems_nonsquare_and_hole_range_counterexample`.
  * Section 2.2, Proposition 2.4(5):
    `projFFToHoles_norm_zero_when_nx_eq_one` and `projFFToCC_norm_zero_when_ncx_eq_zero`.
-/

public section

namespace Papers.arxiv_2303_01163

/-! ### 1. Discrepancy 1: Grid Vector Ordering Formula (Remark 2.2) -/

/-- Counterexample to Remark 2.2: for `N_f^{(x)} = 2`, `N_f^{(y)} = 3`
and grid point `(i, j) = (2, 1)`, the 1-based position in the `x`-fastest column-major layout
equals `2`, whereas Remark 2.2's formula `(i - 1) N_f^{(y)} + j` evaluates to `4 ≠ 2`. -/
theorem remark_ordering_formula_counterexample :
    colMajorOneBasedPos 2 2 1 = 2 ∧
      (colMajorEquiv 2 3 (⟨0, by decide⟩, ⟨1, by decide⟩)).1 + 1 = 2 ∧
      paperRemarkOrderingPos 3 2 1 = 4 ∧
      paperRemarkOrderingPos 3 2 1 ≠ colMajorOneBasedPos 2 2 1 := by
  simp only [colMajorOneBasedPos_apply, colMajorEquiv_apply, paperRemarkOrderingPos_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ### 2. Discrepancy 2: Vector Dimensions and Hole Index Ranges in Eq. `(6)` -/

/-- Valid anisotropic mesh parameters `(N_c^{(x)}, N_f^{(x)}, N_c^{(y)}, N_f^{(y)}, n_x, n_y) =
(1, 3, 2, 5, 2, 2)` satisfying `3 + 1 = 2 * (1 + 1)` and `5 + 1 = 2 * (2 + 1)`. -/
def nonsquareHoleRangeParams : MeshParams2D where
  ncx := 1
  nfx := 3
  ncy := 2
  nfy := 5
  nx := 2
  ny := 2
  hx_compat := rfl
  hy_compat := rfl

/-- Counterexample to eq. `(6)`: on `nonsquareHoleRangeParams`,
(a) all four true state-space dimensions `N_f^{(x)} N_f^{(y)} = 15`, `N_f^{(x)} N_c^{(y)} = 6`,
`N_c^{(x)} N_f^{(y)} = 5`, and `N_c^{(x)} N_c^{(y)} = 2` differ from the repeated-axis products
`9, 3, 3, 10, 1` printed in eq. `(6)`; and (b) there are `(N_c^{(x)} + 1)(N_c^{(y)} + 1) = 6`
nonempty hole subdomains (starting at `i = 0, j = 0`), whereas `(n_x - 1)(n_y - 1) = 1`. -/
theorem linear_systems_nonsquare_and_hole_range_counterexample :
    let p := nonsquareHoleRangeParams
    (p.nfx * p.nfy = 15 ∧ p.nfx * p.nfx = 9 ∧ p.nfx * p.nfy ≠ p.nfx * p.nfx) ∧
      (p.nfx * p.ncy = 6 ∧ p.nfx * p.ncx = 3 ∧ p.nfx * p.ncy ≠ p.nfx * p.ncx) ∧
      (p.ncx * p.nfy = 5 ∧ p.ncx * p.nfx = 3 ∧ p.ncy * p.nfy = 10 ∧
        p.ncx * p.nfy ≠ p.ncx * p.nfx ∧ p.ncx * p.nfy ≠ p.ncy * p.nfy) ∧
      (p.ncx * p.ncy = 2 ∧ p.ncx * p.ncx = 1 ∧ p.ncx * p.ncy ≠ p.ncx * p.ncx) ∧
      ((p.ncx + 1) * (p.ncy + 1) = 6 ∧ (p.nx - 1) * (p.ny - 1) = 1 ∧
        (p.ncx + 1) * (p.ncy + 1) ≠ (p.nx - 1) * (p.ny - 1)) ∧
      ((p.hx, p.hy) ∈ p.holeMesh 0 0 ∧ (p.holeMesh 0 0).Nonempty) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hmem : (nonsquareHoleRangeParams.hx, nonsquareHoleRangeParams.hy) ∈
      nonsquareHoleRangeParams.holeMesh 0 0 := by
    rw [MeshParams2D.mem_holeMesh_iff]
    refine ⟨1, 1, by decide, by decide, by decide, by decide, ?_⟩
    simp
  exact ⟨hmem, ⟨_, hmem⟩⟩

/-! ### 3. Discrepancy 3: Matrix Norms on Empty Target Submeshes (Proposition 2.4(5)) -/

private theorem matrixOneNorm_of_isEmpty_rows {m n : Type*} [Fintype m] [Fintype n]
    [IsEmpty m] (A : Matrix m n ℝ) :
    matrixOneNorm A = 0 := by
  rw [matrixOneNorm_def]
  simp

private theorem matrixInfNorm_of_isEmpty_rows {m n : Type*} [Fintype m] [Fintype n]
    [IsEmpty m] (A : Matrix m n ℝ) :
    matrixInfNorm A = 0 := by
  rw [matrixInfNorm_def]
  simp

/-- Valid mesh parameters `(N_c^{(x)}, N_f^{(x)}, N_c^{(y)}, N_f^{(y)}, n_x, n_y) =
(1, 1, 1, 3, 1, 2)` satisfying `1 + 1 = 1 * (1 + 1)` and `3 + 1 = 2 * (1 + 1)`, where
`n_x = 1` leaves no interior hole points along `x`. -/
def emptyHolesParams : MeshParams2D where
  ncx := 1
  nfx := 1
  ncy := 1
  nfy := 3
  nx := 1
  ny := 2
  hx_compat := rfl
  hy_compat := rfl

/-- Counterexample to Proposition 2.4(5): on `emptyHolesParams`
(`n_x = 1`), the union of hole submeshes `Ω^{h_x, h_y}_{holes}` is empty and `P_{ff}^{holes}`
has `1`-norm and `∞`-norm equal to `0` rather than `1`. -/
theorem projFFToHoles_norm_zero_when_nx_eq_one :
    let p := emptyHolesParams
    p.holesUnionMesh = ∅ ∧
      matrixOneNorm p.projFFToHoles = 0 ∧
      matrixInfNorm p.projFFToHoles = 0 ∧
      matrixOneNorm p.projFFToHoles ≠ 1 ∧
      matrixInfNorm p.projFFToHoles ≠ 1 := by
  dsimp only
  have hempty : emptyHolesParams.holesUnionMesh = ∅ := by
    ext q
    simp only [MeshParams2D.mem_holesUnionMesh_iff, MeshParams2D.mem_holeMesh_iff,
      emptyHolesParams, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i _ j _ k l hk1 hkn
    omega
  have hempty_x : IsEmpty (Fin (emptyHolesParams.nx - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  have hone : matrixOneNorm emptyHolesParams.projFFToHoles = 0 :=
    matrixOneNorm_of_isEmpty_rows emptyHolesParams.projFFToHoles
  have hinf : matrixInfNorm emptyHolesParams.projFFToHoles = 0 :=
    matrixInfNorm_of_isEmpty_rows emptyHolesParams.projFFToHoles
  refine ⟨hempty, hone, hinf, ?_, ?_⟩ <;> norm_num [hone, hinf]

/-- Valid mesh parameters `(N_c^{(x)}, N_f^{(x)}, N_c^{(y)}, N_f^{(y)}, n_x, n_y) =
(0, 1, 1, 3, 2, 2)` satisfying `1 + 1 = 2 * (0 + 1)` and `3 + 1 = 2 * (1 + 1)`, where
`N_c^{(x)} = 0` leaves no interior coarse grid points along `x`. -/
def emptyCoarseParams : MeshParams2D where
  ncx := 0
  nfx := 1
  ncy := 1
  nfy := 3
  nx := 2
  ny := 2
  hx_compat := rfl
  hy_compat := rfl

/-- Counterexample to Proposition 2.4(5): on `emptyCoarseParams`
(`N_c^{(x)} = 0`), the coarse mesh `Ω^{H_x, H_y}` is empty and `P_{ff}^{cc}` has `1`-norm and
`∞`-norm equal to `0` rather than `1`. -/
theorem projFFToCC_norm_zero_when_ncx_eq_zero :
    let p := emptyCoarseParams
    p.coarseMesh = ∅ ∧
      matrixOneNorm p.projFFToCC = 0 ∧
      matrixInfNorm p.projFFToCC = 0 ∧
      matrixOneNorm p.projFFToCC ≠ 1 ∧
      matrixInfNorm p.projFFToCC ≠ 1 := by
  dsimp only
  have hempty : emptyCoarseParams.coarseMesh = ∅ := by
    ext q
    simp only [MeshParams2D.mem_coarseMesh_iff, emptyCoarseParams, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    intro i j hi1 hic
    omega
  have hempty_x : IsEmpty (Fin emptyCoarseParams.ncx) := inferInstanceAs (IsEmpty (Fin 0))
  have hone : matrixOneNorm emptyCoarseParams.projFFToCC = 0 :=
    matrixOneNorm_of_isEmpty_rows emptyCoarseParams.projFFToCC
  have hinf : matrixInfNorm emptyCoarseParams.projFFToCC = 0 :=
    matrixInfNorm_of_isEmpty_rows emptyCoarseParams.projFFToCC
  refine ⟨hempty, hone, hinf, ?_, ?_⟩ <;> norm_num [hone, hinf]

end Papers.arxiv_2303_01163
