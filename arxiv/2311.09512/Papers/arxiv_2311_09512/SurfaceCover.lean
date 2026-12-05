module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, "Covers
   of fractal interpolation surfaces with finite families of octahedrons", arXiv:2311.09512v1,
   https://arxiv.org/abs/2311.09512. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Bivariate
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import Mathlib.Tactic.LinearCombination
public import Papers.arxiv_2311_09512.AttractorCover
public import Papers.arxiv_2311_09512.SurfaceDefs

/-!
# Fractal Interpolation Surface Existence (Dalla Proposition 2.2) and Octahedron Covers

This module completes the formalization of Section 4 (*Fractal interpolation surfaces*) and the
iterated-system algorithms of the Appendix of Bogdan Anghelina and Radu Miculescu, *"Covers of
fractal interpolation surfaces with finite families of octahedrons"* (`arXiv:2311.09512v1`):

1. **Bivariate fractal interpolation surface existence (Dalla Proposition 2.2, lines 354–366)**:
   - `Papers.arxiv_2311_09512.GridInterpolationData.isRBCompatible` and
     `Papers.arxiv_2311_09512.GridInterpolationData.isRBVerticallyContractive`: verification of
     Read–Bajraktarević compatibility on $I \times J = [a, b] \times [c, d]$ under the boundary
     collinearity condition $(\ast)$.
   - `Papers.arxiv_2311_09512.GridInterpolationData.interpSurface`,
     `Papers.arxiv_2311_09512.GridInterpolationData.continuousOn_interpSurface`, and
     `Papers.arxiv_2311_09512.GridInterpolationData.interpSurface_node`: existence of a
     continuous function $f : I \times J \to \mathbb{R}$ satisfying $f(x_k, y_l) = z_{k, l}$ for
     all $k \in \{0, \dots, n\}$ and $l \in \{0, \dots, m\}$.
   - `Papers.arxiv_2311_09512.GridInterpolationData.surfaceGraph`,
     `Papers.arxiv_2311_09512.GridInterpolationData.RhoSlab`,
     `Papers.arxiv_2311_09512.GridInterpolationData.isHyperbolicIFS_slabBranchMap`, and
     `Papers.arxiv_2311_09512.GridInterpolationData.image_slabAttractor_eq_surfaceGraph`:
     identification $G_f = \mathcal{A}_{\mathscr{S}}$ of the graph of $f$ with the attractor of
     $\mathscr{S} = ((I \times J \times \mathbb{R}, \rho), (F_{k, l}))$.
2. **Main Octahedron Cover Theorem (Theorem 4.1 `\label{incl}`, lines 410–446, and Remark 4.1)**:
   - `Papers.arxiv_2311_09512.GridInterpolationData.maxFixedPointRhoDist`,
     `Papers.arxiv_2311_09512.GridInterpolationData.octahedronRadius`,
     `Papers.arxiv_2311_09512.GridInterpolationData.octahedronCover`, and
     `Papers.arxiv_2311_09512.GridInterpolationData.surfaceGraph_subset_octahedronCover`:
     Theorem 4.1 proving $G_f \subseteq \mathcal{C}_{\mathscr{S}}$ and Appendix Algorithm 4
     (`radii`).
   - `Papers.arxiv_2311_09512.GridInterpolationData.iteratedBranchCoeffs`,
     `Papers.arxiv_2311_09512.GridInterpolationData.evalBilinearSkew_iteratedBranchCoeffs_eq`,
     `Papers.arxiv_2311_09512.GridInterpolationData.iteratedOctahedronCover`,
     `Papers.arxiv_2311_09512.GridInterpolationData.surfaceGraph_subset_iteratedOctahedronCover`,
     and `Papers.arxiv_2311_09512.GridInterpolationData.tendsto_iteratedOctahedronRadiusBound`:
     Appendix Algorithm 3 (`sisComp` / `sisCompOrd`), the level-$p$ covers $\mathcal{C}_p$, and
     Remark 4.1 establishing arbitrarily small octahedron radii and $\rho$-diameters as
     $p \to \infty$.
-/

public section

namespace Papers.arxiv_2311_09512

open Set Filter Metric TopologicalSpace Dynamics
open scoped NNReal Topology BigOperators

namespace GridInterpolationData

variable {n m : ℕ} (D : GridInterpolationData n m)

/-! ## Read–Bajraktarević Setup and Dalla Proposition 2.2 (Section 4, lines 354–366) -/

/-- Horizontal affine subinterval map $x \mapsto a_k x + b_k$ on $I = [a, b]$. -/
noncomputable def subMapX (k : Fin n) (x : ℝ) : ℝ :=
  D.ak k * x + D.bk k

/-- Inverse horizontal affine map $x \mapsto (x - b_k) / a_k$. -/
noncomputable def subInvMapX (k : Fin n) (x : ℝ) : ℝ :=
  (x - D.bk k) / D.ak k

/-- Vertical-axis (in $J$) affine subinterval map $y \mapsto c_l y + d_l$ on $J = [c, d]$. -/
noncomputable def subMapY (l : Fin m) (y : ℝ) : ℝ :=
  D.cl l * y + D.dl l

/-- Inverse affine map $y \mapsto (y - d_l) / c_l$. -/
noncomputable def subInvMapY (l : Fin m) (y : ℝ) : ℝ :=
  (y - D.dl l) / D.cl l

/-- Planar subdomain map $L_{k, l}(x, y) = (a_k x + b_k, c_l y + d_l)$ on $I \times J$. -/
noncomputable def subMap (idx : Fin n × Fin m) (u : ℝ × ℝ) : ℝ × ℝ :=
  (D.subMapX idx.1 u.1, D.subMapY idx.2 u.2)

/-- Planar inverse map $L_{k, l}^{-1}(x, y) = ((x - b_k)/a_k, (y - d_l)/c_l)$. -/
noncomputable def subInvMap (idx : Fin n × Fin m) (u : ℝ × ℝ) : ℝ × ℝ :=
  (D.subInvMapX idx.1 u.1, D.subInvMapY idx.2 u.2)

/-- Bilinear vertical perturbation $Q_{k, l}(x, y) = e_{k, l} x + f_{k, l} y + \alpha_{k, l} x y +
\beta_{k, l}$ of $F_{k, l}$ (Section 4, line 231). -/
noncomputable def verticalPerturb (idx : Fin n × Fin m) (u : ℝ × ℝ) : ℝ :=
  D.ekl idx.1 idx.2 * u.1 + D.fkl idx.1 idx.2 * u.2 +
    D.alphakl idx.1 idx.2 * u.1 * u.2 + D.betakl idx.1 idx.2

/-- Vertical scaling factor $g_{k, l}$ indexed by pairs $(k, l) \in \mathrm{Fin}\,n \times
\mathrm{Fin}\,m$. -/
def vertScale (idx : Fin n × Fin m) : ℝ :=
  D.g idx.1 idx.2

/-- `D.subMapX k` agrees with `Dynamics.fifSubMap D.x k`. -/
lemma subMapX_eq_fifSubMap (k : Fin n) (x : ℝ) :
    D.subMapX k x = fifSubMap D.x k x := by
  have hx : D.x (Fin.last n) - D.x 0 ≠ 0 := D.sub_x_ne_zero
  dsimp [subMapX]
  rw [D.ak_def, D.bk_def, D.a_def, D.b_def, fifSubMap_apply, fifShiftCoeff_apply,
    fifScaleCoeff_apply]
  field_simp [hx]
  ring

/-- `D.subInvMapX k` agrees with `Dynamics.fifSubInvMap D.x k`. -/
lemma subInvMapX_eq_fifSubInvMap (k : Fin n) (x : ℝ) :
    D.subInvMapX k x = fifSubInvMap D.x k x := by
  have hx : D.x (Fin.last n) - D.x 0 ≠ 0 := D.sub_x_ne_zero
  have hak : D.x k.succ - D.x k.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)).ne'
  dsimp [subInvMapX]
  rw [D.ak_def, D.bk_def, D.a_def, D.b_def, fifSubInvMap_apply, fifScaleCoeff_apply]
  field_simp [hx, hak]
  ring

/-- `D.subMapY l` agrees with `Dynamics.fifSubMap D.y l`. -/
lemma subMapY_eq_fifSubMap (l : Fin m) (y : ℝ) :
    D.subMapY l y = fifSubMap D.y l y := by
  have hy : D.y (Fin.last m) - D.y 0 ≠ 0 := D.sub_y_ne_zero
  dsimp [subMapY]
  rw [D.cl_def, D.dl_def, D.c_def, D.d_def, fifSubMap_apply, fifShiftCoeff_apply,
    fifScaleCoeff_apply]
  field_simp [hy]
  ring

/-- `D.subInvMapY l` agrees with `Dynamics.fifSubInvMap D.y l`. -/
lemma subInvMapY_eq_fifSubInvMap (l : Fin m) (y : ℝ) :
    D.subInvMapY l y = fifSubInvMap D.y l y := by
  have hy : D.y (Fin.last m) - D.y 0 ≠ 0 := D.sub_y_ne_zero
  have hcl : D.y l.succ - D.y l.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)).ne'
  dsimp [subInvMapY]
  rw [D.cl_def, D.dl_def, D.c_def, D.d_def, fifSubInvMap_apply, fifScaleCoeff_apply]
  field_simp [hy, hcl]
  ring

@[simp]
lemma subInvMapX_subMapX (k : Fin n) (x : ℝ) :
    D.subInvMapX k (D.subMapX k x) = x := by
  rw [subInvMapX_eq_fifSubInvMap, subMapX_eq_fifSubMap]
  exact fifSubInvMap_fifSubMap D.strictMono_x k x

@[simp]
lemma subMapX_subInvMapX (k : Fin n) (x : ℝ) :
    D.subMapX k (D.subInvMapX k x) = x := by
  rw [subMapX_eq_fifSubMap, subInvMapX_eq_fifSubInvMap]
  exact fifSubMap_fifSubInvMap D.strictMono_x k x

@[simp]
lemma subInvMapY_subMapY (l : Fin m) (y : ℝ) :
    D.subInvMapY l (D.subMapY l y) = y := by
  rw [subInvMapY_eq_fifSubInvMap, subMapY_eq_fifSubMap]
  exact fifSubInvMap_fifSubMap D.strictMono_y l y

@[simp]
lemma subMapY_subInvMapY (l : Fin m) (y : ℝ) :
    D.subMapY l (D.subInvMapY l y) = y := by
  rw [subMapY_eq_fifSubMap, subInvMapY_eq_fifSubInvMap]
  exact fifSubMap_fifSubInvMap D.strictMono_y l y

@[simp]
lemma subInvMapX_castSucc (k : Fin n) :
    D.subInvMapX k (D.x k.castSucc) = D.a := by
  rw [subInvMapX_eq_fifSubInvMap, fifSubInvMap_castSucc, D.a_def]

@[simp]
lemma subInvMapX_succ (k : Fin n) :
    D.subInvMapX k (D.x k.succ) = D.b := by
  rw [subInvMapX_eq_fifSubInvMap, fifSubInvMap_succ D.strictMono_x, D.b_def]

@[simp]
lemma subInvMapY_castSucc (l : Fin m) :
    D.subInvMapY l (D.y l.castSucc) = D.c := by
  rw [subInvMapY_eq_fifSubInvMap, fifSubInvMap_castSucc, D.c_def]

@[simp]
lemma subInvMapY_succ (l : Fin m) :
    D.subInvMapY l (D.y l.succ) = D.d := by
  rw [subInvMapY_eq_fifSubInvMap, fifSubInvMap_succ D.strictMono_y, D.d_def]

@[simp]
lemma subInvMap_subMap (idx : Fin n × Fin m) (u : ℝ × ℝ) :
    D.subInvMap idx (D.subMap idx u) = u :=
  Prod.ext (D.subInvMapX_subMapX idx.1 u.1) (D.subInvMapY_subMapY idx.2 u.2)

/-- Image of $I \times J$ under `D.subMap (k, l)` is the grid cell
$[x_{k-1}, x_k] \times [y_{l-1}, y_l]$. -/
lemma image_subMap_domainRect (idx : Fin n × Fin m) :
    D.subMap idx '' D.domainRect =
      Icc (D.x idx.1.castSucc) (D.x idx.1.succ) ×ˢ
        Icc (D.y idx.2.castSucc) (D.y idx.2.succ) := by
  have hEq : D.subMap idx = Prod.map (fifSubMap D.x idx.1) (fifSubMap D.y idx.2) := by
    ext ⟨x, y⟩ <;> simp [subMap, subMapX_eq_fifSubMap, subMapY_eq_fifSubMap]
  rw [hEq, D.domainRect_def, D.intervalI_def, D.intervalJ_def, prodMap_image_prod,
    D.a_def, D.b_def, D.c_def, D.d_def,
    image_fifSubMap_Icc D.strictMono_x idx.1, image_fifSubMap_Icc D.strictMono_y idx.2]

/-- The grid cells $[x_{k-1}, x_k] \times [y_{l-1}, y_l]$ cover $I \times J$. -/
lemma iUnion_image_subMap_domainRect :
    (⋃ idx : Fin n × Fin m, D.subMap idx '' D.domainRect) = D.domainRect := by
  have : NeZero n := ⟨by have := D.hn; omega⟩
  have : NeZero m := ⟨by have := D.hm; omega⟩
  ext ⟨x, y⟩
  simp only [mem_iUnion, D.image_subMap_domainRect, Prod.exists, mem_prod]
  simp_rw [exists_and_left, exists_and_right, ← mem_iUnion,
    iUnion_Icc_eq_Icc D.strictMono_x.monotone,
    iUnion_Icc_eq_Icc D.strictMono_y.monotone, D.domainRect_def, mem_prod, D.intervalI_def,
    D.intervalJ_def, D.a_def, D.b_def, D.c_def, D.d_def]

/-- If $(x, y) \in [x_{k-1}, x_k] \times [y_{l-1}, y_l]$, then its inverse image under
`D.subInvMap (k, l)` lies in $I \times J$. -/
lemma subInvMap_mem_domainRect {idx : Fin n × Fin m} {u : ℝ × ℝ}
    (hu : u ∈ Icc (D.x idx.1.castSucc) (D.x idx.1.succ) ×ˢ
      Icc (D.y idx.2.castSucc) (D.y idx.2.succ)) :
    D.subInvMap idx u ∈ D.domainRect := by
  rw [← D.image_subMap_domainRect idx] at hu
  rcases hu with ⟨w, hw, rfl⟩
  simpa using hw

/-- `D.branchMap k l` coincides with `Dynamics.spatialRBMap D.subMap D.vertScale D.verticalPerturb
(k, l)`. -/
lemma branchMap_eq_spatialRBMap (k : Fin n) (l : Fin m) (v : ℝ × ℝ × ℝ) :
    D.branchMap k l v =
      spatialRBMap D.subMap D.vertScale D.verticalPerturb (k, l) v := by
  rcases v with ⟨x, y, z⟩
  rw [D.branchMap_apply, spatialRBMap_apply]
  dsimp [subMap, subMapX, subMapY, vertScale, verticalPerturb]
  ext <;> ring

/-- The outer boundary $\partial(I \times J)$ of the rectangle $I \times J = [a, b] \times [c, d]$.
-/
def boundaryRect : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | u ∈ D.domainRect ∧ (u.1 = D.a ∨ u.1 = D.b ∨ u.2 = D.c ∨ u.2 = D.d)}

/-- Global bilinear interpolant of the four corner values $z_{0, 0}, z_{n, 0}, z_{0, m}, z_{n, m}$
over $[a, b] \times [c, d]$. -/
noncomputable def bilinearCornerInterp (u : ℝ × ℝ) : ℝ :=
  ((D.b - u.1) * (D.d - u.2) * D.z 0 0 +
    (u.1 - D.a) * (D.d - u.2) * D.z (Fin.last n) 0 +
    (D.b - u.1) * (u.2 - D.c) * D.z 0 (Fin.last m) +
    (u.1 - D.a) * (u.2 - D.c) * D.z (Fin.last n) (Fin.last m)) /
  ((D.b - D.a) * (D.d - D.c))

/-- Linear interpolant along the vertical grid segment $\{x_K\} \times [y_{l-1}, y_l]$. -/
noncomputable def vertEdgeInterp (K : Fin (n + 1)) (l : Fin m) (y : ℝ) : ℝ :=
  ((D.y l.succ - y) * D.z K l.castSucc + (y - D.y l.castSucc) * D.z K l.succ) /
    (D.y l.succ - D.y l.castSucc)

/-- Linear interpolant along the horizontal grid segment $[x_{k-1}, x_k] \times \{y_L\}$. -/
noncomputable def horizEdgeInterp (k : Fin n) (L : Fin (m + 1)) (x : ℝ) : ℝ :=
  ((D.x k.succ - x) * D.z k.castSucc L + (x - D.x k.castSucc) * D.z k.succ L) /
    (D.x k.succ - D.x k.castSucc)

@[simp]
lemma vertEdgeInterp_castSucc (K : Fin (n + 1)) (l : Fin m) :
    D.vertEdgeInterp K l (D.y l.castSucc) = D.z K l.castSucc := by
  have hy : D.y l.succ - D.y l.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)).ne'
  dsimp [vertEdgeInterp]
  field_simp [hy]
  ring

@[simp]
lemma vertEdgeInterp_succ (K : Fin (n + 1)) (l : Fin m) :
    D.vertEdgeInterp K l (D.y l.succ) = D.z K l.succ := by
  have hy : D.y l.succ - D.y l.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)).ne'
  dsimp [vertEdgeInterp]
  field_simp [hy]
  ring

@[simp]
lemma horizEdgeInterp_castSucc (k : Fin n) (L : Fin (m + 1)) :
    D.horizEdgeInterp k L (D.x k.castSucc) = D.z k.castSucc L := by
  have hx : D.x k.succ - D.x k.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)).ne'
  dsimp [horizEdgeInterp]
  field_simp [hx]
  ring

@[simp]
lemma horizEdgeInterp_succ (k : Fin n) (L : Fin (m + 1)) :
    D.horizEdgeInterp k L (D.x k.succ) = D.z k.succ L := by
  have hx : D.x k.succ - D.x k.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)).ne'
  dsimp [horizEdgeInterp]
  field_simp [hx]
  ring

/-- Along the left edge $x = x_{k-1}$ of cell $(k, l)$, the Read–Bajraktarević branch of any
function matching `D.bilinearCornerInterp` on `D.boundaryRect` equals
`D.vertEdgeInterp k.castSucc l y`. -/
lemma rbBranch_left_edge {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ D.boundaryRect, f p = D.bilinearCornerInterp p)
    (k : Fin n) (l : Fin m) {y : ℝ} (hy : y ∈ Icc (D.y l.castSucc) (D.y l.succ)) :
    rbBranch (D.subInvMap (k, l)) (D.vertScale (k, l)) (D.verticalPerturb (k, l))
        f (D.x k.castSucc, y) =
      D.vertEdgeInterp k.castSucc l y := by
  have hmem : D.subInvMap (k, l) (D.x k.castSucc, y) ∈ D.boundaryRect := by
    refine ⟨D.subInvMap_mem_domainRect ⟨⟨le_rfl, (D.strictMono_x Fin.castSucc_lt_succ).le⟩, hy⟩,
      Or.inl ?_⟩
    simp [subInvMap]
  rw [rbBranch_apply, rbVerticalMap_apply, hf _ hmem]
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy_tot : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hy_sub : D.y l.succ - D.y l.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)).ne'
  simp only [subInvMap, subInvMapX_castSucc, vertScale, smul_eq_mul, bilinearCornerInterp,
    verticalPerturb, D.ekl_def, D.fkl_def, D.alphakl_def, D.betakl_def, D.pkl_def, D.qkl_def,
    D.rkl_def, D.tkl_def, subInvMapY, D.cl_def, D.dl_def, vertEdgeInterp]
  field_simp [hx, hy_tot, hy_sub]
  ring

/-- Along the right edge $x = x_k$ of cell $(k, l)$, the Read–Bajraktarević branch of any function
matching `D.bilinearCornerInterp` on `D.boundaryRect` equals `D.vertEdgeInterp k.succ l y`. -/
lemma rbBranch_right_edge {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ D.boundaryRect, f p = D.bilinearCornerInterp p)
    (k : Fin n) (l : Fin m) {y : ℝ} (hy : y ∈ Icc (D.y l.castSucc) (D.y l.succ)) :
    rbBranch (D.subInvMap (k, l)) (D.vertScale (k, l)) (D.verticalPerturb (k, l))
        f (D.x k.succ, y) =
      D.vertEdgeInterp k.succ l y := by
  have hmem : D.subInvMap (k, l) (D.x k.succ, y) ∈ D.boundaryRect := by
    refine ⟨D.subInvMap_mem_domainRect ⟨⟨(D.strictMono_x Fin.castSucc_lt_succ).le, le_rfl⟩, hy⟩,
      Or.inr (Or.inl ?_)⟩
    simp [subInvMap]
  rw [rbBranch_apply, rbVerticalMap_apply, hf _ hmem]
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy_tot : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hy_sub : D.y l.succ - D.y l.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)).ne'
  simp only [subInvMap, subInvMapX_succ, vertScale, smul_eq_mul, bilinearCornerInterp,
    verticalPerturb, D.ekl_def, D.fkl_def, D.alphakl_def, D.betakl_def, D.pkl_def, D.qkl_def,
    D.rkl_def, D.tkl_def, subInvMapY, D.cl_def, D.dl_def, vertEdgeInterp]
  field_simp [hx, hy_tot, hy_sub]
  ring

/-- Along the bottom edge $y = y_{l-1}$ of cell $(k, l)$, the Read–Bajraktarević branch of any
function matching `D.bilinearCornerInterp` on `D.boundaryRect` equals
`D.horizEdgeInterp k l.castSucc x`. -/
lemma rbBranch_bottom_edge {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ D.boundaryRect, f p = D.bilinearCornerInterp p)
    (k : Fin n) (l : Fin m) {x : ℝ} (hx_mem : x ∈ Icc (D.x k.castSucc) (D.x k.succ)) :
    rbBranch (D.subInvMap (k, l)) (D.vertScale (k, l)) (D.verticalPerturb (k, l))
        f (x, D.y l.castSucc) =
      D.horizEdgeInterp k l.castSucc x := by
  have hmem : D.subInvMap (k, l) (x, D.y l.castSucc) ∈ D.boundaryRect := by
    refine ⟨D.subInvMap_mem_domainRect ⟨hx_mem, ⟨le_rfl, (D.strictMono_y Fin.castSucc_lt_succ).le⟩⟩,
      Or.inr (Or.inr (Or.inl ?_))⟩
    simp [subInvMap]
  rw [rbBranch_apply, rbVerticalMap_apply, hf _ hmem]
  have hx_tot : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hx_sub : D.x k.succ - D.x k.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)).ne'
  simp only [subInvMap, subInvMapY_castSucc, vertScale, smul_eq_mul, bilinearCornerInterp,
    verticalPerturb, D.ekl_def, D.fkl_def, D.alphakl_def, D.betakl_def, D.pkl_def, D.qkl_def,
    D.rkl_def, D.tkl_def, subInvMapX, D.ak_def, D.bk_def, horizEdgeInterp]
  field_simp [hx_tot, hy, hx_sub]
  ring

/-- Along the top edge $y = y_l$ of cell $(k, l)$, the Read–Bajraktarević branch of any function
matching `D.bilinearCornerInterp` on `D.boundaryRect` equals `D.horizEdgeInterp k l.succ x`. -/
lemma rbBranch_top_edge {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ D.boundaryRect, f p = D.bilinearCornerInterp p)
    (k : Fin n) (l : Fin m) {x : ℝ} (hx_mem : x ∈ Icc (D.x k.castSucc) (D.x k.succ)) :
    rbBranch (D.subInvMap (k, l)) (D.vertScale (k, l)) (D.verticalPerturb (k, l))
        f (x, D.y l.succ) =
      D.horizEdgeInterp k l.succ x := by
  have hmem : D.subInvMap (k, l) (x, D.y l.succ) ∈ D.boundaryRect := by
    refine ⟨D.subInvMap_mem_domainRect ⟨hx_mem, ⟨(D.strictMono_y Fin.castSucc_lt_succ).le, le_rfl⟩⟩,
      Or.inr (Or.inr (Or.inr ?_))⟩
    simp [subInvMap]
  rw [rbBranch_apply, rbVerticalMap_apply, hf _ hmem]
  have hx_tot : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hx_sub : D.x k.succ - D.x k.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)).ne'
  simp only [subInvMap, subInvMapY_succ, vertScale, smul_eq_mul, bilinearCornerInterp,
    verticalPerturb, D.ekl_def, D.fkl_def, D.alphakl_def, D.betakl_def, D.pkl_def, D.qkl_def,
    D.rkl_def, D.tkl_def, subInvMapX, D.ak_def, D.bk_def, horizEdgeInterp]
  field_simp [hx_tot, hy, hx_sub]
  ring

/-- On the outer left boundary $x = x_0 = a$, `D.vertEdgeInterp 0 l y` agrees with
`D.bilinearCornerInterp (D.a, y)` by the left-edge collinearity condition $(\ast)$. -/
lemma vertEdgeInterp_zero_eq_bilinearCornerInterp (l : Fin m) (y : ℝ) :
    D.vertEdgeInterp 0 l y = D.bilinearCornerInterp (D.a, y) := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy_tot : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hy_sub : D.y l.succ - D.y l.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)).ne'
  have hcol1 := D.collinear_left_mul_eq l.castSucc
  have hcol2 := D.collinear_left_mul_eq l.succ
  dsimp [vertEdgeInterp, bilinearCornerInterp]
  simp only [D.a_def, D.b_def, D.c_def, D.d_def] at hx hy_tot ⊢
  rw [div_eq_div_iff hy_sub (mul_ne_zero hx hy_tot)]
  linear_combination -(D.x (Fin.last n) - D.x 0) * ((D.y l.succ - y) * hcol1 +
    (y - D.y l.castSucc) * hcol2)

/-- On the outer right boundary $x = x_n = b$, `D.vertEdgeInterp (Fin.last n) l y` agrees with
`D.bilinearCornerInterp (D.b, y)` by the right-edge collinearity condition $(\ast)$. -/
lemma vertEdgeInterp_last_eq_bilinearCornerInterp (l : Fin m) (y : ℝ) :
    D.vertEdgeInterp (Fin.last n) l y = D.bilinearCornerInterp (D.b, y) := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy_tot : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hy_sub : D.y l.succ - D.y l.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)).ne'
  have hcol1 := D.collinear_right_mul_eq l.castSucc
  have hcol2 := D.collinear_right_mul_eq l.succ
  dsimp [vertEdgeInterp, bilinearCornerInterp]
  simp only [D.a_def, D.b_def, D.c_def, D.d_def] at hx hy_tot ⊢
  rw [div_eq_div_iff hy_sub (mul_ne_zero hx hy_tot)]
  linear_combination -(D.x (Fin.last n) - D.x 0) * ((D.y l.succ - y) * hcol1 +
    (y - D.y l.castSucc) * hcol2)

/-- On the outer bottom boundary $y = y_0 = c$, `D.horizEdgeInterp k 0 x` agrees with
`D.bilinearCornerInterp (x, D.c)` by the bottom-edge collinearity condition $(\ast)$. -/
lemma horizEdgeInterp_zero_eq_bilinearCornerInterp (k : Fin n) (x : ℝ) :
    D.horizEdgeInterp k 0 x = D.bilinearCornerInterp (x, D.c) := by
  have hx_tot : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hx_sub : D.x k.succ - D.x k.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)).ne'
  have hcol1 := D.collinear_bottom_mul_eq k.castSucc
  have hcol2 := D.collinear_bottom_mul_eq k.succ
  dsimp [horizEdgeInterp, bilinearCornerInterp]
  simp only [D.a_def, D.b_def, D.c_def, D.d_def] at hx_tot hy ⊢
  rw [div_eq_div_iff hx_sub (mul_ne_zero hx_tot hy)]
  linear_combination -(D.y (Fin.last m) - D.y 0) * ((D.x k.succ - x) * hcol1 +
    (x - D.x k.castSucc) * hcol2)

/-- On the outer top boundary $y = y_m = d$, `D.horizEdgeInterp k (Fin.last m) x` agrees with
`D.bilinearCornerInterp (x, D.d)` by the top-edge collinearity condition $(\ast)$. -/
lemma horizEdgeInterp_last_eq_bilinearCornerInterp (k : Fin n) (x : ℝ) :
    D.horizEdgeInterp k (Fin.last m) x = D.bilinearCornerInterp (x, D.d) := by
  have hx_tot : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  have hx_sub : D.x k.succ - D.x k.castSucc ≠ 0 :=
    (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)).ne'
  have hcol1 := D.collinear_top_mul_eq k.castSucc
  have hcol2 := D.collinear_top_mul_eq k.succ
  dsimp [horizEdgeInterp, bilinearCornerInterp]
  simp only [D.a_def, D.b_def, D.c_def, D.d_def] at hx_tot hy ⊢
  rw [div_eq_div_iff hx_sub (mul_ne_zero hx_tot hy)]
  linear_combination -(D.y (Fin.last m) - D.y 0) * ((D.x k.succ - x) * hcol1 +
    (x - D.x k.castSucc) * hcol2)

private lemma x_overlap_index_eq {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) {x : ℝ}
    (hx₁ : x ∈ Icc (D.x k₁.castSucc) (D.x k₁.succ))
    (hx₂ : x ∈ Icc (D.x k₂.castSucc) (D.x k₂.succ)) :
    ∃ K : Fin (n + 1), x = D.x K ∧
      ((K = k₁.succ ∧ K = k₂.castSucc) ∨ (K = k₁.castSucc ∧ K = k₂.succ)) := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle : D.x k₁.succ ≤ D.x k₂.castSucc := D.strictMono_x.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hlt
    have hx_eq1 : x = D.x k₁.succ := le_antisymm hx₁.2 (hle.trans hx₂.1)
    have hx_eq2 : x = D.x k₂.castSucc := le_antisymm (hx₁.2.trans hle) hx₂.1
    exact ⟨k₁.succ, hx_eq1, Or.inl ⟨rfl, D.strictMono_x.injective (hx_eq1.symm.trans hx_eq2)⟩⟩
  · exact absurd rfl hne
  · have hle : D.x k₂.succ ≤ D.x k₁.castSucc := D.strictMono_x.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hgt
    have hx_eq2 : x = D.x k₂.succ := le_antisymm hx₂.2 (hle.trans hx₁.1)
    have hx_eq1 : x = D.x k₁.castSucc := le_antisymm (hx₂.2.trans hle) hx₁.1
    exact ⟨k₁.castSucc, hx_eq1, Or.inr ⟨rfl, D.strictMono_x.injective (hx_eq1.symm.trans hx_eq2)⟩⟩

private lemma y_overlap_index_eq {l₁ l₂ : Fin m} (hne : l₁ ≠ l₂) {y : ℝ}
    (hy₁ : y ∈ Icc (D.y l₁.castSucc) (D.y l₁.succ))
    (hy₂ : y ∈ Icc (D.y l₂.castSucc) (D.y l₂.succ)) :
    ∃ L : Fin (m + 1), y = D.y L ∧
      ((L = l₁.succ ∧ L = l₂.castSucc) ∨ (L = l₁.castSucc ∧ L = l₂.succ)) := by
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · have hle : D.y l₁.succ ≤ D.y l₂.castSucc := D.strictMono_y.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hlt
    have hy_eq1 : y = D.y l₁.succ := le_antisymm hy₁.2 (hle.trans hy₂.1)
    have hy_eq2 : y = D.y l₂.castSucc := le_antisymm (hy₁.2.trans hle) hy₂.1
    exact ⟨l₁.succ, hy_eq1, Or.inl ⟨rfl, D.strictMono_y.injective (hy_eq1.symm.trans hy_eq2)⟩⟩
  · exact absurd rfl hne
  · have hle : D.y l₂.succ ≤ D.y l₁.castSucc := D.strictMono_y.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hgt
    have hy_eq2 : y = D.y l₂.succ := le_antisymm hy₂.2 (hle.trans hy₁.1)
    have hy_eq1 : y = D.y l₁.castSucc := le_antisymm (hy₂.2.trans hle) hy₁.1
    exact ⟨l₁.castSucc, hy_eq1, Or.inr ⟨rfl, D.strictMono_y.injective (hy_eq1.symm.trans hy_eq2)⟩⟩

private lemma rbBranch_at_vertical_line {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ D.boundaryRect, f p = D.bilinearCornerInterp p)
    (k : Fin n) (l : Fin m) {K : Fin (n + 1)} (hK : K = k.castSucc ∨ K = k.succ)
    {y : ℝ} (hy : y ∈ Icc (D.y l.castSucc) (D.y l.succ)) :
    rbBranch (D.subInvMap (k, l)) (D.vertScale (k, l)) (D.verticalPerturb (k, l))
        f (D.x K, y) =
      D.vertEdgeInterp K l y := by
  rcases hK with rfl | rfl
  · exact D.rbBranch_left_edge hf k l hy
  · exact D.rbBranch_right_edge hf k l hy

private lemma rbBranch_at_horizontal_line {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ D.boundaryRect, f p = D.bilinearCornerInterp p)
    (k : Fin n) (l : Fin m) {L : Fin (m + 1)} (hL : L = l.castSucc ∨ L = l.succ)
    {x : ℝ} (hx : x ∈ Icc (D.x k.castSucc) (D.x k.succ)) :
    rbBranch (D.subInvMap (k, l)) (D.vertScale (k, l)) (D.verticalPerturb (k, l))
        f (x, D.y L) =
      D.horizEdgeInterp k L x := by
  rcases hL with rfl | rfl
  · exact D.rbBranch_bottom_edge hf k l hx
  · exact D.rbBranch_top_edge hf k l hx

private lemma vertEdgeInterp_at_node (K : Fin (n + 1)) (l : Fin m) {L : Fin (m + 1)}
    (hL : L = l.castSucc ∨ L = l.succ) :
    D.vertEdgeInterp K l (D.y L) = D.z K L := by
  rcases hL with rfl | rfl
  · exact D.vertEdgeInterp_castSucc K l
  · exact D.vertEdgeInterp_succ K l

/-- **Dalla Proposition 2.2 (Read–Bajraktarević compatibility, Section 4, lines 357–365)**:
Under the collinearity condition $(\ast)$, the bivariate grid interpolation scheme satisfies
`Dynamics.IsRBCompatible` on $I \times J$. -/
theorem isRBCompatible :
    IsRBCompatible D.domainRect D.subMap D.subInvMap D.boundaryRect
      D.bilinearCornerInterp D.vertScale D.verticalPerturb := by
  rw [isRBCompatible_iff]
  refine ⟨⟨(D.a, D.c), ⟨le_rfl, D.a_lt_b.le⟩, ⟨le_rfl, D.c_lt_d.le⟩⟩,
    isCompact_Icc.prod isCompact_Icc, fun _ hp ↦ hp.1,
    ⟨D.bilinearCornerInterp, by unfold bilinearCornerInterp; fun_prop, fun _ _ ↦ rfl⟩,
    D.iUnion_image_subMap_domainRect,
    fun idx ↦ by unfold subMap subMapX subMapY; fun_prop,
    fun idx ↦ by unfold subInvMap subInvMapX subInvMapY; fun_prop,
    fun idx u _ ↦ D.subInvMap_subMap idx u,
    fun idx ↦ by unfold verticalPerturb; fun_prop, ?_, ?_⟩
  · rintro f hf ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ ⟨x, y⟩ h₁ h₂
    rw [D.image_subMap_domainRect] at h₁ h₂
    rcases h₁ with ⟨hx₁, hy₁⟩
    rcases h₂ with ⟨hx₂, hy₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hl : l₁ = l₂
      · subst hl; rfl
      · obtain ⟨L, rfl, (⟨hL₁, hL₂⟩ | ⟨hL₁, hL₂⟩)⟩ := D.y_overlap_index_eq hl hy₁ hy₂
        · rw [D.rbBranch_at_horizontal_line hf k₁ l₁ (Or.inr hL₁) hx₁,
            D.rbBranch_at_horizontal_line hf k₁ l₂ (Or.inl hL₂) hx₂]
        · rw [D.rbBranch_at_horizontal_line hf k₁ l₁ (Or.inl hL₁) hx₁,
            D.rbBranch_at_horizontal_line hf k₁ l₂ (Or.inr hL₂) hx₂]
    · obtain ⟨K, rfl, hK⟩ := D.x_overlap_index_eq hk hx₁ hx₂
      have hK₁ : K = k₁.castSucc ∨ K = k₁.succ := by
        rcases hK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inr h1; exact Or.inl h1]
      have hK₂ : K = k₂.castSucc ∨ K = k₂.succ := by
        rcases hK with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inl h2; exact Or.inr h2]
      by_cases hl : l₁ = l₂
      · subst hl
        rw [D.rbBranch_at_vertical_line hf k₁ l₁ hK₁ hy₁,
          D.rbBranch_at_vertical_line hf k₂ l₁ hK₂ hy₂]
      · obtain ⟨L, rfl, hL⟩ := D.y_overlap_index_eq hl hy₁ hy₂
        have hL₁ : L = l₁.castSucc ∨ L = l₁.succ := by
          rcases hL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inr h1; exact Or.inl h1]
        have hL₂ : L = l₂.castSucc ∨ L = l₂.succ := by
          rcases hL with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inl h2; exact Or.inr h2]
        rw [D.rbBranch_at_vertical_line hf k₁ l₁ hK₁ hy₁,
          D.rbBranch_at_vertical_line hf k₂ l₂ hK₂ hy₂,
          D.vertEdgeInterp_at_node K l₁ hL₁, D.vertEdgeInterp_at_node K l₂ hL₂]
  · rintro f hf ⟨k, l⟩ ⟨x, y⟩ ⟨_, hbd⟩ hsub
    rw [D.image_subMap_domainRect] at hsub
    rcases hsub with ⟨hx, hy⟩
    rcases hbd with rfl | rfl | rfl | rfl
    · have hk0 : D.x k.castSucc = D.x 0 :=
        le_antisymm hx.1 (D.strictMono_x.monotone (Fin.zero_le _))
      have hk_idx : k.castSucc = 0 := D.strictMono_x.injective hk0
      change rbBranch _ _ _ f (D.x 0, y) = D.bilinearCornerInterp (D.a, y)
      rw [D.rbBranch_at_vertical_line hf k l (Or.inl hk_idx.symm) hy,
        D.vertEdgeInterp_zero_eq_bilinearCornerInterp]
    · have hkn : D.x k.succ = D.x (Fin.last n) :=
        le_antisymm (D.strictMono_x.monotone (Fin.le_last _)) hx.2
      have hk_idx : k.succ = Fin.last n := D.strictMono_x.injective hkn
      change rbBranch _ _ _ f (D.x (Fin.last n), y) = D.bilinearCornerInterp (D.b, y)
      rw [D.rbBranch_at_vertical_line hf k l (Or.inr hk_idx.symm) hy,
        D.vertEdgeInterp_last_eq_bilinearCornerInterp]
    · have hl0 : D.y l.castSucc = D.y 0 :=
        le_antisymm hy.1 (D.strictMono_y.monotone (Fin.zero_le _))
      have hl_idx : l.castSucc = 0 := D.strictMono_y.injective hl0
      change rbBranch _ _ _ f (x, D.y 0) = D.bilinearCornerInterp (x, D.c)
      rw [D.rbBranch_at_horizontal_line hf k l (Or.inl hl_idx.symm) hx,
        D.horizEdgeInterp_zero_eq_bilinearCornerInterp]
    · have hlm : D.y l.succ = D.y (Fin.last m) :=
        le_antisymm (D.strictMono_y.monotone (Fin.le_last _)) hy.2
      have hl_idx : l.succ = Fin.last m := D.strictMono_y.injective hlm
      change rbBranch _ _ _ f (x, D.y (Fin.last m)) = D.bilinearCornerInterp (x, D.d)
      rw [D.rbBranch_at_horizontal_line hf k l (Or.inr hl_idx.symm) hx,
        D.horizEdgeInterp_last_eq_bilinearCornerInterp]

/-- Vertical contractivity $|g_{k, l}| < 1$ of `D.vertScale`. -/
theorem isRBVerticallyContractive :
    IsRBVerticallyContractive D.vertScale := by
  rintro ⟨k, l⟩
  dsimp [vertScale]
  rw [abs_of_pos (D.g_pos k l)]
  exact D.g_lt_one k l

/-- **Dalla Proposition 2.2 (interpolating surface function $f : I \times J \to \mathbb{R}$,
Section 4, line 357)**: The fractal interpolation function on $I \times J$ associated with
$\mathcal{D}$. -/
noncomputable def interpSurface : ℝ × ℝ → ℝ :=
  D.isRBCompatible.fif D.isRBVerticallyContractive

/-- Continuity of `D.interpSurface` on $I \times J$ (Section 4, line 357). -/
theorem continuousOn_interpSurface :
    ContinuousOn D.interpSurface D.domainRect :=
  D.isRBCompatible.continuousOn_fif D.isRBVerticallyContractive

/-- Functional equation of `D.interpSurface` on each grid cell $(k, l)$. -/
theorem interpSurface_subMap_eq (k : Fin n) (l : Fin m) {u : ℝ × ℝ} (hu : u ∈ D.domainRect) :
    D.interpSurface (D.subMap (k, l) u) =
      D.g k l * D.interpSurface u + D.verticalPerturb (k, l) u := by
  simpa only [interpSurface, vertScale, smul_eq_mul] using
    D.isRBCompatible.fif_domainMap_eq D.isRBVerticallyContractive (k, l) hu

/-- **Dalla Proposition 2.2 (Property 1: Grid Interpolation, Section 4, lines 359–360)**:
$f(x_k, y_l) = z_{k, l}$ for all $k \in \{0, 1, \dots, n\}$ and $l \in \{0, 1, \dots, m\}$. -/
@[simp]
theorem interpSurface_node (K : Fin (n + 1)) (L : Fin (m + 1)) :
    D.interpSurface (D.x K, D.y L) = D.z K L := by
  have hK : ∃ k : Fin n, K = k.castSucc ∨ K = k.succ := by
    refine K.lastCases ?_ (fun k ↦ ⟨k, Or.inl rfl⟩)
    let kLast : Fin n := ⟨n - 1, by have := D.hn; omega⟩
    refine ⟨kLast, Or.inr ?_⟩
    ext; dsimp [kLast]; have := D.hn; omega
  have hL : ∃ l : Fin m, L = l.castSucc ∨ L = l.succ := by
    refine L.lastCases ?_ (fun l ↦ ⟨l, Or.inl rfl⟩)
    let lLast : Fin m := ⟨m - 1, by have := D.hm; omega⟩
    refine ⟨lLast, Or.inr ?_⟩
    ext; dsimp [lLast]; have := D.hm; omega
  obtain ⟨k, hk⟩ := hK
  obtain ⟨l, hl⟩ := hL
  have hx_mem : D.x K ∈ Icc (D.x k.castSucc) (D.x k.succ) := by
    rcases hk with rfl | rfl
    · exact ⟨le_rfl, (D.strictMono_x Fin.castSucc_lt_succ).le⟩
    · exact ⟨(D.strictMono_x Fin.castSucc_lt_succ).le, le_rfl⟩
  have hy_mem : D.y L ∈ Icc (D.y l.castSucc) (D.y l.succ) := by
    rcases hl with rfl | rfl
    · exact ⟨le_rfl, (D.strictMono_y Fin.castSucc_lt_succ).le⟩
    · exact ⟨(D.strictMono_y Fin.castSucc_lt_succ).le, le_rfl⟩
  have hsub : (D.x K, D.y L) ∈ D.subMap (k, l) '' D.domainRect := by
    rw [D.image_subMap_domainRect]
    exact ⟨hx_mem, hy_mem⟩
  change D.isRBCompatible.fif D.isRBVerticallyContractive (D.x K, D.y L) = D.z K L
  rw [D.isRBCompatible.fif_eq_on_subdomain D.isRBVerticallyContractive (k, l) hsub]
  change rbBranch (D.subInvMap (k, l)) (D.vertScale (k, l)) (D.verticalPerturb (k, l))
      (D.isRBCompatible.fif D.isRBVerticallyContractive) (D.x K, D.y L) = D.z K L
  rw [D.rbBranch_at_vertical_line
      (fun _ hp ↦ D.isRBCompatible.fif_interp D.isRBVerticallyContractive hp) k l hk hy_mem,
    D.vertEdgeInterp_at_node K l hl]

/-- The graph $G_f = \{(x, y, f(x, y)) \mid (x, y) \in I \times J\} \subseteq \mathbb{R}^3$ of the
interpolating surface $f$ (Section 4, line 361). -/
noncomputable def surfaceGraph : Set (ℝ × ℝ × ℝ) :=
  D.isRBCompatible.spatialFIFGraph D.isRBVerticallyContractive

/-- Membership characterization for `D.surfaceGraph`: $p \in G_f \iff (p.1, p.2.1) \in I \times J$
and $p.2.2 = f(p.1, p.2.1)$. -/
@[simp]
lemma mem_surfaceGraph_iff {p : ℝ × ℝ × ℝ} :
    p ∈ D.surfaceGraph ↔ (p.1, p.2.1) ∈ D.domainRect ∧ D.interpSurface (p.1, p.2.1) = p.2.2 := by
  rcases p with ⟨x, y, z⟩
  simp only [surfaceGraph, IsRBCompatible.mem_spatialFIFGraph_iff, interpSurface, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl, rfl, rfl⟩
    exact ⟨huv, rfl⟩
  · rintro ⟨hxy, rfl⟩
    exact ⟨(x, y), hxy, rfl, rfl, rfl⟩

/-- Compactness of $G_f$ in $\mathbb{R}^3$. -/
theorem isCompact_surfaceGraph : IsCompact D.surfaceGraph :=
  D.isRBCompatible.isCompact_spatialFIFGraph D.isRBVerticallyContractive

/-- Nonemptiness of $G_f$. -/
theorem nonempty_surfaceGraph : D.surfaceGraph.Nonempty :=
  D.isRBCompatible.nonempty_spatialFIFGraph D.isRBVerticallyContractive

/-- $G_f$ is contained in the domain slab $I \times J \times \mathbb{R}$. -/
theorem surfaceGraph_subset_domainSlab : D.surfaceGraph ⊆ D.domainSlab := by
  rintro ⟨x, y, z⟩ hp
  exact (D.mem_surfaceGraph_iff.mp hp).1

/-- Every data point $(x_k, y_l, z_{k, l}) \in \mathcal{D}$ belongs to $G_f$. -/
theorem node_mem_surfaceGraph (K : Fin (n + 1)) (L : Fin (m + 1)) :
    (D.x K, D.y L, D.z K L) ∈ D.surfaceGraph := by
  rw [mem_surfaceGraph_iff]
  exact ⟨⟨⟨D.strictMono_x.monotone (Fin.zero_le K), D.strictMono_x.monotone (Fin.le_last K)⟩,
      ⟨D.strictMono_y.monotone (Fin.zero_le L), D.strictMono_y.monotone (Fin.le_last L)⟩⟩,
    D.interpSurface_node K L⟩

/-- Self-affinity of $G_f$ under the branch maps $F_{k, l}$:
$\bigcup_{k, l} F_{k, l}(G_f) = G_f$. -/
theorem iUnion_branchMap_surfaceGraph_eq :
    (⋃ idx : Fin n × Fin m, D.branchMap idx.1 idx.2 '' D.surfaceGraph) = D.surfaceGraph := by
  have hcongr (idx : Fin n × Fin m) :
      D.branchMap idx.1 idx.2 '' D.surfaceGraph =
        spatialRBMap D.subMap D.vertScale D.verticalPerturb idx '' D.surfaceGraph :=
    image_congr fun v _ ↦ D.branchMap_eq_spatialRBMap idx.1 idx.2 v
  simp_rw [hcongr]
  exact D.isRBCompatible.iUnion_spatialRBMap_spatialFIFGraph_eq D.isRBVerticallyContractive

/-! ## Complete Metric Slab $(I \times J \times \mathbb{R}, \rho)$ and Attractor $G_f =
\mathcal{A}_{\mathscr{S}}$ -/

instance instFactThetaPos : Fact (0 < D.theta) :=
  ⟨D.theta_pos⟩

/-- The domain slab $I \times J \times \mathbb{R}$ as a subset of `RhoSpace D.theta`
(Section 4, line 362). -/
def rhoSlabSet : Set (RhoSpace D.theta) :=
  {u : RhoSpace D.theta | u.toTriple ∈ D.domainSlab}

/-- The metric space $I \times J \times \mathbb{R}$ equipped with the metric $\rho$
(Section 4, line 362). -/
abbrev RhoSlab : Type :=
  ↥D.rhoSlabSet

lemma isClosed_rhoSlabSet : IsClosed D.rhoSlabSet := by
  have h1 : IsClosed D.intervalI := isClosed_Icc
  have h2 : IsClosed D.intervalJ := isClosed_Icc
  have hcont := (RhoSpace.lipschitzWith_toTriple D.theta).continuous
  exact (h1.preimage (continuous_fst.comp hcont)).inter
    (h2.preimage ((continuous_fst.comp continuous_snd).comp hcont))

instance instCompleteSpaceRhoSlab : CompleteSpace D.RhoSlab :=
  D.isClosed_rhoSlabSet.completeSpace_coe

instance instNonemptyRhoSlab : Nonempty D.RhoSlab :=
  ⟨⟨RhoSpace.ofTriple (D.fixedPoint D.finNZero D.finMZero),
    D.fixedPoint_mem_domainSlab D.finNZero D.finMZero⟩⟩

/-- The $(k, l)$-th branch map $F_{k, l} : I \times J \times \mathbb{R} \to I \times J \times
\mathbb{R}$ on the metric space `D.RhoSlab` (Section 4, lines 229 & 362). -/
noncomputable def slabBranchMap (idx : Fin n × Fin m) (u : D.RhoSlab) : D.RhoSlab :=
  ⟨RhoSpace.ofTriple (D.branchMap idx.1 idx.2 u.1.toTriple),
    D.branchMap_mem_domainSlab idx.1 idx.2 u.2⟩

/-- Fixed point $\gamma_{k, l}$ as an element of `D.RhoSlab`. -/
noncomputable def slabFixedPoint (idx : Fin n × Fin m) : D.RhoSlab :=
  ⟨RhoSpace.ofTriple (D.fixedPoint idx.1 idx.2), D.fixedPoint_mem_domainSlab idx.1 idx.2⟩

@[simp]
lemma toTriple_slabFixedPoint (idx : Fin n × Fin m) :
    (D.slabFixedPoint idx).1.toTriple = D.fixedPoint idx.1 idx.2 := by
  rfl

@[simp]
lemma slabBranchMap_slabFixedPoint (idx : Fin n × Fin m) :
    D.slabBranchMap idx (D.slabFixedPoint idx) = D.slabFixedPoint idx := by
  apply Subtype.ext
  apply RhoSpace.ext
  exact D.branchMap_fixedPoint idx.1 idx.2

/-- Contraction bound for `D.slabBranchMap` on `D.RhoSlab`:
$d_\rho(F_{k, l}(u), F_{k, l}(v)) \le C_{k, l}\, d_\rho(u, v)$ (Section 4, lines 341–352). -/
theorem dist_slabBranchMap_le (idx : Fin n × Fin m) (u v : D.RhoSlab) :
    dist (D.slabBranchMap idx u) (D.slabBranchMap idx v) ≤
      D.contractionConst idx.1 idx.2 * dist u v :=
  D.rhoDist_branchMap_le idx.1 idx.2 u.2 v.2

/-- The family $\mathscr{S} = ((I \times J \times \mathbb{R}, \rho), (F_{k, l}))$ is a hyperbolic
iterated function system on `D.RhoSlab` (Section 4, lines 352 & 362). -/
theorem isHyperbolicIFS_slabBranchMap :
    IsHyperbolicIFS D.slabBranchMap := by
  have : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  exact isHyperbolicIFS_of_contractions
    (fun idx ↦ D.contractionConst_nonneg idx.1 idx.2)
    (fun idx ↦ D.contractionConst_lt_one idx.1 idx.2)
    D.dist_slabBranchMap_le

/-- The attractor $\mathcal{A}_{\mathscr{S}}$ of the IFS
$\mathscr{S} = ((I \times J \times \mathbb{R}, \rho), (F_{k, l}))$ in
`NonemptyCompacts D.RhoSlab` (Section 4, line 361). -/
noncomputable def slabAttractor : NonemptyCompacts D.RhoSlab :=
  let _ : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  D.isHyperbolicIFS_slabBranchMap.attractor

/-- The compact graph $G_f$ lifted to `NonemptyCompacts D.RhoSlab`. -/
noncomputable def slabGraphCompacts : NonemptyCompacts D.RhoSlab where
  toCompacts :=
    ⟨{u : D.RhoSlab | u.1.toTriple ∈ D.surfaceGraph}, by
      let f : ℝ × ℝ × ℝ → D.RhoSlab := fun p ↦
        ⟨RhoSpace.ofTriple (min (max p.1 D.a) D.b, min (max p.2.1 D.c) D.d, p.2.2),
          ⟨le_min (le_max_right _ _) D.a_lt_b.le, min_le_right _ _⟩,
          ⟨le_min (le_max_right _ _) D.c_lt_d.le, min_le_right _ _⟩⟩
      have hf_cont : Continuous f := by
        refine Continuous.subtype_mk ?_ _
        exact (RhoSpace.lipschitzWith_ofTriple D.theta).continuous.comp (by fun_prop)
      have himg : f '' D.surfaceGraph = {u : D.RhoSlab | u.1.toTriple ∈ D.surfaceGraph} := by
        ext u
        simp only [mem_image]
        constructor
        · rintro ⟨p, hmem, rfl⟩
          rcases D.surfaceGraph_subset_domainSlab hmem with ⟨hx', hy'⟩
          change (min (max p.1 D.a) D.b, min (max p.2.1 D.c) D.d, p.2.2) ∈ D.surfaceGraph
          rw [max_eq_left hx'.1, min_eq_left hx'.2, max_eq_left hy'.1, min_eq_left hy'.2]
          exact hmem
        · intro hmem
          refine ⟨u.1.toTriple, hmem, ?_⟩
          rcases u with ⟨⟨⟨x, y, z⟩⟩, hx, hy⟩
          ext <;> simp [f, max_eq_left hx.1, min_eq_left hx.2,
            max_eq_left hy.1, min_eq_left hy.2]
      rw [← himg]
      exact D.isCompact_surfaceGraph.image hf_cont⟩
  nonempty' := by
    obtain ⟨p, hp⟩ := D.nonempty_surfaceGraph
    exact ⟨⟨RhoSpace.ofTriple p, D.surfaceGraph_subset_domainSlab hp⟩, hp⟩

/-- The lifted graph `D.slabGraphCompacts` coincides with the attractor $\mathcal{A}_{\mathscr{S}}$
(`D.slabAttractor`). -/
theorem slabAttractor_eq_slabGraphCompacts :
    D.slabAttractor = D.slabGraphCompacts := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  symm
  refine eq_attractor_of_iUnion_image_eq D.isHyperbolicIFS_slabBranchMap ?_
  ext ⟨⟨p⟩, hp_slab⟩
  simp only [slabGraphCompacts, Compacts.coe_mk, NonemptyCompacts.coe_mk, mem_iUnion, mem_image]
  constructor
  · rintro ⟨idx, ⟨⟨q⟩, hq_slab⟩, hq_graph, heq⟩
    have hpq : D.branchMap idx.1 idx.2 q = p := by
      simpa [slabBranchMap] using congr_arg (fun u : D.RhoSlab ↦ u.1.toTriple) heq
    rw [← D.iUnion_branchMap_surfaceGraph_eq]
    exact mem_iUnion.mpr ⟨idx, q, hq_graph, hpq⟩
  · intro hp_graph
    rw [← D.iUnion_branchMap_surfaceGraph_eq] at hp_graph
    obtain ⟨idx, q, hq_graph, rfl⟩ := mem_iUnion.mp hp_graph
    exact ⟨idx, ⟨RhoSpace.ofTriple q, D.surfaceGraph_subset_domainSlab hq_graph⟩, hq_graph, rfl⟩

/-- **Dalla Proposition 2.2 (Property 2: Graph–Attractor Identity $G_f = \mathcal{A}_{\mathscr{S}}$,
Section 4, lines 361–362)**: Projecting the attractor $\mathcal{A}_{\mathscr{S}}$ of the IFS
$\mathscr{S} = ((I \times J \times \mathbb{R}, \rho), (F_{k, l}))$ into $\mathbb{R}^3$ yields the
graph $G_f$ of the fractal interpolation surface $f$. -/
theorem image_slabAttractor_eq_surfaceGraph :
    (fun u : D.RhoSlab ↦ u.1.toTriple) ''
        (D.slabAttractor : Set D.RhoSlab) =
      D.surfaceGraph := by
  rw [D.slabAttractor_eq_slabGraphCompacts]
  ext p
  simp only [slabGraphCompacts, Compacts.coe_mk, NonemptyCompacts.coe_mk, mem_image]
  exact ⟨fun ⟨u, hu, hup⟩ ↦ hup ▸ hu,
    fun hp ↦ ⟨⟨RhoSpace.ofTriple p, D.surfaceGraph_subset_domainSlab hp⟩, hp, rfl⟩⟩

/-- Every branch fixed point $\gamma_{k, l}$ belongs to the surface graph $G_f$. -/
theorem fixedPoint_mem_surfaceGraph (k : Fin n) (l : Fin m) :
    D.fixedPoint k l ∈ D.surfaceGraph := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  rw [← D.image_slabAttractor_eq_surfaceGraph]
  exact ⟨D.slabFixedPoint (k, l),
    fixedPoint_mem_attractor D.isHyperbolicIFS_slabBranchMap
      (D.slabBranchMap_slabFixedPoint (k, l)),
    rfl⟩

/-! ## Theorem 4.1: Finite Octahedron Cover $\mathcal{C}_{\mathscr{S}}$ of $G_f$ -/

/-- Maximum pairwise $\rho$-distance between the fixed points $\gamma_{k, l}$
(Section 4, line 429, and Appendix Algorithm 4, line 814):
$$M = \max_{\substack{i, k \in \{1, \dots, n\} \\ j, l \in \{1, \dots, m\}}}
  \rho(\gamma_{i, j}, \gamma_{k, l}).$$ -/
noncomputable def maxFixedPointRhoDist : ℝ :=
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  maxFixedPointDist D.slabFixedPoint

/-- Every pairwise fixed-point distance $\rho(\gamma_{i, j}, \gamma_{k, l})$ is bounded by $M$. -/
lemma rhoDist_fixedPoint_le_maxFixedPointRhoDist (i k : Fin n) (j l : Fin m) :
    rhoDist D.theta (D.fixedPoint i j) (D.fixedPoint k l) ≤ D.maxFixedPointRhoDist := by
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  exact dist_le_maxFixedPointDist D.slabFixedPoint (i, j) (k, l)

/-- Nonnegativity $M \ge 0$. -/
lemma maxFixedPointRhoDist_nonneg : 0 ≤ D.maxFixedPointRhoDist := by
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  exact maxFixedPointDist_nonneg D.slabFixedPoint

/-- Upper bound characterization for `D.maxFixedPointRhoDist`. -/
@[simp]
lemma maxFixedPointRhoDist_le_iff {b : ℝ} :
    D.maxFixedPointRhoDist ≤ b ↔
      ∀ (i k : Fin n) (j l : Fin m),
        rhoDist D.theta (D.fixedPoint i j) (D.fixedPoint k l) ≤ b := by
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  change maxFixedPointDist D.slabFixedPoint ≤ b ↔ _
  rw [maxFixedPointDist_le_iff]
  constructor
  · intro h i k j l
    exact h (i, j) (k, l)
  · rintro h ⟨i, j⟩ ⟨k, l⟩
    exact h i k j l

/-- Indexed contraction constant $C_{(k, l)} = C_{k, l}$. -/
noncomputable def indexedContractionConst (idx : Fin n × Fin m) : ℝ :=
  D.contractionConst idx.1 idx.2

/-- Pointwise unfolding of `D.indexedContractionConst`. -/
@[simp]
lemma indexedContractionConst_apply (idx : Fin n × Fin m) :
    D.indexedContractionConst idx = D.contractionConst idx.1 idx.2 := by
  rfl

/-- **Appendix Algorithm 4 (`radii`, lines 849–852)**: The octahedron radius $r_{k, l}$ associated
with branch $(k, l)$ for a maximizing index pair `idx' = (k', l')` and second-maximizing index pair
`idx'' = (k'', l'')`:
- $r_{k', l'} = M C_{k', l'} \frac{1 + C_{k'', l''}}{1 - C_{k', l'} C_{k'', l''}}$,
- $r_{k, l} = M C_{k, l} \frac{1 + C_{k', l'}}{1 - C_{k', l'} C_{k'', l''}}$ for
  $(k, l) \ne (k', l')$. -/
noncomputable def octahedronRadius (idx' idx'' idx : Fin n × Fin m) : ℝ :=
  twoMaxRadius D.indexedContractionConst D.maxFixedPointRhoDist idx' idx'' idx

/-- The finite family of octahedrons $\mathcal{C}_{\mathscr{S}}$ of Theorem 4.1 (lines 441–443) and
Appendix Algorithm 4 (`radii`, lines 849–852):
$$\mathcal{C}_{\mathscr{S}} =
  \left(\bigcup_{(k, l) \ne (k', l')}
    O\left[\gamma_{k, l},\; M C_{k, l} \frac{1 + C_{k', l'}}{1 - C_{k', l'} C_{k'', l''}}\right]
  \right) \cup
  O\left[\gamma_{k', l'},\;
    M C_{k', l'} \frac{1 + C_{k'', l''}}{1 - C_{k', l'} C_{k'', l''}}\right].$$
-/
noncomputable def octahedronCover (idx' idx'' : Fin n × Fin m) : Set (ℝ × ℝ × ℝ) :=
  (⋃ (idx : Fin n × Fin m) (_ : idx ≠ idx'),
    octahedron D.theta (D.fixedPoint idx.1 idx.2)
      (D.maxFixedPointRhoDist * D.contractionConst idx.1 idx.2 *
        (1 + D.contractionConst idx'.1 idx'.2) /
        (1 - D.contractionConst idx'.1 idx'.2 * D.contractionConst idx''.1 idx''.2))) ∪
    octahedron D.theta (D.fixedPoint idx'.1 idx'.2)
      (D.maxFixedPointRhoDist * D.contractionConst idx'.1 idx'.2 *
        (1 + D.contractionConst idx''.1 idx''.2) /
        (1 - D.contractionConst idx'.1 idx'.2 * D.contractionConst idx''.1 idx''.2))

/-- `D.octahedronCover idx' idx''` coincides with the full union
$\bigcup_{(k, l)} O[\gamma_{k, l}, r_{k, l}]$. -/
theorem octahedronCover_eq_iUnion (idx' idx'' : Fin n × Fin m) :
    D.octahedronCover idx' idx'' =
      ⋃ idx : Fin n × Fin m,
        octahedron D.theta (D.fixedPoint idx.1 idx.2) (D.octahedronRadius idx' idx'' idx) := by
  ext p
  simp only [octahedronCover, octahedronRadius, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro (⟨idx, hne, hp⟩ | hp)
    · refine ⟨idx, ?_⟩
      simpa [twoMaxRadius_of_ne D.indexedContractionConst D.maxFixedPointRhoDist hne,
        indexedContractionConst] using hp
    · refine ⟨idx', ?_⟩
      simpa [twoMaxRadius_first, indexedContractionConst] using hp
  · rintro ⟨idx, hp⟩
    by_cases h : idx = idx'
    · subst h
      right
      simpa [twoMaxRadius_first, indexedContractionConst] using hp
    · left
      refine ⟨idx, h, ?_⟩
      simpa [twoMaxRadius_of_ne D.indexedContractionConst D.maxFixedPointRhoDist h,
        indexedContractionConst] using hp

/-- **Theorem 4.1 (`\label{incl}`, lines 440–442)**: For any maximizing index pair
$(k', l') \in \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ and second-maximizing index pair
$(k'', l'') \in (\mathrm{Fin}\,n \times \mathrm{Fin}\,m) \setminus \{(k', l')\}$, the graph $G_f$ of
the fractal interpolation surface is covered by the finite family of octahedrons
$\mathcal{C}_{\mathscr{S}}$:
$$G_f \subseteq
  \left(\bigcup_{(k, l) \ne (k', l')}
    O\left[\gamma_{k, l},\; M C_{k, l} \frac{1 + C_{k', l'}}{1 - C_{k', l'} C_{k'', l''}}\right]
  \right) \cup
  O\left[\gamma_{k', l'},\;
    M C_{k', l'} \frac{1 + C_{k'', l''}}{1 - C_{k', l'} C_{k'', l''}}\right].$$
-/
theorem surfaceGraph_subset_octahedronCover
    {idx' idx'' : Fin n × Fin m} (hne : idx'' ≠ idx')
    (hmax1 : ∀ idx : Fin n × Fin m,
      D.contractionConst idx.1 idx.2 ≤ D.contractionConst idx'.1 idx'.2)
    (hmax2 : ∀ idx : Fin n × Fin m, idx ≠ idx' →
      D.contractionConst idx.1 idx.2 ≤ D.contractionConst idx''.1 idx''.2) :
    D.surfaceGraph ⊆ D.octahedronCover idx' idx'' := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  let _ : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  rw [← D.image_slabAttractor_eq_surfaceGraph, D.octahedronCover_eq_iUnion]
  have hsub := attractor_subset_twoMaxBallCover
    D.isHyperbolicIFS_slabBranchMap
    D.slabBranchMap_slabFixedPoint
    (c := D.indexedContractionConst)
    (fun idx ↦ D.contractionConst_nonneg idx.1 idx.2)
    (fun idx ↦ D.contractionConst_lt_one idx.1 idx.2)
    D.dist_slabBranchMap_le
    hne hmax1 hmax2
  rw [twoMaxBallCover_eq_iUnion_twoMaxRadius] at hsub
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hsub hu)
  refine mem_iUnion.mpr ⟨idx, ?_⟩
  rw [octahedron_def]
  exact mem_closedBall.mp hidx

/-- **Theorem 4.1 (`\label{incl}`, existential form, lines 436–442)**: There exist a maximizing
branch index pair `(k', l')` and a second-maximizing branch index pair `(k'', l'') ≠ (k', l')`
such that $G_f \subseteq \mathcal{C}_{\mathscr{S}}$. -/
theorem exists_octahedronCover :
    ∃ idx' idx'' : Fin n × Fin m, idx'' ≠ idx' ∧
      (∀ idx : Fin n × Fin m,
        D.contractionConst idx.1 idx.2 ≤ D.contractionConst idx'.1 idx'.2) ∧
      (∀ idx : Fin n × Fin m, idx ≠ idx' →
        D.contractionConst idx.1 idx.2 ≤ D.contractionConst idx''.1 idx''.2) ∧
      D.surfaceGraph ⊆ D.octahedronCover idx' idx'' := by
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  obtain ⟨idx', idx'', hne, h1, h2⟩ := exists_two_max_indices D.indexedContractionConst
  simp only [indexedContractionConst_apply] at h1 h2
  exact ⟨idx', idx'', hne, h1, h2, D.surfaceGraph_subset_octahedronCover hne h1 h2⟩

/-! ## Appendix Algorithm 3 (`sisComp` / `sisCompOrd`), Level-$p$ Covers $\mathcal{C}_p$, and
Remark 4.1 -/

/-- **Appendix Algorithm 3 (`sisComp` / `sisCompOrd`, lines 765–797)**: The 9-parameter bilinear
skew-product coefficients of the $p$-fold composed map
$F_{\omega(0)} \circ \dots \circ F_{\omega(p-1)}$ for a word
$\omega : \mathrm{Fin}\,p \to \mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
noncomputable def iteratedBranchCoeffs :
    ∀ {p : ℕ}, (Fin p → Fin n × Fin m) → BilinearSkewCoeffs
  | 0, _ => ⟨1, 0, 1, 0, 0, 0, 1, 0, 0⟩
  | _ + 1, ω =>
      compBilinearSkew (D.branchCoeffs (ω 0).1 (ω 0).2)
        (iteratedBranchCoeffs (fun r ↦ ω r.succ))

/-- **Correctness of Appendix Algorithm 3 (`sisCompOrd`, lines 765–797)**: Evaluating
`D.iteratedBranchCoeffs ω` at any point $v \in \mathbb{R}^3$ equals the $p$-fold composition
`iteratedBranch (fun idx ↦ D.branchMap idx.1 idx.2) ω v`. -/
theorem evalBilinearSkew_iteratedBranchCoeffs_eq :
    ∀ {p : ℕ} (ω : Fin p → Fin n × Fin m) (v : ℝ × ℝ × ℝ),
      evalBilinearSkew (D.iteratedBranchCoeffs ω) v =
        iteratedBranch (fun idx : Fin n × Fin m ↦ D.branchMap idx.1 idx.2) ω v
  | 0, _, ⟨x, y, z⟩ => by simp [iteratedBranchCoeffs, evalBilinearSkew_apply]
  | p + 1, ω, v => by
      rw [iteratedBranchCoeffs, evalBilinearSkew_compBilinearSkew,
        evalBilinearSkew_iteratedBranchCoeffs_eq (fun r ↦ ω r.succ) v, iteratedBranch_succ,
        D.branchMap_def]

/-- Product contraction constant $C_{\omega(0)} \cdots C_{\omega(p-1)}$ for a level-$p$ word
$\omega : \mathrm{Fin}\,p \to \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ (Appendix Algorithm 3, line
780). -/
noncomputable def iteratedContractionConst {p : ℕ} (ω : Fin p → Fin n × Fin m) : ℝ :=
  iteratedContraction D.indexedContractionConst ω

/-- For $p \ge 1$, every level-$p$ composed branch `iteratedBranch D.slabBranchMap ω` is a strict
contraction on `D.RhoSlab`, and its unique fixed point in `D.RhoSlab` is given by
`ContractingWith.fixedPoint`. -/
noncomputable def slabIteratedFixedPoint {p : ℕ} (hp : 1 ≤ p)
    (ω : Fin p → Fin n × Fin m) : D.RhoSlab :=
  let hifs := isHyperbolicIFS_iteratedBranch D.isHyperbolicIFS_slabBranchMap hp
  (hifs.choose_spec.contractingWith ω).fixedPoint (iteratedBranch D.slabBranchMap ω)

/-- `D.slabIteratedFixedPoint hp ω` is a fixed point of `iteratedBranch D.slabBranchMap ω`. -/
@[simp]
lemma iteratedBranch_slabIteratedFixedPoint {p : ℕ} (hp : 1 ≤ p)
    (ω : Fin p → Fin n × Fin m) :
    iteratedBranch D.slabBranchMap ω (D.slabIteratedFixedPoint hp ω) =
      D.slabIteratedFixedPoint hp ω :=
  ContractingWith.fixedPoint_isFixedPt _

/-- The $\mathbb{R}^3$ coordinates $\gamma^{(p)}_\omega$ of the fixed point of the level-$p$
composed branch $F_{\omega(0)} \circ \dots \circ F_{\omega(p-1)}$. -/
noncomputable def iteratedFixedPoint {p : ℕ} (hp : 1 ≤ p)
    (ω : Fin p → Fin n × Fin m) : ℝ × ℝ × ℝ :=
  (D.slabIteratedFixedPoint hp ω).1.toTriple

/-- Every level-$p$ fixed point $\gamma^{(p)}_\omega$ belongs to the surface graph $G_f$. -/
theorem iteratedFixedPoint_mem_surfaceGraph {p : ℕ} (hp : 1 ≤ p)
    (ω : Fin p → Fin n × Fin m) :
    D.iteratedFixedPoint hp ω ∈ D.surfaceGraph := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  rw [← D.image_slabAttractor_eq_surfaceGraph]
  change (D.slabIteratedFixedPoint hp ω).1.toTriple ∈
    (fun u : D.RhoSlab ↦ u.1.toTriple) ''
      (D.isHyperbolicIFS_slabBranchMap.attractor : Set D.RhoSlab)
  rw [← attractor_iteratedBranch_eq D.isHyperbolicIFS_slabBranchMap hp]
  exact ⟨D.slabIteratedFixedPoint hp ω,
    fixedPoint_mem_attractor (isHyperbolicIFS_iteratedBranch D.isHyperbolicIFS_slabBranchMap hp)
      (D.iteratedBranch_slabIteratedFixedPoint hp ω),
    rfl⟩

/-- Maximum pairwise $\rho$-distance $M_p$ between level-$p$ fixed points $\gamma^{(p)}_\omega$. -/
noncomputable def iteratedMaxFixedPointRhoDist {p : ℕ} (hp : 1 ≤ p) : ℝ :=
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  maxFixedPointDist (D.slabIteratedFixedPoint hp)

/-- Level-$p$ octahedron radius $r^{(p)}_\omega$ in $\mathcal{C}_p = \mathcal{C}_{\mathscr{S}_p}$
(Section 4, line 445). -/
noncomputable def iteratedOctahedronRadius {p : ℕ} (hp : 1 ≤ p)
    (ω' ω'' ω : Fin p → Fin n × Fin m) : ℝ :=
  twoMaxRadius D.iteratedContractionConst (D.iteratedMaxFixedPointRhoDist hp) ω' ω'' ω

/-- The level-$p$ octahedron cover $\mathcal{C}_p := \mathcal{C}_{\mathscr{S}_p}$ of $G_f$
(Section 4, line 445). -/
noncomputable def iteratedOctahedronCover {p : ℕ} (hp : 1 ≤ p)
    (ω' ω'' : Fin p → Fin n × Fin m) : Set (ℝ × ℝ × ℝ) :=
  ⋃ ω : Fin p → Fin n × Fin m,
    octahedron D.theta (D.iteratedFixedPoint hp ω)
      (D.iteratedOctahedronRadius hp ω' ω'' ω)

/-- Explicit split form of $\mathcal{C}_p = \mathcal{C}_{\mathscr{S}_p}$ matching lines 443–445:
$$\mathcal{C}_p = \left(\bigcup_{\omega \ne \omega'}
  O\left[\gamma^{(p)}_\omega,\; M_p C^{(p)}_\omega
    \frac{1 + C^{(p)}_{\omega'}}{1 - C^{(p)}_{\omega'} C^{(p)}_{\omega''}}\right]\right) \cup
  O\left[\gamma^{(p)}_{\omega'},\; M_p C^{(p)}_{\omega'}
    \frac{1 + C^{(p)}_{\omega''}}{1 - C^{(p)}_{\omega'} C^{(p)}_{\omega''}}\right].$$ -/
theorem iteratedOctahedronCover_eq_split {p : ℕ} (hp : 1 ≤ p)
    (ω' ω'' : Fin p → Fin n × Fin m) :
    D.iteratedOctahedronCover hp ω' ω'' =
      (⋃ (ω : Fin p → Fin n × Fin m) (_ : ω ≠ ω'),
        octahedron D.theta (D.iteratedFixedPoint hp ω)
          (D.iteratedMaxFixedPointRhoDist hp * D.iteratedContractionConst ω *
            (1 + D.iteratedContractionConst ω') /
            (1 - D.iteratedContractionConst ω' * D.iteratedContractionConst ω''))) ∪
        octahedron D.theta (D.iteratedFixedPoint hp ω')
          (D.iteratedMaxFixedPointRhoDist hp * D.iteratedContractionConst ω' *
            (1 + D.iteratedContractionConst ω'') /
            (1 - D.iteratedContractionConst ω' * D.iteratedContractionConst ω'')) := by
  ext q
  simp only [iteratedOctahedronCover, iteratedOctahedronRadius, mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨ω, hq⟩
    by_cases h : ω = ω'
    · subst h
      right
      simpa [twoMaxRadius_first] using hq
    · left
      refine ⟨ω, h, ?_⟩
      simpa [twoMaxRadius_of_ne D.iteratedContractionConst (D.iteratedMaxFixedPointRhoDist hp) h]
        using hq
  · rintro (⟨ω, hne, hq⟩ | hq)
    · refine ⟨ω, ?_⟩
      simpa [twoMaxRadius_of_ne D.iteratedContractionConst (D.iteratedMaxFixedPointRhoDist hp) hne]
        using hq
    · refine ⟨ω', ?_⟩
      simpa [twoMaxRadius_first] using hq

/-- **Section 4, line 445 ($\mathcal{C}_p$ is a cover of $G_f$)**: For every $p \ge 1$ and any
maximizing word $\omega'$ and second-maximizing word $\omega'' \ne \omega'$ of
`D.iteratedContractionConst`, the level-$p$ octahedron family $\mathcal{C}_p$ covers $G_f$:
$G_f \subseteq \mathcal{C}_p$. -/
theorem surfaceGraph_subset_iteratedOctahedronCover {p : ℕ} (hp : 1 ≤ p)
    {ω' ω'' : Fin p → Fin n × Fin m} (hne : ω'' ≠ ω')
    (hmax1 : ∀ ω : Fin p → Fin n × Fin m,
      D.iteratedContractionConst ω ≤ D.iteratedContractionConst ω')
    (hmax2 : ∀ ω : Fin p → Fin n × Fin m, ω ≠ ω' →
      D.iteratedContractionConst ω ≤ D.iteratedContractionConst ω'') :
    D.surfaceGraph ⊆ D.iteratedOctahedronCover hp ω' ω'' := by
  have : NeZero p := ⟨by omega⟩
  let _ : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  let _ : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  have hmax_idx : ∃ idx' : Fin n × Fin m, ∀ idx, D.indexedContractionConst idx ≤
      D.indexedContractionConst idx' := by
    obtain ⟨idx', _, _, h1, _⟩ := exists_two_max_indices D.indexedContractionConst
    exact ⟨idx', h1⟩
  obtain ⟨idx', hidx'⟩ := hmax_idx
  rw [← D.image_slabAttractor_eq_surfaceGraph]
  change (fun u : D.RhoSlab ↦ u.1.toTriple) ''
      (D.isHyperbolicIFS_slabBranchMap.attractor : Set D.RhoSlab) ⊆
    D.iteratedOctahedronCover hp ω' ω''
  rw [← attractor_iteratedBranch_eq D.isHyperbolicIFS_slabBranchMap hp]
  have hsub := attractor_subset_twoMaxBallCover
    (isHyperbolicIFS_iteratedBranch D.isHyperbolicIFS_slabBranchMap hp)
    (D.iteratedBranch_slabIteratedFixedPoint hp)
    (c := D.iteratedContractionConst)
    (iteratedContraction_nonneg (c := D.indexedContractionConst)
      (fun idx ↦ D.contractionConst_nonneg idx.1 idx.2))
    (iteratedContraction_lt_one (c := D.indexedContractionConst)
      (fun idx ↦ D.contractionConst_nonneg idx.1 idx.2)
      (fun idx ↦ D.contractionConst_lt_one idx.1 idx.2) hidx' hp)
    (dist_iteratedBranch_le (c := D.indexedContractionConst)
      (fun idx ↦ D.contractionConst_nonneg idx.1 idx.2)
      D.dist_slabBranchMap_le)
    hne hmax1 hmax2
  rw [twoMaxBallCover_eq_iUnion_twoMaxRadius] at hsub
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨ω, hω⟩ := mem_iUnion.mp (hsub hu)
  refine mem_iUnion.mpr ⟨ω, ?_⟩
  rw [octahedron_def]
  exact mem_closedBall.mp hω

/-- Existential form of Section 4, line 445: for every $p \ge 1$, there exist maximizing and
second-maximizing words $\omega', \omega''$ with $\omega'' \ne \omega'$ such that
$G_f \subseteq \mathcal{C}_p$. -/
theorem exists_iteratedOctahedronCover {p : ℕ} (hp : 1 ≤ p) :
    ∃ ω' ω'' : Fin p → Fin n × Fin m, ω'' ≠ ω' ∧
      (∀ ω : Fin p → Fin n × Fin m,
        D.iteratedContractionConst ω ≤ D.iteratedContractionConst ω') ∧
      (∀ ω : Fin p → Fin n × Fin m, ω ≠ ω' →
        D.iteratedContractionConst ω ≤ D.iteratedContractionConst ω'') ∧
      D.surfaceGraph ⊆ D.iteratedOctahedronCover hp ω' ω'' := by
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  obtain ⟨ω', ω'', hne, h1, h2⟩ :=
    exists_two_max_indices (D.iteratedContractionConst (p := p))
  exact ⟨ω', ω'', hne, h1, h2, D.surfaceGraph_subset_iteratedOctahedronCover hp hne h1 h2⟩

/-- **Remark 4.1 (radius bound for $\mathcal{C}_p$, lines 447–449)**: For every $p \ge 1$ and every
maximizing index `idx'` of $C_{k, l}$, every octahedron radius in $\mathcal{C}_p$ is bounded above
by $\mathrm{diam}_\rho(G_f) \cdot C_{k', l'}^p \frac{1 + C_{k', l'}^p}{1 - C_{k', l'}^{2p}}$. -/
theorem iteratedOctahedronRadius_le {p : ℕ} (hp : 1 ≤ p)
    {idx' : Fin n × Fin m}
    (hidx' : ∀ idx : Fin n × Fin m,
      D.indexedContractionConst idx ≤ D.indexedContractionConst idx')
    (ω' ω'' ω : Fin p → Fin n × Fin m) :
    D.iteratedOctahedronRadius hp ω' ω'' ω ≤
      diam (D.slabAttractor : Set D.RhoSlab) *
        (D.indexedContractionConst idx') ^ p *
        (1 + (D.indexedContractionConst idx') ^ p) /
        (1 - (D.indexedContractionConst idx') ^ p * (D.indexedContractionConst idx') ^ p) := by
  have : NeZero p := ⟨by omega⟩
  let _ : Nonempty (Fin n × Fin m) := ⟨(D.finNZero, D.finMZero)⟩
  let _ : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  exact twoMaxRadius_iteratedBranch_le
    (A := (D.slabAttractor : Set D.RhoSlab))
    (c := D.indexedContractionConst)
    D.slabAttractor.isCompact.isBounded
    (fun idx ↦ D.contractionConst_nonneg idx.1 idx.2)
    (fun idx ↦ D.contractionConst_lt_one idx.1 idx.2)
    hidx'
    (fun u ↦ by
      change D.slabIteratedFixedPoint hp u ∈
        (D.isHyperbolicIFS_slabBranchMap.attractor : Set D.RhoSlab)
      rw [← attractor_iteratedBranch_eq D.isHyperbolicIFS_slabBranchMap hp]
      exact fixedPoint_mem_attractor
        (isHyperbolicIFS_iteratedBranch D.isHyperbolicIFS_slabBranchMap hp)
        (D.iteratedBranch_slabIteratedFixedPoint hp u))
    ω

/-- **Remark 4.1 (arbitrarily small octahedron radii/diameters as $p \to \infty$, lines 447–449)**:
The upper bound on the radii (and hence on the $\rho$-diameters $2 r$) of the octahedrons in
$\mathcal{C}_p$ converges to $0$ as $p \to \infty$. -/
theorem tendsto_iteratedOctahedronRadiusBound (idx' : Fin n × Fin m) :
    Tendsto
      (fun p : ℕ ↦
        diam (D.slabAttractor : Set D.RhoSlab) *
          (D.indexedContractionConst idx') ^ p *
          (1 + (D.indexedContractionConst idx') ^ p) /
          (1 - (D.indexedContractionConst idx') ^ p * (D.indexedContractionConst idx') ^ p))
      atTop (𝓝 0) :=
  tendsto_iteratedRadiusBound _
    (D.contractionConst_nonneg idx'.1 idx'.2)
    (D.contractionConst_lt_one idx'.1 idx'.2)

/-- **Remark 4.1 (explicit $\varepsilon$-formulation, lines 447–449)**: For every $\varepsilon > 0$,
there exists $p \ge 1$ such that every octahedron $O[\gamma^{(p)}_\omega, r^{(p)}_\omega]$
occurring in $\mathcal{C}_p$ has $\rho$-diameter strictly less than $\varepsilon$ (in fact
$2 r^{(p)}_\omega < \varepsilon$, so $\rho(u, v) < \varepsilon$ for all
$u, v \in O[\gamma^{(p)}_\omega, r^{(p)}_\omega]$). -/
theorem exists_iteratedOctahedron_diam_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, ∃ hp : 1 ≤ p, ∀ (ω' ω'' ω : Fin p → Fin n × Fin m),
      2 * D.iteratedOctahedronRadius hp ω' ω'' ω < ε ∧
        ∀ u v, u ∈ octahedron D.theta (D.iteratedFixedPoint hp ω)
            (D.iteratedOctahedronRadius hp ω' ω'' ω) →
          v ∈ octahedron D.theta (D.iteratedFixedPoint hp ω)
            (D.iteratedOctahedronRadius hp ω' ω'' ω) →
          rhoDist D.theta u v < ε := by
  have : Nontrivial (Fin n × Fin m) := D.nontrivial_prod
  obtain ⟨idx', _, _, hidx', _⟩ := exists_two_max_indices D.indexedContractionConst
  have htend := D.tendsto_iteratedOctahedronRadiusBound idx'
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
  refine ⟨max N 1, le_max_right N 1, fun ω' ω'' ω ↦ ?_⟩
  have hle := D.iteratedOctahedronRadius_le (le_max_right N 1) hidx' ω' ω'' ω
  have hlt := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero] at hlt
  have hr_lt : D.iteratedOctahedronRadius (le_max_right N 1) ω' ω'' ω < ε / 2 :=
    hle.trans_lt ((le_abs_self _).trans_lt hlt)
  refine ⟨by linarith, fun u v hu hv ↦ ?_⟩
  exact (rhoDist_le_two_mul_of_mem_octahedron D.theta_pos.le hu hv).trans_lt (by linarith)

/-- **Remark 4.1 (combined cover and diameter bound, lines 447–449)**: For every $\varepsilon > 0$,
there exists $p \ge 1$ and a cover $\mathcal{C}_p$ of $G_f$ ($G_f \subseteq \mathcal{C}_p$) such
that every octahedron in $\mathcal{C}_p$ has $\rho$-diameter strictly less than $\varepsilon$. -/
theorem exists_iteratedOctahedronCover_diam_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (ω' ω'' : Fin p → Fin n × Fin m),
      ω'' ≠ ω' ∧
      D.surfaceGraph ⊆ D.iteratedOctahedronCover hp ω' ω'' ∧
      ∀ ω : Fin p → Fin n × Fin m,
        2 * D.iteratedOctahedronRadius hp ω' ω'' ω < ε ∧
          ∀ u v, u ∈ octahedron D.theta (D.iteratedFixedPoint hp ω)
              (D.iteratedOctahedronRadius hp ω' ω'' ω) →
            v ∈ octahedron D.theta (D.iteratedFixedPoint hp ω)
              (D.iteratedOctahedronRadius hp ω' ω'' ω) →
            rhoDist D.theta u v < ε := by
  obtain ⟨p, hp, hdiam⟩ := D.exists_iteratedOctahedron_diam_lt hε
  obtain ⟨ω', ω'', hne, _, _, hsub⟩ := D.exists_iteratedOctahedronCover hp
  exact ⟨p, hp, ω', ω'', hne, hsub, hdiam ω' ω''⟩

end GridInterpolationData

end Papers.arxiv_2311_09512
