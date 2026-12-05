module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13695.RegularPolygonSetup

/-!
# Half-Open Centrally Symmetric Hexagon Tile and Lattice Partition

Planar coordinates, centrally symmetric hexagon parametrization, half-open hexagon tile, exact
`ℤ × ℤ`-translate partition of `EuclideanSpace ℝ (Fin 2)`, and convex-hull containment:

* **Linear coordinates and hexagon vertices**: planar determinant `hexDet`, basis coordinates
  `hexCoordS` and `hexCoordT`, hexagon vertices `hexVertex`, vertex-triple parameterization
  `hexVertex_of_triple`, and edge linear forms `hexL1`, `hexL2`, `hexL3`.
* **Half-open tile and lattice partition**: `hexTile`, coordinate bounds
  `hexTile_coord_abs_lt_one`, exact `ℤ × ℤ`-translate partition `hexTile_partition`, and convex hull
  containment `hexTile_subset_convexHull`.

## Main declarations

* `hexDet`, `hexDet_def`, `hexDet_smul_left`, `hexDet_smul_right`.
* `hexCoordS`, `hexCoordS_def`, `hexCoordT`, `hexCoordT_def`,
  `hexCoordS_smul_add_hexCoordT_smul`, `hexCoordS_add_smul`, `hexCoordT_add_smul`,
  `hexCoordS_sub_smul`, `hexCoordT_sub_smul`.
* `hexVertex`, `hexVertex_def`, `hexVertex_apply`, `hexVertex_of_triple`.
* `hexL1`, `hexL1_def`, `hexL2`, `hexL2_def`, `hexL3`, `hexL3_def`, `hexL1_add_hexL3`,
  `hexL2_add_hexL3`.
* `hexTile`, `hexTile_def`, `mem_hexTile_iff`, `hexTile_coord_abs_lt_one`, `hexTile_partition`,
  `hexTile_subset_convexHull`.

## Source correspondence

* `szines.tex`: Section 2 (`\label{coloring}`, half-open
  hexagon tiling of the plane by translates of $H$ along lattice $\mathcal{L}$,
  `arXiv:2301.13695v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Linear Coordinates, Hexagon Vertices, and Edge Forms -/

section CoordinatesAndVertices

/-- Planar 2×2 determinant `e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0` of two vectors in
`EuclideanSpace ℝ (Fin 2)`. -/
def hexDet (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) : ℝ := e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0

/-- Definitional unfolding of `hexDet`. -/
theorem hexDet_def (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) :
    hexDet e₁ e₂ = e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 := by rfl

@[simp, grind =]
theorem hexDet_smul_left (c : ℝ) (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) :
    hexDet (c • e₁) e₂ = c * hexDet e₁ e₂ := by
  simp only [hexDet_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem hexDet_smul_right (c : ℝ) (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) :
    hexDet e₁ (c • e₂) = c * hexDet e₁ e₂ := by
  simp only [hexDet_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- First basis coordinate `s` of `x` with respect to `(e₁, e₂)` via Cramer's rule. -/
noncomputable def hexCoordS (e₁ e₂ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 * e₂ 1 - x 1 * e₂ 0) / hexDet e₁ e₂

/-- Definitional unfolding of `hexCoordS`. -/
theorem hexCoordS_def (e₁ e₂ x : EuclideanSpace ℝ (Fin 2)) :
    hexCoordS e₁ e₂ x = (x 0 * e₂ 1 - x 1 * e₂ 0) / hexDet e₁ e₂ := by rfl

/-- Second basis coordinate `t` of `x` with respect to `(e₁, e₂)` via Cramer's rule. -/
noncomputable def hexCoordT (e₁ e₂ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (e₁ 0 * x 1 - e₁ 1 * x 0) / hexDet e₁ e₂

/-- Definitional unfolding of `hexCoordT`. -/
theorem hexCoordT_def (e₁ e₂ x : EuclideanSpace ℝ (Fin 2)) :
    hexCoordT e₁ e₂ x = (e₁ 0 * x 1 - e₁ 1 * x 0) / hexDet e₁ e₂ := by rfl

/-- Basis reconstruction `hexCoordS e₁ e₂ x • e₁ + hexCoordT e₁ e₂ x • e₂ = x` when
`hexDet e₁ e₂ ≠ 0`. -/
theorem hexCoordS_smul_add_hexCoordT_smul {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : hexDet e₁ e₂ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    hexCoordS e₁ e₂ x • e₁ + hexCoordT e₁ e₂ x • e₂ = x := by
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    hexCoordS_def, hexCoordT_def, hexDet_def, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  have hd : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0 := hdet
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl
  · have hn : (x 0 * e₂ 1 - x 1 * e₂ 0) * e₁ 0 + (e₁ 0 * x 1 - e₁ 1 * x 0) * e₂ 0 =
        x 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) := by ring
    rw [hn, mul_div_cancel_right₀ _ hd]
  · have hn : (x 0 * e₂ 1 - x 1 * e₂ 0) * e₁ 1 + (e₁ 0 * x 1 - e₁ 1 * x 0) * e₂ 1 =
        x 1 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) := by ring
    rw [hn, mul_div_cancel_right₀ _ hd]

@[simp, grind =] theorem hexCoordS_zero (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) :
    hexCoordS e₁ e₂ 0 = 0 := by simp [hexCoordS_def]

@[simp, grind =] theorem hexCoordT_zero (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) :
    hexCoordT e₁ e₂ 0 = 0 := by simp [hexCoordT_def]

@[simp, grind =] theorem hexCoordS_add (e₁ e₂ x y : EuclideanSpace ℝ (Fin 2)) :
    hexCoordS e₁ e₂ (x + y) = hexCoordS e₁ e₂ x + hexCoordS e₁ e₂ y := by
  simp only [hexCoordS_def, PiLp.add_apply]; ring

@[simp, grind =] theorem hexCoordS_sub (e₁ e₂ x y : EuclideanSpace ℝ (Fin 2)) :
    hexCoordS e₁ e₂ (x - y) = hexCoordS e₁ e₂ x - hexCoordS e₁ e₂ y := by
  simp only [hexCoordS_def, PiLp.sub_apply]; ring

@[simp, grind =] theorem hexCoordS_smul (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hexCoordS e₁ e₂ (c • x) = c * hexCoordS e₁ e₂ x := by
  simp only [hexCoordS_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem hexCoordT_add (e₁ e₂ x y : EuclideanSpace ℝ (Fin 2)) :
    hexCoordT e₁ e₂ (x + y) = hexCoordT e₁ e₂ x + hexCoordT e₁ e₂ y := by
  simp only [hexCoordT_def, PiLp.add_apply]; ring

@[simp, grind =] theorem hexCoordT_sub (e₁ e₂ x y : EuclideanSpace ℝ (Fin 2)) :
    hexCoordT e₁ e₂ (x - y) = hexCoordT e₁ e₂ x - hexCoordT e₁ e₂ y := by
  simp only [hexCoordT_def, PiLp.sub_apply]; ring

@[simp, grind =] theorem hexCoordT_smul (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hexCoordT e₁ e₂ (c • x) = c * hexCoordT e₁ e₂ x := by
  simp only [hexCoordT_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Shifting by `a • e₁ + b • e₂` shifts `hexCoordS` by `a` when `hexDet e₁ e₂ ≠ 0`. -/
theorem hexCoordS_add_smul {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (hdet : hexDet e₁ e₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    hexCoordS e₁ e₂ (x + a • e₁ + b • e₂) = hexCoordS e₁ e₂ x + a := by
  rw [hexCoordS_add, hexCoordS_add, hexCoordS_smul, hexCoordS_smul,
    show hexCoordS e₁ e₂ e₁ = 1 from by rw [hexCoordS_def, ← hexDet_def, div_self hdet],
    show hexCoordS e₁ e₂ e₂ = 0 from by rw [hexCoordS_def]; ring]
  ring

/-- Shifting by `a • e₁ + b • e₂` shifts `hexCoordT` by `b` when `hexDet e₁ e₂ ≠ 0`. -/
theorem hexCoordT_add_smul {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (hdet : hexDet e₁ e₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    hexCoordT e₁ e₂ (x + a • e₁ + b • e₂) = hexCoordT e₁ e₂ x + b := by
  rw [hexCoordT_add, hexCoordT_add, hexCoordT_smul, hexCoordT_smul,
    show hexCoordT e₁ e₂ e₁ = 0 from by rw [hexCoordT_def]; ring,
    show hexCoordT e₁ e₂ e₂ = 1 from by rw [hexCoordT_def, ← hexDet_def, div_self hdet]]
  ring

/-- Subtracting `a • e₁ + b • e₂` shifts `hexCoordS` by `-a` when `hexDet e₁ e₂ ≠ 0`. -/
theorem hexCoordS_sub_smul {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (hdet : hexDet e₁ e₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    hexCoordS e₁ e₂ (x - a • e₁ - b • e₂) = hexCoordS e₁ e₂ x - a := by
  rw [show x - a • e₁ - b • e₂ = x + (-a) • e₁ + (-b) • e₂ by module,
    hexCoordS_add_smul hdet, sub_eq_add_neg]

/-- Subtracting `a • e₁ + b • e₂` shifts `hexCoordT` by `-b` when `hexDet e₁ e₂ ≠ 0`. -/
theorem hexCoordT_sub_smul {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (hdet : hexDet e₁ e₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    hexCoordT e₁ e₂ (x - a • e₁ - b • e₂) = hexCoordT e₁ e₂ x - b := by
  rw [show x - a • e₁ - b • e₂ = x + (-a) • e₁ + (-b) • e₂ by module,
    hexCoordT_add_smul hdet, sub_eq_add_neg]

/-- Six vertices `A₁, ..., A₆` of the centrally symmetric hexagon generated by `(e₁, e₂, α, β)`.
-/
def hexVertex (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => (α + 1) • e₁ + β • e₂
  | 1 => (-α) • e₁ + (1 - β) • e₂
  | 2 => α • e₁ + β • e₂
  | 3 => (-α - 1) • e₁ + (-β) • e₂
  | 4 => α • e₁ + (β - 1) • e₂
  | 5 => (-α) • e₁ + (-β) • e₂

/-- Definitional unfolding of `hexVertex`. -/
theorem hexVertex_def (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    hexVertex e₁ e₂ α β = ![
      (α + 1) • e₁ + β • e₂, (-α) • e₁ + (1 - β) • e₂, α • e₁ + β • e₂,
      (-α - 1) • e₁ + (-β) • e₂, α • e₁ + (β - 1) • e₂, (-α) • e₁ + (-β) • e₂] := by
  ext i k; fin_cases i <;> rfl

/-- Evaluation of `hexVertex` at each index `i : Fin 6`. -/
@[simp, grind =]
theorem hexVertex_apply (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) (i : Fin 6) :
    hexVertex e₁ e₂ α β i = match i with
      | 0 => (α + 1) • e₁ + β • e₂ | 1 => (-α) • e₁ + (1 - β) • e₂
      | 2 => α • e₁ + β • e₂ | 3 => (-α - 1) • e₁ + (-β) • e₂
      | 4 => α • e₁ + (β - 1) • e₂ | 5 => (-α) • e₁ + (-β) • e₂ := by
  fin_cases i <;> rfl

/-- Identification of `hexVertex e₁ e₂ α β` with `![a₁, a₂, a₃, -a₁, -a₂, -a₃]` when
`e₁ = a₁ - a₃`, `e₂ = a₂ + a₃`, and `a₃ = α • e₁ + β • e₂`. -/
theorem hexVertex_of_triple {e₁ e₂ a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (he₁ : e₁ = a₁ - a₃) (he₂ : e₂ = a₂ + a₃) (ha₃ : a₃ = α • e₁ + β • e₂) :
    hexVertex e₁ e₂ α β = ![a₁, a₂, a₃, -a₁, -a₂, -a₃] := by
  have ha₁ : (α + 1) • e₁ + β • e₂ = a₁ := by
    calc (α + 1) • e₁ + β • e₂ = (α • e₁ + β • e₂) + e₁ := by module
      _ = a₁ := by rw [← ha₃, he₁]; abel
  have ha₂ : (-α) • e₁ + (1 - β) • e₂ = a₂ := by
    calc (-α) • e₁ + (1 - β) • e₂ = e₂ - (α • e₁ + β • e₂) := by module
      _ = a₂ := by rw [← ha₃, he₂]; abel
  ext i k
  fin_cases i
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) ha₁
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) ha₂
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) ha₃.symm
  · change ((-α - 1) • e₁ + (-β) • e₂) k = (-a₁) k
    rw [show (-α - 1) • e₁ + (-β) • e₂ = -a₁ by rw [← ha₁]; module]
  · change (α • e₁ + (β - 1) • e₂) k = (-a₂) k
    rw [show α • e₁ + (β - 1) • e₂ = -a₂ by rw [← ha₂]; module]
  · change ((-α) • e₁ + (-β) • e₂) k = (-a₃) k
    rw [show (-α) • e₁ + (-β) • e₂ = -a₃ by rw [ha₃]; module]

/-- First edge linear form `2 * β * s - (1 + 2 * α) * t` for the hexagon tile. -/
def hexL1 (α β s t : ℝ) : ℝ := 2 * β * s - (1 + 2 * α) * t

/-- Definitional unfolding of `hexL1`. -/
theorem hexL1_def (α β s t : ℝ) : hexL1 α β s t = 2 * β * s - (1 + 2 * α) * t := by rfl

/-- Second edge linear form `-(1 - 2 * β) * s - 2 * α * t` for the hexagon tile. -/
def hexL2 (α β s t : ℝ) : ℝ := -(1 - 2 * β) * s - 2 * α * t

/-- Definitional unfolding of `hexL2`. -/
theorem hexL2_def (α β s t : ℝ) : hexL2 α β s t = -(1 - 2 * β) * s - 2 * α * t := by rfl

/-- Third edge linear form `(1 - 2 * β) * s + (1 + 2 * α) * t` for the hexagon tile. -/
def hexL3 (α β s t : ℝ) : ℝ := (1 - 2 * β) * s + (1 + 2 * α) * t

/-- Definitional unfolding of `hexL3`. -/
theorem hexL3_def (α β s t : ℝ) : hexL3 α β s t = (1 - 2 * β) * s + (1 + 2 * α) * t := by rfl

/-- Sum identity `hexL1 α β s t + hexL3 α β s t = s`. -/
theorem hexL1_add_hexL3 (α β s t : ℝ) : hexL1 α β s t + hexL3 α β s t = s := by
  simp only [hexL1_def, hexL3_def]; ring

/-- Sum identity `hexL2 α β s t + hexL3 α β s t = t`. -/
theorem hexL2_add_hexL3 (α β s t : ℝ) : hexL2 α β s t + hexL3 α β s t = t := by
  simp only [hexL2_def, hexL3_def]; ring

end CoordinatesAndVertices

/-! ### Half-Open Hexagon Tile and Lattice Partition -/

section TileAndPartition

/-- Half-open centrally symmetric hexagon tile determined by basis `(e₁, e₂)` and
parameters `(α, β)`, excluding the boundary chain `A₁ -- A₂ -- A₃ -- A₄` (including `A₁`
and `A₄`) so that translates by `ℤ • e₁ + ℤ • e₂` partition the plane. -/
def hexTile (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x |
    let s := hexCoordS e₁ e₂ x
    let t := hexCoordT e₁ e₂ x
    (-β < hexL1 α β s t ∧ hexL1 α β s t ≤ β) ∧
      (α ≤ hexL2 α β s t ∧ hexL2 α β s t < -α) ∧
      (-(1 + α - β) ≤ hexL3 α β s t ∧ hexL3 α β s t < 1 + α - β)}

/-- Definitional unfolding of `hexTile`. -/
theorem hexTile_def (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    hexTile e₁ e₂ α β =
      {x |
        let s := hexCoordS e₁ e₂ x
        let t := hexCoordT e₁ e₂ x
        (-β < hexL1 α β s t ∧ hexL1 α β s t ≤ β) ∧
          (α ≤ hexL2 α β s t ∧ hexL2 α β s t < -α) ∧
          (-(1 + α - β) ≤ hexL3 α β s t ∧ hexL3 α β s t < 1 + α - β)} := by rfl

/-- Membership characterization for `hexTile`. -/
@[simp, grind =]
theorem mem_hexTile_iff {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hexTile e₁ e₂ α β ↔
      (-β < hexL1 α β (hexCoordS e₁ e₂ x) (hexCoordT e₁ e₂ x) ∧
        hexL1 α β (hexCoordS e₁ e₂ x) (hexCoordT e₁ e₂ x) ≤ β) ∧
      (α ≤ hexL2 α β (hexCoordS e₁ e₂ x) (hexCoordT e₁ e₂ x) ∧
        hexL2 α β (hexCoordS e₁ e₂ x) (hexCoordT e₁ e₂ x) < -α) ∧
      (-(1 + α - β) ≤ hexL3 α β (hexCoordS e₁ e₂ x) (hexCoordT e₁ e₂ x) ∧
        hexL3 α β (hexCoordS e₁ e₂ x) (hexCoordT e₁ e₂ x) < 1 + α - β) := by
  exact Iff.rfl

/-- Every point of `hexTile e₁ e₂ α β` has basis coordinates strictly inside `(-1, 1)`
when `α < 0` and `0 < β`. -/
theorem hexTile_coord_abs_lt_one {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hα₂ : α < 0) (hβ₁ : 0 < β) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexTile e₁ e₂ α β) :
    |hexCoordS e₁ e₂ x| < 1 ∧ |hexCoordT e₁ e₂ x| < 1 := by
  rw [mem_hexTile_iff] at hx
  rcases hx with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
  set s := hexCoordS e₁ e₂ x
  set t := hexCoordT e₁ e₂ x
  have hs_eq := hexL1_add_hexL3 α β s t
  have ht_eq := hexL2_add_hexL3 α β s t
  rw [abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma hexTile_box_00 {α β u v : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 0)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (ha : hexL1 α β u v ≤ β) (hb : hexL2 α β u v < -α) (hc : hexL3 α β u v < 1 + α - β) :
    (-β < hexL1 α β u v ∧ hexL1 α β u v ≤ β) ∧ (α ≤ hexL2 α β u v ∧ hexL2 α β u v < -α) ∧
      (-(1 + α - β) ≤ hexL3 α β u v ∧ hexL3 α β u v < 1 + α - β) := by
  have h1a : 0 < 1 + 2 * α := by linarith
  have h1b : 0 < 1 - 2 * β := by linarith
  have hab : 0 < 2 * (β - α) - 1 := by linarith
  have id_u : (1 + 2 * α) * hexL2 α β u v - 2 * α * hexL1 α β u v =
      (2 * (β - α) - 1) * u := by simp only [hexL1, hexL2]; ring
  have id_v : (1 - 2 * β) * hexL1 α β u v + 2 * β * hexL2 α β u v =
      (2 * (β - α) - 1) * v := by simp only [hexL1, hexL2]; ring
  have ha_lo : -β < hexL1 α β u v := by
    have hmul := mul_lt_mul_of_pos_left hb h1a
    have hu_nn : 0 ≤ (2 * (β - α) - 1) * u := mul_nonneg hab.le hu0
    have hm : (-α) * (-(1 + 2 * α)) < (-α) * (2 * hexL1 α β u v) := by linarith
    linarith [lt_of_mul_lt_mul_left hm (by linarith : 0 ≤ -α)]
  have hb_lo : α ≤ hexL2 α β u v := by
    have hmul := mul_le_mul_of_nonneg_left ha h1b.le
    have hv_nn : 0 ≤ (2 * (β - α) - 1) * v := mul_nonneg hab.le hv0
    have hm : β * (-(1 - 2 * β)) ≤ β * (2 * hexL2 α β u v) := by linarith
    linarith [le_of_mul_le_mul_left hm (by linarith : 0 < β)]
  have hc_nn : 0 ≤ hexL3 α β u v := by
    have t1 := mul_nonneg h1b.le hu0
    have t2 := mul_nonneg h1a.le hv0
    have hL3 : hexL3 α β u v = (1 - 2 * β) * u + (1 + 2 * α) * v := rfl
    linarith
  exact ⟨⟨ha_lo, ha⟩, ⟨hb_lo, hb⟩, ⟨by linarith, hc⟩⟩

private lemma hexTile_box_01 {α β u v : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 0)
    (hβ₁ : 0 < β) (hβ₂ : β < 1 / 2) (hu0 : 0 ≤ u) (hv1 : v < 1)
    (ha : hexL1 α β u v ≤ β - (1 + 2 * α)) (hb : -α ≤ hexL2 α β u v) :
    (-β < hexL1 α β u (v - 1) ∧ hexL1 α β u (v - 1) ≤ β) ∧
      (α ≤ hexL2 α β u (v - 1) ∧ hexL2 α β u (v - 1) < -α) ∧
      (-(1 + α - β) ≤ hexL3 α β u (v - 1) ∧ hexL3 α β u (v - 1) < 1 + α - β) := by
  have h1a : 0 < 1 + 2 * α := by linarith
  have h1b : 0 < 1 - 2 * β := by linarith
  have hL1 : hexL1 α β u (v - 1) = hexL1 α β u v + (1 + 2 * α) := by simp [hexL1]; ring
  have hL2 : hexL2 α β u (v - 1) = hexL2 α β u v + 2 * α := by simp [hexL2]; ring
  have hL3 : hexL3 α β u (v - 1) = hexL3 α β u v - (1 + 2 * α) := by simp [hexL3]; ring
  have hb_up : hexL2 α β u v < -2 * α := by
    have t1 := mul_nonneg h1b.le hu0
    have t2 := mul_lt_mul_of_pos_left hv1 (by linarith : 0 < -2 * α)
    have hL2' : hexL2 α β u v = -(1 - 2 * β) * u - 2 * α * v := rfl
    linarith
  have h1_lo : -β < hexL1 α β u v + (1 + 2 * α) := by
    have id_true : (1 + 2 * α) * (hexL1 α β u v + (1 + 2 * α)) =
        2 * β * (1 + 2 * α) * u + (1 + 2 * α) * (1 + 2 * α) * (1 - v) := by
      simp only [hexL1]; ring
    have a1 : 0 ≤ 2 * β * (1 + 2 * α) * u := mul_nonneg (mul_nonneg (by linarith) h1a.le) hu0
    have a2 : 0 < (1 + 2 * α) * (1 + 2 * α) * (1 - v) := mul_pos (mul_pos h1a h1a) (by linarith)
    have hm : (1 + 2 * α) * 0 < (1 + 2 * α) * (hexL1 α β u v + (1 + 2 * α)) := by linarith
    linarith [lt_of_mul_lt_mul_left hm h1a.le]
  have h3_lo : -(1 + α - β) ≤ hexL3 α β u v - (1 + 2 * α) := by
    have id_cb : (-2 * α) * (hexL3 α β u v - (1 + 2 * α)) - (1 + 2 * α) * hexL2 α β u v =
        (1 - 2 * β) * u + 2 * α * (1 + 2 * α) := by simp only [hexL2, hexL3]; ring
    have t1 := mul_nonneg h1b.le hu0
    have t2 := mul_le_mul_of_nonneg_left hb h1a.le
    have hm : (-α) * (-(1 + 2 * α)) ≤ (-α) * (2 * (hexL3 α β u v - (1 + 2 * α))) := by linarith
    linarith [le_of_mul_le_mul_left hm (by linarith : 0 < -α)]
  have h3_up : hexL3 α β u v - (1 + 2 * α) < 1 + α - β := by
    have id_ca : 2 * β * hexL3 α β u v - (1 - 2 * β) * hexL1 α β u v = (1 + 2 * α) * v := by
      simp only [hexL1, hexL3]; ring
    have t1 := mul_lt_mul_of_pos_left hv1 h1a
    have t2 := mul_le_mul_of_nonneg_left ha h1b.le
    have t3 : (1 - 2 * β) * (β - (1 + 2 * α)) + (1 + 2 * α) < 2 * β * (2 + 3 * α - β) := by
      nlinarith [mul_pos h1a hβ₁]
    have hmul : 2 * β * hexL3 α β u v < 2 * β * (2 + 3 * α - β) := by linarith
    linarith [lt_of_mul_lt_mul_left hmul (by linarith : 0 ≤ 2 * β)]
  rw [hL1, hL2, hL3]
  exact ⟨⟨h1_lo, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h3_lo, h3_up⟩⟩

private lemma hexTile_box_10 {α β u v : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 0)
    (hβ₁ : 0 < β) (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (hu1 : u < 1) (hv0 : 0 ≤ v)
    (ha : β < hexL1 α β u v) (hb : hexL2 α β u v < -α - (1 - 2 * β)) :
    (-β < hexL1 α β (u - 1) v ∧ hexL1 α β (u - 1) v ≤ β) ∧
      (α ≤ hexL2 α β (u - 1) v ∧ hexL2 α β (u - 1) v < -α) ∧
      (-(1 + α - β) ≤ hexL3 α β (u - 1) v ∧ hexL3 α β (u - 1) v < 1 + α - β) := by
  have h1a : 0 < 1 + 2 * α := by linarith
  have h1b : 0 < 1 - 2 * β := by linarith
  have hab : 0 < 2 * (β - α) - 1 := by linarith
  have hL1 : hexL1 α β (u - 1) v = hexL1 α β u v - 2 * β := by simp [hexL1]; ring
  have hL2 : hexL2 α β (u - 1) v = hexL2 α β u v + (1 - 2 * β) := by simp [hexL2]; ring
  have hL3 : hexL3 α β (u - 1) v = hexL3 α β u v - (1 - 2 * β) := by simp [hexL3]; ring
  have ha_up : hexL1 α β u v < 2 * β := by
    have t1 := mul_lt_mul_of_pos_left hu1 (by linarith : 0 < 2 * β)
    have t2 := mul_nonneg h1a.le hv0
    have hL1' : hexL1 α β u v = 2 * β * u - (1 + 2 * α) * v := rfl
    linarith
  have h2_lo : α ≤ hexL2 α β u v + (1 - 2 * β) := by
    have id_v : (1 - 2 * β) * (hexL1 α β u v - 2 * β) +
        2 * β * (hexL2 α β u v + (1 - 2 * β)) = (2 * (β - α) - 1) * v := by
      simp only [hexL1, hexL2]; ring
    have t1 := mul_neg_of_pos_of_neg h1b (by linarith : hexL1 α β u v - 2 * β < 0)
    have t2 := mul_nonneg hab.le hv0
    have hm : 2 * β * 0 < 2 * β * (hexL2 α β u v + (1 - 2 * β)) := by linarith
    linarith [lt_of_mul_lt_mul_left hm (by linarith : 0 ≤ 2 * β)]
  have h3_lo : -(1 + α - β) ≤ hexL3 α β u v - (1 - 2 * β) := by
    have id_ca : 2 * β * (hexL3 α β u v - (1 - 2 * β)) - (1 - 2 * β) * hexL1 α β u v =
        (1 + 2 * α) * v - 2 * β * (1 - 2 * β) := by simp only [hexL1, hexL3]; ring
    have t1 := mul_nonneg h1a.le hv0
    have t2 := mul_lt_mul_of_pos_left ha h1b
    have hm : β * (-(1 - 2 * β)) < β * (2 * (hexL3 α β u v - (1 - 2 * β))) := by linarith
    linarith [lt_of_mul_lt_mul_left hm hβ₁.le]
  have h3_up : hexL3 α β u v - (1 - 2 * β) < 1 + α - β := by
    have id_cb : (-2 * α) * hexL3 α β u v - (1 + 2 * α) * hexL2 α β u v = (1 - 2 * β) * u := by
      simp only [hexL2, hexL3]; ring
    have t1 := mul_lt_mul_of_pos_left hu1 h1b
    have t2 := mul_lt_mul_of_pos_left hb h1a
    have t3 : (1 + 2 * α) * (-α - (1 - 2 * β)) + (1 - 2 * β) < (-2 * α) * (2 + α - 3 * β) := by
      nlinarith [mul_pos h1b (by linarith : 0 < -α)]
    have hmul : (-2 * α) * hexL3 α β u v < (-2 * α) * (2 + α - 3 * β) := by linarith
    linarith [lt_of_mul_lt_mul_left hmul (by linarith : 0 ≤ -2 * α)]
  rw [hL1, hL2, hL3]
  exact ⟨⟨by linarith, by linarith⟩, ⟨h2_lo, by linarith⟩, ⟨h3_lo, h3_up⟩⟩

private lemma hexTile_box_11 {α β u v : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 0)
    (hβ₁ : 0 < β) (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (hu1 : u < 1) (hv1 : v < 1)
    (ha : β - (1 + 2 * α) < hexL1 α β u v) (hb : -α - (1 - 2 * β) ≤ hexL2 α β u v)
    (hc : 1 + α - β ≤ hexL3 α β u v) :
    (-β < hexL1 α β (u - 1) (v - 1) ∧ hexL1 α β (u - 1) (v - 1) ≤ β) ∧
      (α ≤ hexL2 α β (u - 1) (v - 1) ∧ hexL2 α β (u - 1) (v - 1) < -α) ∧
      (-(1 + α - β) ≤ hexL3 α β (u - 1) (v - 1) ∧ hexL3 α β (u - 1) (v - 1) < 1 + α - β) := by
  set u₁ := 1 - u; set v₁ := 1 - v
  have h1a : 0 < 1 + 2 * α := by linarith
  have h1b : 0 < 1 - 2 * β := by linarith
  have hab : 0 < 2 * (β - α) - 1 := by linarith
  have ha_neg : hexL1 α β (u - 1) (v - 1) = -hexL1 α β u₁ v₁ := by
    simp only [u₁, v₁, hexL1]; ring
  have hb_neg : hexL2 α β (u - 1) (v - 1) = -hexL2 α β u₁ v₁ := by
    simp only [u₁, v₁, hexL2]; ring
  have hc_neg : hexL3 α β (u - 1) (v - 1) = -hexL3 α β u₁ v₁ := by
    simp only [u₁, v₁, hexL3]; ring
  have ha₁_lt : hexL1 α β u₁ v₁ < β := by
    have h : hexL1 α β u₁ v₁ = 2 * β - (1 + 2 * α) - hexL1 α β u v := by
      simp [u₁, v₁, hexL1]; ring
    linarith
  have hb₁_le : hexL2 α β u₁ v₁ ≤ -α := by
    have h : hexL2 α β u₁ v₁ = -(1 - 2 * β) - 2 * α - hexL2 α β u v := by
      simp [u₁, v₁, hexL2]; ring
    linarith
  have hc₁_le : hexL3 α β u₁ v₁ ≤ 1 + α - β := by
    have h : hexL3 α β u₁ v₁ = (1 - 2 * β) + (1 + 2 * α) - hexL3 α β u v := by
      simp [u₁, v₁, hexL3]; ring
    linarith
  have ha₁_lo : -β ≤ hexL1 α β u₁ v₁ := by
    have id_u : (1 + 2 * α) * hexL2 α β u₁ v₁ - 2 * α * hexL1 α β u₁ v₁ =
        (2 * (β - α) - 1) * u₁ := by simp only [hexL1, hexL2]; ring
    have t1 := mul_le_mul_of_nonneg_left hb₁_le h1a.le
    have t2 := mul_pos hab (by linarith : 0 < u₁)
    have hm : (-α) * (-(1 + 2 * α)) < (-α) * (2 * hexL1 α β u₁ v₁) := by linarith
    linarith [lt_of_mul_lt_mul_left hm (by linarith : 0 ≤ -α)]
  have hb₁_lo : α < hexL2 α β u₁ v₁ := by
    have id_v : (1 - 2 * β) * hexL1 α β u₁ v₁ + 2 * β * hexL2 α β u₁ v₁ =
        (2 * (β - α) - 1) * v₁ := by simp only [hexL1, hexL2]; ring
    have t1 := mul_lt_mul_of_pos_left ha₁_lt h1b
    have t2 := mul_pos hab (by linarith : 0 < v₁)
    have hm : β * (-(1 - 2 * β)) < β * (2 * hexL2 α β u₁ v₁) := by linarith
    linarith [lt_of_mul_lt_mul_left hm hβ₁.le]
  have hc₁_pos : 0 < hexL3 α β u₁ v₁ := by
    have t1 := mul_pos h1b (by linarith : 0 < u₁)
    have t2 := mul_pos h1a (by linarith : 0 < v₁)
    have hL3' : hexL3 α β u₁ v₁ = (1 - 2 * β) * u₁ + (1 + 2 * α) * v₁ := rfl
    linarith
  rw [ha_neg, hb_neg, hc_neg]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma hexTile_unitSquare_exists {α β u v : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 0)
    (hβ₁ : 0 < β) (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ∃ dm dn : ℤ,
      (-β < hexL1 α β (u - (dm : ℝ)) (v - (dn : ℝ)) ∧
        hexL1 α β (u - (dm : ℝ)) (v - (dn : ℝ)) ≤ β) ∧
      (α ≤ hexL2 α β (u - (dm : ℝ)) (v - (dn : ℝ)) ∧
        hexL2 α β (u - (dm : ℝ)) (v - (dn : ℝ)) < -α) ∧
      (-(1 + α - β) ≤ hexL3 α β (u - (dm : ℝ)) (v - (dn : ℝ)) ∧
        hexL3 α β (u - (dm : ℝ)) (v - (dn : ℝ)) < 1 + α - β) := by
  set a := hexL1 α β u v; set b := hexL2 α β u v; set c := hexL3 α β u v
  have h1a : 0 < 1 + 2 * α := by linarith
  have h1b : 0 < 1 - 2 * β := by linarith
  have hab : 0 < 2 * (β - α) - 1 := by linarith
  have hid : (1 - 2 * β) * a + (1 + 2 * α) * b = (2 * (β - α) - 1) * c := by
    dsimp [a, b, c, hexL1, hexL2, hexL3]; ring
  by_cases hc : c < 1 + α - β
  · by_cases ha : a ≤ β
    · by_cases hb : b < -α
      · exact ⟨0, 0, by simpa using hexTile_box_00 hα₁ hα₂ hβ₂ hαβ hu0 hv0 ha hb hc⟩
      · have hV1 : (1 - 2 * β) * (a - (β - (1 + 2 * α))) + (1 + 2 * α) * (b - (-α)) =
            (2 * (β - α) - 1) * (c - (1 + α - β)) := by linear_combination hid
        have h1 := mul_neg_of_pos_of_neg hab (by linarith : c - (1 + α - β) < 0)
        have h2 := mul_nonneg h1a.le (by linarith : 0 ≤ b - (-α))
        have ha_up : a ≤ β - (1 + 2 * α) := by
          have hlt := lt_of_mul_lt_mul_left (by linarith : (1 - 2 * β) * (a - (β - (1 + 2 * α))) <
            (1 - 2 * β) * 0) h1b.le
          linarith
        exact ⟨0, 1, by simpa using hexTile_box_01 hα₁ hα₂ hβ₁ hβ₂ hu0 hv1 ha_up (not_lt.mp hb)⟩
    · have ha_gt := not_le.mp ha
      have hV0 : (1 - 2 * β) * (a - β) + (1 + 2 * α) * (b - (-α - (1 - 2 * β))) =
          (2 * (β - α) - 1) * (c - (1 + α - β)) := by linear_combination hid
      have h1 := mul_neg_of_pos_of_neg hab (by linarith : c - (1 + α - β) < 0)
      have h2 := mul_pos h1b (by linarith : 0 < a - β)
      have hb_lt : b < -α - (1 - 2 * β) := by
        have hlt := lt_of_mul_lt_mul_left (by linarith : (1 + 2 * α) * (b - (-α - (1 - 2 * β))) <
          (1 + 2 * α) * 0) h1a.le
        linarith
      exact ⟨1, 0, by simpa using hexTile_box_10 hα₁ hα₂ hβ₁ hβ₂ hαβ hu1 hv0 ha_gt hb_lt⟩
  · have hc_ge := not_lt.mp hc
    have h1 := mul_nonneg hab.le (by linarith : 0 ≤ c - (1 + α - β))
    by_cases ha : a ≤ β - (1 + 2 * α)
    · have hV1 : (1 - 2 * β) * (a - (β - (1 + 2 * α))) + (1 + 2 * α) * (b - (-α)) =
          (2 * (β - α) - 1) * (c - (1 + α - β)) := by linear_combination hid
      have h2 := mul_nonpos_of_nonneg_of_nonpos h1b.le (by linarith : a - (β - (1 + 2 * α)) ≤ 0)
      have hb_ge : -α ≤ b := by
        have hle := le_of_mul_le_mul_left (by linarith : (1 + 2 * α) * 0 ≤ (1 + 2 * α) * (b - (-α)))
          h1a
        linarith
      exact ⟨0, 1, by simpa using hexTile_box_01 hα₁ hα₂ hβ₁ hβ₂ hu0 hv1 ha hb_ge⟩
    · have ha_gt := not_le.mp ha
      by_cases hb : b < -α - (1 - 2 * β)
      · have hV0 : (1 - 2 * β) * (a - β) + (1 + 2 * α) * (b - (-α - (1 - 2 * β))) =
            (2 * (β - α) - 1) * (c - (1 + α - β)) := by linear_combination hid
        have h2 := mul_neg_of_pos_of_neg h1a (by linarith : b - (-α - (1 - 2 * β)) < 0)
        have ha_gt_b : β < a := by
          have hlt := lt_of_mul_lt_mul_left (by linarith : (1 - 2 * β) * 0 < (1 - 2 * β) * (a - β))
            h1b.le
          linarith
        exact ⟨1, 0, by simpa using hexTile_box_10 hα₁ hα₂ hβ₁ hβ₂ hαβ hu1 hv0 ha_gt_b hb⟩
      · exact ⟨1, 1, by
          simpa using hexTile_box_11 hα₁ hα₂ hβ₁ hβ₂ hαβ hu1 hv1 ha_gt (not_lt.mp hb) hc_ge⟩

/-- Every point `x : EuclideanSpace ℝ (Fin 2)` has a unique `(m, n) : ℤ × ℤ` such that
`x - (m : ℝ) • e₁ - (n : ℝ) • e₂ ∈ hexTile e₁ e₂ α β`. -/
theorem hexTile_partition {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃! p : ℤ × ℤ, x - (p.1 : ℝ) • e₁ - (p.2 : ℝ) • e₂ ∈ hexTile e₁ e₂ α β := by
  set s := hexCoordS e₁ e₂ x; set t := hexCoordT e₁ e₂ x
  let m₀ : ℤ := ⌊s⌋; let n₀ : ℤ := ⌊t⌋
  have hu0 : 0 ≤ s - (m₀ : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hu1 : s - (m₀ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)
  have hv0 : 0 ≤ t - (n₀ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have hv1 : t - (n₀ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  obtain ⟨dm, dn, hex⟩ := hexTile_unitSquare_exists hα₁ hα₂ hβ₁ hβ₂ hαβ hu0 hu1 hv0 hv1
  have hm₀_mem : x - ((m₀ + dm : ℤ) : ℝ) • e₁ - ((n₀ + dn : ℤ) : ℝ) • e₂ ∈
      hexTile e₁ e₂ α β := by
    rw [mem_hexTile_iff, hexCoordS_sub_smul hdet, hexCoordT_sub_smul hdet]
    push_cast
    rwa [show s - ((m₀ : ℝ) + (dm : ℝ)) = s - (m₀ : ℝ) - (dm : ℝ) by ring,
      show t - ((n₀ : ℝ) + (dn : ℝ)) = t - (n₀ : ℝ) - (dn : ℝ) by ring]
  refine ⟨(m₀ + dm, n₀ + dn), hm₀_mem, ?_⟩
  rintro ⟨m, n⟩ hmn
  set y₁ := x - (m : ℝ) • e₁ - (n : ℝ) • e₂
  set y₂ := x - ((m₀ + dm : ℤ) : ℝ) • e₁ - ((n₀ + dn : ℤ) : ℝ) • e₂
  have h1 := hexTile_coord_abs_lt_one hα₂ hβ₁ hmn
  have h2 := hexTile_coord_abs_lt_one hα₂ hβ₁ hm₀_mem
  have hds : hexCoordS e₁ e₂ y₂ - hexCoordS e₁ e₂ y₁ = ((m - (m₀ + dm) : ℤ) : ℝ) := by
    rw [hexCoordS_sub_smul hdet, hexCoordS_sub_smul hdet]; push_cast; ring
  have hdt : hexCoordT e₁ e₂ y₂ - hexCoordT e₁ e₂ y₁ = ((n - (n₀ + dn) : ℤ) : ℝ) := by
    rw [hexCoordT_sub_smul hdet, hexCoordT_sub_smul hdet]; push_cast; ring
  have hdm_abs : |((m - (m₀ + dm) : ℤ) : ℝ)| < 2 := by
    rw [← hds]
    exact (abs_sub _ _).trans_lt (by linarith [h2.1, h1.1])
  have hdn_abs : |((n - (n₀ + dn) : ℤ) : ℝ)| < 2 := by
    rw [← hdt]
    exact (abs_sub _ _).trans_lt (by linarith [h2.2, h1.2])
  have hdm_int : m - (m₀ + dm) = -1 ∨ m - (m₀ + dm) = 0 ∨ m - (m₀ + dm) = 1 := by
    rw [abs_lt] at hdm_abs
    have hlo : (-2 : ℤ) < m - (m₀ + dm) := by exact_mod_cast hdm_abs.1
    have hhi : m - (m₀ + dm) < (2 : ℤ) := by exact_mod_cast hdm_abs.2
    omega
  have hdn_int : n - (n₀ + dn) = -1 ∨ n - (n₀ + dn) = 0 ∨ n - (n₀ + dn) = 1 := by
    rw [abs_lt] at hdn_abs
    have hlo : (-2 : ℤ) < n - (n₀ + dn) := by exact_mod_cast hdn_abs.1
    have hhi : n - (n₀ + dn) < (2 : ℤ) := by exact_mod_cast hdn_abs.2
    omega
  rw [mem_hexTile_iff] at hmn hm₀_mem
  rcases hmn with ⟨⟨h1a, h1b⟩, ⟨h1c, h1d⟩, ⟨h1e, h1f⟩⟩
  rcases hm₀_mem with ⟨⟨h2a, h2b⟩, ⟨h2c, h2d⟩, ⟨h2e, h2f⟩⟩
  have hL1_bd : -2 * β < hexL1 α β ((m - (m₀ + dm) : ℤ) : ℝ) ((n - (n₀ + dn) : ℤ) : ℝ) ∧
      hexL1 α β ((m - (m₀ + dm) : ℤ) : ℝ) ((n - (n₀ + dn) : ℤ) : ℝ) < 2 * β := by
    rw [← hds, ← hdt]; simp only [hexL1_def] at h1a h1b h2a h2b ⊢; constructor <;> linarith
  have hL2_bd : 2 * α < hexL2 α β ((m - (m₀ + dm) : ℤ) : ℝ) ((n - (n₀ + dn) : ℤ) : ℝ) ∧
      hexL2 α β ((m - (m₀ + dm) : ℤ) : ℝ) ((n - (n₀ + dn) : ℤ) : ℝ) < -2 * α := by
    rw [← hds, ← hdt]; simp only [hexL2_def] at h1c h1d h2c h2d ⊢; constructor <;> linarith
  have hL3_bd : -2 * (1 + α - β) < hexL3 α β ((m - (m₀ + dm) : ℤ) : ℝ)
        ((n - (n₀ + dn) : ℤ) : ℝ) ∧
      hexL3 α β ((m - (m₀ + dm) : ℤ) : ℝ) ((n - (n₀ + dn) : ℤ) : ℝ) < 2 * (1 + α - β) := by
    rw [← hds, ← hdt]; simp only [hexL3_def] at h1e h1f h2e h2f ⊢; constructor <;> linarith
  rcases hdm_int with hm | hm | hm <;> rcases hdn_int with hn | hn | hn
  · exfalso; rw [hm, hn] at hL3_bd; norm_num [hexL3] at hL3_bd; linarith
  · exfalso; rw [hm, hn] at hL1_bd; norm_num [hexL1] at hL1_bd
  · exfalso; rw [hm, hn] at hL1_bd; norm_num [hexL1] at hL1_bd; linarith
  · exfalso; rw [hm, hn] at hL2_bd; norm_num [hexL2] at hL2_bd
  · exact Prod.ext (by omega) (by omega)
  · exfalso; rw [hm, hn] at hL2_bd; norm_num [hexL2] at hL2_bd
  · exfalso; rw [hm, hn] at hL1_bd; norm_num [hexL1] at hL1_bd; linarith
  · exfalso; rw [hm, hn] at hL1_bd; norm_num [hexL1] at hL1_bd
  · exfalso; rw [hm, hn] at hL3_bd; norm_num [hexL3] at hL3_bd; linarith

end TileAndPartition

/-! ### Convex Hull Containment -/

section ConvexHullContainment

private noncomputable def hexStdVert (α β : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[α + 1, β] | 1 => !₂[-α, 1 - β] | 2 => !₂[α, β]
  | 3 => !₂[-α - 1, -β] | 4 => !₂[α, β - 1] | 5 => !₂[-α, -β]

private noncomputable def hexStdPoly (α β : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  ⟨hexStdVert α β⟩

private lemma hexStdPoly_areaForm (α β : ℝ) (i : Fin 6) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm ((hexStdPoly α β).edgeVec i)
        (y -ᵥ hexStdPoly α β i) =
      match i with
      | 0 => (1 + α - β) - hexL3 α β (y 0) (y 1)
      | 1 => (-α) - hexL2 α β (y 0) (y 1)
      | 2 => hexL1 α β (y 0) (y 1) + β
      | 3 => (1 + α - β) + hexL3 α β (y 0) (y 1)
      | 4 => hexL2 α β (y 0) (y 1) - α
      | 5 => β - hexL1 α β (y 0) (y 1) := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;>
    simp [hexStdPoly, hexStdVert, hexL1_def, hexL2_def, hexL3_def, finRotate_apply] <;>
    ring

private lemma hexStdPoly_isStrictlyPosConvex {α β : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 0)
    (hβ₁ : 0 < β) (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) :
    (hexStdPoly α β).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, hexStdPoly_areaForm]
  fin_cases i <;> fin_cases k <;> simp [finRotate_apply] at hki hkr ⊢
  all_goals simp [hexStdPoly, hexStdVert, hexL1_def, hexL2_def, hexL3_def]; linarith

private noncomputable def hexBasisMap (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := y 0 • e₁ + y 1 • e₂
  map_add' y₁ y₂ := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c y := by
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]

private lemma hexBasisMap_hexStdPoly (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    (hexStdPoly α β).map (hexBasisMap e₁ e₂).toAffineMap = ⟨hexVertex e₁ e₂ α β⟩ := by
  ext i k
  rw [map_apply]
  change (hexStdVert α β i 0 • e₁ + hexStdVert α β i 1 • e₂) k = hexVertex e₁ e₂ α β i k
  fin_cases i <;> simp [hexStdVert, hexVertex_apply]

/-- The half-open tile `hexTile e₁ e₂ α β` is contained in the convex hull of the six vertices
`hexVertex e₁ e₂ α β`. -/
theorem hexTile_subset_convexHull {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) :
    hexTile e₁ e₂ α β ⊆ convexHull ℝ (Set.range (hexVertex e₁ e₂ α β)) := by
  intro x hx
  rw [mem_hexTile_iff] at hx
  rcases hx with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
  set y : EuclideanSpace ℝ (Fin 2) := !₂[hexCoordS e₁ e₂ x, hexCoordT e₁ e₂ x]
  have hy_hull : y ∈ (hexStdPoly α β).hull ℝ := by
    have hstrict := hexStdPoly_isStrictlyPosConvex hα₁ hα₂ hβ₁ hβ₂ hαβ
    rw [hstrict.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
    intro i
    rw [mem_closedEdgeHalfPlane_iff, hexStdPoly_areaForm]
    fin_cases i <;> simp [y] <;> linarith
  have hx_map : hexBasisMap e₁ e₂ y = x := hexCoordS_smul_add_hexCoordT_smul hdet x
  have hx_hull : x ∈ ((hexStdPoly α β).map (hexBasisMap e₁ e₂).toAffineMap).hull ℝ := by
    rw [hull_map]
    exact ⟨y, hy_hull, hx_map⟩
  rwa [hexBasisMap_hexStdPoly, hull_def, vertexSet_def] at hx_hull

end ConvexHullContainment

end Papers.arxiv_2301_13695
