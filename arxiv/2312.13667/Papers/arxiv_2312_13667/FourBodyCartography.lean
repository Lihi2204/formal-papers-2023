module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13667.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Four-Body Weyl Chamber Cartography on Cube and Tetrahedron

Formalization of Sections 4.2 and 4.3 (and Figures 5–9) of M. Znojil, *Calogero-like model
without rearrangement symmetry* (`arXiv:2312.13667v1`), developed under standard Lean axioms:

* `Papers.arxiv_2312_13667.cubeProj4`, `com4`, and `cubeUnproj4`: orthonormal relative
  coordinates `(u_0, u_1, u_2) ∈ ℝ^3` on the center-of-mass-free hyperplane
  `comFreeSubspace 4 ⊂ ℝ^4`, identifying the 6 two-particle collision hyperplanes `x_m = x_n`
  with the 6 diagonal planes `u_i = ±u_j`.
* `Papers.arxiv_2312_13667.cubeTriangleToPerm`: explicit bijection between the 24 subdivided
  triangles of the auxiliary cube `[-1/2, 1/2]^3` and the 24 Weyl chambers `W_a`
  (`a : Perm (Fin 4)`).
* `Papers.arxiv_2312_13667.lemma_seven_geometric_uniqueness` and
  `lemma_seven_unique_cube_allocation`: geometric and combinatorial uniqueness of the cube
  triangle allocation determined by the 4 positive particle-axis vertices (`Lemma 7`).
* `Papers.arxiv_2312_13667.unique_two_coloring_four`: uniqueness (up to color swap) of the
  all-barriers-asymmetric 2-coloring of the 24 chambers via permutation parity (`Section 4.3`).
* `Papers.arxiv_2312_13667.shortThreeDigit`, `shortTwoDigit`, `tetLongLength`,
  `tetMiddleLength`, and `tetShortLength`: shortened tetrahedral chamber notations and the
  `12 + 12 + 12 = 36` singular boundary lengths `α = 1/√3`, `β = 1/2`, `γ = 1/√12`.
-/

public section

namespace Papers.arxiv_2312_13667

open scoped BigOperators
open Set

/-! ### 1. Orthonormal Relative Coordinates `(u_0, u_1, u_2) ∈ ℝ^3` and Collision Planes -/

/-- Orthonormal relative coordinates `(u_0, u_1, u_2) ∈ ℝ^3` on `ℝ^4` (`Section 4.2`, `A = 4`
analogue of `Eq. (13)`). -/
@[expose] noncomputable def cubeProj4 (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 + x 1 - x 2 - x 3) / 2,
    (x 0 - x 1 + x 2 - x 3) / 2,
    (x 0 - x 1 - x 2 + x 3) / 2]

/-- Orthonormal center-of-mass coordinate `R = (x_0 + x_1 + x_2 + x_3) / 2` on `ℝ^4`. -/
@[expose] noncomputable def com4 (x : Fin 4 → ℝ) : ℝ :=
  (x 0 + x 1 + x 2 + x 3) / 2

/-- Inverse of `cubeProj4` mapping `u ∈ ℝ^3` into the center-of-mass-free plane `com4 x = 0`. -/
@[expose] noncomputable def cubeUnproj4 (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(u 0 + u 1 + u 2) / 2,
    (u 0 - u 1 - u 2) / 2,
    (-u 0 + u 1 - u 2) / 2,
    (-u 0 - u 1 + u 2) / 2]

@[simp] theorem cubeProj4_zero (x : Fin 4 → ℝ) :
    cubeProj4 x 0 = (x 0 + x 1 - x 2 - x 3) / 2 := rfl
@[simp] theorem cubeProj4_one (x : Fin 4 → ℝ) : cubeProj4 x 1 = (x 0 - x 1 + x 2 - x 3) / 2 := rfl
@[simp] theorem cubeProj4_two (x : Fin 4 → ℝ) : cubeProj4 x 2 = (x 0 - x 1 - x 2 + x 3) / 2 := rfl
@[simp] theorem cubeUnproj4_zero (u : Fin 3 → ℝ) : cubeUnproj4 u 0 = (u 0 + u 1 + u 2) / 2 := rfl
@[simp] theorem cubeUnproj4_one (u : Fin 3 → ℝ) : cubeUnproj4 u 1 = (u 0 - u 1 - u 2) / 2 := rfl
@[simp] theorem cubeUnproj4_two (u : Fin 3 → ℝ) : cubeUnproj4 u 2 = (-u 0 + u 1 - u 2) / 2 := rfl
@[simp] theorem cubeUnproj4_three (u : Fin 3 → ℝ) :
    cubeUnproj4 u 3 = (-u 0 - u 1 + u 2) / 2 := rfl

/-- Orthogonality of `(com4, cubeProj4)` on `ℝ^4`. -/
theorem cubeProj4_orthogonality (x : Fin 4 → ℝ) :
    com4 x ^ 2 + (cubeProj4 x 0) ^ 2 + (cubeProj4 x 1) ^ 2 + (cubeProj4 x 2) ^ 2 =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  simp only [com4, cubeProj4_zero, cubeProj4_one, cubeProj4_two]
  ring

@[simp] theorem com4_cubeUnproj4 (u : Fin 3 → ℝ) : com4 (cubeUnproj4 u) = 0 := by
  simp only [com4, cubeUnproj4_zero, cubeUnproj4_one, cubeUnproj4_two, cubeUnproj4_three]
  ring

@[simp] theorem cubeProj4_cubeUnproj4 (u : Fin 3 → ℝ) :
    cubeProj4 (cubeUnproj4 u) = u := by
  ext i; fin_cases i <;>
    simp [cubeProj4, cubeUnproj4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem cubeUnproj4_cubeProj4 {x : Fin 4 → ℝ} (hx : com4 x = 0) :
    cubeUnproj4 (cubeProj4 x) = x := by
  have hsum : x 0 + x 1 + x 2 + x 3 = 0 := by simp only [com4] at hx; linarith
  ext m; fin_cases m <;>
    (simp [cubeUnproj4, cubeProj4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

theorem cubeProj4_sub_01 (x : Fin 4 → ℝ) : x 0 - x 1 = cubeProj4 x 1 + cubeProj4 x 2 := by
  simp only [cubeProj4_one, cubeProj4_two]; ring

theorem cubeProj4_sub_23 (x : Fin 4 → ℝ) : x 2 - x 3 = cubeProj4 x 1 - cubeProj4 x 2 := by
  simp only [cubeProj4_one, cubeProj4_two]; ring

theorem cubeProj4_sub_02 (x : Fin 4 → ℝ) : x 0 - x 2 = cubeProj4 x 0 + cubeProj4 x 2 := by
  simp only [cubeProj4_zero, cubeProj4_two]; ring

theorem cubeProj4_sub_13 (x : Fin 4 → ℝ) : x 1 - x 3 = cubeProj4 x 0 - cubeProj4 x 2 := by
  simp only [cubeProj4_zero, cubeProj4_two]; ring

theorem cubeProj4_sub_03 (x : Fin 4 → ℝ) : x 0 - x 3 = cubeProj4 x 0 + cubeProj4 x 1 := by
  simp only [cubeProj4_zero, cubeProj4_one]; ring

theorem cubeProj4_sub_12 (x : Fin 4 → ℝ) : x 1 - x 2 = cubeProj4 x 0 - cubeProj4 x 1 := by
  simp only [cubeProj4_zero, cubeProj4_one]; ring

private lemma pair_eq_iff_diag4 (x : Fin 4 → ℝ) {m n : Fin 4} (hmn : m < n) (hEq : x m = x n) :
    cubeProj4 x 1 = -cubeProj4 x 2 ∨ cubeProj4 x 1 = cubeProj4 x 2 ∨
    cubeProj4 x 0 = -cubeProj4 x 2 ∨ cubeProj4 x 0 = cubeProj4 x 2 ∨
    cubeProj4 x 0 = -cubeProj4 x 1 ∨ cubeProj4 x 0 = cubeProj4 x 1 := by
  fin_cases m <;> fin_cases n <;> simp at hmn
  · left; have : x 0 = x 1 := hEq; linarith [cubeProj4_sub_01 x]
  · right; right; left; have : x 0 = x 2 := hEq; linarith [cubeProj4_sub_02 x]
  · right; right; right; right; left; have : x 0 = x 3 := hEq; linarith [cubeProj4_sub_03 x]
  · right; right; right; right; right; have : x 1 = x 2 := hEq; linarith [cubeProj4_sub_12 x]
  · right; right; right; left; have : x 1 = x 3 := hEq; linarith [cubeProj4_sub_13 x]
  · right; left; have : x 2 = x 3 := hEq; linarith [cubeProj4_sub_23 x]

/-- The 6 collision hyperplanes `x_m = x_n` (`m < n`) correspond under `cubeProj4` to the
6 diagonal planes `u_i = u_j` and `u_i = -u_j` (`0 ≤ i < j ≤ 2`). -/
theorem mem_collisionLocus4_iff (x : Fin 4 → ℝ) :
    x ∈ collisionLocus 4 ↔
      cubeProj4 x 1 = -cubeProj4 x 2 ∨ cubeProj4 x 1 = cubeProj4 x 2 ∨
      cubeProj4 x 0 = -cubeProj4 x 2 ∨ cubeProj4 x 0 = cubeProj4 x 2 ∨
      cubeProj4 x 0 = -cubeProj4 x 1 ∨ cubeProj4 x 0 = cubeProj4 x 1 := by
  rw [mem_collisionLocus_iff_not_injective]
  simp only [Function.Injective, not_forall]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n, hEq, hne⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact pair_eq_iff_diag4 x hlt hEq
    · exact False.elim (hne rfl)
    · exact pair_eq_iff_diag4 x hgt hEq.symm
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, 1, by linarith [cubeProj4_sub_01 x], by decide⟩
    · exact ⟨2, 3, by linarith [cubeProj4_sub_23 x], by decide⟩
    · exact ⟨0, 2, by linarith [cubeProj4_sub_02 x], by decide⟩
    · exact ⟨1, 3, by linarith [cubeProj4_sub_13 x], by decide⟩
    · exact ⟨0, 3, by linarith [cubeProj4_sub_03 x], by decide⟩
    · exact ⟨1, 2, by linarith [cubeProj4_sub_12 x], by decide⟩

/-! ### 2. Cube Vertices, 24 Subdivided Cube Triangles, and Chamber Bijection -/

/-- Positive particle-axis vertex `(x_m)` on the auxiliary cube `[-1/2, 1/2]^3` (`Figure 5`). -/
@[expose] noncomputable def posAxisCubeVertex : Fin 4 → Fin 3 → ℝ
  | 0 => ![1 / 2, 1 / 2, 1 / 2]
  | 1 => ![1 / 2, -(1 / 2), -(1 / 2)]
  | 2 => ![-(1 / 2), 1 / 2, -(1 / 2)]
  | 3 => ![-(1 / 2), -(1 / 2), 1 / 2]

/-- Negative particle-axis vertex `-(x_m)` on the auxiliary cube `[-1/2, 1/2]^3`. -/
@[expose] noncomputable def negAxisCubeVertex (m : Fin 4) : Fin 3 → ℝ :=
  -posAxisCubeVertex m

theorem cubeProj4_posAxisRay (m : Fin 4) :
    cubeProj4 (fun k => if k = m then (3 / 4 : ℝ) else -(1 / 4 : ℝ)) = posAxisCubeVertex m := by
  fin_cases m <;> ext i <;> fin_cases i <;>
    simp [cubeProj4, posAxisCubeVertex] <;> norm_num

theorem cubeProj4_negAxisRay (m : Fin 4) :
    cubeProj4 (fun k => if k = m then -(3 / 4 : ℝ) else (1 / 4 : ℝ)) = negAxisCubeVertex m := by
  fin_cases m <;> ext i <;> fin_cases i <;>
    simp [cubeProj4, negAxisCubeVertex, posAxisCubeVertex] <;> norm_num

/-- Ordered pair `(a, b)` of the two tangent axes of a cube face orthogonal to `axis : Fin 3`. -/
@[expose] def cubeOtherAxes : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- Open interior of one of the 24 subdivided cube triangles `T = (axis, pos, s)`:
on face `u_axis = ±1/2`, quadrant `s : Fin 4` is cut by the two face diagonals `u_a = ±u_b`. -/
@[expose] def cubeTriangleInterior (T : Fin 3 × Bool × Fin 4) : Set (Fin 3 → ℝ) :=
  let axis := T.1
  let pos := T.2.1
  let s := T.2.2
  let a := (cubeOtherAxes axis).1
  let b := (cubeOtherAxes axis).2
  {u | u axis = (if pos then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∧
    match s with
    | 0 => |u b| < u a ∧ u a < 1 / 2
    | 1 => |u a| < u b ∧ u b < 1 / 2
    | 2 => |u b| < -u a ∧ -u a < 1 / 2
    | 3 => |u a| < -u b ∧ -u b < 1 / 2}

/-- Explicit interior barycenter witness of cube triangle `T`. -/
@[expose] noncomputable def cubeTriangleCenter (T : Fin 3 × Bool × Fin 4) : Fin 3 → ℝ :=
  fun i =>
    if i = T.1 then (if T.2.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    else if i = (cubeOtherAxes T.1).1 then
      match T.2.2 with | 0 => 1 / 4 | 2 => -(1 / 4) | _ => 0
    else
      match T.2.2 with | 1 => 1 / 4 | 3 => -(1 / 4) | _ => 0

theorem cubeTriangleCenter_mem_interior (T : Fin 3 × Bool × Fin 4) :
    cubeTriangleCenter T ∈ cubeTriangleInterior T := by
  rcases T with ⟨axis, pos, s⟩
  fin_cases axis <;> fin_cases pos <;> fin_cases s <;>
    simp [cubeTriangleInterior, cubeTriangleCenter, cubeOtherAxes] <;> norm_num

/-- Set of 3 vertices (face center and two cube corners) of subdivided cube triangle `T`. -/
noncomputable def cubeTriangleVertices (T : Fin 3 × Bool × Fin 4) : Set (Fin 3 → ℝ) :=
  let axis := T.1
  let sgn : ℝ := if T.2.1 then 1 / 2 else -(1 / 2)
  let a := (cubeOtherAxes axis).1
  let mkPt (va vb : ℝ) : Fin 3 → ℝ := fun i =>
    if i = axis then sgn else if i = a then va else vb
  {mkPt 0 0} ∪
    match T.2.2 with
    | 0 => {mkPt (1 / 2) (1 / 2), mkPt (1 / 2) (-(1 / 2))}
    | 1 => {mkPt (1 / 2) (1 / 2), mkPt (-(1 / 2)) (1 / 2)}
    | 2 => {mkPt (-(1 / 2)) (1 / 2), mkPt (-(1 / 2)) (-(1 / 2))}
    | 3 => {mkPt (-(1 / 2)) (-(1 / 2)), mkPt (1 / 2) (-(1 / 2))}

private def cubeTriangleTuple : (Fin 3 × Bool × Fin 4) → Fin 4 → Fin 4
  | (0, true, 0) => ![3, 2, 1, 0]  | (0, true, 1) => ![2, 3, 1, 0]
  | (0, true, 2) => ![2, 3, 0, 1]  | (0, true, 3) => ![3, 2, 0, 1]
  | (0, false, 0) => ![1, 0, 3, 2] | (0, false, 1) => ![1, 0, 2, 3]
  | (0, false, 2) => ![0, 1, 2, 3] | (0, false, 3) => ![0, 1, 3, 2]
  | (1, true, 0) => ![3, 1, 2, 0]  | (1, true, 1) => ![1, 3, 2, 0]
  | (1, true, 2) => ![1, 3, 0, 2]  | (1, true, 3) => ![3, 1, 0, 2]
  | (1, false, 0) => ![2, 0, 3, 1] | (1, false, 1) => ![2, 0, 1, 3]
  | (1, false, 2) => ![0, 2, 1, 3] | (1, false, 3) => ![0, 2, 3, 1]
  | (2, true, 0) => ![2, 1, 3, 0]  | (2, true, 1) => ![1, 2, 3, 0]
  | (2, true, 2) => ![1, 2, 0, 3]  | (2, true, 3) => ![2, 1, 0, 3]
  | (2, false, 0) => ![3, 0, 2, 1] | (2, false, 1) => ![3, 0, 1, 2]
  | (2, false, 2) => ![0, 3, 1, 2] | (2, false, 3) => ![0, 3, 2, 1]

private def cubeTriangleInvTuple (T : Fin 3 × Bool × Fin 4) : Fin 4 → Fin 4 :=
  fun m =>
    let p := cubeTriangleTuple T
    if p 0 == m then 0 else if p 1 == m then 1 else if p 2 == m then 2 else 3

private def permToCubeTriangle (a : Equiv.Perm (Fin 4)) : Fin 3 × Bool × Fin 4 :=
  let (axis, pos) : Fin 3 × Bool :=
    if (a 2 == 0 || a 3 == 0) && (a 2 == 1 || a 3 == 1) then (0, true)
    else if (a 0 == 0 || a 1 == 0) && (a 0 == 1 || a 1 == 1) then (0, false)
    else if (a 2 == 0 || a 3 == 0) && (a 2 == 2 || a 3 == 2) then (1, true)
    else if (a 0 == 0 || a 1 == 0) && (a 0 == 2 || a 1 == 2) then (1, false)
    else if (a 2 == 0 || a 3 == 0) && (a 2 == 3 || a 3 == 3) then (2, true)
    else (2, false)
  let s : Fin 4 :=
    match pos, decide (a 0 < a 1), decide (a 2 < a 3) with
    | true, false, false | false, false, false => 0
    | true, true, false | false, false, true => 1
    | true, true, true | false, true, true => 2
    | true, false, true | false, true, false => 3
  (axis, pos, s)

/-- Explicit bijection between the 24 subdivided cube triangles and the 24 Weyl chamber labels
`Equiv.Perm (Fin 4)` (`Figure 5 rothab.eps`, `Figure 7 circum.eps`). -/
def cubeTriangleToPerm : (Fin 3 × Bool × Fin 4) ≃ Equiv.Perm (Fin 4) where
  toFun T :=
    ⟨cubeTriangleTuple T, cubeTriangleInvTuple T,
      by fin_cases T <;> decide, by fin_cases T <;> decide⟩
  invFun := permToCubeTriangle
  left_inv T := by fin_cases T <;> decide
  right_inv a := by revert a; decide

private lemma cubeUnproj4_chain_of_mem_interior (T : Fin 3 × Bool × Fin 4) {u : Fin 3 → ℝ}
    (hu : u ∈ cubeTriangleInterior T) :
    let p := cubeTriangleToPerm T
    cubeUnproj4 u (p 0) < cubeUnproj4 u (p 1) ∧
    cubeUnproj4 u (p 1) < cubeUnproj4 u (p 2) ∧
    cubeUnproj4 u (p 2) < cubeUnproj4 u (p 3) := by
  dsimp only [cubeTriangleToPerm, Equiv.coe_fn_mk]
  rcases T with ⟨axis, pos, s⟩
  fin_cases axis <;> fin_cases pos <;> fin_cases s <;>
    simp only [cubeTriangleInterior, cubeOtherAxes, mem_ofPred_eq, ↓reduceIte,
      Bool.false_eq_true, abs_lt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cubeTriangleTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, cubeUnproj4_zero, cubeUnproj4_one,
      cubeUnproj4_two, cubeUnproj4_three] at hu ⊢ <;>
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Every interior point of cube triangle `T` lifts via `cubeUnproj4` into the open Weyl chamber
`openWeylChamber (cubeTriangleToPerm T)`. -/
theorem cubeUnproj4_mem_openWeylChamber_of_mem_interior (T : Fin 3 × Bool × Fin 4)
    {u : Fin 3 → ℝ} (hu : u ∈ cubeTriangleInterior T) :
    cubeUnproj4 u ∈ openWeylChamber (cubeTriangleToPerm T) := by
  obtain ⟨h01, h12, h23⟩ := cubeUnproj4_chain_of_mem_interior T hu
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h01
  · exact lt_trans h01 h12
  · exact lt_trans (lt_trans h01 h12) h23
  · exact h12
  · exact lt_trans h12 h23
  · exact h23

private lemma posAxisCubeVertex_mem_self (T : Fin 3 × Bool × Fin 4) :
    posAxisCubeVertex (cubeTriangleToPerm T 3) ∈ cubeTriangleVertices T := by
  dsimp only [cubeTriangleToPerm, Equiv.coe_fn_mk]
  rcases T with ⟨axis, pos, s⟩
  fin_cases axis <;> fin_cases pos <;> fin_cases s <;>
    simp [cubeTriangleVertices, cubeOtherAxes, posAxisCubeVertex, cubeTriangleTuple,
      funext_iff, Fin.forall_fin_succ]

private lemma cubeTriangleVertices_posAxis_unique (T : Fin 3 × Bool × Fin 4) {m : Fin 4}
    (hm : posAxisCubeVertex m ∈ cubeTriangleVertices T) :
    m = cubeTriangleToPerm T 3 := by
  dsimp only [cubeTriangleToPerm, Equiv.coe_fn_mk]
  rcases T with ⟨axis, pos, s⟩
  fin_cases axis <;> fin_cases pos <;> fin_cases s <;> fin_cases m <;>
    simp only [cubeTriangleVertices, cubeOtherAxes, posAxisCubeVertex, cubeTriangleTuple,
      mem_union, mem_singleton_iff, mem_insert_iff, ↓reduceIte, Bool.false_eq_true,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hm ⊢ <;>
    rcases hm with h | h | h <;>
    (exfalso
     have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
     simp only [div_eq_mul_inv] at h0 h1 h2; norm_num at *)

theorem posAxisCubeVertex_mem_cubeTriangleVertices_iff (T : Fin 3 × Bool × Fin 4) (m : Fin 4) :
    posAxisCubeVertex m ∈ cubeTriangleVertices T ↔ cubeTriangleToPerm T 3 = m :=
  ⟨fun hm => (cubeTriangleVertices_posAxis_unique T hm).symm,
   fun hm => hm ▸ posAxisCubeVertex_mem_self T⟩

/-! ### 3. Lemma 7: Uniqueness of the Cube Triangle Allocation -/

/-- **Lemma 7 (Geometric uniqueness)**: any labeling `L` of the 24 cube triangles whose chambers
meet the `cubeUnproj4`-lifts of the triangle interiors coincides with `cubeTriangleToPerm`. -/
theorem lemma_seven_geometric_uniqueness
    {L : (Fin 3 × Bool × Fin 4) → Equiv.Perm (Fin 4)}
    (hL : ∀ T, ∃ u ∈ cubeTriangleInterior T, cubeUnproj4 u ∈ openWeylChamber (L T)) :
    L = cubeTriangleToPerm := by
  ext T : 1
  rcases hL T with ⟨u, hu_int, hu_L⟩
  have hu_can := cubeUnproj4_mem_openWeylChamber_of_mem_interior T hu_int
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_openWeylChamber hne) hu_L hu_can

/-- Adjacent cube triangle across the face diagonal incident to the positive axis vertex. -/
def diagPosNeighbor : Fin 3 × Bool × Fin 4 → Fin 3 × Bool × Fin 4
  | (axis, true, 0) => (axis, true, 1)  | (axis, true, 1) => (axis, true, 0)
  | (axis, true, 2) => (axis, true, 3)  | (axis, true, 3) => (axis, true, 2)
  | (axis, false, 0) => (axis, false, 3) | (axis, false, 1) => (axis, false, 2)
  | (axis, false, 2) => (axis, false, 1) | (axis, false, 3) => (axis, false, 0)

/-- Adjacent cube triangle across the face diagonal incident to the negative axis vertex. -/
def diagNegNeighbor : Fin 3 × Bool × Fin 4 → Fin 3 × Bool × Fin 4
  | (axis, true, 0) => (axis, true, 3)  | (axis, true, 1) => (axis, true, 2)
  | (axis, true, 2) => (axis, true, 1)  | (axis, true, 3) => (axis, true, 0)
  | (axis, false, 0) => (axis, false, 1) | (axis, false, 1) => (axis, false, 0)
  | (axis, false, 2) => (axis, false, 3) | (axis, false, 3) => (axis, false, 2)

/-- Adjacent cube triangle across the outer cube edge of `T` (on the neighboring cube face). -/
def cubeEdgeNeighbor (T : Fin 3 × Bool × Fin 4) : Fin 3 × Bool × Fin 4 :=
  let nextAxis :=
    if T.2.2 == 0 || T.2.2 == 2 then (cubeOtherAxes T.1).1 else (cubeOtherAxes T.1).2
  let nextPos := T.2.2 == 0 || T.2.2 == 1
  let nextS : Fin 4 :=
    if T.1 == (cubeOtherAxes nextAxis).1 then (if T.2.1 then 0 else 2)
    else (if T.2.1 then 1 else 3)
  (nextAxis, nextPos, nextS)

theorem cubeTriangleToPerm_diagPosNeighbor (T : Fin 3 × Bool × Fin 4) :
    cubeTriangleToPerm (diagPosNeighbor T) = cubeTriangleToPerm T * Equiv.swap 0 1 := by
  fin_cases T <;> decide

theorem cubeTriangleToPerm_diagNegNeighbor (T : Fin 3 × Bool × Fin 4) :
    cubeTriangleToPerm (diagNegNeighbor T) = cubeTriangleToPerm T * Equiv.swap 2 3 := by
  fin_cases T <;> decide

theorem cubeTriangleToPerm_cubeEdgeNeighbor (T : Fin 3 × Bool × Fin 4) :
    cubeTriangleToPerm (cubeEdgeNeighbor T) = cubeTriangleToPerm T * Equiv.swap 1 2 := by
  fin_cases T <;> decide

/-- **Lemma 7 (`\label{lemmajedna}`, combinatorial uniqueness)**: fixing the 4 positive half-line
vertices `(x_1), (x_2), (x_3), (x_4)` on the cube together with the adjacent-transposition
edge-crossing rule uniquely determines the allocation `L = cubeTriangleToPerm`. -/
theorem lemma_seven_unique_cube_allocation
    {L : (Fin 3 × Bool × Fin 4) → Equiv.Perm (Fin 4)}
    (hpos : ∀ T m, posAxisCubeVertex m ∈ cubeTriangleVertices T → L T 3 = m)
    (hdiagPos : ∀ T, L (diagPosNeighbor T) = L T * Equiv.swap 0 1)
    (hdiagNeg : ∀ T, L (diagNegNeighbor T) = L T * Equiv.swap 2 3)
    (hedge : ∀ T, L (cubeEdgeNeighbor T) = L T * Equiv.swap 1 2) :
    L = cubeTriangleToPerm := by
  have hL3 : ∀ T, L T 3 = cubeTriangleToPerm T 3 := fun T =>
    hpos T (cubeTriangleToPerm T 3) ((posAxisCubeVertex_mem_cubeTriangleVertices_iff T _).mpr rfl)
  have hidx0 : Equiv.swap (0 : Fin 4) 1 (Equiv.swap 1 2 (Equiv.swap 2 3 3)) = 0 := by decide
  have hidx2 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  ext T i
  fin_cases i
  · have h3 := hL3 (diagNegNeighbor (cubeEdgeNeighbor (diagPosNeighbor T)))
    rw [hdiagNeg, hedge, hdiagPos, cubeTriangleToPerm_diagNegNeighbor,
      cubeTriangleToPerm_cubeEdgeNeighbor, cubeTriangleToPerm_diagPosNeighbor] at h3
    simp only [Equiv.Perm.mul_apply, hidx0] at h3; exact congrArg Fin.val h3
  · have h3 := hL3 (diagNegNeighbor (cubeEdgeNeighbor T))
    rw [hdiagNeg, hedge, cubeTriangleToPerm_diagNegNeighbor,
      cubeTriangleToPerm_cubeEdgeNeighbor] at h3
    simp only [Equiv.Perm.mul_apply] at h3; exact congrArg Fin.val h3
  · have h3 := hL3 (diagNegNeighbor T)
    rw [hdiagNeg, cubeTriangleToPerm_diagNegNeighbor] at h3
    simp only [Equiv.Perm.mul_apply, hidx2] at h3; exact congrArg Fin.val h3
  · exact congrArg Fin.val (hL3 T)

/-! ### 4. Unique All-Barriers-Asymmetric 2-Coloring at `A = 4` (`Figure 6 rgroth.eps`) -/

/-- A 2-coloring of the 24 four-body Weyl chambers is all-barriers-asymmetric if every shared
wall `W_a | W_{a s_r}` (`r ∈ {0, 1, 2}`) separates chambers of opposite colors (`Section 4.3`). -/
@[expose] def AllBarriersAsymmetricColoring4 (c : Equiv.Perm (Fin 4) → Bool) : Prop :=
  ∀ (a : Equiv.Perm (Fin 4)) (r : Fin 3), c a ≠ c (a * Equiv.swap r.castSucc r.succ)

/-- Canonical parity 2-coloring of `Perm (Fin 4)` (`true` for even / "right", `false` for odd /
"left", matching `Figure 6 rgroth.eps`). -/
@[expose] def parityColoring4 (a : Equiv.Perm (Fin 4)) : Bool :=
  decide (Equiv.Perm.sign a = 1)

theorem parityColoring4_is_allBarriersAsymmetric :
    AllBarriersAsymmetricColoring4 parityColoring4 := by
  intro a r
  have hne : r.castSucc ≠ r.succ := Fin.ne_of_lt r.castSucc_lt_succ
  have hsign : Equiv.Perm.sign (a * Equiv.swap r.castSucc r.succ) = -Equiv.Perm.sign a := by
    rw [map_mul, Equiv.Perm.sign_swap hne, mul_neg_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;>
    simp [parityColoring4, hsign, h]

private def adjSwap4 (r : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap r.castSucc r.succ

private def permWord4 (a : Equiv.Perm (Fin 4)) : List (Fin 3) :=
  let p0 := if a 3 == 0 then [2, 1, 0]
    else if a 2 == 0 then [1, 0] else if a 1 == 0 then [0] else []
  let b := a * (p0.map adjSwap4).prod
  let p1 := if b 3 == 1 then [2, 1] else if b 2 == 1 then [1] else []
  let c := b * (p1.map adjSwap4).prod
  let p2 := if c 3 == 2 then [2] else []
  (p0 ++ p1 ++ p2).reverse

private theorem permWord4_prod (a : Equiv.Perm (Fin 4)) :
    ((permWord4 a).map adjSwap4).prod = a := by revert a; decide

private theorem agree_of_allBarriersAsymmetric {c c' : Equiv.Perm (Fin 4) → Bool}
    (hc : AllBarriersAsymmetricColoring4 c) (hc' : AllBarriersAsymmetricColoring4 c')
    (h1 : c 1 = c' 1) (a : Equiv.Perm (Fin 4)) : c a = c' a := by
  have hstep : ∀ {f : Equiv.Perm (Fin 4) → Bool}, AllBarriersAsymmetricColoring4 f →
      ∀ x r, f (x * adjSwap4 r) = !f x := by
    intro f hf x r
    have h := hf x r
    cases hfx : f x <;> cases hfxr : f (x * adjSwap4 r) <;> simp_all [adjSwap4]
  have hwalk : ∀ (l : List (Fin 3)) (x : Equiv.Perm (Fin 4)),
      c x = c' x → c (x * (l.map adjSwap4).prod) = c' (x * (l.map adjSwap4).prod) := by
    intro l
    induction l with
    | nil => intro x hx; simpa using hx
    | cons r rs ih =>
      intro x hx
      simpa [List.map_cons, List.prod_cons, mul_assoc] using
        ih (x * adjSwap4 r) (by rw [hstep hc, hstep hc', hx])
  simpa [permWord4_prod a] using hwalk (permWord4 a) 1 h1

/-- **Unique 2-coloring at `A = 4` (`Section 4.3`)**: up to exchanging the two colors,
`parityColoring4` is the unique 2-coloring of the 24 Weyl chambers making all 36 barriers
left-right asymmetric. -/
theorem unique_two_coloring_four {c : Equiv.Perm (Fin 4) → Bool}
    (hc : AllBarriersAsymmetricColoring4 c) :
    c = parityColoring4 ∨ c = fun a => !(parityColoring4 a) := by
  have hneg : AllBarriersAsymmetricColoring4 (fun a => !(parityColoring4 a)) := fun a r h =>
    parityColoring4_is_allBarriersAsymmetric a r (by simpa using h)
  cases hc1 : c 1
  · right; ext a; exact agree_of_allBarriersAsymmetric hc hneg (by simp [hc1, parityColoring4]) a
  · left; ext a
    exact agree_of_allBarriersAsymmetric hc parityColoring4_is_allBarriersAsymmetric
      (by simp [hc1, parityColoring4]) a

/-! ### 5. Tetrahedral Projection, Shortened Codes, and 36 Edge Lengths (`Figures 8 & 9`) -/

/-- Nearest tetrahedron vertex `(i)` (`a 0`, smallest coordinate) of chamber `a` (`Figure 8`). -/
@[expose] def leadingVertex (a : Equiv.Perm (Fin 4)) : Fin 4 := a 0

/-- Shortened 3-digit notation `jkl` (`(a 1, a 2, a 3)`) of chamber `a`
(`Figure 8 kodeda.eps`). -/
@[expose] def shortThreeDigit (a : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 :=
  (a 1, a 2, a 3)

/-- Further shortened 2-digit notation `jk` (`(a 1, a 2)`) of chamber `a`
(`Figure 9 kodex.eps`). -/
@[expose] def shortTwoDigit (a : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 :=
  (a 1, a 2)

/-- Opposite face-center label `[l]` (`a 3`, largest coordinate) of chamber `a` (`Figure 9`). -/
@[expose] def trailingFaceCenter (a : Equiv.Perm (Fin 4)) : Fin 4 := a 3

theorem leadingVertex_shortThreeDigit_injective :
    Function.Injective (fun a : Equiv.Perm (Fin 4) => (leadingVertex a, shortThreeDigit a)) := by
  intro a b h
  simp only [leadingVertex, shortThreeDigit, Prod.mk.injEq] at h
  ext i
  fin_cases i <;> tauto

theorem shortThreeDigit_injective : Function.Injective shortThreeDigit := by
  intro a b h
  revert a b; decide

theorem twoDigitCode_injective :
    Function.Injective (fun a : Equiv.Perm (Fin 4) =>
      (leadingVertex a, shortTwoDigit a, trailingFaceCenter a)) := by
  intro a b h
  simp only [leadingVertex, shortTwoDigit, trailingFaceCenter, Prod.mk.injEq] at h
  ext i
  fin_cases i <;> tauto

/-- Vertices of the unit-edge regular tetrahedron in `ℝ^3` obtained by scaling `posAxisCubeVertex`
by `1 / √2` (`Section 4.3`). -/
@[expose] noncomputable def tetVertex (m : Fin 4) : Fin 3 → ℝ :=
  (1 / Real.sqrt 2) • posAxisCubeVertex m

/-- Long singular boundary length `α = 1 / √3` connecting `(i)` to `[l]` (`Section 4.3`). -/
@[expose] noncomputable def tetLongLength : ℝ := 1 / Real.sqrt 3

/-- Middle singular boundary length `β = 1 / 2` along tetrahedron edges (`Section 4.3`). -/
@[expose] noncomputable def tetMiddleLength : ℝ := 1 / 2

/-- Short singular boundary length `γ = 1 / √12` connecting `[l]` to edge midpoints. -/
@[expose] noncomputable def tetShortLength : ℝ := 1 / Real.sqrt 12

theorem tetVertex_sq_dist_eq_one {m n : Fin 4} (hmn : m ≠ n) :
    ∑ k : Fin 3, (tetVertex m k - tetVertex n k) ^ 2 = 1 := by
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 2⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  fin_cases m <;> fin_cases n <;> simp at hmn <;>
    simp only [Fin.sum_univ_three, tetVertex, posAxisCubeVertex, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply] <;>
    (ring_nf; simp [hinv2]; norm_num)

private lemma tet_coord_sq_identities (u v w : ℝ) :
    9 * (u - 1 / 3 * (u + v + w)) ^ 2 = 2 * (u - v) ^ 2 + 2 * (u - w) ^ 2 - (v - w) ^ 2 ∧
    4 * (u - 1 / 2 * (u + v)) ^ 2 = (u - v) ^ 2 ∧
    36 * (1 / 2 * (u + v) - 1 / 3 * (u + v + w)) ^ 2 =
      2 * (u - w) ^ 2 + 2 * (v - w) ^ 2 - (u - v) ^ 2 :=
  ⟨by ring, by ring, by ring⟩

theorem tetChamber_edge_sq_lengths (a : Equiv.Perm (Fin 4)) :
    let vVert := tetVertex (a 0)
    let vMid := (1 / 2 : ℝ) • (tetVertex (a 0) + tetVertex (a 1))
    let vFace := (1 / 3 : ℝ) • (tetVertex (a 0) + tetVertex (a 1) + tetVertex (a 2))
    (∑ k : Fin 3, (vVert k - vFace k) ^ 2) = tetLongLength ^ 2 ∧
    (∑ k : Fin 3, (vVert k - vMid k) ^ 2) = tetMiddleLength ^ 2 ∧
    (∑ k : Fin 3, (vMid k - vFace k) ^ 2) = tetShortLength ^ 2 := by
  have h01 : ∑ k : Fin 3, (tetVertex (a 0) k - tetVertex (a 1) k) ^ 2 = 1 :=
    tetVertex_sq_dist_eq_one (a.injective.ne (by decide))
  have h02 : ∑ k : Fin 3, (tetVertex (a 0) k - tetVertex (a 2) k) ^ 2 = 1 :=
    tetVertex_sq_dist_eq_one (a.injective.ne (by decide))
  have h12 : ∑ k : Fin 3, (tetVertex (a 1) k - tetVertex (a 2) k) ^ 2 = 1 :=
    tetVertex_sq_dist_eq_one (a.injective.ne (by decide))
  have hval3 : tetLongLength ^ 2 = 1 / 3 := by
    simp only [tetLongLength, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hval12 : tetShortLength ^ 2 = 1 / 12 := by
    simp only [tetShortLength, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  dsimp only
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    tetMiddleLength] at h01 h02 h12 ⊢
  let v0 := tetVertex (a 0); let v1 := tetVertex (a 1); let v2 := tetVertex (a 2)
  obtain ⟨hL0, hM0, hS0⟩ := tet_coord_sq_identities (v0 0) (v1 0) (v2 0)
  obtain ⟨hL1, hM1, hS1⟩ := tet_coord_sq_identities (v0 1) (v1 1) (v2 1)
  obtain ⟨hL2, hM2, hS2⟩ := tet_coord_sq_identities (v0 2) (v1 2) (v2 2)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Right-triangle Pythagorean identity `β^2 + γ^2 = α^2` (`1/4 + 1/12 = 1/3`) for each
subdivided tetrahedral triangle (`Section 4.3`). -/
theorem tetRightTriangle_pythagoras :
    tetMiddleLength ^ 2 + tetShortLength ^ 2 = tetLongLength ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  simp only [tetMiddleLength, tetShortLength, tetLongLength, div_pow, one_pow, hsq3, hsq12]
  norm_num

/-- Unordered singular boundary wall of type `r : Fin 3` (`0` short `γ`, `1` long `α`,
`2` middle `β`) separating chambers `a` and `a * Equiv.swap r.castSucc r.succ`. -/
def wallPair4 (r : Fin 3) (a : Equiv.Perm (Fin 4)) : Sym2 (Equiv.Perm (Fin 4)) :=
  s(a, a * adjSwap4 r)

private lemma wallPair4_eq_iff {r r' : Fin 3} {a b : Equiv.Perm (Fin 4)} :
    wallPair4 r a = wallPair4 r' b ↔ r = r' ∧ (b = a ∨ b = a * adjSwap4 r) := by
  have hrr_of : ∀ {s s' : Fin 3}, adjSwap4 s * adjSwap4 s' = 1 → s = s' := by
    intro s s' h; fin_cases s <;> fin_cases s' <;> first | rfl | (exfalso; revert h; decide)
  simp only [wallPair4, Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1
      have hswap : adjSwap4 r * adjSwap4 r' = 1 := by
        have h' : adjSwap4 r = adjSwap4 r' := mul_left_cancel h2
        rw [← h']; simp [adjSwap4]
      exact ⟨hrr_of hswap, Or.inl rfl⟩
    · have hswap : adjSwap4 r * adjSwap4 r' = 1 := by
        calc adjSwap4 r * adjSwap4 r' = a⁻¹ * (a * adjSwap4 r * adjSwap4 r') := by group
          _ = a⁻¹ * (b * adjSwap4 r') := by rw [← h2]
          _ = a⁻¹ * a := by rw [h1]
          _ = 1 := inv_mul_cancel a
      have hrr := hrr_of hswap; subst hrr
      exact ⟨rfl, Or.inr h2.symm⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by simp [adjSwap4, mul_assoc], rfl⟩

private lemma card_wallPair4_type (r : Fin 3) :
    (Finset.univ.image (wallPair4 r)).card = 12 := by
  let S : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun a => a r.castSucc < a r.succ
  have himg : Finset.univ.image (wallPair4 r) = S.image (wallPair4 r) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter]
    refine ⟨?_, fun ⟨a, _, he⟩ => ⟨a, he⟩⟩
    rintro ⟨a, rfl⟩
    by_cases hlt : a r.castSucc < a r.succ
    · exact ⟨a, hlt, rfl⟩
    · have hne : a r.castSucc ≠ a r.succ := a.injective.ne (Fin.ne_of_lt r.castSucc_lt_succ)
      exact ⟨a * adjSwap4 r, by simpa [adjSwap4] using lt_of_le_of_ne (not_lt.mp hlt) hne.symm,
        wallPair4_eq_iff.mpr ⟨rfl, Or.inr (by simp [adjSwap4, mul_assoc])⟩⟩
  rw [himg, Finset.card_image_of_injOn]
  · fin_cases r <;> decide
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at ha hb
    rcases (wallPair4_eq_iff.mp hab).2 with rfl | rfl
    · rfl
    · simp only [adjSwap4, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hb
      omega

/-- Exact count of the `12 + 12 + 12 = 36` singular boundary segments on the subdivided
tetrahedron (`Section 4.3`). -/
theorem card_tetSingularWalls :
    (Finset.univ.image (wallPair4 0)).card = 12 ∧
    (Finset.univ.image (wallPair4 1)).card = 12 ∧
    (Finset.univ.image (wallPair4 2)).card = 12 ∧
    (Finset.univ.biUnion fun r : Fin 3 => Finset.univ.image (wallPair4 r)).card = 36 := by
  refine ⟨card_wallPair4_type 0, card_wallPair4_type 1, card_wallPair4_type 2, ?_⟩
  rw [Finset.card_biUnion]
  · simp [card_wallPair4_type]
  · intro r _ r' _ hne
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp he' with ⟨b, _, hab⟩
    exact hne (wallPair4_eq_iff.mp hab).1.symm

/-- Shared tetrahedral boundary segment and exact squared length for each wall type `r ∈ {0, 1, 2}`
(`Section 4.3`, `Figures 8 & 9`):
* `r = 0` (`wallPair4 0 a`): fixes the edge midpoint and face center (`[l]`), giving a short
  segment of length `γ = 1/√12`;
* `r = 1` (`wallPair4 1 a`): fixes vertex `(i)` and face center `[l]` while reordering `(j, k)`,
  giving a long segment `(i)[l]` of length `α = 1/√3`;
* `r = 2` (`wallPair4 2 a`): fixes vertex `(i)` and the edge midpoint, giving a middle segment
  of length `β = 1/2`. -/
theorem wallPair4_tet_shared_segment (a : Equiv.Perm (Fin 4)) :
    let vVert := fun b : Equiv.Perm (Fin 4) => tetVertex (b 0)
    let vMid := fun b : Equiv.Perm (Fin 4) => (1 / 2 : ℝ) • (tetVertex (b 0) + tetVertex (b 1))
    let vFace := fun b : Equiv.Perm (Fin 4) =>
      (1 / 3 : ℝ) • (tetVertex (b 0) + tetVertex (b 1) + tetVertex (b 2))
    let b0 := a * Equiv.swap (0 : Fin 4) 1
    let b1 := a * Equiv.swap (1 : Fin 4) 2
    let b2 := a * Equiv.swap (2 : Fin 4) 3
    (wallPair4 0 a = s(a, b0) ∧ vMid b0 = vMid a ∧ vFace b0 = vFace a ∧
      (∑ k : Fin 3, (vMid a k - vFace a k) ^ 2) = tetShortLength ^ 2) ∧
    (wallPair4 1 a = s(a, b1) ∧ leadingVertex b1 = leadingVertex a ∧
      trailingFaceCenter b1 = trailingFaceCenter a ∧ vVert b1 = vVert a ∧ vFace b1 = vFace a ∧
      (∑ k : Fin 3, (vVert a k - vFace a k) ^ 2) = tetLongLength ^ 2) ∧
    (wallPair4 2 a = s(a, b2) ∧ vVert b2 = vVert a ∧ vMid b2 = vMid a ∧
      (∑ k : Fin 3, (vVert a k - vMid a k) ^ 2) = tetMiddleLength ^ 2) := by
  have hlen := tetChamber_edge_sq_lengths a
  have h01_0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have h01_1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have h01_2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have h12_0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h12_1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have h12_2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have h12_3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have h23_0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have h23_1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  refine ⟨⟨rfl, ?_, ?_, hlen.2.2⟩, ⟨rfl, ?_, ?_, ?_, ?_, hlen.1⟩, ⟨rfl, ?_, ?_, hlen.2.1⟩⟩
  · simp only [Equiv.Perm.mul_apply, h01_0, h01_1, add_comm]
  · simp only [Equiv.Perm.mul_apply, h01_0, h01_1, h01_2]; rw [add_comm (tetVertex (a 1))]
  · simp only [leadingVertex, Equiv.Perm.mul_apply, h12_0]
  · simp only [trailingFaceCenter, Equiv.Perm.mul_apply, h12_3]
  · simp only [Equiv.Perm.mul_apply, h12_0]
  · simp only [Equiv.Perm.mul_apply, h12_0, h12_1, h12_2]; rw [add_right_comm]
  · simp only [Equiv.Perm.mul_apply, h23_0]
  · simp only [Equiv.Perm.mul_apply, h23_0, h23_1]

end Papers.arxiv_2312_13667
