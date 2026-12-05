module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Vavpetič, Emil Žagar, "Optimal
   approximation of spherical squares by tensor product quadratic B\'ezier patches",
   arXiv:2303.04434 (v1), https://arxiv.org/abs/2303.04434. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Definitions for Optimal Quadratic Bézier Approximation of Spherical Squares

This module defines the geometric setup, quadratic Bernstein basis on `[-1, 1]`, symmetric
control net, tensor-product quadratic Bézier patch, radial and simplified radial error functions,
side and diagonal restrictions, and minimax optimality predicates on the angle set and on the
parameter square `[-1, 1]^2`.

## Main declarations

* `Papers.«arxiv-2303.04434».bernsteinQuad`: quadratic Bernstein basis polynomials on `[-1, 1]`.
* `Papers.«arxiv-2303.04434».IsAdmissibleSquareParam`: admissibility `0 < a ≤ √2 / 2` for the
  projected half-side length `a` of a spherical square on the unit sphere in `ℝ³`.
* `Papers.«arxiv-2303.04434».sphericalSquareControlPoint`: symmetric `3 × 3` control net
  `b_{ij}(a, α, β)` in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2303.04434».bezierSquarePatch`: tensor-product quadratic Bézier patch
  `p(u, v, α, β)` parameterized on `[-1, 1]^2`.
* `Papers.«arxiv-2303.04434».simplifiedRadialError` and `Papers.«arxiv-2303.04434».radialError`:
  simplified radial error `f(u, v, α, β) = ‖p(u, v, α, β)‖ ^ 2 - 1` and radial error
  `g(u, v, α, β) = ‖p(u, v, α, β)‖ - 1`.
* `Papers.«arxiv-2303.04434».angleSet`, `Papers.«arxiv-2303.04434».sideError`,
  `Papers.«arxiv-2303.04434».diagonalError`, and `Papers.«arxiv-2303.04434».equalCenterBeta`:
  restrictions of `f` to `∠ = {(u, v) ∈ [-1, 1]^2 | u = v ∨ v = -1}` and the center-matching
  curve `β₀(α)` solving `f_d(0, α, β) = f_s(0, α)`.

## Source correspondence

* Section 2 (`sec:preliminaries`, `eq:p`, `eq:simplified_radial`, `eq:b_square`) and Section 3
  center-matching relation (`\beta_0(\alpha)`) of `arXiv:2303.04434v1`.
* In `eq:p` (`tensor_sphere.tex:148`), `bernsteinQuad` uses the standard quadratic Bernstein basis
  `B_i^2(u) = C(2, i) ((1+u)/2)^i ((1-u)/2)^{2-i}` (without the printed leading `\sum_{i=0}^2`).
-/

public section

namespace Papers.arxiv_2303_04434

/-- The unit sphere `S ⊂ ℝ³` centered at the origin in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def unitSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere 0 1

lemma unitSphere_def : unitSphere = Metric.sphere 0 1 := by
  unfold unitSphere
  rfl

@[simp]
lemma mem_unitSphere_iff (x : EuclideanSpace ℝ (Fin 3)) : x ∈ unitSphere ↔ ‖x‖ = 1 := by
  simp [unitSphere]

/-- Admissibility condition `0 < a ≤ √2 / 2` for the projected half-side length `a` of a
spherical square on the upper hemisphere of `S ⊂ ℝ³`. -/
def IsAdmissibleSquareParam (a : ℝ) : Prop :=
  0 < a ∧ a ≤ Real.sqrt 2 / 2

@[simp]
lemma isAdmissibleSquareParam_iff (a : ℝ) :
    IsAdmissibleSquareParam a ↔ 0 < a ∧ a ≤ Real.sqrt 2 / 2 := by
  unfold IsAdmissibleSquareParam
  rfl

lemma IsAdmissibleSquareParam.pos {a : ℝ} (ha : IsAdmissibleSquareParam a) : 0 < a := ha.1

lemma IsAdmissibleSquareParam.le_sqrt_two_div_two {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    a ≤ Real.sqrt 2 / 2 := ha.2

lemma IsAdmissibleSquareParam.sq_le_half {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    a ^ 2 ≤ 1 / 2 := by
  have h1 : a ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by nlinarith [ha.1, ha.2]
  have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

lemma IsAdmissibleSquareParam.one_sub_two_sq_nonneg {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    0 ≤ 1 - 2 * a ^ 2 := by
  linarith [ha.sq_le_half]

lemma IsAdmissibleSquareParam.one_sub_sq_pos {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    0 < 1 - a ^ 2 := by
  have hsq : 0 < a ^ 2 := sq_pos_of_pos ha.1
  linarith [ha.sq_le_half]

lemma IsAdmissibleSquareParam.one_sub_sq_nonneg {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    0 ≤ 1 - a ^ 2 :=
  le_of_lt ha.one_sub_sq_pos

/-- The `i`-th quadratic Bernstein basis polynomial on `[-1, 1]`, defined by
`B_i^2(u) = (2.choose i) * ((1 + u) / 2)^i * ((1 - u) / 2)^(2 - i)`. -/
noncomputable def bernsteinQuad (i : Fin 3) (u : ℝ) : ℝ :=
  (Nat.choose 2 i.1 : ℝ) * ((1 + u) / 2) ^ i.1 * ((1 - u) / 2) ^ (2 - i.1)

lemma bernsteinQuad_def (i : Fin 3) :
    bernsteinQuad i = fun u ↦
      (Nat.choose 2 i.1 : ℝ) * ((1 + u) / 2) ^ i.1 * ((1 - u) / 2) ^ (2 - i.1) := by
  unfold bernsteinQuad
  rfl

@[simp]
lemma bernsteinQuad_zero (u : ℝ) : bernsteinQuad 0 u = (1 - u) ^ 2 / 4 := by
  simp [bernsteinQuad]
  ring

@[simp]
lemma bernsteinQuad_one (u : ℝ) : bernsteinQuad 1 u = (1 - u ^ 2) / 2 := by
  simp [bernsteinQuad]
  ring

@[simp]
lemma bernsteinQuad_two (u : ℝ) : bernsteinQuad 2 u = (1 + u) ^ 2 / 4 := by
  simp [bernsteinQuad]
  ring

/-- Bridge connecting `bernsteinQuad` on `[-1, 1]` to Mathlib's `bernstein 2` on `[0, 1]`. -/
lemma bernsteinQuad_eq_bernstein (i : Fin 3) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    bernsteinQuad i u =
      bernstein 2 i.1 ⟨(1 + u) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩ := by
  rw [bernsteinQuad, bernstein_apply]
  have h1 : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
  rw [h1]

@[simp]
lemma sum_bernsteinQuad (u : ℝ) : (∑ i : Fin 3, bernsteinQuad i u) = 1 := by
  rw [Fin.sum_univ_three, bernsteinQuad_zero, bernsteinQuad_one, bernsteinQuad_two]
  ring

lemma bernsteinQuad_nonneg (i : Fin 3) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ bernsteinQuad i u := by
  rw [bernsteinQuad_eq_bernstein i hu]
  exact bernstein_nonneg

/-- Helper constructor for points in `EuclideanSpace ℝ (Fin 3)` from Cartesian coordinates. -/
noncomputable def mkVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
lemma mkVec3_ofLp_zero (x y z : ℝ) : (mkVec3 x y z).ofLp 0 = x := by
  simp [mkVec3]

@[simp]
lemma mkVec3_ofLp_one (x y z : ℝ) : (mkVec3 x y z).ofLp 1 = y := by
  simp [mkVec3]

@[simp]
lemma mkVec3_ofLp_two (x y z : ℝ) : (mkVec3 x y z).ofLp 2 = z := by
  simp [mkVec3]

@[simp]
lemma norm_sq_mkVec3 (x y z : ℝ) : ‖mkVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [mkVec3, Real.norm_eq_abs, sq_abs]

lemma mkVec3_mem_unitSphere_iff {x y z : ℝ} :
    mkVec3 x y z ∈ unitSphere ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  simp only [unitSphere, Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    calc x ^ 2 + y ^ 2 + z ^ 2 = ‖mkVec3 x y z‖ ^ 2 := (norm_sq_mkVec3 x y z).symm
      _ = 1 ^ 2 := by rw [h]
      _ = 1 := one_pow 2
  · intro h
    have hn : ‖mkVec3 x y z‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_mkVec3, h, one_pow]
    have hnonneg : 0 ≤ ‖mkVec3 x y z‖ := norm_nonneg _
    nlinarith

/-- Symmetric `3 × 3` Bézier control net `b_{ij}(a, α, β) ∈ ℝ³` for a spherical square of
projected half-side `a` with edge parameter `α` and center parameter `β`. -/
noncomputable def sphericalSquareControlPoint (a α β : ℝ) (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt (1 - 2 * a ^ 2)
  match i.1, j.1 with
  | 0, 0 => mkVec3 (-a) (-a) s
  | 2, 0 => mkVec3 a (-a) s
  | 0, 2 => mkVec3 (-a) a s
  | 2, 2 => mkVec3 a a s
  | 1, 0 => mkVec3 0 (-2 * a * α) (2 * α * s)
  | 0, 1 => mkVec3 (-2 * a * α) 0 (2 * α * s)
  | 2, 1 => mkVec3 (2 * a * α) 0 (2 * α * s)
  | 1, 2 => mkVec3 0 (2 * a * α) (2 * α * s)
  | _, _ => mkVec3 0 0 β

lemma sphericalSquareControlPoint_zero_zero (a α β : ℝ) :
    sphericalSquareControlPoint a α β 0 0 =
      mkVec3 (-a) (-a) (Real.sqrt (1 - 2 * a ^ 2)) := by
  unfold sphericalSquareControlPoint
  rfl

lemma sphericalSquareControlPoint_corner_mem_unitSphere {a α β : ℝ}
    (ha : IsAdmissibleSquareParam a) (i : Fin 3) (j : Fin 3)
    (hi : i = 0 ∨ i = 2) (hj : j = 0 ∨ j = 2) :
    sphericalSquareControlPoint a α β i j ∈ unitSphere := by
  have hs : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 :=
    Real.sq_sqrt ha.one_sub_two_sq_nonneg
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [sphericalSquareControlPoint, Fin.val_zero, Fin.val_two,
      mkVec3_mem_unitSphere_iff] <;>
    nlinarith

/-- The tensor-product quadratic Bézier patch
`p(u, v, α, β) = ∑_{i=0}^2 ∑_{j=0}^2 B_i^2(u) B_j^2(v) b_{ij}(a, α, β)`. -/
noncomputable def bezierSquarePatch (a α β u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (bernsteinQuad i u * bernsteinQuad j v) • sphericalSquareControlPoint a α β i j

/-- Explicit Cartesian coordinates of `bezierSquarePatch a α β u v`. -/
lemma bezierSquarePatch_eq_mkVec3 (a α β u v : ℝ) :
    bezierSquarePatch a α β u v =
      mkVec3
        (a * u * (1 + v ^ 2 + 2 * α * (1 - v ^ 2)) / 2)
        (a * v * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2)
        ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) * (1 + v ^ 2)
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 2 * v ^ 2)
          + β * (1 - u ^ 2) * (1 - v ^ 2)) / 4) := by
  ext k
  fin_cases k <;>
    simp [bezierSquarePatch, sphericalSquareControlPoint, mkVec3, Fin.sum_univ_three] <;>
    ring

/-- The Bézier patch interpolates the four vertices of the spherical square at `(±1, ±1)`. -/
lemma bezierSquarePatch_corner_mem_unitSphere {a α β : ℝ}
    (ha : IsAdmissibleSquareParam a) {u v : ℝ}
    (hu : u = -1 ∨ u = 1) (hv : v = -1 ∨ v = 1) :
    bezierSquarePatch a α β u v ∈ unitSphere := by
  rw [bezierSquarePatch_eq_mkVec3, mkVec3_mem_unitSphere_iff]
  have hs : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 :=
    Real.sq_sqrt ha.one_sub_two_sq_nonneg
  ring_nf at hs
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    · norm_num
      ring_nf
      linarith

/-- The simplified radial error `f(u, v, α, β) = ‖p(u, v, α, β)‖^2 - 1`. -/
noncomputable def simplifiedRadialError (a α β u v : ℝ) : ℝ :=
  ‖bezierSquarePatch a α β u v‖ ^ 2 - 1

lemma simplifiedRadialError_def (a α β : ℝ) :
    simplifiedRadialError a α β = fun u v ↦ ‖bezierSquarePatch a α β u v‖ ^ 2 - 1 := by
  unfold simplifiedRadialError
  rfl

lemma simplifiedRadialError_apply (a α β u v : ℝ) :
    simplifiedRadialError a α β u v = ‖bezierSquarePatch a α β u v‖ ^ 2 - 1 := by
  unfold simplifiedRadialError
  rfl

/-- The radial error `g(u, v, α, β) = ‖p(u, v, α, β)‖ - 1 = √(f(u, v, α, β) + 1) - 1`. -/
noncomputable def radialError (a α β u v : ℝ) : ℝ :=
  ‖bezierSquarePatch a α β u v‖ - 1

lemma radialError_def (a α β : ℝ) :
    radialError a α β = fun u v ↦ ‖bezierSquarePatch a α β u v‖ - 1 := by
  unfold radialError
  rfl

lemma radialError_apply (a α β u v : ℝ) :
    radialError a α β u v = ‖bezierSquarePatch a α β u v‖ - 1 := by
  unfold radialError
  rfl

lemma simplifiedRadialError_ge_neg_one (a α β u v : ℝ) :
    -1 ≤ simplifiedRadialError a α β u v := by
  unfold simplifiedRadialError
  linarith [sq_nonneg ‖bezierSquarePatch a α β u v‖]

lemma radialError_eq_sqrt (a α β u v : ℝ) :
    radialError a α β u v = Real.sqrt (simplifiedRadialError a α β u v + 1) - 1 := by
  unfold radialError simplifiedRadialError
  have h : ‖bezierSquarePatch a α β u v‖ ^ 2 - 1 + 1 = ‖bezierSquarePatch a α β u v‖ ^ 2 := by
    ring
  rw [h, Real.sqrt_sq (norm_nonneg _)]

lemma simplifiedRadialError_eq (a α β u v : ℝ) :
    simplifiedRadialError a α β u v =
      (a * u * (1 + v ^ 2 + 2 * α * (1 - v ^ 2)) / 2) ^ 2
      + (a * v * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
      + ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) * (1 + v ^ 2)
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 2 * v ^ 2)
          + β * (1 - u ^ 2) * (1 - v ^ 2)) / 4) ^ 2 - 1 := by
  rw [simplifiedRadialError, bezierSquarePatch_eq_mkVec3, norm_sq_mkVec3]

lemma simplifiedRadialError_swap (a α β u v : ℝ) :
    simplifiedRadialError a α β u v = simplifiedRadialError a α β v u := by
  simp only [simplifiedRadialError_eq]
  ring

lemma simplifiedRadialError_neg_left (a α β u v : ℝ) :
    simplifiedRadialError a α β (-u) v = simplifiedRadialError a α β u v := by
  simp only [simplifiedRadialError_eq]
  ring

lemma simplifiedRadialError_neg_right (a α β u v : ℝ) :
    simplifiedRadialError a α β u (-v) = simplifiedRadialError a α β u v := by
  simp only [simplifiedRadialError_eq]
  ring

/-- The angle subset `∠ = {(u, v) ∈ [-1, 1]^2 | u = v ∨ v = -1}` consisting of a diagonal
and a bottom edge of the parameter square `[-1, 1]^2`. -/
def angleSet : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ (p.1 = p.2 ∨ p.2 = -1)}

lemma angleSet_def :
    angleSet =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
        (p.1 = p.2 ∨ p.2 = -1)} := by
  unfold angleSet
  rfl

@[simp]
lemma mem_angleSet_iff (p : ℝ × ℝ) :
    p ∈ angleSet ↔
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ (p.1 = p.2 ∨ p.2 = -1) := by
  unfold angleSet
  rfl

/-- The side error function `f_s(u, α) = f(u, -1, α, β)`, which is independent of `β`. -/
noncomputable def sideError (a α u : ℝ) : ℝ :=
  a ^ 2 * u ^ 2 + (1 - a ^ 2) * ((1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2 - 1

lemma sideError_def (a α : ℝ) :
    sideError a α = fun u ↦
      a ^ 2 * u ^ 2 + (1 - a ^ 2) * ((1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2 - 1 := by
  unfold sideError
  rfl

lemma sideError_apply (a α u : ℝ) :
    sideError a α u =
      a ^ 2 * u ^ 2 + (1 - a ^ 2) * ((1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2 - 1 := by
  unfold sideError
  rfl

/-- The diagonal error function `f_d(u, α, β) = f(u, u, α, β)`. -/
noncomputable def diagonalError (a α β u : ℝ) : ℝ :=
  2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
  + ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2
      + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4)
      + β * (1 - u ^ 2) ^ 2) / 4) ^ 2 - 1

lemma diagonalError_def (a α β : ℝ) :
    diagonalError a α β = fun u ↦
      2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
      + ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4)
          + β * (1 - u ^ 2) ^ 2) / 4) ^ 2 - 1 := by
  unfold diagonalError
  rfl

lemma diagonalError_apply (a α β u : ℝ) :
    diagonalError a α β u =
      2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
      + ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4)
          + β * (1 - u ^ 2) ^ 2) / 4) ^ 2 - 1 := by
  unfold diagonalError
  rfl

lemma simplifiedRadialError_side {a : ℝ} (ha : IsAdmissibleSquareParam a) (α β u : ℝ) :
    simplifiedRadialError a α β u (-1) = sideError a α u := by
  rw [simplifiedRadialError_eq, sideError]
  have hs : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 :=
    Real.sq_sqrt ha.one_sub_two_sq_nonneg
  ring_nf at hs
  ring_nf
  rw [hs]
  ring

lemma simplifiedRadialError_diagonal (a α β u : ℝ) :
    simplifiedRadialError a α β u u = diagonalError a α β u := by
  rw [simplifiedRadialError_eq, diagonalError]
  ring

@[simp]
lemma sideError_neg (a α u : ℝ) : sideError a α (-u) = sideError a α u := by
  simp only [sideError]
  ring

@[simp]
lemma diagonalError_neg (a α β u : ℝ) : diagonalError a α β (-u) = diagonalError a α β u := by
  simp only [diagonalError]
  ring

@[simp]
lemma sideError_one (a α : ℝ) : sideError a α 1 = 0 := by
  simp only [sideError]
  ring

lemma diagonalError_one {a : ℝ} (ha : IsAdmissibleSquareParam a) (α β : ℝ) :
    diagonalError a α β 1 = 0 := by
  simp only [diagonalError]
  have hs : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 :=
    Real.sq_sqrt ha.one_sub_two_sq_nonneg
  ring_nf at hs
  ring_nf
  rw [hs]
  ring

lemma sideError_zero (a α : ℝ) :
    sideError a α 0 = (1 - a ^ 2) * ((1 + 2 * α) / 2) ^ 2 - 1 := by
  simp only [sideError]
  ring

lemma diagonalError_zero (a α β : ℝ) :
    diagonalError a α β 0 =
      ((Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4) ^ 2 - 1 := by
  simp only [diagonalError]
  ring

/-- The unique positive center parameter `β₀(α)` solving `f_d(0, α, β) = f_s(0, α)`. -/
noncomputable def equalCenterBeta (a α : ℝ) : ℝ :=
  2 * (1 + 2 * α) * Real.sqrt (1 - a ^ 2) - (1 + 4 * α) * Real.sqrt (1 - 2 * a ^ 2)

lemma equalCenterBeta_def (a : ℝ) :
    equalCenterBeta a = fun α ↦
      2 * (1 + 2 * α) * Real.sqrt (1 - a ^ 2) - (1 + 4 * α) * Real.sqrt (1 - 2 * a ^ 2) := by
  unfold equalCenterBeta
  rfl

lemma equalCenterBeta_apply (a α : ℝ) :
    equalCenterBeta a α =
      2 * (1 + 2 * α) * Real.sqrt (1 - a ^ 2) - (1 + 4 * α) * Real.sqrt (1 - 2 * a ^ 2) := by
  unfold equalCenterBeta
  rfl

lemma equalCenterBeta_pos {a α : ℝ} (ha : IsAdmissibleSquareParam a) (hα : 0 ≤ α) :
    0 < equalCenterBeta a α := by
  unfold equalCenterBeta
  have h1 : 0 ≤ 1 - 2 * a ^ 2 := ha.one_sub_two_sq_nonneg
  have h2 : 1 - 2 * a ^ 2 < 1 - a ^ 2 := by nlinarith [ha.1]
  have hs : Real.sqrt (1 - 2 * a ^ 2) < Real.sqrt (1 - a ^ 2) := Real.sqrt_lt_sqrt h1 h2
  have hs0 : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
  nlinarith

lemma diagonalError_zero_eq_sideError_zero_iff {a α β : ℝ}
    (ha : IsAdmissibleSquareParam a) (hα : 0 ≤ α) (hβ : 0 < β) :
    diagonalError a α β 0 = sideError a α 0 ↔ β = equalCenterBeta a α := by
  rw [diagonalError_zero, sideError_zero]
  have hs0 : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
  have hr0 : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr ha.one_sub_sq_pos
  have hr_sq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  have hA : 0 < (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4 := by positivity
  have hB : 0 < Real.sqrt (1 - a ^ 2) * ((1 + 2 * α) / 2) := by positivity
  have hsq : ((Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4) ^ 2 - 1 =
      (1 - a ^ 2) * ((1 + 2 * α) / 2) ^ 2 - 1 ↔
      ((Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4) ^ 2 =
      (Real.sqrt (1 - a ^ 2) * ((1 + 2 * α) / 2)) ^ 2 := by
    rw [mul_pow, hr_sq]
    constructor <;> intro h <;> linarith
  rw [hsq, sq_eq_sq₀ (le_of_lt hA) (le_of_lt hB)]
  unfold equalCenterBeta
  constructor <;> intro h <;> linarith

lemma diagonalError_zero_lt_sideError_zero_iff {a α β : ℝ}
    (ha : IsAdmissibleSquareParam a) (hα : 0 ≤ α) (hβ : 0 < β) :
    diagonalError a α β 0 < sideError a α 0 ↔ β < equalCenterBeta a α := by
  rw [diagonalError_zero, sideError_zero]
  have hs0 : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
  have hr0 : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr ha.one_sub_sq_pos
  have hr_sq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  have hA : 0 < (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4 := by positivity
  have hB : 0 < Real.sqrt (1 - a ^ 2) * ((1 + 2 * α) / 2) := by positivity
  have hsq : ((Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4) ^ 2 - 1 <
      (1 - a ^ 2) * ((1 + 2 * α) / 2) ^ 2 - 1 ↔
      ((Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4) ^ 2 <
      (Real.sqrt (1 - a ^ 2) * ((1 + 2 * α) / 2)) ^ 2 := by
    rw [mul_pow, hr_sq]
    constructor <;> intro h <;> linarith
  rw [hsq]
  constructor
  · intro h
    have hlt : (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4 <
        Real.sqrt (1 - a ^ 2) * ((1 + 2 * α) / 2) := by nlinarith
    unfold equalCenterBeta
    linarith
  · intro h
    unfold equalCenterBeta at h
    have hlt : (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4 <
        Real.sqrt (1 - a ^ 2) * ((1 + 2 * α) / 2) := by linarith
    nlinarith

/-- Maximum simplified radial error `sup_{(u, v) ∈ [-1, 1]^2} |f(u, v, α, β)|` on the square. -/
noncomputable def patchMaxSimplifiedError (a α β : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
    r = |simplifiedRadialError a α β u v|}

lemma patchMaxSimplifiedError_def (a α β : ℝ) :
    patchMaxSimplifiedError a α β =
      sSup {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
        r = |simplifiedRadialError a α β u v|} := by
  unfold patchMaxSimplifiedError
  rfl

lemma patchMaxSimplifiedError_apply (a α β : ℝ) :
    patchMaxSimplifiedError a α β =
      sSup {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
        r = |simplifiedRadialError a α β u v|} := by
  unfold patchMaxSimplifiedError
  rfl

/-- Maximum simplified radial error `sup_{(u, v) ∈ ∠} |f(u, v, α, β)|` on the angle set `∠`. -/
noncomputable def angleMaxSimplifiedError (a α β : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|}

lemma angleMaxSimplifiedError_def (a α β : ℝ) :
    angleMaxSimplifiedError a α β =
      sSup {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|} := by
  unfold angleMaxSimplifiedError
  rfl

lemma angleMaxSimplifiedError_apply (a α β : ℝ) :
    angleMaxSimplifiedError a α β =
      sSup {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|} := by
  unfold angleMaxSimplifiedError
  rfl

/-- A pair `(α*, β*) ∈ (0, ∞)^2` is optimal on `∠` if it minimizes `angleMaxSimplifiedError`. -/
def IsOptimalAnglePair (a α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ ∀ α' > 0, ∀ β' > 0,
    angleMaxSimplifiedError a α β ≤ angleMaxSimplifiedError a α' β'

@[simp]
lemma isOptimalAnglePair_iff (a α β : ℝ) :
    IsOptimalAnglePair a α β ↔
      0 < α ∧ 0 < β ∧ ∀ α' > 0, ∀ β' > 0,
        angleMaxSimplifiedError a α β ≤ angleMaxSimplifiedError a α' β' := by
  unfold IsOptimalAnglePair
  rfl

/-- A pair `(α*, β*) ∈ (0, ∞)^2` is globally optimal on `[-1, 1]^2` if it minimizes
`patchMaxSimplifiedError`. -/
def IsOptimalPatchPair (a α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ ∀ α' > 0, ∀ β' > 0,
    patchMaxSimplifiedError a α β ≤ patchMaxSimplifiedError a α' β'

@[simp]
lemma isOptimalPatchPair_iff (a α β : ℝ) :
    IsOptimalPatchPair a α β ↔
      0 < α ∧ 0 < β ∧ ∀ α' > 0, ∀ β' > 0,
        patchMaxSimplifiedError a α β ≤ patchMaxSimplifiedError a α' β' := by
  unfold IsOptimalPatchPair
  rfl

end Papers.arxiv_2303_04434
