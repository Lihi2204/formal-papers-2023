module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.CoordCharts

/-!
# Circumrectangular Hyperbola Matrix and Chart Transfer API

Basic properties of `circumRectHyperbolaMatrix`, `rectHyperbolaCenter`, `conicCenter`, and
isometric conic chart transfer lemmas supporting the formalization of `arXiv:2312.02024v1`
(*Concyclic Centroids and the Anti-Fuhrmann Triangle* by Sudharshan K and Shantanu Nene):

* Incidence and symmetry of `circumRectHyperbolaMatrix` (`circumRectHyperbolaMatrix_symm`,
  `mem_conicOn_circumRectHyperbolaMatrix_zero`, `_one`, `_two`, `_point`).
* Center characterization and central reflection invariance (`rectHyperbolaCenter_isCenter`,
  `pointReflection_conicCenter_mem_conicOn_iff`).
* Orthogonal chart transfer (`isometry_pullback_conic`, `exists_unitBase_chart_with_conic`,
  `rectHyperbola_unitBase_setup`, `not_collinear_of_isOnConic`) and coordinate helper lemmas
  (`cons_two_zero`, `cons_two_one`, `eq_of_eucl_coords`, `eucl_inner_eq`, `eucl_dist_sq`,
  `midpoint_eucl_zero`, `midpoint_eucl_one`).

## Main declarations
* `Papers.arxiv_2312_02024.circumRectHyperbolaMatrix_symm`
* `Papers.arxiv_2312_02024.mem_conicOn_circumRectHyperbolaMatrix_zero`, `_one`, `_two`, `_point`
* `Papers.arxiv_2312_02024.rectHyperbolaCenter_isCenter`
* `Papers.arxiv_2312_02024.pointReflection_conicCenter_mem_conicOn_iff`
* `Papers.arxiv_2312_02024.rectHyperbola_unitBase_setup`
* `Papers.arxiv_2312_02024.not_collinear_of_isOnConic`

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Sections 1–2 (lines 90–188): analytic rectangular-hyperbola infrastructure supporting
    `Lemma 1.1` through `Proposition 2.3`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry Matrix
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

section ConicBasics

/-- If $a^2 + b^2 = 0$ in $\mathbb{R}$, then $a = 0$ and $b = 0$. -/
theorem eq_zero_of_sq_add_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
private lemma eq_zero_of_sq_add_two_sq_add_sq_eq_zero {a b c : ℝ}
    (h : a ^ 2 + 2 * b ^ 2 + c ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩
/-- Push forward `AffineIndependent ℝ ![A, B, C]` along an affine isometry chart `e`. -/
theorem map_affineIndependent_eucl (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![e A, e B, e C] := by
  convert h.map' e.toAffineMap e.injective using 1; ext i; fin_cases i <;> rfl
/-- Pull back `AffineIndependent ℝ ![e A, e B, e C]` along an affine isometry chart `e`. -/
theorem unmap_affineIndependent_eucl (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {A B C : P}
    (h : AffineIndependent ℝ ![e A, e B, e C]) : AffineIndependent ℝ ![A, B, C] := by
  convert h.map' e.symm.toAffineMap e.symm.injective using 1
  ext i; fin_cases i <;> simp [e.symm_apply_apply]
/-- Any vector in `EuclideanSpace ℝ (Fin 2)` equals `!₂[x 0, x 1]`. -/
theorem eucl_eq_pair (x : EuclideanSpace ℝ (Fin 2)) : x = !₂[x 0, x 1] := by
  ext i; fin_cases i <;> rfl
/-- Zeroth component of `!₂[a, b]` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem cons_two_zero (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
/-- First component of `!₂[a, b]` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem cons_two_one (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
/-- Extensionality on `EuclideanSpace ℝ (Fin 2)` via coordinates `0` and `1`. -/
theorem fin2_ext_eq {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> assumption
private lemma pair_ext_eq {a b c d : ℝ} (h0 : a = c) (h1 : b = d) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] := fin2_ext_eq h0 h1
/-- Equality of two points in $P$ from their coordinates in a chart `e`. -/
theorem eq_of_eucl_coords (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {X Y : P} {x y : ℝ}
    (hX0 : e X 0 = x) (hX1 : e X 1 = y) (hY : e Y = !₂[x, y]) : X = Y := by
  apply e.injective; rw [hY]; exact fin2_ext_eq hX0 hX1
/-- Nonvanishing of the $2 \times 2$ determinant for an affinely independent triple in chart
`e'`. -/
theorem chart_det_ne_zero (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {ax ay bx by_ cx cy : ℝ}
    (heA : e' A = !₂[ax, ay]) (heB : e' B = !₂[bx, by_]) (heC : e' C = !₂[cx, cy]) :
    (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax) ≠ 0 := by
  have hd := (affineIndependent_eucl_iff _ _ _).mp (map_affineIndependent_eucl e' h)
  rwa [heA, heB, heC, cons_two_zero, cons_two_one] at hd
/-- Standard inner product formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eucl_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
/-- Squared norm formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eucl_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
/-- Squared distance formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eucl_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
/-- Zeroth coordinate of `midpoint ℝ x y` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem midpoint_eucl_zero (x y : EuclideanSpace ℝ (Fin 2)) :
    (midpoint ℝ x y) 0 = (1 / 2 : ℝ) * (y 0 - x 0) + x 0 := by
  rw [midpoint_eq_smul_add]; change (⅟(2 : ℝ)) * (x 0 + y 0) = _; norm_num; ring
/-- First coordinate of `midpoint ℝ x y` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem midpoint_eucl_one (x y : EuclideanSpace ℝ (Fin 2)) :
    (midpoint ℝ x y) 1 = (1 / 2 : ℝ) * (y 1 - x 1) + x 1 := by
  rw [midpoint_eq_smul_add]; change (⅟(2 : ℝ)) * (x 1 + y 1) = _; norm_num; ring
private lemma mulVec_three_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ) (i : Fin 3) :
    (M.mulVec ![x, y, z]) i = M i 0 * x + M i 1 * y + M i 2 * z := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three]; rfl
private lemma map_orthocenter (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P) :
    e T.orthocenter = Affine.Triangle.orthocenter
      ⟨e ∘ T.points, T.independent.map' e.toAffineMap e.injective⟩ :=
  (orthocenter_map T e.toAffineIsometry).symm
/-- Affine isometries intertwine `Equiv.pointReflection`. -/
theorem map_pointReflection_eucl (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (Z X : P) :
    e (Equiv.pointReflection Z X) = Equiv.pointReflection (e Z) (e X) := by
  rw [Equiv.pointReflection_apply, Equiv.pointReflection_apply,
    AffineIsometryEquiv.map_vadd, AffineIsometryEquiv.map_vsub]
/-- Affine isometries intertwine `midpoint ℝ`. -/
theorem map_midpoint_eucl (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (X Y : P) :
    e (midpoint ℝ X Y) = midpoint ℝ (e X) (e Y) := e.toAffineEquiv.map_midpoint X Y
/-- Affine isometries intertwine `baryPoint` when the weight sum is nonzero. -/
theorem map_baryPoint_eucl (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (A B C : P)
    {u v w : ℝ} (h : u + v + w ≠ 0) :
    e (baryPoint A B C u v w) = baryPoint (e A) (e B) (e C) u v w :=
  map_baryPoint e.toAffineMap A B C h
private lemma baryPoint_eucl_coord (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {A B C : P}
    {ax ay bx by_ cx cy u v w : ℝ} (h : u + v + w ≠ 0)
    (heA : e' A = !₂[ax, ay]) (heB : e' B = !₂[bx, by_]) (heC : e' C = !₂[cx, cy]) :
    e' (baryPoint A B C u v w) =
      !₂[(u * ax + v * bx + w * cx) / (u + v + w), (u * ay + v * by_ + w * cy) / (u + v + w)] := by
  rw [map_baryPoint_eucl e' A B C h, baryPoint_eq_linear_combination _ _ _ h, heA, heB, heC]
  refine fin2_ext_eq ?_ ?_
  · change (u + v + w)⁻¹ * u * ax + (u + v + w)⁻¹ * v * bx + (u + v + w)⁻¹ * w * cx =
      (u * ax + v * bx + w * cx) / (u + v + w)
    field_simp [h]
  · change (u + v + w)⁻¹ * u * ay + (u + v + w)⁻¹ * v * by_ + (u + v + w)⁻¹ * w * cy =
      (u * ay + v * by_ + w * cy) / (u + v + w)
    field_simp [h]
/-- Expanded quadratic form for `IsOnConic M (affineToProj X)` when `M` is symmetric. -/
theorem isOnConic_affineToProj_iff_symm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (X : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic M (affineToProj X) ↔
      M 0 0 * X 0 ^ 2 + 2 * M 0 1 * X 0 * X 1 + M 1 1 * X 1 ^ 2 +
        2 * M 0 2 * X 0 + 2 * M 1 2 * X 1 + M 2 2 = 0 := by
  rw [isOnConic_iff]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, affineToProj_zero, affineToProj_one,
    affineToProj_two, hM.apply 0 1, hM.apply 0 2, hM.apply 1 2]
  constructor <;> intro h <;> linarith [show
    X 0 * (M 0 0 * X 0 + M 0 1 * X 1 + M 0 2 * 1) +
      X 1 * (M 0 1 * X 0 + M 1 1 * X 1 + M 1 2 * 1) +
      1 * (M 0 2 * X 0 + M 1 2 * X 1 + M 2 2 * 1) =
    M 0 0 * X 0 ^ 2 + 2 * M 0 1 * X 0 * X 1 + M 1 1 * X 1 ^ 2 +
      2 * M 0 2 * X 0 + 2 * M 1 2 * X 1 + M 2 2 by ring]
private lemma mem_conicOn_iff_of_eq (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) {X : P} {x y : ℝ} (he : e X = !₂[x, y]) :
    X ∈ ConicOn e M ↔ M 0 0 * x ^ 2 + 2 * M 0 1 * x * y + M 1 1 * y ^ 2 +
      2 * M 0 2 * x + 2 * M 1 2 * y + M 2 2 = 0 := by
  rw [mem_conicOn_iff, isOnConic_affineToProj_iff_symm hM, he, cons_two_zero, cons_two_one]
/-- Membership criterion for `ConicOn e M` given explicit coordinates `(x, y)`. -/
theorem mem_conicOn_of_eq (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) {X : P} {x y : ℝ} (he : e X = !₂[x, y])
    (heq : M 0 0 * x ^ 2 + 2 * M 0 1 * x * y + M 1 1 * y ^ 2 +
      2 * M 0 2 * x + 2 * M 1 2 * y + M 2 2 = 0) : X ∈ ConicOn e M :=
  (mem_conicOn_iff_of_eq e hM he).mpr heq

/-- `circumRectHyperbolaMatrix A B C P₀` is always symmetric. -/
theorem circumRectHyperbolaMatrix_symm (A B C P₀ : EuclideanSpace ℝ (Fin 2)) :
    (circumRectHyperbolaMatrix A B C P₀).IsSymm := by
  rw [circumRectHyperbolaMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma isOnConic_circumRectHyperbolaMatrix_iff (A B C P₀ X : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic (circumRectHyperbolaMatrix A B C P₀) (affineToProj X) ↔
      let Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
      let d₁ := -(((B 0 ^ 2 - B 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2)) * (C 1 - A 1) -
        ((C 0 ^ 2 - C 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2)) * (B 1 - A 1)) / (2 * Δ)
      let e₁ := -((B 0 - A 0) * ((C 0 ^ 2 - C 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2)) -
        (C 0 - A 0) * ((B 0 ^ 2 - B 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2))) / (2 * Δ)
      let f₁ := -(A 0 ^ 2 - A 1 ^ 2 + 2 * d₁ * A 0 + 2 * e₁ * A 1)
      let d₂ := -((2 * B 0 * B 1 - 2 * A 0 * A 1) * (C 1 - A 1) -
        (2 * C 0 * C 1 - 2 * A 0 * A 1) * (B 1 - A 1)) / (2 * Δ)
      let e₂ := -((B 0 - A 0) * (2 * C 0 * C 1 - 2 * A 0 * A 1) -
        (C 0 - A 0) * (2 * B 0 * B 1 - 2 * A 0 * A 1)) / (2 * Δ)
      let f₂ := -(2 * A 0 * A 1 + 2 * d₂ * A 0 + 2 * e₂ * A 1)
      let val₁ := P₀ 0 ^ 2 - P₀ 1 ^ 2 + 2 * d₁ * P₀ 0 + 2 * e₁ * P₀ 1 + f₁
      let val₂ := 2 * P₀ 0 * P₀ 1 + 2 * d₂ * P₀ 0 + 2 * e₂ * P₀ 1 + f₂
      val₂ * (X 0 ^ 2 - X 1 ^ 2 + 2 * d₁ * X 0 + 2 * e₁ * X 1 + f₁) -
        val₁ * (2 * X 0 * X 1 + 2 * d₂ * X 0 + 2 * e₂ * X 1 + f₂) = 0 := by
  rw [isOnConic_affineToProj_iff_symm (circumRectHyperbolaMatrix_symm A B C P₀),
    circumRectHyperbolaMatrix_def]
  set Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
  set d₁ := -(((B 0 ^ 2 - B 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2)) * (C 1 - A 1) -
    ((C 0 ^ 2 - C 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2)) * (B 1 - A 1)) / (2 * Δ)
  set e₁ := -((B 0 - A 0) * ((C 0 ^ 2 - C 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2)) -
    (C 0 - A 0) * ((B 0 ^ 2 - B 1 ^ 2) - (A 0 ^ 2 - A 1 ^ 2))) / (2 * Δ)
  set f₁ := -(A 0 ^ 2 - A 1 ^ 2 + 2 * d₁ * A 0 + 2 * e₁ * A 1)
  set d₂ := -((2 * B 0 * B 1 - 2 * A 0 * A 1) * (C 1 - A 1) -
    (2 * C 0 * C 1 - 2 * A 0 * A 1) * (B 1 - A 1)) / (2 * Δ)
  set e₂ := -((B 0 - A 0) * (2 * C 0 * C 1 - 2 * A 0 * A 1) -
    (C 0 - A 0) * (2 * B 0 * B 1 - 2 * A 0 * A 1)) / (2 * Δ)
  set f₂ := -(2 * A 0 * A 1 + 2 * d₂ * A 0 + 2 * e₂ * A 1)
  set val₁ := P₀ 0 ^ 2 - P₀ 1 ^ 2 + 2 * d₁ * P₀ 0 + 2 * e₁ * P₀ 1 + f₁
  set val₂ := 2 * P₀ 0 * P₀ 1 + 2 * d₂ * P₀ 0 + 2 * e₂ * P₀ 1 + f₂
  change val₂ * X 0 ^ 2 + 2 * -val₁ * X 0 * X 1 + -val₂ * X 1 ^ 2 +
    2 * (val₂ * d₁ - val₁ * d₂) * X 0 + 2 * (val₂ * e₁ - val₁ * e₂) * X 1 +
    (val₂ * f₁ - val₁ * f₂) = 0 ↔ _
  have hid : val₂ * X 0 ^ 2 + 2 * -val₁ * X 0 * X 1 + -val₂ * X 1 ^ 2 +
      2 * (val₂ * d₁ - val₁ * d₂) * X 0 + 2 * (val₂ * e₁ - val₁ * e₂) * X 1 +
      (val₂ * f₁ - val₁ * f₂) =
    val₂ * (X 0 ^ 2 - X 1 ^ 2 + 2 * d₁ * X 0 + 2 * e₁ * X 1 + f₁) -
      val₁ * (2 * X 0 * X 1 + 2 * d₂ * X 0 + 2 * e₂ * X 1 + f₂) := by ring
  rw [hid]

private lemma quad_interp_zero {ax ay bx by_ cx cy uA uB uC : ℝ}
    (hΔ : (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax) ≠ 0) :
    let Δ := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
    let d := -((uB - uA) * (cy - ay) - (uC - uA) * (by_ - ay)) / (2 * Δ)
    let e := -((bx - ax) * (uC - uA) - (cx - ax) * (uB - uA)) / (2 * Δ)
    let f := -(uA + 2 * d * ax + 2 * e * ay)
    uB + 2 * d * bx + 2 * e * by_ + f = 0 ∧ uC + 2 * d * cx + 2 * e * cy + f = 0 := by
  intro Δ d e f
  have hΔ' : Δ ≠ 0 := hΔ
  constructor
  · dsimp only [f, d, e]; field_simp [hΔ']; ring
  · dsimp only [f, d, e]; field_simp [hΔ']; ring

/-- The zeroth vertex `T.points 0` lies on `ConicOn e (circumRectHyperbolaMatrix ...)`. -/
theorem mem_conicOn_circumRectHyperbolaMatrix_zero
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P) (P₀ : P) :
    T.points 0 ∈ ConicOn e
      (circumRectHyperbolaMatrix (e (T.points 0)) (e (T.points 1)) (e (T.points 2)) (e P₀)) := by
  rw [mem_conicOn_iff, isOnConic_circumRectHyperbolaMatrix_iff]; dsimp only; ring

/-- The first vertex `T.points 1` lies on `ConicOn e (circumRectHyperbolaMatrix ...)`. -/
theorem mem_conicOn_circumRectHyperbolaMatrix_one
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P) (P₀ : P) :
    T.points 1 ∈ ConicOn e
      (circumRectHyperbolaMatrix (e (T.points 0)) (e (T.points 1)) (e (T.points 2)) (e P₀)) := by
  have hΔ := (affineIndependent_eucl_iff _ _ _).mp
    (map_affineIndependent_eucl e (triangle_affineIndependent T))
  rw [mem_conicOn_iff, isOnConic_circumRectHyperbolaMatrix_iff]; dsimp only
  rw [(quad_interp_zero hΔ).1, (quad_interp_zero hΔ).1]; ring

/-- The second vertex `T.points 2` lies on `ConicOn e (circumRectHyperbolaMatrix ...)`. -/
theorem mem_conicOn_circumRectHyperbolaMatrix_two
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P) (P₀ : P) :
    T.points 2 ∈ ConicOn e
      (circumRectHyperbolaMatrix (e (T.points 0)) (e (T.points 1)) (e (T.points 2)) (e P₀)) := by
  have hΔ := (affineIndependent_eucl_iff _ _ _).mp
    (map_affineIndependent_eucl e (triangle_affineIndependent T))
  rw [mem_conicOn_iff, isOnConic_circumRectHyperbolaMatrix_iff]; dsimp only
  rw [(quad_interp_zero hΔ).2, (quad_interp_zero hΔ).2]; ring

/-- The fourth point `P₀` lies on `ConicOn e (circumRectHyperbolaMatrix ...)`. -/
theorem mem_conicOn_circumRectHyperbolaMatrix_point
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P) (P₀ : P) :
    P₀ ∈ ConicOn e
      (circumRectHyperbolaMatrix (e (T.points 0)) (e (T.points 1)) (e (T.points 2)) (e P₀)) := by
  rw [mem_conicOn_iff, isOnConic_circumRectHyperbolaMatrix_iff]; dsimp only; ring

/-- The center `rectHyperbolaCenter M` of a rectangular hyperbola $M$ is uniquely characterized by
the vanishing of the first two homogeneous coordinates of $M \cdot (c_0, c_1, 1)^\top$. -/
theorem rectHyperbolaCenter_isCenter {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (c : EuclideanSpace ℝ (Fin 2)) :
    c = rectHyperbolaCenter M ↔
      (M.mulVec ![c 0, c 1, 1]) 0 = 0 ∧ (M.mulVec ![c 0, c 1, 1]) 1 = 0 := by
  rw [isRectangularHyperbola_def] at hM; rcases hM with ⟨hMsym, htr, hnz⟩
  have h11 : M 1 1 = -M 0 0 := by linarith
  have hD : M 0 0 ^ 2 + M 0 1 ^ 2 ≠ 0 := fun h0 ↦
    have h00 := eq_zero_of_sq_add_sq_eq_zero h0
    hnz.elim (fun h ↦ h h00.1) (fun h ↦ h h00.2)
  rw [mulVec_three_apply, mulVec_three_apply, hMsym.apply 0 1, h11]
  constructor
  · rintro rfl; rw [rectHyperbolaCenter_zero, rectHyperbolaCenter_one]
    constructor <;> · field_simp [hD]; ring
  · rintro ⟨heq0, heq1⟩; refine fin2_ext_eq ?_ ?_
    · rw [rectHyperbolaCenter_zero]; field_simp [hD]
      linear_combination M 0 0 * heq0 + M 0 1 * heq1
    · rw [rectHyperbolaCenter_one]; field_simp [hD]
      linear_combination M 0 1 * heq0 - M 0 0 * heq1

/-- A rectangular hyperbola `ConicOn e M` is invariant under point reflection across its center
`conicCenter e M`. -/
theorem pointReflection_conicCenter_mem_conicOn_iff
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (X : P) :
    Equiv.pointReflection (conicCenter e M) X ∈ ConicOn e M ↔ X ∈ ConicOn e M := by
  have hM' := (isRectangularHyperbola_def M).mp hM
  set c := rectHyperbolaCenter M
  obtain ⟨hc0, hc1⟩ := (rectHyperbolaCenter_isCenter hM c).mp rfl
  rw [mulVec_three_apply] at hc0 hc1
  have h11 : M 1 1 = -M 0 0 := by linarith [hM'.2.1]
  have href : e (Equiv.pointReflection (conicCenter e M) X) =
      !₂[2 * c 0 - e X 0, 2 * c 1 - e X 1] := by
    rw [map_pointReflection_eucl, conicCenter_def, AffineIsometryEquiv.apply_symm_apply,
      Equiv.pointReflection_apply]
    refine fin2_ext_eq ?_ ?_
    · change (c 0 - e X 0) + c 0 = 2 * c 0 - e X 0; ring
    · change (c 1 - e X 1) + c 1 = 2 * c 1 - e X 1; ring
  rw [mem_conicOn_iff, mem_conicOn_iff, href, isOnConic_affineToProj_iff_symm hM'.1,
    isOnConic_affineToProj_iff_symm hM'.1, cons_two_zero, cons_two_one]
  have hid :
      (M 0 0 * (2 * c 0 - e X 0) ^ 2 + 2 * M 0 1 * (2 * c 0 - e X 0) * (2 * c 1 - e X 1) +
        M 1 1 * (2 * c 1 - e X 1) ^ 2 + 2 * M 0 2 * (2 * c 0 - e X 0) +
        2 * M 1 2 * (2 * c 1 - e X 1) + M 2 2) -
      (M 0 0 * e X 0 ^ 2 + 2 * M 0 1 * e X 0 * e X 1 + M 1 1 * e X 1 ^ 2 +
        2 * M 0 2 * e X 0 + 2 * M 1 2 * e X 1 + M 2 2) =
      4 * (c 0 - e X 0) * (M 0 0 * c 0 + M 0 1 * c 1 + M 0 2 * 1) +
        4 * (c 1 - e X 1) * (M 1 0 * c 0 + M 1 1 * c 1 + M 1 2 * 1) := by
    rw [hM'.1.apply 0 1, h11]; ring
  rw [hc0, hc1] at hid; constructor <;> intro h <;> linarith

end ConicBasics

section ChartTransfer

/-- Affine isometry pullback of a symmetric conic matrix $M$ preserving rectangular hyperbolas
and determinants. -/
theorem isometry_pullback_conic
    (ϕ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℝ),
      let M' := Bᵀ * M * B
      B.det ≠ 0 ∧ B 2 0 = 0 ∧ B 2 1 = 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), B.mulVec (affineToProj y) = affineToProj (ϕ y)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        IsOnConic M' (affineToProj y) ↔ IsOnConic M (affineToProj (ϕ y))) ∧
      M'.IsSymm ∧ (IsRectangularHyperbola M' ↔ IsRectangularHyperbola M) ∧
      (M'.det ≠ 0 ↔ M.det ≠ 0) ∧
      ((M' 0 0 ≠ 0 ∨ M' 0 1 ≠ 0 ∨ M' 1 1 ≠ 0) ↔ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 1 ≠ 0)) ∧
      (∀ y₁ y₂ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
        (ϕ y₁ 0 - ϕ y₂ 0) * (ϕ z₁ 1 - ϕ z₂ 1) - (ϕ y₁ 1 - ϕ y₂ 1) * (ϕ z₁ 0 - ϕ z₂ 0) =
          B.det * ((y₁ 0 - y₂ 0) * (z₁ 1 - z₂ 1) - (y₁ 1 - y₂ 1) * (z₁ 0 - z₂ 0))) := by
  let L := ϕ.linearIsometryEquiv
  let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let u₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  set r00 := L u₀ 0; set r10 := L u₀ 1; set r01 := L u₁ 0; set r11 := L u₁ 1
  set t0 := ϕ !₂[0, 0] 0; set t1 := ϕ !₂[0, 0] 1
  have hr0 : r00 ^ 2 + r10 ^ 2 = 1 := by
    have hn : ‖L u₀‖ ^ 2 = ‖u₀‖ ^ 2 := by rw [L.norm_map]
    rw [eucl_norm_sq, eucl_norm_sq] at hn
    change r00 ^ 2 + r10 ^ 2 = (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 at hn; linarith
  have hr1 : r01 ^ 2 + r11 ^ 2 = 1 := by
    have hn : ‖L u₁‖ ^ 2 = ‖u₁‖ ^ 2 := by rw [L.norm_map]
    rw [eucl_norm_sq, eucl_norm_sq] at hn
    change r01 ^ 2 + r11 ^ 2 = (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 at hn; linarith
  have hror : r00 * r01 + r10 * r11 = 0 := by
    have hi : ⟪L u₀, L u₁⟫ = ⟪u₀, u₁⟫ := L.inner_map_map u₀ u₁
    rw [eucl_inner_eq, eucl_inner_eq] at hi
    change r00 * r01 + r10 * r11 = (1 : ℝ) * 0 + (0 : ℝ) * 1 at hi; linarith
  have hdetR2 : (r00 * r11 - r01 * r10) ^ 2 = 1 := by
    linear_combination (r01 ^ 2 + r11 ^ 2) * hr0 + hr1 - (r00 * r01 + r10 * r11) * hror
  have hrow0 : r00 ^ 2 + r01 ^ 2 = 1 := by
    linear_combination -(r01 ^ 2) * hr0 - (r00 ^ 2) * hr1 + 2 * r00 * r01 * hror + hdetR2
  have hrow1 : r10 ^ 2 + r11 ^ 2 = 1 := by
    linear_combination -(r11 ^ 2) * hr0 - (r10 ^ 2) * hr1 + 2 * r10 * r11 * hror + hdetR2
  have hrow01 : r00 * r10 + r01 * r11 = 0 := by
    have hsq : (r00 * r10 + r01 * r11) ^ 2 =
        (r00 ^ 2 + r01 ^ 2) * (r10 ^ 2 + r11 ^ 2) - (r00 * r11 - r01 * r10) ^ 2 := by ring
    rw [hrow0, hrow1, hdetR2] at hsq; exact sq_eq_zero_iff.mp (by linarith)
  have hdetR : r00 * r11 - r01 * r10 ≠ 0 := fun h0 ↦ by rw [h0] at hdetR2; norm_num at hdetR2
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![r00, r01, t0], ![r10, r11, t1], ![0, 0, 1]]
  have hBdet_eq : B.det = r00 * r11 - r01 * r10 := by
    rw [det_fin_three]; dsimp only [B]
    change r00 * r11 * 1 - r00 * t1 * 0 - r01 * r10 * 1 + r01 * t1 * 0 + t0 * r10 * 0 -
      t0 * r11 * 0 = r00 * r11 - r01 * r10; ring
  have hBdet : B.det ≠ 0 := hBdet_eq ▸ hdetR
  let M' : Matrix (Fin 3) (Fin 3) ℝ := Bᵀ * M * B
  have hLy_coord : ∀ w : EuclideanSpace ℝ (Fin 2),
      L w 0 = r00 * w 0 + r01 * w 1 ∧ L w 1 = r10 * w 0 + r11 * w 1 := by
    intro w
    have hw : w = w 0 • u₀ + w 1 • u₁ := fin2_ext_eq
      (by change w 0 = w 0 * 1 + w 1 * 0; ring) (by change w 1 = w 0 * 0 + w 1 * 1; ring)
    have hLw : L w = w 0 • L u₀ + w 1 • L u₁ := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul]
    exact ⟨by rw [hLw]; change w 0 * r00 + w 1 * r01 = _; ring,
           by rw [hLw]; change w 0 * r10 + w 1 * r11 = _; ring⟩
  have hBmul : ∀ y : EuclideanSpace ℝ (Fin 2), B.mulVec (affineToProj y) = affineToProj (ϕ y) := by
    intro y
    have hy0 : y +ᵥ (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = y := by ext i; fin_cases i <;> simp
    have hϕy : ϕ y = L y +ᵥ ϕ !₂[0, 0] := by conv_lhs => rw [← hy0]; exact ϕ.map_vadd !₂[0, 0] y
    obtain ⟨hL0, hL1⟩ := hLy_coord y; ext i; fin_cases i
    · dsimp only [B]
      simp only [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_def, hϕy]
      change r00 * y 0 + r01 * y 1 + t0 * 1 = L y 0 + t0; rw [hL0]; ring
    · dsimp only [B]
      simp only [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_def, hϕy]
      change r10 * y 0 + r11 * y 1 + t1 * 1 = L y 1 + t1; rw [hL1]; ring
    · dsimp only [B]
      simp only [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_def]
      change 0 * y 0 + 0 * y 1 + 1 * 1 = (1 : ℝ); ring
  have h10 : M 1 0 = M 0 1 := hMsym.apply 0 1
  have hM'00 : M' 0 0 = r00 ^ 2 * M 0 0 + 2 * r00 * r10 * M 0 1 + r10 ^ 2 * M 1 1 := by
    dsimp only [M', B]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    change (r00 * M 0 0 + r10 * M 1 0 + 0 * M 2 0) * r00 + (r00 * M 0 1 + r10 * M 1 1 + 0 * M 2 1) *
      r10 + (r00 * M 0 2 + r10 * M 1 2 + 0 * M 2 2) * 0 = _; rw [h10]; ring
  have hM'01 : M' 0 1 =
      r00 * r01 * M 0 0 + (r00 * r11 + r10 * r01) * M 0 1 + r10 * r11 * M 1 1 := by
    dsimp only [M', B]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    change (r00 * M 0 0 + r10 * M 1 0 + 0 * M 2 0) * r01 + (r00 * M 0 1 + r10 * M 1 1 + 0 * M 2 1) *
      r11 + (r00 * M 0 2 + r10 * M 1 2 + 0 * M 2 2) * 0 = _; rw [h10]; ring
  have hM'11 : M' 1 1 = r01 ^ 2 * M 0 0 + 2 * r01 * r11 * M 0 1 + r11 ^ 2 * M 1 1 := by
    dsimp only [M', B]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    change (r01 * M 0 0 + r11 * M 1 0 + 0 * M 2 0) * r01 + (r01 * M 0 1 + r11 * M 1 1 + 0 * M 2 1) *
      r11 + (r01 * M 0 2 + r11 * M 1 2 + 0 * M 2 2) * 0 = _; rw [h10]; ring
  have hsymm' : M'.IsSymm := by
    dsimp only [M']; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      transpose_transpose, hMsym.eq, Matrix.mul_assoc]
  have htr_eq : M' 0 0 + M' 1 1 = M 0 0 + M 1 1 := by
    rw [hM'00, hM'11]; linear_combination M 0 0 * hrow0 + 2 * M 0 1 * hrow01 + M 1 1 * hrow1
  have hdet2_eq : M' 0 0 * M' 1 1 - M' 0 1 ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    have hpol : (r00 ^ 2 * M 0 0 + 2 * r00 * r10 * M 0 1 + r10 ^ 2 * M 1 1) *
          (r01 ^ 2 * M 0 0 + 2 * r01 * r11 * M 0 1 + r11 ^ 2 * M 1 1) -
        (r00 * r01 * M 0 0 + (r00 * r11 + r10 * r01) * M 0 1 + r10 * r11 * M 1 1) ^ 2 =
        (r00 * r11 - r01 * r10) ^ 2 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by ring
    rw [hM'00, hM'01, hM'11, hpol, hdetR2, one_mul]
  have hsumsq : M' 0 0 ^ 2 + 2 * M' 0 1 ^ 2 + M' 1 1 ^ 2 =
      M 0 0 ^ 2 + 2 * M 0 1 ^ 2 + M 1 1 ^ 2 := by
    linear_combination (M' 0 0 + M' 1 1 + M 0 0 + M 1 1) * htr_eq - 2 * hdet2_eq
  have hquad_imp : ∀ A C : Matrix (Fin 3) (Fin 3) ℝ,
      A 0 0 ^ 2 + 2 * A 0 1 ^ 2 + A 1 1 ^ 2 = C 0 0 ^ 2 + 2 * C 0 1 ^ 2 + C 1 1 ^ 2 →
      (A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 1 ≠ 0) → (C 0 0 ≠ 0 ∨ C 0 1 ≠ 0 ∨ C 1 1 ≠ 0) := by
    intro A C hsq h
    by_contra h0; push Not at h0; rw [h0.1, h0.2.1, h0.2.2] at hsq
    have hsum0 : A 0 0 ^ 2 + 2 * A 0 1 ^ 2 + A 1 1 ^ 2 = 0 := by linarith
    obtain ⟨a0, b0, c0⟩ := eq_zero_of_sq_add_two_sq_add_sq_eq_zero hsum0
    rcases h with ha | hb | hc <;> contradiction
  have hquad_iff : (M' 0 0 ≠ 0 ∨ M' 0 1 ≠ 0 ∨ M' 1 1 ≠ 0) ↔ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 1 ≠ 0) :=
    ⟨hquad_imp M' M hsumsq, hquad_imp M M' hsumsq.symm⟩
  have hrect_iff : IsRectangularHyperbola M' ↔ IsRectangularHyperbola M := by
    rw [isRectangularHyperbola_def, isRectangularHyperbola_def, htr_eq]
    refine ⟨fun ⟨_, htr, h⟩ ↦ ⟨hMsym, htr, ?_⟩, fun ⟨_, htr, h⟩ ↦ ⟨hsymm', htr, ?_⟩⟩
    · have h11 : M 1 1 = -M 0 0 := by linarith
      rcases hquad_iff.mp (h.elim Or.inl (Or.inr ∘ Or.inl)) with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr hb
      · exact Or.inl (fun h00 ↦ hc (by linarith))
    · have h11' : M' 1 1 = -M' 0 0 := by linarith
      rcases hquad_iff.mpr (h.elim Or.inl (Or.inr ∘ Or.inl)) with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr hb
      · exact Or.inl (fun h00 ↦ hc (by linarith))
  refine ⟨B, hBdet, rfl, rfl, hBmul, fun y ↦ ?_, hsymm', hrect_iff, ?_, hquad_iff,
    fun y₁ y₂ z₁ z₂ ↦ ?_⟩
  · rw [← isOnConic_mulVec, hBmul]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact ⟨fun h h0 ↦ h (by simp [h0]), fun h ↦ mul_ne_zero (mul_ne_zero hBdet h) hBdet⟩
  · have hv : ∀ u w : EuclideanSpace ℝ (Fin 2),
        (ϕ u 0 - ϕ w 0 = r00 * (u 0 - w 0) + r01 * (u 1 - w 1)) ∧
        (ϕ u 1 - ϕ w 1 = r10 * (u 0 - w 0) + r11 * (u 1 - w 1)) := by
      intro u w; have hd : ϕ u -ᵥ ϕ w = L (u -ᵥ w) := (ϕ.map_vsub u w).symm
      obtain ⟨hL0, hL1⟩ := hLy_coord (u -ᵥ w)
      exact ⟨by have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hd
                change ϕ u 0 - ϕ w 0 = L (u -ᵥ w) 0 at h0; rw [hL0] at h0; exact h0,
             by have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hd
                change ϕ u 1 - ϕ w 1 = L (u -ᵥ w) 1 at h1; rw [hL1] at h1; exact h1⟩
    obtain ⟨hy0, hy1⟩ := hv y₁ y₂; obtain ⟨hz0, hz1⟩ := hv z₁ z₂
    rw [hy0, hy1, hz0, hz1, hBdet_eq]; ring

/-- Unit-base chart transferring a symmetric conic `ConicOn e M` onto a canonical triangle chart. -/
theorem exists_unitBase_chart_with_conic [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) :
    ∃ (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (M' : Matrix (Fin 3) (Fin 3) ℝ) (c x₃ y₃ : ℝ),
      0 < c ∧ y₃ ≠ 0 ∧
      e' (T.points 0) = !₂[0, 0] ∧ e' (T.points 1) = !₂[c, 0] ∧ e' (T.points 2) = !₂[x₃, y₃] ∧
      (∀ X : P, X ∈ ConicOn e' M' ↔ X ∈ ConicOn e M) ∧
      M'.IsSymm ∧ (IsRectangularHyperbola M' ↔ IsRectangularHyperbola M) ∧
      (M'.det ≠ 0 ↔ M.det ≠ 0) ∧
      ((M' 0 0 ≠ 0 ∨ M' 0 1 ≠ 0 ∨ M' 1 1 ≠ 0) ↔ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 1 ≠ 0)) ∧
      (IsRectangularHyperbola M → conicCenter e' M' = conicCenter e M) := by
  have h01 : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
  obtain ⟨e', he'0, he'1⟩ := exists_unitBase_chart (V := V) h01
  set c := dist (T.points 0) (T.points 1); have hc : 0 < c := dist_pos.mpr h01
  set x₃ := e' (T.points 2) 0; set y₃ := e' (T.points 2) 1
  have he'2 : e' (T.points 2) = !₂[x₃, y₃] := eucl_eq_pair _
  have hy₃ : y₃ ≠ 0 := fun h0 ↦
    chart_det_ne_zero e' (triangle_affineIndependent T) he'0 he'1 he'2 (by rw [h0]; ring)
  let ϕ := e'.symm.trans e; have hϕ : ∀ X : P, ϕ (e' X) = e X := fun X ↦ by simp [ϕ]
  obtain ⟨B, _, hB20, hB21, hBmul, hBcon, hsymm', hrect_iff, hdet_iff, hquad_iff, _⟩ :=
    isometry_pullback_conic ϕ hMsym
  refine ⟨e', Bᵀ * M * B, c, x₃, y₃, hc, hy₃, he'0, he'1, he'2,
    fun X ↦ by rw [mem_conicOn_iff, mem_conicOn_iff, hBcon, hϕ],
    hsymm', hrect_iff, hdet_iff, hquad_iff, fun hM ↦ ?_⟩
  have hM' : IsRectangularHyperbola (Bᵀ * M * B) := hrect_iff.mpr hM
  rw [conicCenter_def, conicCenter_def, e'.symm_apply_eq]
  set c₁ := rectHyperbolaCenter M; set c₂ : EuclideanSpace ℝ (Fin 2) := e' (e.symm c₁)
  have hc₂ϕ : ϕ c₂ = c₁ := by simp [c₂, ϕ]
  obtain ⟨h0, h1⟩ := (rectHyperbolaCenter_isCenter hM c₁).mp rfl
  rw [mulVec_three_apply] at h0 h1; refine ((rectHyperbolaCenter_isCenter hM' c₂).mpr ?_).symm
  have hvec : B.mulVec ![c₂ 0, c₂ 1, 1] = ![c₁ 0, c₁ 1, 1] := by
    rw [← affineToProj_def, ← affineToProj_def]; have hb := hBmul c₂; rw [hc₂ϕ] at hb; exact hb
  have hm : (Bᵀ * M * B).mulVec ![c₂ 0, c₂ 1, 1] = Bᵀ.mulVec (M.mulVec ![c₁ 0, c₁ 1, 1]) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hvec]
  rw [hm]; simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
  change B 0 0 * (M 0 0 * c₁ 0 + M 0 1 * c₁ 1 + M 0 2 * 1) + B 1 0 * (M 1 0 * c₁ 0 + M 1 1 * c₁ 1 +
    M 1 2 * 1) + B 2 0 * (M 2 0 * c₁ 0 + M 2 1 * c₁ 1 + M 2 2 * 1) = 0 ∧
    B 0 1 * (M 0 0 * c₁ 0 + M 0 1 * c₁ 1 + M 0 2 * 1) + B 1 1 * (M 1 0 * c₁ 0 + M 1 1 * c₁ 1 +
    M 1 2 * 1) + B 2 1 * (M 2 0 * c₁ 0 + M 2 1 * c₁ 1 + M 2 2 * 1) = 0
  rw [h0, h1, hB20, hB21]; constructor <;> ring

/-- Normal form for a symmetric circumconic of a unit-base triangle `(0, 0), (c, 0), (x₃, y₃)`. -/
theorem circumconic_normal_form (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : Affine.Triangle ℝ P) {M' : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M'.IsSymm)
    {c x₃ y₃ : ℝ} (hc : c ≠ 0) (hy₃ : y₃ ≠ 0)
    (he0 : e' (T.points 0) = !₂[0, 0]) (he1 : e' (T.points 1) = !₂[c, 0])
    (he2 : e' (T.points 2) = !₂[x₃, y₃])
    (h0 : T.points 0 ∈ ConicOn e' M') (h1 : T.points 1 ∈ ConicOn e' M')
    (h2 : T.points 2 ∈ ConicOn e' M') :
    M' 2 2 = 0 ∧ M' 0 2 = -(M' 0 0 * c) / 2 ∧
      M' 1 2 = -(M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + M' 1 1 * y₃ ^ 2 -
        M' 0 0 * c * x₃) / (2 * y₃) ∧
      ∀ X : P, X ∈ ConicOn e' M' ↔
        M' 0 0 * (e' X 0) ^ 2 + 2 * M' 0 1 * (e' X 0) * (e' X 1) + M' 1 1 * (e' X 1) ^ 2 -
          M' 0 0 * c * (e' X 0) -
          ((M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + M' 1 1 * y₃ ^ 2 -
            M' 0 0 * c * x₃) / y₃) * (e' X 1) = 0 := by
  rw [mem_conicOn_iff_of_eq e' hMsym he0] at h0
  rw [mem_conicOn_iff_of_eq e' hMsym he1] at h1
  rw [mem_conicOn_iff_of_eq e' hMsym he2] at h2
  have hm22 : M' 2 2 = 0 := by linarith
  have hm02 : M' 0 2 = -(M' 0 0 * c) / 2 := by
    have h1'' := (mul_eq_zero.mp (by linear_combination h1 - hm22 :
      c * (M' 0 0 * c + 2 * M' 0 2) = 0)).resolve_left hc; linarith
  have hm12 : M' 1 2 = -(M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + M' 1 1 * y₃ ^ 2 -
      M' 0 0 * c * x₃) / (2 * y₃) := by
    rw [hm22, hm02] at h2; field_simp [hy₃] at h2 ⊢; linarith
  refine ⟨hm22, hm02, hm12, fun X ↦ ?_⟩
  rw [mem_conicOn_iff, isOnConic_affineToProj_iff_symm hMsym, hm22, hm02, hm12]
  constructor <;> intro hX <;> · field_simp [hy₃] at hX ⊢; linarith

private lemma rectHyperbola_quad_nonzero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) : M 0 0 ^ 2 + M 0 1 ^ 2 ≠ 0 := fun h0 ↦
  have h := eq_zero_of_sq_add_sq_eq_zero h0
  ((isRectangularHyperbola_def M).mp hM).2.2.elim (fun ha ↦ ha h.1) (fun hb ↦ hb h.2)

/-- Normal form and center-preservation setup for a circumrectangular hyperbola in a unit-base
chart. -/
theorem rectHyperbola_unitBase_setup [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P)
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) :
    ∃ (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (M' : Matrix (Fin 3) (Fin 3) ℝ) (c x₃ y₃ : ℝ),
      0 < c ∧ y₃ ≠ 0 ∧
      e' (T.points 0) = !₂[0, 0] ∧ e' (T.points 1) = !₂[c, 0] ∧ e' (T.points 2) = !₂[x₃, y₃] ∧
      (∀ X : P, X ∈ ConicOn e' M' ↔ X ∈ ConicOn e M) ∧
      M'.IsSymm ∧ IsRectangularHyperbola M' ∧ (M'.det ≠ 0 ↔ M.det ≠ 0) ∧
      conicCenter e' M' = conicCenter e M ∧ M' 1 1 = -M' 0 0 ∧
      M' 0 0 ^ 2 + M' 0 1 ^ 2 ≠ 0 ∧ M' 2 2 = 0 ∧ M' 0 2 = -(M' 0 0 * c) / 2 ∧
      M' 1 2 = -(M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + M' 1 1 * y₃ ^ 2 -
        M' 0 0 * c * x₃) / (2 * y₃) ∧
      ∀ X : P, X ∈ ConicOn e' M' ↔
        M' 0 0 * (e' X 0) ^ 2 + 2 * M' 0 1 * (e' X 0) * (e' X 1) + M' 1 1 * (e' X 1) ^ 2 -
          M' 0 0 * c * (e' X 0) -
          ((M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + M' 1 1 * y₃ ^ 2 -
            M' 0 0 * c * x₃) / y₃) * (e' X 1) = 0 := by
  have hMsym := ((isRectangularHyperbola_def M).mp hM).1
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', hrect, hdet', _, hcen⟩ :=
    exists_unitBase_chart_with_conic e T hMsym
  have hM' := hrect.mpr hM
  have h11 : M' 1 1 = -M' 0 0 := by linarith [((isRectangularHyperbola_def M').mp hM').2.1]
  obtain ⟨hm22, hm02, hm12, heval⟩ := circumconic_normal_form e' T hMsym' hc.ne' hy₃ he0 he1 he2
    ((hcon _).mpr h0) ((hcon _).mpr h1) ((hcon _).mpr h2)
  exact ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', hM', hdet',
    hcen hM, h11, rectHyperbola_quad_nonzero hM', hm22, hm02, hm12, heval⟩

/-- Linear relation between `M' 0 0` and `M' 0 1` for an extra point `P₀` on a
circumrectangular hyperbola. -/
theorem rectHyperbola_unitBase_point_rel (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : Affine.Triangle ℝ P) {M' : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M'.IsSymm)
    (h11 : M' 1 1 = -M' 0 0) {c x₃ y₃ : ℝ} (hc : c ≠ 0) (hy₃ : y₃ ≠ 0)
    (he0 : e' (T.points 0) = !₂[0, 0]) (he1 : e' (T.points 1) = !₂[c, 0])
    (he2 : e' (T.points 2) = !₂[x₃, y₃])
    (h0 : T.points 0 ∈ ConicOn e' M') (h1 : T.points 1 ∈ ConicOn e' M')
    (h2 : T.points 2 ∈ ConicOn e' M') {P₀ : P} (hP : P₀ ∈ ConicOn e' M') :
    let px := e' P₀ 0; let py := e' P₀ 1
    M' 0 0 * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) +
      2 * M' 0 1 * (px - x₃) * py * y₃ = 0 := by
  obtain ⟨_, _, _, heval⟩ := circumconic_normal_form e' T hMsym hc hy₃ he0 he1 he2 h0 h1 h2
  have hP' := (heval P₀).mp hP; rw [h11] at hP'; field_simp [hy₃] at hP'; linarith

/-- Cartesian orthocenter formula in chart `e'` for an arbitrary triangle. -/
theorem orthocenter_coord_of_eq (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : Affine.Triangle ℝ P) {ax ay bx by_ cx cy : ℝ}
    (he0 : e' (T.points 0) = !₂[ax, ay]) (he1 : e' (T.points 1) = !₂[bx, by_])
    (he2 : e' (T.points 2) = !₂[cx, cy]) :
    let Δ := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
    e' T.orthocenter = !₂[((bx * cx + by_ * cy - (cx * ax + cy * ay)) * (cy - ay) -
          (bx * cx + by_ * cy - (ax * bx + ay * by_)) * (by_ - ay)) / Δ,
        ((bx - ax) * (bx * cx + by_ * cy - (ax * bx + ay * by_)) -
          (cx - ax) * (bx * cx + by_ * cy - (cx * ax + cy * ay))) / Δ] := by
  let T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨e' ∘ T.points, T.independent.map' e'.toAffineMap e'.injective⟩
  change e' T.orthocenter = _; rw [map_orthocenter, orthocenter_eq_coord T']
  have hp0 : T'.points 0 = !₂[ax, ay] := he0
  have hp1 : T'.points 1 = !₂[bx, by_] := he1
  have hp2 : T'.points 2 = !₂[cx, cy] := he2
  dsimp only; rw [hp0, hp1, hp2]; ext i; fin_cases i <;> rfl

/-- Cartesian orthocenter formula for `mkTriangle h` in chart `e'`. -/
theorem mkTriangle_orthocenter_coord (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {ax ay bx by_ cx cy : ℝ}
    (he0 : e' A = !₂[ax, ay]) (he1 : e' B = !₂[bx, by_]) (he2 : e' C = !₂[cx, cy]) :
    let Δ := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
    e' (mkTriangle h).orthocenter =
      !₂[((bx * cx + by_ * cy - (cx * ax + cy * ay)) * (cy - ay) -
          (bx * cx + by_ * cy - (ax * bx + ay * by_)) * (by_ - ay)) / Δ,
        ((bx - ax) * (bx * cx + by_ * cy - (ax * bx + ay * by_)) -
          (cx - ax) * (bx * cx + by_ * cy - (cx * ax + cy * ay))) / Δ] :=
  orthocenter_coord_of_eq e' (mkTriangle h)
    (by rw [mkTriangle_points_zero]; exact he0)
    (by rw [mkTriangle_points_one]; exact he1)
    (by rw [mkTriangle_points_two]; exact he2)

/-- Cartesian orthocenter formula `(x₃, x₃ * (c - x₃) / y₃)` in a unit-base chart. -/
theorem orthocenter_unitBase_coord (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : Affine.Triangle ℝ P) {c x₃ y₃ : ℝ} (hc : c ≠ 0) (hy₃ : y₃ ≠ 0)
    (he0 : e' (T.points 0) = !₂[0, 0]) (he1 : e' (T.points 1) = !₂[c, 0])
    (he2 : e' (T.points 2) = !₂[x₃, y₃]) :
    e' T.orthocenter = !₂[x₃, x₃ * (c - x₃) / y₃] := by
  rw [orthocenter_coord_of_eq e' T he0 he1 he2]; refine pair_ext_eq ?_ ?_
  · field_simp [hc, hy₃]; ring
  · field_simp [hc, hy₃]; ring

/-- Cartesian circumcenter formula `(c / 2, (x₃^2 + y₃^2 - c * x₃) / (2 * y₃))`
in a unit-base chart. -/
theorem circumcenter_unitBase_coord (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : Affine.Triangle ℝ P) {c x₃ y₃ : ℝ} (hc : c ≠ 0) (hy₃ : y₃ ≠ 0)
    (he0 : e' (T.points 0) = !₂[0, 0]) (he1 : e' (T.points 1) = !₂[c, 0])
    (he2 : e' (T.points 2) = !₂[x₃, y₃]) :
    e' T.circumcenter = !₂[c / 2, (x₃ ^ 2 + y₃ ^ 2 - c * x₃) / (2 * y₃)] := by
  let T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨e' ∘ T.points, T.independent.map' e'.toAffineMap e'.injective⟩
  have hsum : ‖T.points 1 -ᵥ T.points 2‖ ^ 2 * innerFactorA (T.points 0) (T.points 1) (T.points 2) +
      ‖T.points 2 -ᵥ T.points 0‖ ^ 2 * innerFactorB (T.points 0) (T.points 1) (T.points 2) +
      ‖T.points 0 -ᵥ T.points 1‖ ^ 2 * innerFactorC (T.points 0) (T.points 1) (T.points 2) ≠ 0 :=
    (circumcenter_weight_sum_pos (triangle_affineIndependent T)).ne'
  have hmap : e' T.circumcenter = T'.circumcenter := by
    rw [← baryCircumcenter_eq_circumcenter T, ← baryCircumcenter_eq_circumcenter T',
      baryCircumcenter_def, baryCircumcenter_def,
      map_baryPoint_eucl e' (T.points 0) (T.points 1) (T.points 2) hsum]
    simp only [innerFactorA_apply, innerFactorB_apply, innerFactorC_apply]
    have hp : ∀ i : Fin 3, T'.points i = e' (T.points i) := fun _ ↦ rfl
    simp only [hp, ← e'.map_vsub, e'.linearIsometryEquiv.norm_map,
      e'.linearIsometryEquiv.inner_map_map]
  rw [hmap, circumcenter_eq_coord T']
  have hp0 : T'.points 0 = !₂[0, 0] := he0
  have hp1 : T'.points 1 = !₂[c, 0] := he1
  have hp2 : T'.points 2 = !₂[x₃, y₃] := he2
  dsimp only; rw [hp0, hp1, hp2]; refine fin2_ext_eq ?_ ?_
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hc, hy₃]; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hc, hy₃]; ring

/-- Three distinct points on a nondegenerate conic (`M.det ≠ 0`) are affinely independent. -/
theorem not_collinear_of_isOnConic {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (hp : IsOnConic M (affineToProj p)) (hq : IsOnConic M (affineToProj q))
    (hr : IsOnConic M (affineToProj r)) : AffineIndependent ℝ ![p, q, r] := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  rw [affineIndependent_eucl_iff]; intro hdet0
  obtain ⟨ϕ, hϕp, hϕq⟩ := exists_unitBase_chart
    (V := EuclideanSpace ℝ (Fin 2)) (P := EuclideanSpace ℝ (Fin 2)) hpq
  set d := dist p q; have hd : d ≠ 0 := (dist_pos.mpr hpq).ne'
  obtain ⟨B, hBdet', _, _, _, hBcon, hMsym', _, hdet_iff, _, hdet_cross⟩ :=
    isometry_pullback_conic ϕ.symm hMsym
  let M' := Bᵀ * M * B
  have hM'det : M'.det ≠ 0 := hdet_iff.mpr hMdet
  have hcon_iff : ∀ u : EuclideanSpace ℝ (Fin 2),
      IsOnConic M' (affineToProj u) ↔ IsOnConic M (affineToProj (ϕ.symm u)) := fun u ↦ by
    simpa [M'] using hBcon u
  have hp' := (hcon_iff (ϕ p)).mpr (by simpa using hp)
  have hq' := (hcon_iff (ϕ q)).mpr (by simpa using hq)
  have hr' := (hcon_iff (ϕ r)).mpr (by simpa using hr)
  rw [hϕp, isOnConic_affineToProj_iff_symm hMsym', cons_two_zero, cons_two_one] at hp'
  rw [hϕq, isOnConic_affineToProj_iff_symm hMsym', cons_two_zero, cons_two_one] at hq'
  rw [isOnConic_affineToProj_iff_symm hMsym'] at hr'
  have hry : ϕ r 1 = 0 := by
    have hdc := hdet_cross (ϕ q) (ϕ p) (ϕ r) (ϕ p)
    simp only [AffineIsometryEquiv.symm_apply_apply] at hdc
    rw [hdet0, hϕp, hϕq] at hdc
    have hdc' : 0 = B.det * ((d - 0) * (ϕ r 1 - 0) - (0 - 0) * (ϕ r 0 - 0)) := hdc
    have hmul0 : d * ϕ r 1 = 0 :=
      (mul_eq_zero.mp (by linarith : B.det * (d * ϕ r 1) = 0)).resolve_left hBdet'
    exact (mul_eq_zero.mp hmul0).resolve_left hd
  have hr0 : ϕ r 0 ≠ 0 := fun h0 ↦ hrp <| ϕ.injective <| by rw [hϕp]; exact fin2_ext_eq h0 hry
  have hrd : ϕ r 0 ≠ d := fun h0 ↦
    hqr <| ϕ.injective <| by rw [hϕq]; exact fin2_ext_eq h0.symm hry.symm
  rw [hry] at hr'
  have hm22 : M' 2 2 = 0 := by linarith
  have hm02 : M' 0 2 = -(M' 0 0 * d) / 2 := by
    have h := (mul_eq_zero.mp (by linear_combination hq' - hm22 :
      d * (M' 0 0 * d + 2 * M' 0 2) = 0)).resolve_left hd; linarith
  have hm00 : M' 0 0 = 0 := by
    change M' 0 0 * (ϕ r 0) ^ 2 + 2 * M' 0 1 * (ϕ r 0) * 0 + M' 1 1 * 0 ^ 2 +
      2 * M' 0 2 * (ϕ r 0) + 2 * M' 1 2 * 0 + M' 2 2 = 0 at hr'
    rw [hm22, hm02] at hr'
    have hfac : M' 0 0 * ϕ r 0 * (ϕ r 0 - d) = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hrd))).resolve_right
      hr0
  have hm02' : M' 0 2 = 0 := by rw [hm00] at hm02; linarith
  apply hM'det
  rw [det_fin_three]; dsimp only [M']
  have hs01 : M' 1 0 = M' 0 1 := hMsym'.apply 0 1
  have hs02 : M' 2 0 = M' 0 2 := hMsym'.apply 0 2
  have hs12 : M' 2 1 = M' 1 2 := hMsym'.apply 1 2
  dsimp only [M'] at hs01 hs02 hs12 hm00 hm02' hm22
  rw [hs01, hs02, hs12, hm00, hm02', hm22]; ring

end ChartTransfer

end Papers.arxiv_2312_02024
