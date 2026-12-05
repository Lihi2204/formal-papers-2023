module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Potapov, Jason Ralph, Theofilos
   Triommatis, "The Maximum Cover with Rotating Field of View", arXiv:2309.15573 (v1),
   https://arxiv.org/abs/2309.15573. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_15573/README.md.
-/

public import Papers.arxiv_2309_15573.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Two-Sector Intersection Area, Parallel Strip, and Radical Form (`arXiv:2309.15573v1`)

Sharp two-line and two-sector quadrilateral area formulas, refutations of literal sign and domain
errors in `lemma:General_Case2`, `theor:Analytical_Area`, and `eq:Parallel`, and the radical
rational representation of `proposition:difcil_Ath` (`arXiv:2309.15573v1`), proved under standard
Lean axioms.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - `theor:Analytical_Area` (`eq:General_Case_Alt`, L463-479) and `lemma:General_Case2`
    (`eq:General_Case_Alt_lemma`, L1777-2044): `slopeLine`, `verticalOffset`,
    `raySlopeLineParam`, `repaired_quad_interArea_below`, `repaired_quad_interArea_above`,
    `repaired_analytical_area_below`, `repaired_analytical_area_above`, `paperLemma7Formula`,
    `lemmaGeneralCase2_false`, `paperThm1Formula`, `theorAnalyticalArea_false`.
  - `eq:Parallel` (L597-604): `parallelStrip`, `repaired_parallel_strip_interArea`,
    `repaired_parallel_strip_interArea_above`, `eqParallel_literal_signs_false`.
  - `proposition:difcil_Ath` & `eq:det_sin` (L611-615, L2047-2119): `trigBlockMatrix`,
    `det_trigBlockMatrix`, `denomPolyEven`, `denomPolyOdd`, `twoTermNumerEven`,
    `twoTermNumerOdd`, `sin_mul_sin_eq_denomPoly`, `two_term_area_eq_radical_rational`,
    `proposition_difcil_Ath`.

## Formalization Notes

* `lemma:General_Case2` (`archive.tex:1777-1813`) writes `+` instead of `-` between terms, omits
  ray-entry positivity, and puts `θ ∈ (ω, \hat{CK})`, giving an empty intersection when `C` lies
  above `ε₁` (`lemmaGeneralCase2_false`).
* `theor:Analytical_Area` (`archive.tex:463-479`) swaps `E` and `E'` in `d₁, d₂` and gives them
  opposite signs with `-` between terms (`theorAnalyticalArea_false`).
* `eq:Parallel` (`archive.tex:597-604`) inherits the opposite-sign bug and omits strip-side
  hypotheses (`eqParallel_literal_signs_false`).
* `archive.tex:2093` writes `cos θ = √(1 - x²)` unconditionally, omitting the sign factor
  `s = if 0 ≤ cos θ then 1 else -1` (`exists_theta_cos_ne_sqrt_one_sub_sin_sq`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set
open scoped Real EuclideanGeometry

/-! ### Section 1: Slope Lines, Vertical Offsets, and Repaired Quadrilateral Area -/

section RepairedTwoSectorArea

/-- The line through `P` with slope `tan α`: `{x | x 1 - P 1 = tan α * (x 0 - P 0)}`. -/
noncomputable def slopeLine (P : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 - P 1 = Real.tan α * (x 0 - P 0)}

/-- Definitional unfolding of `slopeLine`. -/
theorem slopeLine_def (P : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    slopeLine P α = {x | x 1 - P 1 = Real.tan α * (x 0 - P 0)} := by rfl

/-- Membership characterization for `slopeLine`. -/
@[simp, grind =] theorem mem_slopeLine_iff {P x : EuclideanSpace ℝ (Fin 2)} {α : ℝ} :
    x ∈ slopeLine P α ↔ x 1 - P 1 = Real.tan α * (x 0 - P 0) := by exact Iff.rfl

/-- `P` lies on `slopeLine P α`. -/
theorem self_mem_slopeLine (P : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : P ∈ slopeLine P α := by simp

/-- When `cos α ≠ 0`, `areaForm (unitDir α) (x - P)` equals
`cos α * ((x 1 - P 1) - tan α * (x 0 - P 0))`. -/
theorem areaForm_unitDir_sub_eq_tan (α : ℝ) (hcos : Real.cos α ≠ 0)
    (x P : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (unitDir α) (x - P) =
      Real.cos α * ((x 1 - P 1) - Real.tan α * (x 0 - P 0)) := by
  rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one, PiLp.sub_apply,
    PiLp.sub_apply, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

/-- When `cos α ≠ 0`, `x ∈ slopeLine P α ↔ areaForm (unitDir α) (x - P) = 0`. -/
theorem mem_slopeLine_iff_areaForm {P x : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hcos : Real.cos α ≠ 0) :
    x ∈ slopeLine P α ↔ stdPlaneOrientation.areaForm (unitDir α) (x - P) = 0 := by
  rw [mem_slopeLine_iff, areaForm_unitDir_sub_eq_tan α hcos, mul_eq_zero,
    or_iff_right hcos, sub_eq_zero]

/-- Signed vertical offset of `slopeLine P α` above `C`: `tan α * (C 0 - P 0) + P 1 - C 1`. -/
noncomputable def verticalOffset (C P : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : ℝ :=
  Real.tan α * (C 0 - P 0) + P 1 - C 1

/-- Definitional unfolding of `verticalOffset`. -/
theorem verticalOffset_def (C P : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    verticalOffset C P α = Real.tan α * (C 0 - P 0) + P 1 - C 1 := by rfl

/-- Evaluation of `verticalOffset`. -/
@[simp, grind =] theorem verticalOffset_apply (C P : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    verticalOffset C P α = Real.tan α * (C 0 - P 0) + P 1 - C 1 := by rfl

/-- When `cos α ≠ 0`, `areaForm (unitDir α) (C - P) = -(cos α * verticalOffset C P α)`. -/
theorem areaForm_unitDir_sub_center_eq_verticalOffset (α : ℝ) (hcos : Real.cos α ≠ 0)
    (C P : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (unitDir α) (C - P) =
      -(Real.cos α * verticalOffset C P α) := by
  rw [areaForm_unitDir_sub_eq_tan α hcos, verticalOffset_def]
  ring

/-- When `cos α ≠ 0`, `areaForm (C - P) (unitDir α) = cos α * verticalOffset C P α`. -/
theorem areaForm_sub_center_unitDir_eq_verticalOffset (α : ℝ) (hcos : Real.cos α ≠ 0)
    (C P : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (C - P) (unitDir α) = Real.cos α * verticalOffset C P α := by
  rw [stdPlaneOrientation.areaForm_swap, areaForm_unitDir_sub_center_eq_verticalOffset α hcos,
    neg_neg]

/-- Ray parameter `t` where `C + t • unitDir γ` meets `slopeLine P α`. -/
noncomputable def raySlopeLineParam (C P : EuclideanSpace ℝ (Fin 2)) (α γ : ℝ) : ℝ :=
  verticalOffset C P α * Real.cos α / Real.sin (γ - α)

/-- Definitional unfolding of `raySlopeLineParam`. -/
theorem raySlopeLineParam_def (C P : EuclideanSpace ℝ (Fin 2)) (α γ : ℝ) :
    raySlopeLineParam C P α γ = verticalOffset C P α * Real.cos α / Real.sin (γ - α) := by rfl

/-- Evaluation of `raySlopeLineParam`. -/
@[simp, grind =] theorem raySlopeLineParam_apply (C P : EuclideanSpace ℝ (Fin 2)) (α γ : ℝ) :
    raySlopeLineParam C P α γ = verticalOffset C P α * Real.cos α / Real.sin (γ - α) := by rfl

/-- When `cos α ≠ 0` and `sin (γ - α) ≠ 0`,
`C + raySlopeLineParam C P α γ • unitDir γ ∈ slopeLine P α`. -/
theorem add_raySlopeLineParam_smul_unitDir_mem_slopeLine {C P : EuclideanSpace ℝ (Fin 2)}
    {α γ : ℝ} (hcos : Real.cos α ≠ 0) (hsin : Real.sin (γ - α) ≠ 0) :
    C + raySlopeLineParam C P α γ • unitDir γ ∈ slopeLine P α := by
  rw [mem_slopeLine_iff_areaForm hcos, add_sub_right_comm, map_add, map_smul, smul_eq_mul,
    areaForm_unitDir_sub_center_eq_verticalOffset α hcos, areaForm_unitDir_unitDir,
    raySlopeLineParam_def]
  field_simp [hsin]
  ring

/-- Tangent expression for `raySlopeLineParam C P α γ` when `cos α ≠ 0` and `cos γ ≠ 0`. -/
theorem raySlopeLineParam_eq_tan (C P : EuclideanSpace ℝ (Fin 2)) {α γ : ℝ}
    (hcosα : Real.cos α ≠ 0) (hcosγ : Real.cos γ ≠ 0) :
    raySlopeLineParam C P α γ =
      verticalOffset C P α / (Real.cos γ * (Real.tan γ - Real.tan α)) := by
  rw [raySlopeLineParam_def, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
  have hmul :
      Real.cos γ * (Real.sin γ / Real.cos γ - Real.sin α / Real.cos α) =
        (Real.sin γ * Real.cos α - Real.cos γ * Real.sin α) / Real.cos α := by
    field_simp [hcosα, hcosγ]
  rw [hmul, div_div_eq_mul_div]

private noncomputable def twoLineStrip (B D : EuclideanSpace ℝ (Fin 2)) (β ω : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ stdPlaneOrientation.areaForm (unitDir β) (x - B) ∧
    0 ≤ stdPlaneOrientation.areaForm (x - D) (unitDir ω)}

private lemma mem_twoLineStrip_iff {B D x : EuclideanSpace ℝ (Fin 2)} {β ω : ℝ} :
    x ∈ twoLineStrip B D β ω ↔
      0 ≤ stdPlaneOrientation.areaForm (unitDir β) (x - B) ∧
        0 ≤ stdPlaneOrientation.areaForm (x - D) (unitDir ω) := Iff.rfl

private noncomputable def rayQuad (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![C + a₀ • unitDir θ, C + b₀ • unitDir θ,
    C + b₁ • unitDir (θ + φ), C + a₁ • unitDir (θ + φ)]⟩

private lemma rayQuad_zero (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    rayQuad C θ φ a₀ b₀ a₁ b₁ 0 = C + a₀ • unitDir θ := rfl
private lemma rayQuad_one (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    rayQuad C θ φ a₀ b₀ a₁ b₁ 1 = C + b₀ • unitDir θ := rfl
private lemma rayQuad_two (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    rayQuad C θ φ a₀ b₀ a₁ b₁ 2 = C + b₁ • unitDir (θ + φ) := rfl
private lemma rayQuad_three (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    rayQuad C θ φ a₀ b₀ a₁ b₁ 3 = C + a₁ • unitDir (θ + φ) := rfl
private lemma rayQuad_v0 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (rayQuad C θ φ a₀ b₀ a₁ b₁).vertices 0 = C + a₀ • unitDir θ := rfl
private lemma rayQuad_v1 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (rayQuad C θ φ a₀ b₀ a₁ b₁).vertices 1 = C + b₀ • unitDir θ := rfl
private lemma rayQuad_v2 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (rayQuad C θ φ a₀ b₀ a₁ b₁).vertices 2 = C + b₁ • unitDir (θ + φ) := rfl
private lemma rayQuad_v3 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (rayQuad C θ φ a₀ b₀ a₁ b₁).vertices 3 = C + a₁ • unitDir (θ + φ) := rfl

private lemma areaForm_ray_diff (u v : EuclideanSpace ℝ (Fin 2)) (p q r s : ℝ) :
    stdPlaneOrientation.areaForm (p • u - q • v) (r • u - s • v) =
      (q * r - p * s) * stdPlaneOrientation.areaForm u v := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap v u]
  ring

private lemma areaForm_ray_quad_eval (u v : EuclideanSpace ℝ (Fin 2)) (p₁ q₁ p₂ q₂ : ℝ) :
    stdPlaneOrientation.areaForm (p₁ • u + q₁ • v) (p₂ • u + q₂ • v) =
      (p₁ * q₂ - q₁ * p₂) * stdPlaneOrientation.areaForm u v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap v u]
  ring

private lemma isStrictlyPosConvex_four_of_areaForm_pos
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hki hkr ⊢
  all_goals first | exact (hki rfl).elim | exact (hkr rfl).elim | assumption

private lemma rayQuad_isStrictlyPosConvex {C : EuclideanSpace ℝ (Fin 2)} {θ φ a₀ b₀ a₁ b₁ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) :
    (rayQuad C θ φ a₀ b₀ a₁ b₁).IsStrictlyPosConvex stdPlaneOrientation := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hdir : stdPlaneOrientation.areaForm (unitDir θ) (unitDir (θ + φ)) = Real.sin φ := by
    rw [areaForm_unitDir_unitDir, add_sub_cancel_left]
  have h1 : 0 < b₀ - a₀ := sub_pos.mpr hab₀; have h2 : 0 < b₁ - a₁ := sub_pos.mpr hab₁
  have hb₀ : 0 < b₀ := ha₀.trans hab₀; have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have step : ∀ (p₁ q₁ p₂ q₂ : ℝ) {x y : EuclideanSpace ℝ (Fin 2)},
      x = p₁ • unitDir θ + q₁ • unitDir (θ + φ) →
      y = p₂ • unitDir θ + q₂ • unitDir (θ + φ) → 0 < p₁ * q₂ - q₁ * p₂ →
      0 < stdPlaneOrientation.areaForm x y := fun p₁ q₁ p₂ q₂ x y hx hy hp ↦ by
    rw [hx, hy, areaForm_ray_quad_eval, hdir]; exact mul_pos hp hsin
  refine isStrictlyPosConvex_four_of_areaForm_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [rayQuad_zero, rayQuad_one, rayQuad_two, rayQuad_three]
  · exact step (b₀ - a₀) 0 (-a₀) b₁ (by module) (by module) (by nlinarith)
  · exact step (b₀ - a₀) 0 (-a₀) a₁ (by module) (by module) (by nlinarith)
  · exact step (-b₀) b₁ (-(b₀ - a₀)) 0 (by module) (by module) (by nlinarith)
  · exact step (-b₀) b₁ (-b₀) a₁ (by module) (by module) (by nlinarith)
  · exact step 0 (-(b₁ - a₁)) a₀ (-b₁) (by module) (by module) (by nlinarith)
  · exact step 0 (-(b₁ - a₁)) b₀ (-b₁) (by module) (by module) (by nlinarith)
  · exact step a₀ (-a₁) b₀ (-a₁) (by module) (by module) (by nlinarith)
  · exact step a₀ (-a₁) 0 (b₁ - a₁) (by module) (by module) (by nlinarith)

private lemma rayQuad_signedArea (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (rayQuad C θ φ a₀ b₀ a₁ b₁).signedArea stdPlaneOrientation =
      2⁻¹ * (b₀ * b₁ - a₀ * a₁) * Real.sin φ := by
  rw [Polygon.signedArea_four_eq_diag, vsub_eq_sub, vsub_eq_sub,
    rayQuad_zero, rayQuad_one, rayQuad_two, rayQuad_three,
    show (C + b₁ • unitDir (θ + φ)) - (C + a₀ • unitDir θ) =
      b₁ • unitDir (θ + φ) - a₀ • unitDir θ by module,
    show (C + a₁ • unitDir (θ + φ)) - (C + b₀ • unitDir θ) =
      a₁ • unitDir (θ + φ) - b₀ • unitDir θ by module,
    areaForm_ray_diff, stdPlaneOrientation.areaForm_swap (unitDir (θ + φ)),
    areaForm_unitDir_unitDir, add_sub_cancel_left]
  ring

private lemma areaForm_edge_of_mem_slopeLine {P Q R x : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hcos : Real.cos α ≠ 0) (hQ : Q ∈ slopeLine P α) (hR : R ∈ slopeLine P α) :
    stdPlaneOrientation.areaForm (R - Q) (x - Q) =
      ((R 0 - Q 0) / Real.cos α) * stdPlaneOrientation.areaForm (unitDir α) (x - P) := by
  have hRQ : R - Q = ((R 0 - Q 0) / Real.cos α) • unitDir α := by
    rw [mem_slopeLine_iff] at hQ hR
    ext i; fin_cases i
    · simp [unitDir_apply_zero, div_mul_cancel₀ _ hcos]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
        unitDir_apply_one, Real.tan_eq_sin_div_cos] at hQ hR ⊢
      rw [show R 1 - Q 1 = (R 1 - P 1) - (Q 1 - P 1) by ring, hR, hQ]
      field_simp [hcos]; ring
  have hQ0 : stdPlaneOrientation.areaForm (unitDir α) (Q - P) = 0 :=
    (mem_slopeLine_iff_areaForm hcos).mp hQ
  rw [hRQ, map_smul, LinearMap.smul_apply, smul_eq_mul, show x - Q = (x - P) - (Q - P) by module,
    map_sub, hQ0, sub_zero]

private lemma nonneg_edge_iff_right {P Q R C x : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hcos : Real.cos α ≠ 0) (hQ : Q ∈ slopeLine P α) (hR : R ∈ slopeLine P α)
    (h1 : stdPlaneOrientation.areaForm (R - Q) (C - Q) < 0 ∧
        stdPlaneOrientation.areaForm (unitDir α) (C - P) < 0 ∨
      0 < stdPlaneOrientation.areaForm (R - Q) (C - Q) ∧
        0 < stdPlaneOrientation.areaForm (unitDir α) (C - P)) :
    0 ≤ stdPlaneOrientation.areaForm (R - Q) (x - Q) ↔
      0 ≤ stdPlaneOrientation.areaForm (unitDir α) (x - P) := by
  have hC := areaForm_edge_of_mem_slopeLine (x := C) hcos hQ hR
  have hx := areaForm_edge_of_mem_slopeLine (x := x) hcos hQ hR
  have hc : 0 < (R 0 - Q 0) / Real.cos α := by rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  rw [hx, mul_nonneg_iff_of_pos_left hc]

private lemma nonneg_edge_iff_left {P Q R C x : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hcos : Real.cos α ≠ 0) (hQ : Q ∈ slopeLine P α) (hR : R ∈ slopeLine P α)
    (h1 : 0 < stdPlaneOrientation.areaForm (R - Q) (C - Q) ∧
        0 < stdPlaneOrientation.areaForm (C - P) (unitDir α) ∨
      stdPlaneOrientation.areaForm (R - Q) (C - Q) < 0 ∧
        stdPlaneOrientation.areaForm (C - P) (unitDir α) < 0) :
    0 ≤ stdPlaneOrientation.areaForm (R - Q) (x - Q) ↔
      0 ≤ stdPlaneOrientation.areaForm (x - P) (unitDir α) := by
  have hC := areaForm_edge_of_mem_slopeLine (x := C) hcos hQ hR
  have hx := areaForm_edge_of_mem_slopeLine (x := x) hcos hQ hR
  rw [stdPlaneOrientation.areaForm_swap (unitDir α)] at hx hC
  have hc : 0 < -((R 0 - Q 0) / Real.cos α) := by rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  rw [hx, show ((R 0 - Q 0) / Real.cos α) * -stdPlaneOrientation.areaForm (x - P) (unitDir α) =
      (-((R 0 - Q 0) / Real.cos α)) * stdPlaneOrientation.areaForm (x - P) (unitDir α) by ring,
    mul_nonneg_iff_of_pos_left hc]

private lemma rayQuad_edge0_iff (C x : EuclideanSpace ℝ (Fin 2)) {θ φ a₀ b₀ a₁ b₁ : ℝ}
    (hab₀ : a₀ < b₀) :
    0 ≤ stdPlaneOrientation.areaForm
        (rayQuad C θ φ a₀ b₀ a₁ b₁ 1 - rayQuad C θ φ a₀ b₀ a₁ b₁ 0)
        (x - rayQuad C θ φ a₀ b₀ a₁ b₁ 0) ↔
      0 ≤ stdPlaneOrientation.areaForm (unitDir θ) (x - C) := by
  rw [rayQuad_zero, rayQuad_one,
    show (C + b₀ • unitDir θ) - (C + a₀ • unitDir θ) = (b₀ - a₀) • unitDir θ by module,
    show x - (C + a₀ • unitDir θ) = (x - C) - a₀ • unitDir θ by module,
    map_smul, LinearMap.smul_apply, map_sub, map_smul, stdPlaneOrientation.areaForm_apply_self,
    smul_zero, sub_zero, smul_eq_mul, mul_nonneg_iff_of_pos_left (sub_pos.mpr hab₀)]

private lemma rayQuad_edge2_iff (C x : EuclideanSpace ℝ (Fin 2)) {θ φ a₀ b₀ a₁ b₁ : ℝ}
    (hab₁ : a₁ < b₁) :
    0 ≤ stdPlaneOrientation.areaForm
        (rayQuad C θ φ a₀ b₀ a₁ b₁ 3 - rayQuad C θ φ a₀ b₀ a₁ b₁ 2)
        (x - rayQuad C θ φ a₀ b₀ a₁ b₁ 2) ↔
      0 ≤ stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) := by
  rw [rayQuad_two, rayQuad_three,
    show (C + a₁ • unitDir (θ + φ)) - (C + b₁ • unitDir (θ + φ)) =
      -(b₁ - a₁) • unitDir (θ + φ) by module,
    show x - (C + b₁ • unitDir (θ + φ)) = (x - C) - b₁ • unitDir (θ + φ) by module,
    map_smul, LinearMap.smul_apply, map_sub, map_smul, stdPlaneOrientation.areaForm_apply_self,
    smul_zero, sub_zero, smul_eq_mul, stdPlaneOrientation.areaForm_swap (unitDir (θ + φ)) (x - C),
    show -(b₁ - a₁) * -stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) =
      (b₁ - a₁) * stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) by ring,
    mul_nonneg_iff_of_pos_left (sub_pos.mpr hab₁)]

private lemma rayQuad_edge1_C_pos (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ)
    (hφ0 : 0 < φ) (hφπ : φ < π) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    0 < stdPlaneOrientation.areaForm
        (rayQuad C θ φ a₀ b₀ a₁ b₁ 2 - rayQuad C θ φ a₀ b₀ a₁ b₁ 1)
        (C - rayQuad C θ φ a₀ b₀ a₁ b₁ 1) := by
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [rayQuad_one, rayQuad_two,
    show (C + b₁ • unitDir (θ + φ)) - (C + b₀ • unitDir θ) =
      b₁ • unitDir (θ + φ) - b₀ • unitDir θ by module,
    show C - (C + b₀ • unitDir θ) = (0 : ℝ) • unitDir (θ + φ) - b₀ • unitDir θ by module,
    areaForm_ray_diff, stdPlaneOrientation.areaForm_swap (unitDir (θ + φ)),
    areaForm_unitDir_unitDir, add_sub_cancel_left]
  linarith [show 0 < b₁ * b₀ * Real.sin φ by positivity]

private lemma rayQuad_edge3_C_neg (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ)
    (hφ0 : 0 < φ) (hφπ : φ < π) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    stdPlaneOrientation.areaForm
        (rayQuad C θ φ a₀ b₀ a₁ b₁ 0 - rayQuad C θ φ a₀ b₀ a₁ b₁ 3)
        (C - rayQuad C θ φ a₀ b₀ a₁ b₁ 3) < 0 := by
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [rayQuad_zero, rayQuad_three,
    show (C + a₀ • unitDir θ) - (C + a₁ • unitDir (θ + φ)) =
      a₀ • unitDir θ - a₁ • unitDir (θ + φ) by module,
    show C - (C + a₁ • unitDir (θ + φ)) = (0 : ℝ) • unitDir θ - a₁ • unitDir (θ + φ) by module,
    areaForm_ray_diff, areaForm_unitDir_unitDir, add_sub_cancel_left]
  linarith [show 0 < a₀ * a₁ * Real.sin φ by positivity]

private lemma sin_ne_zero_of_raySlopeLineParam_pos {C P : EuclideanSpace ℝ (Fin 2)} {α γ : ℝ}
    (h : 0 < raySlopeLineParam C P α γ) : Real.sin (γ - α) ≠ 0 := by
  intro h0; rw [raySlopeLineParam_def, h0, div_zero] at h; exact lt_irrefl 0 h

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma raySlopeLineParam_mem_slopeLine {C P : EuclideanSpace ℝ (Fin 2)} {α γ : ℝ}
    (hcos : 0 < Real.cos α) (h : 0 < raySlopeLineParam C P α γ) :
    C + raySlopeLineParam C P α γ • unitDir γ ∈ slopeLine P α :=
  add_raySlopeLineParam_smul_unitDir_mem_slopeLine hcos.ne'
    (sin_ne_zero_of_raySlopeLineParam_pos h)

private lemma rayQuad_hull_eq_inter_twoLineStrip_below
    {B D C : EuclideanSpace ℝ (Fin 2)} {β ω θ φ : ℝ}
    (hcosβ : 0 < Real.cos β) (hcosω : 0 < Real.cos ω) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ₂ : 0 < verticalOffset C B β) (hΔ₁ : 0 < verticalOffset C D ω)
    (ha₀ : 0 < raySlopeLineParam C B β θ)
    (hab₀ : raySlopeLineParam C B β θ < raySlopeLineParam C D ω θ)
    (ha₁ : 0 < raySlopeLineParam C B β (θ + φ))
    (hab₁ : raySlopeLineParam C B β (θ + φ) < raySlopeLineParam C D ω (θ + φ)) :
    (rayQuad C θ φ (raySlopeLineParam C B β θ) (raySlopeLineParam C D ω θ)
        (raySlopeLineParam C B β (θ + φ)) (raySlopeLineParam C D ω (θ + φ))).hull ℝ =
      closedSector C θ φ ∩ twoLineStrip B D β ω := by
  have hconv := rayQuad_isStrictlyPosConvex (C := C) (θ := θ) hφ0 hφπ ha₀ hab₀ ha₁ hab₁
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  have hC1 := rayQuad_edge1_C_pos C θ φ (raySlopeLineParam C B β θ) (raySlopeLineParam C D ω θ)
    (raySlopeLineParam C B β (θ + φ)) (raySlopeLineParam C D ω (θ + φ)) hφ0 hφπ
    (ha₀.trans hab₀) (ha₁.trans hab₁)
  have hC3 := rayQuad_edge3_C_neg C θ φ (raySlopeLineParam C B β θ) (raySlopeLineParam C D ω θ)
    (raySlopeLineParam C B β (θ + φ)) (raySlopeLineParam C D ω (θ + φ)) hφ0 hφπ ha₀ ha₁
  have hD_C : 0 < stdPlaneOrientation.areaForm (C - D) (unitDir ω) := by
    rw [areaForm_sub_center_unitDir_eq_verticalOffset ω hcosω.ne']; exact mul_pos hcosω hΔ₁
  have hB_C : stdPlaneOrientation.areaForm (unitDir β) (C - B) < 0 := by
    rw [areaForm_unitDir_sub_center_eq_verticalOffset β hcosβ.ne']; linarith [mul_pos hcosβ hΔ₂]
  ext x
  rw [mem_iInter, forall_fin_four, mem_inter_iff, mem_closedSector_iff_areaForm hφ0 hφπ,
    mem_twoLineStrip_iff]
  simp only [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub,
    finRotate_apply, Fin.reduceAdd]
  rw [rayQuad_edge0_iff C x hab₀, rayQuad_edge2_iff C x hab₁]
  simp only [rayQuad_v0, rayQuad_v1, rayQuad_v2, rayQuad_v3] at hC1 hC3 ⊢
  rw [nonneg_edge_iff_left hcosω.ne' (raySlopeLineParam_mem_slopeLine hcosω (ha₀.trans hab₀))
      (raySlopeLineParam_mem_slopeLine hcosω (ha₁.trans hab₁)) (Or.inl ⟨hC1, hD_C⟩),
    nonneg_edge_iff_right hcosβ.ne' (raySlopeLineParam_mem_slopeLine hcosβ ha₁)
      (raySlopeLineParam_mem_slopeLine hcosβ ha₀) (Or.inl ⟨hC3, hB_C⟩)]
  tauto

private lemma rayQuad_hull_eq_inter_twoLineStrip_above
    {B D C : EuclideanSpace ℝ (Fin 2)} {β ω θ φ : ℝ}
    (hcosβ : 0 < Real.cos β) (hcosω : 0 < Real.cos ω) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ₂ : verticalOffset C B β < 0) (hΔ₁ : verticalOffset C D ω < 0)
    (ha₀ : 0 < raySlopeLineParam C D ω θ)
    (hab₀ : raySlopeLineParam C D ω θ < raySlopeLineParam C B β θ)
    (ha₁ : 0 < raySlopeLineParam C D ω (θ + φ))
    (hab₁ : raySlopeLineParam C D ω (θ + φ) < raySlopeLineParam C B β (θ + φ)) :
    (rayQuad C θ φ (raySlopeLineParam C D ω θ) (raySlopeLineParam C B β θ)
        (raySlopeLineParam C D ω (θ + φ)) (raySlopeLineParam C B β (θ + φ))).hull ℝ =
      closedSector C θ φ ∩ twoLineStrip B D β ω := by
  have hconv := rayQuad_isStrictlyPosConvex (C := C) (θ := θ) hφ0 hφπ ha₀ hab₀ ha₁ hab₁
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
  have hC1 := rayQuad_edge1_C_pos C θ φ (raySlopeLineParam C D ω θ) (raySlopeLineParam C B β θ)
    (raySlopeLineParam C D ω (θ + φ)) (raySlopeLineParam C B β (θ + φ)) hφ0 hφπ
    (ha₀.trans hab₀) (ha₁.trans hab₁)
  have hC3 := rayQuad_edge3_C_neg C θ φ (raySlopeLineParam C D ω θ) (raySlopeLineParam C B β θ)
    (raySlopeLineParam C D ω (θ + φ)) (raySlopeLineParam C B β (θ + φ)) hφ0 hφπ ha₀ ha₁
  have hB_C : 0 < stdPlaneOrientation.areaForm (unitDir β) (C - B) := by
    rw [areaForm_unitDir_sub_center_eq_verticalOffset β hcosβ.ne']
    linarith [mul_neg_of_pos_of_neg hcosβ hΔ₂]
  have hD_C : stdPlaneOrientation.areaForm (C - D) (unitDir ω) < 0 := by
    rw [areaForm_sub_center_unitDir_eq_verticalOffset ω hcosω.ne']
    exact mul_neg_of_pos_of_neg hcosω hΔ₁
  ext x
  rw [mem_iInter, forall_fin_four, mem_inter_iff, mem_closedSector_iff_areaForm hφ0 hφπ,
    mem_twoLineStrip_iff]
  simp only [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub,
    finRotate_apply, Fin.reduceAdd]
  rw [rayQuad_edge0_iff C x hab₀, rayQuad_edge2_iff C x hab₁]
  simp only [rayQuad_v0, rayQuad_v1, rayQuad_v2, rayQuad_v3] at hC1 hC3 ⊢
  rw [nonneg_edge_iff_right hcosβ.ne' (raySlopeLineParam_mem_slopeLine hcosβ (ha₀.trans hab₀))
      (raySlopeLineParam_mem_slopeLine hcosβ (ha₁.trans hab₁)) (Or.inr ⟨hC1, hB_C⟩),
    nonneg_edge_iff_left hcosω.ne' (raySlopeLineParam_mem_slopeLine hcosω ha₁)
      (raySlopeLineParam_mem_slopeLine hcosω ha₀) (Or.inr ⟨hC3, hD_C⟩)]
  tauto

private lemma raySlopeLineParam_prod_formula (C B D : EuclideanSpace ℝ (Fin 2))
    (β ω θ φ : ℝ) :
    2⁻¹ * (raySlopeLineParam C D ω θ * raySlopeLineParam C D ω (θ + φ) -
        raySlopeLineParam C B β θ * raySlopeLineParam C B β (θ + φ)) * Real.sin φ =
      (verticalOffset C D ω ^ 2 * Real.sin φ * Real.cos ω ^ 2) /
          (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        (verticalOffset C B β ^ 2 * Real.sin φ * Real.cos β ^ 2) /
          (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by
  simp only [raySlopeLineParam_def]; ring

private lemma closedSector_eq_twoLineStrip (K : EuclideanSpace ℝ (Fin 2)) {β ω : ℝ}
    (hβω : β < ω) (hωβ : ω - β < π) :
    closedSector K β (ω - β) = twoLineStrip K K β ω := by
  ext x
  rw [mem_closedSector_iff_areaForm (sub_pos.mpr hβω) hωβ, mem_twoLineStrip_iff, add_sub_cancel]

private lemma twoLineStrip_interArea_below {B D C : EuclideanSpace ℝ (Fin 2)} {β ω θ φ : ℝ}
    (hcosβ : 0 < Real.cos β) (hcosω : 0 < Real.cos ω) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ₂ : 0 < verticalOffset C B β) (hΔ₁ : 0 < verticalOffset C D ω)
    (ha₀ : 0 < raySlopeLineParam C B β θ)
    (hab₀ : raySlopeLineParam C B β θ < raySlopeLineParam C D ω θ)
    (ha₁ : 0 < raySlopeLineParam C B β (θ + φ))
    (hab₁ : raySlopeLineParam C B β (θ + φ) < raySlopeLineParam C D ω (θ + φ)) :
    interArea (twoLineStrip B D β ω) C θ φ =
      (verticalOffset C D ω ^ 2 * Real.sin φ * Real.cos ω ^ 2) /
          (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        (verticalOffset C B β ^ 2 * Real.sin φ * Real.cos β ^ 2) /
          (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by
  have hconv := rayQuad_isStrictlyPosConvex (C := C) (θ := θ) hφ0 hφπ ha₀ hab₀ ha₁ hab₁
  have hhull := rayQuad_hull_eq_inter_twoLineStrip_below hcosβ hcosω hφ0 hφπ hΔ₂ hΔ₁
    ha₀ hab₀ ha₁ hab₁
  rw [interArea_eq_measureReal_closedSector _ C hφ0 hφπ, inter_comm, ← hhull,
    hconv.measureReal_hull_eq_signedArea, rayQuad_signedArea, raySlopeLineParam_prod_formula]

private lemma twoLineStrip_interArea_above {B D C : EuclideanSpace ℝ (Fin 2)} {β ω θ φ : ℝ}
    (hcosβ : 0 < Real.cos β) (hcosω : 0 < Real.cos ω) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ₂ : verticalOffset C B β < 0) (hΔ₁ : verticalOffset C D ω < 0)
    (ha₀ : 0 < raySlopeLineParam C D ω θ)
    (hab₀ : raySlopeLineParam C D ω θ < raySlopeLineParam C B β θ)
    (ha₁ : 0 < raySlopeLineParam C D ω (θ + φ))
    (hab₁ : raySlopeLineParam C D ω (θ + φ) < raySlopeLineParam C B β (θ + φ)) :
    interArea (twoLineStrip B D β ω) C θ φ =
      -((verticalOffset C D ω ^ 2 * Real.sin φ * Real.cos ω ^ 2) /
          (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        (verticalOffset C B β ^ 2 * Real.sin φ * Real.cos β ^ 2) /
          (2 * Real.sin (θ + φ - β) * Real.sin (θ - β))) := by
  have hconv := rayQuad_isStrictlyPosConvex (C := C) (θ := θ) hφ0 hφπ ha₀ hab₀ ha₁ hab₁
  have hhull := rayQuad_hull_eq_inter_twoLineStrip_above hcosβ hcosω hφ0 hφπ hΔ₂ hΔ₁
    ha₀ hab₀ ha₁ hab₁
  rw [interArea_eq_measureReal_closedSector _ C hφ0 hφπ, inter_comm, ← hhull,
    hconv.measureReal_hull_eq_signedArea, rayQuad_signedArea,
    show 2⁻¹ * (raySlopeLineParam C B β θ * raySlopeLineParam C B β (θ + φ) -
        raySlopeLineParam C D ω θ * raySlopeLineParam C D ω (θ + φ)) * Real.sin φ =
      -(2⁻¹ * (raySlopeLineParam C D ω θ * raySlopeLineParam C D ω (θ + φ) -
        raySlopeLineParam C B β θ * raySlopeLineParam C B β (θ + φ)) * Real.sin φ) by ring,
    raySlopeLineParam_prod_formula]

private lemma areaForm_ray_diff_slopeLine (K C : EuclideanSpace ℝ (Fin 2)) {α θ t₁ t₂ : ℝ}
    (hcos : Real.cos α ≠ 0) (hsin : Real.sin (θ - α) ≠ 0) (ht₂ : t₂ = raySlopeLineParam C K α θ) :
    stdPlaneOrientation.areaForm (unitDir α) ((C + t₁ • unitDir θ) - K) =
      (t₁ - t₂) * Real.sin (θ - α) := by
  have hmem := (mem_slopeLine_iff_areaForm hcos).mp
    (add_raySlopeLineParam_smul_unitDir_mem_slopeLine (C := C) (P := K) hcos hsin)
  rw [← ht₂] at hmem
  rw [show (C + t₁ • unitDir θ) - K =
      ((C + t₂ • unitDir θ) - K) + (t₁ - t₂) • unitDir θ by module,
    map_add, hmem, zero_add, map_smul, areaForm_unitDir_unitDir, smul_eq_mul]

private lemma offset_sign_of_sin_sign {K C : EuclideanSpace ℝ (Fin 2)} {α θ : ℝ}
    (hcos : 0 < Real.cos α) (hs : 0 < raySlopeLineParam C K α θ) :
    (0 < Real.sin (θ - α) → 0 < verticalOffset C K α) ∧
      (Real.sin (θ - α) < 0 → verticalOffset C K α < 0) := by
  refine ⟨fun hsp ↦ ?_, fun hsn ↦ ?_⟩
  · have hmul : 0 < verticalOffset C K α * Real.cos α := by
      rwa [raySlopeLineParam_def, lt_div_iff₀ hsp, zero_mul] at hs
    exact (mul_pos_iff_of_pos_right hcos).mp hmul
  · have hmul : verticalOffset C K α * Real.cos α < 0 := by
      rwa [raySlopeLineParam_def, lt_div_iff_of_neg hsn, zero_mul] at hs
    nlinarith

/-- **Repaired two-sector quadrilateral area (`lemma:General_Case2`, below case)**:
when `-π/2 < β < ω < π/2`, `0 < φ < π`, both rays hit `slopeLine K β` strictly before
`slopeLine K ω` at positive parameters, and the `θ`-ray intersections lie in
`closedSector K β (ω - β)`. -/
theorem repaired_quad_interArea_below (K C : EuclideanSpace ℝ (Fin 2)) {β ω θ φ : ℝ}
    (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hs₂_pos : 0 < raySlopeLineParam C K β θ)
    (hs_lt : raySlopeLineParam C K β θ < raySlopeLineParam C K ω θ)
    (hs₂'_pos : 0 < raySlopeLineParam C K β (θ + φ))
    (hs_lt' : raySlopeLineParam C K β (θ + φ) < raySlopeLineParam C K ω (θ + φ))
    (hmem₀ : C + raySlopeLineParam C K β θ • unitDir θ ∈ closedSector K β (ω - β))
    (hmem₁ : C + raySlopeLineParam C K ω θ • unitDir θ ∈ closedSector K β (ω - β)) :
    interArea (closedSector K β (ω - β)) C θ φ =
      (verticalOffset C K ω ^ 2 * Real.sin φ * Real.cos ω ^ 2) /
          (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        (verticalOffset C K β ^ 2 * Real.sin φ * Real.cos β ^ 2) /
          (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by
  have hcosβ := Real.cos_pos_of_mem_Ioo ⟨hβ_lo, hβω.trans hω_hi⟩
  have hcosω := Real.cos_pos_of_mem_Ioo ⟨hβ_lo.trans hβω, hω_hi⟩
  have hωβ : ω - β < π := by linarith
  have h0m := (mem_closedSector_iff_areaForm (sub_pos.mpr hβω) hωβ).mp hmem₀
  have h1m := (mem_closedSector_iff_areaForm (sub_pos.mpr hβω) hωβ).mp hmem₁
  rw [add_sub_cancel] at h0m h1m
  have hs₁_pos := hs₂_pos.trans hs_lt
  have haω := areaForm_ray_diff_slopeLine K C hcosω.ne'
    (sin_ne_zero_of_raySlopeLineParam_pos hs₁_pos) rfl (t₁ := raySlopeLineParam C K β θ)
  have haβ := areaForm_ray_diff_slopeLine K C hcosβ.ne'
    (sin_ne_zero_of_raySlopeLineParam_pos hs₂_pos) rfl (t₁ := raySlopeLineParam C K ω θ)
  have h0m2 := h0m.2; rw [stdPlaneOrientation.areaForm_swap] at h0m2
  have hsinω : 0 < Real.sin (θ - ω) :=
    lt_of_le_of_ne (by nlinarith [h0m2, haω]) (sin_ne_zero_of_raySlopeLineParam_pos hs₁_pos).symm
  have hsinβ : 0 < Real.sin (θ - β) :=
    lt_of_le_of_ne (by nlinarith [h1m.1, haβ]) (sin_ne_zero_of_raySlopeLineParam_pos hs₂_pos).symm
  rw [closedSector_eq_twoLineStrip K hβω hωβ]
  exact twoLineStrip_interArea_below hcosβ hcosω hφ0 hφπ
    ((offset_sign_of_sin_sign hcosβ hs₂_pos).1 hsinβ)
    ((offset_sign_of_sin_sign hcosω hs₁_pos).1 hsinω) hs₂_pos hs_lt hs₂'_pos hs_lt'

/-- Offset-based form of `repaired_quad_interArea_below` when `0 < Δ₂` and `0 < Δ₁`. -/
theorem repaired_quad_interArea_below_of_offsets (K C : EuclideanSpace ℝ (Fin 2)) {β ω θ φ : ℝ}
    (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ₂ : 0 < verticalOffset C K β) (hΔ₁ : 0 < verticalOffset C K ω)
    (hs₂_pos : 0 < raySlopeLineParam C K β θ)
    (hs_lt : raySlopeLineParam C K β θ < raySlopeLineParam C K ω θ)
    (hs₂'_pos : 0 < raySlopeLineParam C K β (θ + φ))
    (hs_lt' : raySlopeLineParam C K β (θ + φ) < raySlopeLineParam C K ω (θ + φ)) :
    interArea (closedSector K β (ω - β)) C θ φ =
      (verticalOffset C K ω ^ 2 * Real.sin φ * Real.cos ω ^ 2) /
          (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        (verticalOffset C K β ^ 2 * Real.sin φ * Real.cos β ^ 2) /
          (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by
  have hcosβ := Real.cos_pos_of_mem_Ioo ⟨hβ_lo, hβω.trans hω_hi⟩
  have hcosω := Real.cos_pos_of_mem_Ioo ⟨hβ_lo.trans hβω, hω_hi⟩
  rw [closedSector_eq_twoLineStrip K hβω (by linarith)]
  exact twoLineStrip_interArea_below hcosβ hcosω hφ0 hφπ hΔ₂ hΔ₁ hs₂_pos hs_lt hs₂'_pos hs_lt'

/-- **Repaired two-sector quadrilateral area (`lemma:General_Case2`, above case)**:
symmetric case where both rays cross `slopeLine K ω` strictly before `slopeLine K β`. -/
theorem repaired_quad_interArea_above (K C : EuclideanSpace ℝ (Fin 2)) {β ω θ φ : ℝ}
    (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hs₁_pos : 0 < raySlopeLineParam C K ω θ)
    (hs_lt : raySlopeLineParam C K ω θ < raySlopeLineParam C K β θ)
    (hs₁'_pos : 0 < raySlopeLineParam C K ω (θ + φ))
    (hs_lt' : raySlopeLineParam C K ω (θ + φ) < raySlopeLineParam C K β (θ + φ))
    (hmem₀ : C + raySlopeLineParam C K ω θ • unitDir θ ∈ closedSector K β (ω - β))
    (hmem₁ : C + raySlopeLineParam C K β θ • unitDir θ ∈ closedSector K β (ω - β)) :
    interArea (closedSector K β (ω - β)) C θ φ =
      -((verticalOffset C K ω ^ 2 * Real.sin φ * Real.cos ω ^ 2) /
          (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        (verticalOffset C K β ^ 2 * Real.sin φ * Real.cos β ^ 2) /
          (2 * Real.sin (θ + φ - β) * Real.sin (θ - β))) := by
  have hcosβ := Real.cos_pos_of_mem_Ioo ⟨hβ_lo, hβω.trans hω_hi⟩
  have hcosω := Real.cos_pos_of_mem_Ioo ⟨hβ_lo.trans hβω, hω_hi⟩
  have hωβ : ω - β < π := by linarith
  have h0m := (mem_closedSector_iff_areaForm (sub_pos.mpr hβω) hωβ).mp hmem₀
  have h1m := (mem_closedSector_iff_areaForm (sub_pos.mpr hβω) hωβ).mp hmem₁
  rw [add_sub_cancel] at h0m h1m
  have hs₂_pos := hs₁_pos.trans hs_lt
  have haβ := areaForm_ray_diff_slopeLine K C hcosβ.ne'
    (sin_ne_zero_of_raySlopeLineParam_pos hs₂_pos) rfl (t₁ := raySlopeLineParam C K ω θ)
  have haω := areaForm_ray_diff_slopeLine K C hcosω.ne'
    (sin_ne_zero_of_raySlopeLineParam_pos hs₁_pos) rfl (t₁ := raySlopeLineParam C K β θ)
  have h1m2 := h1m.2; rw [stdPlaneOrientation.areaForm_swap] at h1m2
  have hsinβ : Real.sin (θ - β) < 0 :=
    lt_of_le_of_ne (by nlinarith [h0m.1, haβ]) (sin_ne_zero_of_raySlopeLineParam_pos hs₂_pos)
  have hsinω : Real.sin (θ - ω) < 0 :=
    lt_of_le_of_ne (by nlinarith [h1m2, haω]) (sin_ne_zero_of_raySlopeLineParam_pos hs₁_pos)
  rw [closedSector_eq_twoLineStrip K hβω hωβ]
  exact twoLineStrip_interArea_above hcosβ hcosω hφ0 hφπ
    ((offset_sign_of_sin_sign hcosβ hs₂_pos).2 hsinβ)
    ((offset_sign_of_sin_sign hcosω hs₁_pos).2 hsinω) hs₁_pos hs_lt hs₁'_pos hs_lt'

/-- Packaged `theor:Analytical_Area` version (below case) with `θ_K = β`, `φ_K = ω - β`. -/
theorem repaired_analytical_area_below (K C : EuclideanSpace ℝ (Fin 2)) {θ_K φ_K θ φ : ℝ}
    (hθK_lo : -(π / 2) < θ_K) (hφK_pos : 0 < φ_K) (hsum_hi : θ_K + φ_K < π / 2)
    (hφ0 : 0 < φ) (hφπ : φ < π) (hs₂_pos : 0 < raySlopeLineParam C K θ_K θ)
    (hs_lt : raySlopeLineParam C K θ_K θ < raySlopeLineParam C K (θ_K + φ_K) θ)
    (hs₂'_pos : 0 < raySlopeLineParam C K θ_K (θ + φ))
    (hs_lt' : raySlopeLineParam C K θ_K (θ + φ) < raySlopeLineParam C K (θ_K + φ_K) (θ + φ))
    (hmem₀ : C + raySlopeLineParam C K θ_K θ • unitDir θ ∈ closedSector K θ_K φ_K)
    (hmem₁ : C + raySlopeLineParam C K (θ_K + φ_K) θ • unitDir θ ∈ closedSector K θ_K φ_K) :
    interArea (closedSector K θ_K φ_K) C θ φ =
      (verticalOffset C K (θ_K + φ_K) ^ 2 * Real.sin φ * Real.cos (θ_K + φ_K) ^ 2) /
          (2 * Real.sin (θ + φ - θ_K - φ_K) * Real.sin (θ - θ_K - φ_K)) -
        (verticalOffset C K θ_K ^ 2 * Real.sin φ * Real.cos θ_K ^ 2) /
          (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) := by
  have harea := repaired_quad_interArea_below K C hθK_lo (by linarith) hsum_hi hφ0 hφπ
    hs₂_pos hs_lt hs₂'_pos hs_lt' (by simpa [add_sub_cancel_left] using hmem₀)
    (by simpa [add_sub_cancel_left] using hmem₁)
  rw [add_sub_cancel_left] at harea
  rw [harea, show θ + φ - θ_K - φ_K = θ + φ - (θ_K + φ_K) by ring,
    show θ - θ_K - φ_K = θ - (θ_K + φ_K) by ring]

/-- Packaged `theor:Analytical_Area` version (above case) with `θ_K = β`, `φ_K = ω - β`. -/
theorem repaired_analytical_area_above (K C : EuclideanSpace ℝ (Fin 2)) {θ_K φ_K θ φ : ℝ}
    (hθK_lo : -(π / 2) < θ_K) (hφK_pos : 0 < φ_K) (hsum_hi : θ_K + φ_K < π / 2)
    (hφ0 : 0 < φ) (hφπ : φ < π) (hs₁_pos : 0 < raySlopeLineParam C K (θ_K + φ_K) θ)
    (hs_lt : raySlopeLineParam C K (θ_K + φ_K) θ < raySlopeLineParam C K θ_K θ)
    (hs₁'_pos : 0 < raySlopeLineParam C K (θ_K + φ_K) (θ + φ))
    (hs_lt' : raySlopeLineParam C K (θ_K + φ_K) (θ + φ) < raySlopeLineParam C K θ_K (θ + φ))
    (hmem₀ : C + raySlopeLineParam C K (θ_K + φ_K) θ • unitDir θ ∈ closedSector K θ_K φ_K)
    (hmem₁ : C + raySlopeLineParam C K θ_K θ • unitDir θ ∈ closedSector K θ_K φ_K) :
    interArea (closedSector K θ_K φ_K) C θ φ =
      -((verticalOffset C K (θ_K + φ_K) ^ 2 * Real.sin φ * Real.cos (θ_K + φ_K) ^ 2) /
          (2 * Real.sin (θ + φ - θ_K - φ_K) * Real.sin (θ - θ_K - φ_K)) -
        (verticalOffset C K θ_K ^ 2 * Real.sin φ * Real.cos θ_K ^ 2) /
          (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K))) := by
  have harea := repaired_quad_interArea_above K C hθK_lo (by linarith) hsum_hi hφ0 hφπ
    hs₁_pos hs_lt hs₁'_pos hs_lt' (by simpa [add_sub_cancel_left] using hmem₀)
    (by simpa [add_sub_cancel_left] using hmem₁)
  rw [add_sub_cancel_left] at harea
  rw [harea, show θ + φ - θ_K - φ_K = θ + φ - (θ_K + φ_K) by ring,
    show θ - θ_K - φ_K = θ - (θ_K + φ_K) by ring]

end RepairedTwoSectorArea

/-! ### Section 2: Disproofs (`lemma:General_Case2`, `theor:Analytical_Area`, `eq:Parallel`) -/

section DisproofsAndParallelStrip

/-- Verbatim formula of literal `lemma:General_Case2` (`archive.tex:1787, 1809-1812`). -/
noncomputable def paperLemma7Formula (C B D : EuclideanSpace ℝ (Fin 2))
    (x_k β ω θ φ : ℝ) : ℝ :=
  let d₁ := ((C 0 - x_k) / |C 0 - x_k|) * (Real.tan ω * (C 0 - D 0) + D 1 - C 1) ^ 2
  let d₂ := ((x_k - C 0) / |x_k - C 0|) * (Real.tan β * (C 0 - B 0) + B 1 - C 1) ^ 2
  (d₁ * Real.sin φ * Real.cos ω ^ 2) / (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) +
    (d₂ * Real.sin φ * Real.cos β ^ 2) / (2 * Real.sin (θ + φ - β) * Real.sin (θ - β))

/-- Definitional unfolding of `paperLemma7Formula`. -/
theorem paperLemma7Formula_def (C B D : EuclideanSpace ℝ (Fin 2)) (x_k β ω θ φ : ℝ) :
    paperLemma7Formula C B D x_k β ω θ φ =
      ((((C 0 - x_k) / |C 0 - x_k|) * (Real.tan ω * (C 0 - D 0) + D 1 - C 1) ^ 2) *
          Real.sin φ * Real.cos ω ^ 2) /
        (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) +
      ((((x_k - C 0) / |x_k - C 0|) * (Real.tan β * (C 0 - B 0) + B 1 - C 1) ^ 2) *
          Real.sin φ * Real.cos β ^ 2) /
        (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by rfl

/-- Evaluation of `paperLemma7Formula`. -/
@[simp, grind =] theorem paperLemma7Formula_apply (C B D : EuclideanSpace ℝ (Fin 2))
    (x_k β ω θ φ : ℝ) :
    paperLemma7Formula C B D x_k β ω θ φ =
      ((((C 0 - x_k) / |C 0 - x_k|) * (Real.tan ω * (C 0 - D 0) + D 1 - C 1) ^ 2) *
          Real.sin φ * Real.cos ω ^ 2) /
        (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) +
      ((((x_k - C 0) / |x_k - C 0|) * (Real.tan β * (C 0 - B 0) + B 1 - C 1) ^ 2) *
          Real.sin φ * Real.cos β ^ 2) /
        (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by rfl

private lemma trig_area_term_eq_tan {θ φ α : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hcosθφ : Real.cos (θ + φ) ≠ 0) (hcosα : Real.cos α ≠ 0) :
    (Real.sin φ * Real.cos α ^ 2) / (2 * Real.sin (θ + φ - α) * Real.sin (θ - α)) =
      (Real.tan (θ + φ) - Real.tan θ) /
        (2 * (Real.tan (θ + φ) - Real.tan α) * (Real.tan θ - Real.tan α)) := by
  have htanφ : Real.tan (θ + φ) - Real.tan θ = Real.sin φ / (Real.cos (θ + φ) * Real.cos θ) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    have hsinφ : Real.sin φ = Real.sin (θ + φ) * Real.cos θ - Real.cos (θ + φ) * Real.sin θ := by
      simpa [add_sub_cancel_left] using Real.sin_sub (θ + φ) θ
    rw [hsinφ]; field_simp [hcosθ, hcosθφ]
  have htan1 : Real.tan (θ + φ) - Real.tan α =
      Real.sin (θ + φ - α) / (Real.cos (θ + φ) * Real.cos α) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [hcosθφ, hcosα]
  have htan2 : Real.tan θ - Real.tan α = Real.sin (θ - α) / (Real.cos θ * Real.cos α) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp [hcosθ, hcosα]
  rw [htanφ, htan1, htan2]
  rcases eq_or_ne (Real.sin (θ + φ - α)) 0 with hs1 | hs1 <;>
    rcases eq_or_ne (Real.sin (θ - α)) 0 with hs2 | hs2 <;>
    first | simp [hs1] | simp [hs2] | field_simp [hcosθ, hcosθφ, hcosα, hs1, hs2]

private lemma trig_area_term_of_tan {θ φ α tθ tθφ tα : ℝ}
    (hcosθ : Real.cos θ ≠ 0) (hcosθφ : Real.cos (θ + φ) ≠ 0) (hcosα : Real.cos α ≠ 0)
    (htθ : Real.tan θ = tθ) (htθφ : Real.tan (θ + φ) = tθφ) (htα : Real.tan α = tα) :
    (Real.sin φ * Real.cos α ^ 2) / (2 * Real.sin (θ + φ - α) * Real.sin (θ - α)) =
      (tθφ - tθ) / (2 * (tθφ - tα) * (tθ - tα)) := by
  rw [trig_area_term_eq_tan hcosθ hcosθφ hcosα, htθ, htθφ, htα]

private lemma mul_trig_term_div (k a b c d : ℝ) :
    (k * a * b) / (2 * c * d) = k * ((a * b) / (2 * c * d)) := by ring

/-- Concrete witness refuting literal `lemma:General_Case2` (`archive.tex:1777-1813`). -/
theorem lemmaGeneralCase2_false_witness :
    let K : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[4, 1]
    let β : ℝ := Real.arctan (1 / 4)
    let ω : ℝ := π / 4
    let C : EuclideanSpace ℝ (Fin 2) := !₂[2, 3]
    let θ : ℝ := Real.arctan (6 / 5)
    let φ : ℝ := Real.arctan (4 / 3) - Real.arctan (6 / 5)
    0 < β ∧ β < ω ∧ ω < π / 2 ∧
      slopeLine D ω ∩ slopeLine B β = {K} ∧
      C ∉ closedSector K β (ω - β) ∧ K 0 < C 0 ∧
      0 < φ ∧ φ < π ∧
      ω < θ ∧ θ + φ < Real.arctan ((C 1 - K 1) / (C 0 - K 0)) ∧
      closedSector C θ φ ∩ closedSector K β (ω - β) = ∅ ∧
      slopeLine D ω ∩ closedSector C θ φ = ∅ ∧
      interArea (closedSector K β (ω - β)) C θ φ = 0 ∧
      paperLemma7Formula C B D (K 0) β ω θ φ = 147 / 247 ∧
      paperLemma7Formula C B D (K 0) β ω θ φ ≠ 0 := by
  dsimp only
  have hβ0 : 0 < Real.arctan (1 / 4) := Real.arctan_pos.mpr (by norm_num)
  have hβω : Real.arctan (1 / 4) < π / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hω_hi : π / 4 < π / 2 := by linarith [Real.pi_pos]
  have hω_tan : Real.tan (π / 4) = 1 := by simp
  have hβ_tan : Real.tan (Real.arctan (1 / 4)) = 1 / 4 := Real.tan_arctan _
  have hcosω : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω_hi⟩
  have hcosβ : 0 < Real.cos (Real.arctan (1 / 4)) := Real.cos_arctan_pos _
  have hcosθ : 0 < Real.cos (Real.arctan (6 / 5)) := Real.cos_arctan_pos _
  have hθφ_eq : Real.arctan (6 / 5) + (Real.arctan (4 / 3) - Real.arctan (6 / 5)) =
      Real.arctan (4 / 3) := by ring
  have hcosθφ :
      0 < Real.cos (Real.arctan (6 / 5) + (Real.arctan (4 / 3) - Real.arctan (6 / 5))) := by
    rw [hθφ_eq]; exact Real.cos_arctan_pos _
  have hωθ : π / 4 < Real.arctan (6 / 5) := by
    rw [← Real.arctan_one]; exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hωθφ : π / 4 < Real.arctan (4 / 3) := by
    rw [← Real.arctan_one]; exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hθφ_lt : Real.arctan (6 / 5) + (Real.arctan (4 / 3) - Real.arctan (6 / 5)) <
      Real.arctan (((!₂[2, 3] : EuclideanSpace ℝ (Fin 2)) 1 -
          (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 1) /
        ((!₂[2, 3] : EuclideanSpace ℝ (Fin 2)) 0 -
          (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0)) := by
    rw [hθφ_eq]; exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hφ0 : 0 < Real.arctan (4 / 3) - Real.arctan (6 / 5) :=
    sub_pos.mpr (Real.arctan_lt_arctan_iff.mpr (by norm_num))
  have hφπ : Real.arctan (4 / 3) - Real.arctan (6 / 5) < π := by
    linarith [Real.arctan_lt_pi_div_two (4 / 3), Real.arctan_pos.mpr (by norm_num : (0:ℝ) < 6/5)]
  have hK_inter : slopeLine !₂[1, 1] (π / 4) ∩ slopeLine !₂[4, 1] (Real.arctan (1 / 4)) =
      {(!₂[0, 0] : EuclideanSpace ℝ (Fin 2))} := by
    ext x
    simp only [mem_inter_iff, mem_slopeLine_iff, mem_singleton_iff, hω_tan, hβ_tan,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    exact ⟨fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp <;> linarith,
      fun h ↦ by subst h; norm_num⟩
  have hvo : verticalOffset !₂[2, 3] !₂[0, 0] (π / 4) = -1 := by
    rw [verticalOffset_def, hω_tan]; norm_num
  have hneg_line : ∀ x ∈ closedSector !₂[2, 3] (Real.arctan (6 / 5))
        (Real.arctan (4 / 3) - Real.arctan (6 / 5)),
      stdPlaneOrientation.areaForm (x - !₂[0, 0]) (unitDir (π / 4)) < 0 := by
    rintro x hx; rw [mem_closedSector_iff] at hx; rcases hx with ⟨a, b, ha, hb, h⟩
    rw [show x - !₂[0, 0] = (!₂[2, 3] - !₂[0, 0]) + (a • unitDir (Real.arctan (6 / 5)) +
        b • unitDir (Real.arctan (6 / 5) + (Real.arctan (4 / 3) - Real.arctan (6 / 5)))) by
        rw [← h]; module,
      map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      areaForm_sub_center_unitDir_eq_verticalOffset (π / 4) hcosω.ne', hvo,
      stdPlaneOrientation.areaForm_swap (unitDir (Real.arctan (6 / 5))),
      stdPlaneOrientation.areaForm_swap (unitDir (Real.arctan (6 / 5) + _)),
      areaForm_unitDir_unitDir, areaForm_unitDir_unitDir, hθφ_eq]
    have hs1 : 0 < Real.sin (Real.arctan (6 / 5) - π / 4) := Real.sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr hωθ) (by linarith [Real.arctan_lt_pi_div_two (6 / 5), Real.pi_pos])
    have hs2 : 0 < Real.sin (Real.arctan (4 / 3) - π / 4) := Real.sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr hωθφ) (by linarith [Real.arctan_lt_pi_div_two (4 / 3), Real.pi_pos])
    linarith [mul_nonneg ha hs1.le, mul_nonneg hb hs2.le]
  have hC_not :
      !₂[2, 3] ∉ closedSector !₂[0, 0] (Real.arctan (1 / 4)) (π / 4 - Real.arctan (1 / 4)) := by
    intro hmem
    rw [mem_closedSector_iff_areaForm (sub_pos.mpr hβω) (by linarith), add_sub_cancel,
      areaForm_sub_center_unitDir_eq_verticalOffset (π / 4) hcosω.ne', hvo] at hmem
    linarith [hmem.2]
  have hempty_sec :
      closedSector !₂[2, 3] (Real.arctan (6 / 5)) (Real.arctan (4 / 3) - Real.arctan (6 / 5)) ∩
        closedSector !₂[0, 0] (Real.arctan (1 / 4)) (π / 4 - Real.arctan (1 / 4)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro x ⟨hx1, hx2⟩
    rw [mem_closedSector_iff_areaForm (sub_pos.mpr hβω) (by linarith), add_sub_cancel] at hx2
    exact (hneg_line x hx1).not_ge hx2.2
  have hempty_line : slopeLine !₂[1, 1] (π / 4) ∩ closedSector !₂[2, 3] (Real.arctan (6 / 5))
      (Real.arctan (4 / 3) - Real.arctan (6 / 5)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro x ⟨hx_line, hx_sec⟩
    have hx_neg := hneg_line x hx_sec
    have hD : stdPlaneOrientation.areaForm (!₂[1, 1] - !₂[0, 0]) (unitDir (π / 4)) = 0 := by
      rw [areaForm_sub_center_unitDir_eq_verticalOffset (π / 4) hcosω.ne', verticalOffset_def,
        hω_tan]; norm_num
    have hx0 : stdPlaneOrientation.areaForm (x - !₂[1, 1]) (unitDir (π / 4)) = 0 := by
      rw [stdPlaneOrientation.areaForm_swap, neg_eq_zero]
      exact (mem_slopeLine_iff_areaForm hcosω.ne').mp hx_line
    rw [show x - !₂[0, 0] = (x - !₂[1, 1]) + (!₂[1, 1] - !₂[0, 0]) by module, map_add,
      LinearMap.add_apply, hx0, hD, add_zero] at hx_neg
    exact lt_irrefl 0 hx_neg
  have harea0 :
      interArea (closedSector !₂[0, 0] (Real.arctan (1 / 4)) (π / 4 - Real.arctan (1 / 4)))
        !₂[2, 3] (Real.arctan (6 / 5)) (Real.arctan (4 / 3) - Real.arctan (6 / 5)) = 0 := by
    rw [interArea_eq_measureReal_closedSector _ _ hφ0 hφπ, inter_comm, hempty_sec,
      measureReal_empty]
  have hform : paperLemma7Formula !₂[2, 3] !₂[4, 1] !₂[1, 1]
      ((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0) (Real.arctan (1 / 4)) (π / 4)
      (Real.arctan (6 / 5)) (Real.arctan (4 / 3) - Real.arctan (6 / 5)) = 147 / 247 := by
    have ht1 := trig_area_term_of_tan hcosθ.ne' hcosθφ.ne' hcosω.ne'
      (Real.tan_arctan _) (by rw [hθφ_eq, Real.tan_arctan]) hω_tan
    have ht2 := trig_area_term_of_tan hcosθ.ne' hcosθφ.ne' hcosβ.ne'
      (Real.tan_arctan _) (by rw [hθφ_eq, Real.tan_arctan]) hβ_tan
    rw [paperLemma7Formula_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [mul_trig_term_div, mul_trig_term_div, ht1, ht2, hω_tan, hβ_tan]; norm_num
  refine ⟨hβ0, hβω, hω_hi, hK_inter, hC_not, by simp, hφ0, hφπ, hωθ, hθφ_lt,
    hempty_sec, hempty_line, harea0, hform, by rw [hform]; norm_num⟩

/-- Universal negation refuting literal `lemma:General_Case2` (`archive.tex:1777-1813`). -/
theorem lemmaGeneralCase2_false :
    ¬ (∀ (B D K C : EuclideanSpace ℝ (Fin 2)) (β ω θ φ : ℝ),
      0 < β → β < ω → ω < π / 2 →
      slopeLine D ω ∩ slopeLine B β = {K} →
      C ∉ closedSector K β (ω - β) →
      K 0 < C 0 →
      0 < φ → φ < π →
      ω < θ → θ + φ < Real.arctan ((C 1 - K 1) / (C 0 - K 0)) →
      interArea (closedSector K β (ω - β)) C θ φ =
        paperLemma7Formula C B D (K 0) β ω θ φ) := by
  intro h
  obtain ⟨hβ0, hβω, hω_hi, hK_inter, hC_not, hKC, hφ0, hφπ, hωθ, hθφ_lt,
    _, _, harea0, _, hne⟩ := lemmaGeneralCase2_false_witness
  have heq := h !₂[4, 1] !₂[1, 1] !₂[0, 0] !₂[2, 3] (Real.arctan (1 / 4)) (π / 4)
    (Real.arctan (6 / 5)) (Real.arctan (4 / 3) - Real.arctan (6 / 5))
    hβ0 hβω hω_hi hK_inter hC_not hKC hφ0 hφπ hωθ hθφ_lt
  rw [harea0] at heq; exact hne heq.symm

/-- Verbatim formula of literal `theor:Analytical_Area` (`archive.tex:468, 478-479`). -/
noncomputable def paperThm1Formula (C K : EuclideanSpace ℝ (Fin 2)) (θ_K φ_K θ φ : ℝ) : ℝ :=
  let s₁ := if 0 ≤ C 0 - K 0 then (1 : ℝ) else -1
  let s₂ := if 0 ≤ K 0 - C 0 then (1 : ℝ) else -1
  let d₁ := s₁ * verticalOffset C K θ_K ^ 2
  let d₂ := s₂ * verticalOffset C K (θ_K + φ_K) ^ 2
  (d₁ * Real.sin φ * Real.cos (θ_K + φ_K) ^ 2) /
      (2 * Real.sin (θ + φ - θ_K - φ_K) * Real.sin (θ - θ_K - φ_K)) -
    (d₂ * Real.sin φ * Real.cos θ_K ^ 2) /
      (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K))

/-- Definitional unfolding of `paperThm1Formula`. -/
theorem paperThm1Formula_def (C K : EuclideanSpace ℝ (Fin 2)) (θ_K φ_K θ φ : ℝ) :
    paperThm1Formula C K θ_K φ_K θ φ =
      (((if 0 ≤ C 0 - K 0 then (1 : ℝ) else -1) * verticalOffset C K θ_K ^ 2) *
          Real.sin φ * Real.cos (θ_K + φ_K) ^ 2) /
        (2 * Real.sin (θ + φ - θ_K - φ_K) * Real.sin (θ - θ_K - φ_K)) -
      (((if 0 ≤ K 0 - C 0 then (1 : ℝ) else -1) * verticalOffset C K (θ_K + φ_K) ^ 2) *
          Real.sin φ * Real.cos θ_K ^ 2) /
        (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) := by rfl

/-- Evaluation of `paperThm1Formula`. -/
@[simp, grind =] theorem paperThm1Formula_apply (C K : EuclideanSpace ℝ (Fin 2))
    (θ_K φ_K θ φ : ℝ) :
    paperThm1Formula C K θ_K φ_K θ φ =
      (((if 0 ≤ C 0 - K 0 then (1 : ℝ) else -1) * verticalOffset C K θ_K ^ 2) *
          Real.sin φ * Real.cos (θ_K + φ_K) ^ 2) /
        (2 * Real.sin (θ + φ - θ_K - φ_K) * Real.sin (θ - θ_K - φ_K)) -
      (((if 0 ≤ K 0 - C 0 then (1 : ℝ) else -1) * verticalOffset C K (θ_K + φ_K) ^ 2) *
          Real.sin φ * Real.cos θ_K ^ 2) /
        (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) := by rfl

/-- Concrete witness refuting literal `theor:Analytical_Area` (`archive.tex:463-479`). -/
theorem theorAnalyticalArea_false_witness :
    let K : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let θ_K : ℝ := 0
    let φ_K : ℝ := π / 4
    let C : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    let θ : ℝ := Real.arctan 2
    let φ : ℝ := Real.arctan 3 - Real.arctan 2
    let d₁_unswapped : ℝ :=
      (if 0 ≤ C 0 - K 0 then (1 : ℝ) else -1) * verticalOffset C K (θ_K + φ_K) ^ 2
    let d₂_unswapped : ℝ :=
      (if 0 ≤ K 0 - C 0 then (1 : ℝ) else -1) * verticalOffset C K θ_K ^ 2
    let unswappedVal : ℝ :=
      (d₁_unswapped * Real.sin φ * Real.cos (θ_K + φ_K) ^ 2) /
          (2 * Real.sin (θ + φ - θ_K - φ_K) * Real.sin (θ - θ_K - φ_K)) -
        (d₂_unswapped * Real.sin φ * Real.cos θ_K ^ 2) /
          (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K))
    θ_K ∈ Ioo (-(π / 2)) (π / 2) ∧
      φ_K ∈ Ioo (-(π / 2)) (π / 2) ∧
      C ∉ closedSector K θ_K φ_K ∧ θ ∈ Icc 0 (2 * π) ∧
      0 < φ ∧ φ < π ∧ C 0 ≠ K 0 ∧
      Bornology.IsBounded (closedSector C θ φ ∩ closedSector K θ_K φ_K) ∧
      interArea (closedSector K θ_K φ_K) C θ φ = 13 / 6 ∧
      paperThm1Formula C K θ_K φ_K θ φ = 1 ∧
      paperThm1Formula C K θ_K φ_K θ φ ≠ interArea (closedSector K θ_K φ_K) C θ φ ∧
      unswappedVal = 7 / 3 ∧
      unswappedVal ≠ interArea (closedSector K θ_K φ_K) C θ φ := by
  dsimp only
  have hθK_mem : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hφK_pos : 0 < π / 4 := by linarith [Real.pi_pos]
  have hφK_mem : π / 4 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ_mem : Real.arctan 2 ∈ Icc 0 (2 * π) :=
    ⟨(Real.arctan_pos.mpr (by norm_num)).le,
      (Real.arctan_lt_pi_div_two 2).le.trans (by linarith [Real.pi_pos])⟩
  have hφ0 : 0 < Real.arctan 3 - Real.arctan 2 :=
    sub_pos.mpr (Real.arctan_lt_arctan_iff.mpr (by norm_num))
  have hφπ : Real.arctan 3 - Real.arctan 2 < π := by
    linarith [Real.arctan_lt_pi_div_two 3,
      Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 2), Real.pi_pos]
  have hθφ_eq : Real.arctan 2 + (Real.arctan 3 - Real.arctan 2) = Real.arctan 3 := by ring
  have hcosβ : (0 : ℝ) < Real.cos 0 := by norm_num
  have hcosω : 0 < Real.cos (π / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosθ : 0 < Real.cos (Real.arctan 2) := Real.cos_arctan_pos _
  have hcosθφ : 0 < Real.cos (Real.arctan 3) := Real.cos_arctan_pos _
  have hvoβ : verticalOffset !₂[2, -1] !₂[0, 0] 0 = 1 := by rw [verticalOffset_def]; norm_num
  have hvoω : verticalOffset !₂[2, -1] !₂[0, 0] (π / 4) = 3 := by
    rw [verticalOffset_def, Real.tan_pi_div_four]; norm_num
  have hray_pos : ∀ {γ : ℝ}, 0 < Real.cos γ → 0 < Real.tan γ →
      0 < raySlopeLineParam !₂[2, -1] !₂[0, 0] 0 γ := fun hcos htan ↦ by
    rw [raySlopeLineParam_eq_tan _ _ hcosβ.ne' hcos.ne', hvoβ, Real.tan_zero, sub_zero]
    positivity
  have hray_lt : ∀ {γ : ℝ}, 0 < Real.cos γ → 2 ≤ Real.tan γ →
      raySlopeLineParam !₂[2, -1] !₂[0, 0] 0 γ <
        raySlopeLineParam !₂[2, -1] !₂[0, 0] (0 + π / 4) γ := fun hcos htan ↦ by
    rw [zero_add, raySlopeLineParam_eq_tan _ _ hcosβ.ne' hcos.ne',
      raySlopeLineParam_eq_tan _ _ hcosω.ne' hcos.ne', hvoβ, hvoω, Real.tan_zero,
      Real.tan_pi_div_four, sub_zero,
      div_lt_div_iff₀ (mul_pos hcos (by linarith)) (mul_pos hcos (by linarith))]
    nlinarith
  have hs₂_pos := hray_pos hcosθ (by simp)
  have hs_lt := hray_lt hcosθ (by simp)
  have hs₂'_pos : 0 < raySlopeLineParam !₂[2, -1] !₂[0, 0] 0
      (Real.arctan 2 + (Real.arctan 3 - Real.arctan 2)) := by
    rw [hθφ_eq]; exact hray_pos hcosθφ (by simp)
  have hs_lt' : raySlopeLineParam !₂[2, -1] !₂[0, 0] 0
        (Real.arctan 2 + (Real.arctan 3 - Real.arctan 2)) <
      raySlopeLineParam !₂[2, -1] !₂[0, 0] (0 + π / 4)
        (Real.arctan 2 + (Real.arctan 3 - Real.arctan 2)) := by
    rw [hθφ_eq]; exact hray_lt hcosθφ (by norm_num [Real.tan_arctan])
  have hC_not : !₂[2, -1] ∉ closedSector !₂[0, 0] 0 (π / 4) := by
    intro hmem
    rw [mem_closedSector_iff_areaForm hφK_pos (by linarith [Real.pi_pos]),
      areaForm_unitDir_sub_center_eq_verticalOffset 0 hcosβ.ne', hvoβ] at hmem
    linarith [hmem.1]
  have hbdd : Bornology.IsBounded
      (closedSector !₂[2, -1] (Real.arctan 2) (Real.arctan 3 - Real.arctan 2) ∩
        closedSector !₂[0, 0] 0 (π / 4)) := by
    have hhull := rayQuad_hull_eq_inter_twoLineStrip_below (B := !₂[0, 0]) (D := !₂[0, 0])
      (C := !₂[2, -1]) hcosβ (by rw [zero_add]; exact hcosω) hφ0 hφπ (by rw [hvoβ]; positivity)
      (by rw [zero_add, hvoω]; positivity) hs₂_pos hs_lt hs₂'_pos hs_lt'
    rw [← closedSector_eq_twoLineStrip !₂[0, 0] (by linarith : (0 : ℝ) < 0 + π / 4)
      (by linarith [Real.pi_pos])] at hhull
    simp only [sub_zero, zero_add] at hhull; rw [← hhull]; exact Polygon.isBounded_hull _
  have ht1_val : (Real.sin (Real.arctan 3 - Real.arctan 2) * Real.cos (π / 4) ^ 2) /
      (2 * Real.sin (Real.arctan 2 + (Real.arctan 3 - Real.arctan 2) - π / 4) *
        Real.sin (Real.arctan 2 - π / 4)) = 1 / 4 := by
    rw [trig_area_term_of_tan hcosθ.ne' (by rw [hθφ_eq]; exact hcosθφ.ne') hcosω.ne'
      (Real.tan_arctan _) (by rw [hθφ_eq, Real.tan_arctan]) Real.tan_pi_div_four]; norm_num
  have ht2_val : (Real.sin (Real.arctan 3 - Real.arctan 2) * Real.cos 0 ^ 2) /
      (2 * Real.sin (Real.arctan 2 + (Real.arctan 3 - Real.arctan 2)) *
        Real.sin (Real.arctan 2)) = 1 / 12 := by
    have h := trig_area_term_of_tan (θ := Real.arctan 2) (φ := Real.arctan 3 - Real.arctan 2)
      (α := 0) hcosθ.ne' (by rw [hθφ_eq]; exact hcosθφ.ne') hcosβ.ne' (Real.tan_arctan _)
      (by rw [hθφ_eq, Real.tan_arctan]) Real.tan_zero
    simp only [sub_zero] at h; rw [h]; norm_num
  have harea : interArea (closedSector !₂[0, 0] 0 (π / 4)) !₂[2, -1] (Real.arctan 2)
      (Real.arctan 3 - Real.arctan 2) = 13 / 6 := by
    have hraw := twoLineStrip_interArea_below (B := !₂[0, 0]) (D := !₂[0, 0]) (C := !₂[2, -1])
      hcosβ (by rw [zero_add]; exact hcosω) hφ0 hφπ (by rw [hvoβ]; positivity)
      (by rw [zero_add, hvoω]; positivity) hs₂_pos hs_lt hs₂'_pos hs_lt'
    rw [← closedSector_eq_twoLineStrip !₂[0, 0] (by linarith : (0 : ℝ) < 0 + π / 4)
      (by linarith [Real.pi_pos])] at hraw
    simp only [sub_zero, zero_add] at hraw
    rw [hraw, hvoω, hvoβ, mul_trig_term_div, mul_trig_term_div, ht1_val, ht2_val]; norm_num
  have hsgn1 : (if 0 ≤ (!₂[2, -1] : EuclideanSpace ℝ (Fin 2)) 0 -
      (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0 then (1 : ℝ) else -1) = 1 := by norm_num
  have hsgn2 : (if 0 ≤ (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0 -
      (!₂[2, -1] : EuclideanSpace ℝ (Fin 2)) 0 then (1 : ℝ) else -1) = -1 := by norm_num
  have hthm1 : paperThm1Formula !₂[2, -1] !₂[0, 0] 0 (π / 4) (Real.arctan 2)
      (Real.arctan 3 - Real.arctan 2) = 1 := by
    rw [paperThm1Formula_def, hsgn1, hsgn2]; simp only [zero_add, sub_zero]
    rw [hvoβ, hvoω, mul_trig_term_div, mul_trig_term_div, ht1_val, ht2_val]; norm_num
  have hunswapped :
      ((if 0 ≤ (!₂[2, -1] : EuclideanSpace ℝ (Fin 2)) 0 -
            (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0 then (1 : ℝ) else -1) *
          verticalOffset !₂[2, -1] !₂[0, 0] (0 + π / 4) ^ 2 *
          Real.sin (Real.arctan 3 - Real.arctan 2) * Real.cos (0 + π / 4) ^ 2) /
        (2 * Real.sin (Real.arctan 2 + (Real.arctan 3 - Real.arctan 2) - 0 - π / 4) *
          Real.sin (Real.arctan 2 - 0 - π / 4)) -
      ((if 0 ≤ (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0 -
            (!₂[2, -1] : EuclideanSpace ℝ (Fin 2)) 0 then (1 : ℝ) else -1) *
          verticalOffset !₂[2, -1] !₂[0, 0] 0 ^ 2 *
          Real.sin (Real.arctan 3 - Real.arctan 2) * Real.cos 0 ^ 2) /
        (2 * Real.sin (Real.arctan 2 + (Real.arctan 3 - Real.arctan 2) - 0) *
          Real.sin (Real.arctan 2 - 0)) = 7 / 3 := by
    rw [hsgn1, hsgn2]; simp only [zero_add, sub_zero]
    rw [hvoβ, hvoω, mul_trig_term_div, mul_trig_term_div, ht1_val, ht2_val]; norm_num
  refine ⟨hθK_mem, hφK_mem, hC_not, hθ_mem, hφ0, hφπ, by simp, hbdd, harea, hthm1,
    by rw [hthm1, harea]; norm_num, hunswapped, by rw [hunswapped, harea]; norm_num⟩

/-- Universal negation refuting literal `theor:Analytical_Area` (`archive.tex:463-479`). -/
theorem theorAnalyticalArea_false :
    ¬ (∀ (C K : EuclideanSpace ℝ (Fin 2)) (θ_K φ_K θ φ : ℝ),
      θ_K ∈ Ioo (-(π / 2)) (π / 2) →
      φ_K ∈ Ioo (-(π / 2)) (π / 2) →
      0 < φ_K →
      C ∉ closedSector K θ_K φ_K →
      θ ∈ Icc 0 (2 * π) →
      φ ∈ Ioo 0 π →
      C 0 ≠ K 0 →
      Bornology.IsBounded (closedSector C θ φ ∩ closedSector K θ_K φ_K) →
      interArea (closedSector K θ_K φ_K) C θ φ =
        paperThm1Formula C K θ_K φ_K θ φ) := by
  intro h
  obtain ⟨hθK, hφK, hC, hθ, hφ0, hφπ, hCK, hbdd, _, _, hne, _, _⟩ :=
    theorAnalyticalArea_false_witness
  have heq := h !₂[2, -1] !₂[0, 0] 0 (π / 4) (Real.arctan 2) (Real.arctan 3 - Real.arctan 2)
    hθK hφK (by linarith [Real.pi_pos]) hC hθ ⟨hφ0, hφπ⟩ hCK hbdd
  exact hne heq.symm

/-- Closed parallel strip bounded below by `slopeLine B θ_K` and above by `slopeLine D θ_K`. -/
noncomputable def parallelStrip (B D : EuclideanSpace ℝ (Fin 2)) (θ_K : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ stdPlaneOrientation.areaForm (unitDir θ_K) (x - B) ∧
    0 ≤ stdPlaneOrientation.areaForm (x - D) (unitDir θ_K)}

/-- Definitional unfolding of `parallelStrip`. -/
theorem parallelStrip_def (B D : EuclideanSpace ℝ (Fin 2)) (θ_K : ℝ) :
    parallelStrip B D θ_K =
      {x | 0 ≤ stdPlaneOrientation.areaForm (unitDir θ_K) (x - B) ∧
        0 ≤ stdPlaneOrientation.areaForm (x - D) (unitDir θ_K)} := by rfl

/-- Membership characterization for `parallelStrip`. -/
@[simp, grind =] theorem mem_parallelStrip_iff {B D x : EuclideanSpace ℝ (Fin 2)} {θ_K : ℝ} :
    x ∈ parallelStrip B D θ_K ↔
      0 ≤ stdPlaneOrientation.areaForm (unitDir θ_K) (x - B) ∧
        0 ≤ stdPlaneOrientation.areaForm (x - D) (unitDir θ_K) := by exact Iff.rfl

/-- **Repaired parallel strip corollary (`eq:Parallel`, below case)**:
when `θ_K ∈ (-π/2, π/2)`, `0 < φ < π`, `0 < Δ₂ < Δ₁`, `0 < sin(θ - θ_K)`,
`0 < sin(θ + φ - θ_K)`. -/
theorem repaired_parallel_strip_interArea (B D C : EuclideanSpace ℝ (Fin 2)) {θ_K θ φ : ℝ}
    (hθK_lo : -(π / 2) < θ_K) (hθK_hi : θ_K < π / 2) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ₂ : 0 < verticalOffset C B θ_K) (hΔ_lt : verticalOffset C B θ_K < verticalOffset C D θ_K)
    (hsin₀ : 0 < Real.sin (θ - θ_K)) (hsin₁ : 0 < Real.sin (θ + φ - θ_K)) :
    interArea (parallelStrip B D θ_K) C θ φ =
      ((verticalOffset C D θ_K ^ 2 - verticalOffset C B θ_K ^ 2) *
          Real.sin φ * Real.cos θ_K ^ 2) /
        (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨hθK_lo, hθK_hi⟩
  have hpos : ∀ {γ}, 0 < Real.sin (γ - θ_K) → 0 < raySlopeLineParam C B θ_K γ := fun h ↦ by
    rw [raySlopeLineParam_def]; exact div_pos (mul_pos hΔ₂ hcos) h
  have hlt : ∀ {γ}, 0 < Real.sin (γ - θ_K) →
      raySlopeLineParam C B θ_K γ < raySlopeLineParam C D θ_K γ := fun h ↦ by
    rw [raySlopeLineParam_def, raySlopeLineParam_def]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hΔ_lt hcos) h
  rw [show parallelStrip B D θ_K = twoLineStrip B D θ_K θ_K from rfl,
    twoLineStrip_interArea_below hcos hcos hφ0 hφπ hΔ₂ (hΔ₂.trans hΔ_lt)
      (hpos hsin₀) (hlt hsin₀) (hpos hsin₁) (hlt hsin₁)]
  ring

/-- **Repaired parallel strip corollary (`eq:Parallel`, above case)**:
when `C` lies above the strip (`Δ₂ < Δ₁ < 0`) and rays point downward into it. -/
theorem repaired_parallel_strip_interArea_above (B D C : EuclideanSpace ℝ (Fin 2)) {θ_K θ φ : ℝ}
    (hθK_lo : -(π / 2) < θ_K) (hθK_hi : θ_K < π / 2) (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ_lt : verticalOffset C B θ_K < verticalOffset C D θ_K) (hΔ₁ : verticalOffset C D θ_K < 0)
    (hsin₀ : Real.sin (θ - θ_K) < 0) (hsin₁ : Real.sin (θ + φ - θ_K) < 0) :
    interArea (parallelStrip B D θ_K) C θ φ =
      ((verticalOffset C B θ_K ^ 2 - verticalOffset C D θ_K ^ 2) *
          Real.sin φ * Real.cos θ_K ^ 2) /
        (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) := by
  have hcos := Real.cos_pos_of_mem_Ioo ⟨hθK_lo, hθK_hi⟩
  have hpos : ∀ {γ}, Real.sin (γ - θ_K) < 0 → 0 < raySlopeLineParam C D θ_K γ := fun h ↦ by
    rw [raySlopeLineParam_def]; exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hΔ₁ hcos) h
  have hlt : ∀ {γ}, Real.sin (γ - θ_K) < 0 →
      raySlopeLineParam C D θ_K γ < raySlopeLineParam C B θ_K γ := fun h ↦ by
    rw [raySlopeLineParam_def, raySlopeLineParam_def, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (mul_lt_mul_of_pos_right hΔ_lt hcos) (inv_lt_zero.mpr h)
  rw [show parallelStrip B D θ_K = twoLineStrip B D θ_K θ_K from rfl,
    twoLineStrip_interArea_above hcos hcos hφ0 hφπ (hΔ_lt.trans hΔ₁) hΔ₁
      (hpos hsin₀) (hlt hsin₀) (hpos hsin₁) (hlt hsin₁)]
  ring

/-- Disproof of literal `eq:Parallel` (`archive.tex:597-604`) on `1 ≤ y ≤ 2`. -/
theorem eqParallel_literal_signs_false :
    let B : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let θ_K : ℝ := 0
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let C' : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
    let θ : ℝ := π / 4
    let φ : ℝ := π / 4
    let strip := parallelStrip B D θ_K
    θ ∈ Ioo θ_K (π + θ_K - φ) ∧ φ ∈ Ioo 0 π ∧
      (slopeLine B θ_K ∩ openSector C θ φ).Nonempty ∧
      (slopeLine D θ_K ∩ openSector C θ φ).Nonempty ∧
      interArea strip C θ φ = 3 / 2 ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 →
        let d₁ := s * verticalOffset C B θ_K ^ 2
        let d₂ := (-s) * verticalOffset C D θ_K ^ 2
        ((d₁ - d₂) * Real.sin φ * Real.cos θ_K ^ 2) /
          (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) = s * (5 / 2) ∧
        ((d₁ - d₂) * Real.sin φ * Real.cos θ_K ^ 2) /
          (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) ≠ interArea strip C θ φ) ∧
      strip ∩ closedSector C' θ φ = ∅ ∧
      interArea strip C' θ φ = 0 ∧
      ((verticalOffset C' D θ_K ^ 2 - verticalOffset C' B θ_K ^ 2) *
          Real.sin φ * Real.cos θ_K ^ 2) /
        (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) = -(3 / 2) ∧
      ((verticalOffset C' D θ_K ^ 2 - verticalOffset C' B θ_K ^ 2) *
          Real.sin φ * Real.cos θ_K ^ 2) /
        (2 * Real.sin (θ + φ - θ_K) * Real.sin (θ - θ_K)) ≠ interArea strip C' θ φ := by
  dsimp only
  have hθ_mem : π / 4 ∈ Ioo (0 : ℝ) (π + 0 - π / 4) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hφ_mem : π / 4 ∈ Ioo (0 : ℝ) π :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hvoB : verticalOffset !₂[0, 0] !₂[0, 1] 0 = 1 := by rw [verticalOffset_def]; norm_num
  have hvoD : verticalOffset !₂[0, 0] !₂[0, 2] 0 = 2 := by rw [verticalOffset_def]; norm_num
  have hvoB' : verticalOffset !₂[0, 3] !₂[0, 1] 0 = -2 := by rw [verticalOffset_def]; norm_num
  have hvoD' : verticalOffset !₂[0, 3] !₂[0, 2] 0 = -1 := by rw [verticalOffset_def]; norm_num
  have hsin_pos : 0 < Real.sin (π / 4 - 0) := by
    rw [sub_zero, Real.sin_pi_div_four]; positivity
  have hsin_eq : Real.sin (π / 4 + π / 4 - 0) = 1 := by
    rw [sub_zero, show π / 4 + π / 4 = π / 2 by ring, Real.sin_pi_div_two]
  have hsin_ne : Real.sin (π / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hsqrt2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsec_mem : ∀ {x y : ℝ}, 0 < x → x < y →
      !₂[x, y] ∈ openSector !₂[0, 0] (π / 4) (π / 4) := fun hx hxy ↦ by
    rw [mem_openSector_iff_areaForm hφ_mem.1 hφ_mem.2]
    simp only [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one,
      Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [show π / 4 + π / 4 = π / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact ⟨by nlinarith, by linarith⟩
  have hB_open : (slopeLine !₂[0, 1] 0 ∩ openSector !₂[0, 0] (π / 4) (π / 4)).Nonempty :=
    ⟨!₂[1 / 2, 1], by simp [Real.tan_zero], hsec_mem (by norm_num) (by norm_num)⟩
  have hD_open : (slopeLine !₂[0, 2] 0 ∩ openSector !₂[0, 0] (π / 4) (π / 4)).Nonempty :=
    ⟨!₂[1, 2], by simp [Real.tan_zero], hsec_mem (by norm_num) (by norm_num)⟩
  have hareaC :
      interArea (parallelStrip !₂[0, 1] !₂[0, 2] 0) !₂[0, 0] (π / 4) (π / 4) = 3 / 2 := by
    rw [repaired_parallel_strip_interArea !₂[0, 1] !₂[0, 2] !₂[0, 0]
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hφ_mem.1 hφ_mem.2
      (by rw [hvoB]; norm_num) (by rw [hvoB, hvoD]; norm_num) hsin_pos
      (by rw [hsin_eq]; norm_num), hvoB, hvoD, hsin_eq, Real.cos_zero, sub_zero]
    field_simp [hsin_ne]; norm_num
  have hmiss : parallelStrip !₂[0, 1] !₂[0, 2] 0 ∩ closedSector !₂[0, 3] (π / 4) (π / 4) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro x ⟨hx_strip, hx_sec⟩
    rw [mem_parallelStrip_iff] at hx_strip; rw [mem_closedSector_iff] at hx_sec
    rcases hx_sec with ⟨a, b, ha, hb, hx⟩
    have h2 : x 1 ≤ 2 := by
      have hxD := hx_strip.2
      simp only [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one,
        Real.cos_zero, Real.sin_zero, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] at hxD
      linarith
    have hx1 : x 1 = 3 + a * Real.sin (π / 4) + b * Real.sin (π / 4 + π / 4) := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h1
      linarith
    rw [hx1, show π / 4 + π / 4 = π / 2 by ring, Real.sin_pi_div_two,
      Real.sin_pi_div_four] at h2
    nlinarith
  have hareaC' : interArea (parallelStrip !₂[0, 1] !₂[0, 2] 0) !₂[0, 3] (π / 4) (π / 4) = 0 := by
    rw [interArea_eq_measureReal_closedSector _ _ hφ_mem.1 hφ_mem.2, hmiss, measureReal_empty]
  refine ⟨hθ_mem, hφ_mem, hB_open, hD_open, hareaC, ?_, hmiss, hareaC', ?_, ?_⟩
  · intro s hs; rw [hvoB, hvoD, hsin_eq, Real.cos_zero, sub_zero]
    have hval : ((s * 1 ^ 2 - -s * 2 ^ 2) * Real.sin (π / 4) * 1 ^ 2) /
        (2 * 1 * Real.sin (π / 4)) = s * (5 / 2) := by field_simp [hsin_ne]; ring
    rw [hval, hareaC]; refine ⟨rfl, ?_⟩; rcases hs with rfl | rfl <;> norm_num
  · rw [hvoB', hvoD', hsin_eq, Real.cos_zero, sub_zero]; field_simp [hsin_ne]; norm_num
  · rw [hvoB', hvoD', hsin_eq, Real.cos_zero, sub_zero, hareaC']; field_simp [hsin_ne]; norm_num

end DisproofsAndParallelStrip

/-! ### Section 3: Determinant and Radical Rational Form (`proposition:difcil_Ath`) -/

section RadicalRationalForm

/-- The `5 × 5` block matrix of `eq:det_sin` (`archive.tex:2080-2090`). -/
noncomputable def trigBlockMatrix (θ φ ω : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i, j with
    | 0, 0 => Real.cos ω
    | 0, 1 => Real.cos θ
    | 0, 2 => Real.sin θ
    | 1, 0 => Real.sin ω
    | 1, 1 => Real.sin θ
    | 1, 2 => -Real.cos θ
    | 2, 1 => Real.sin φ
    | 2, 2 => Real.cos φ
    | 3, 3 => Real.sin θ
    | 3, 4 => Real.cos θ
    | 4, 3 => Real.sin ω
    | 4, 4 => Real.cos ω
    | _, _ => 0

/-- Definitional unfolding of `trigBlockMatrix`. -/
theorem trigBlockMatrix_def (θ φ ω : ℝ) :
    trigBlockMatrix θ φ ω =
      Matrix.of fun i j : Fin 5 ↦
        match i, j with
        | 0, 0 => Real.cos ω
        | 0, 1 => Real.cos θ
        | 0, 2 => Real.sin θ
        | 1, 0 => Real.sin ω
        | 1, 1 => Real.sin θ
        | 1, 2 => -Real.cos θ
        | 2, 1 => Real.sin φ
        | 2, 2 => Real.cos φ
        | 3, 3 => Real.sin θ
        | 3, 4 => Real.cos θ
        | 4, 3 => Real.sin ω
        | 4, 4 => Real.cos ω
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `trigBlockMatrix`. -/
@[simp, grind =] theorem trigBlockMatrix_apply (θ φ ω : ℝ) (i j : Fin 5) :
    trigBlockMatrix θ φ ω i j =
      match i, j with
      | 0, 0 => Real.cos ω
      | 0, 1 => Real.cos θ
      | 0, 2 => Real.sin θ
      | 1, 0 => Real.sin ω
      | 1, 1 => Real.sin θ
      | 1, 2 => -Real.cos θ
      | 2, 1 => Real.sin φ
      | 2, 2 => Real.cos φ
      | 3, 3 => Real.sin θ
      | 3, 4 => Real.cos θ
      | 4, 3 => Real.sin ω
      | 4, 4 => Real.cos ω
      | _, _ => 0 := by rfl

/-- **Equation `eq:det_sin` (`archive.tex:2078-2091`)**:
`(trigBlockMatrix θ φ ω).det = sin (θ + φ - ω) * sin (θ - ω)`. -/
theorem det_trigBlockMatrix (θ φ ω : ℝ) :
    (trigBlockMatrix θ φ ω).det = Real.sin (θ + φ - ω) * Real.sin (θ - ω) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ trigBlockMatrix θ φ ω (Fin.castAdd 2 i) (Fin.castAdd 2 j)
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ trigBlockMatrix θ φ ω (Fin.natAdd 3 i) (Fin.natAdd 3 j)
  have hre : Matrix.reindex (finSumFinEquiv (m := 3) (n := 2)).symm
      (finSumFinEquiv (m := 3) (n := 2)).symm (trigBlockMatrix θ φ ω) =
      Matrix.fromBlocks A 0 0 B := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      first | rfl | (fin_cases i <;> fin_cases j <;> rfl)
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 3) (n := 2)).symm (trigBlockMatrix θ φ ω),
    hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_three, Matrix.det_fin_two]
  change (Real.cos ω * Real.sin θ * Real.cos φ - Real.cos ω * -Real.cos θ * Real.sin φ -
      Real.cos θ * Real.sin ω * Real.cos φ + Real.cos θ * -Real.cos θ * 0 +
      Real.sin θ * Real.sin ω * Real.sin φ - Real.sin θ * Real.sin θ * 0) *
      (Real.sin θ * Real.cos ω - Real.cos θ * Real.sin ω) =
    Real.sin (θ + φ - ω) * Real.sin (θ - ω)
  rw [show θ + φ - ω = (θ - ω) + φ by ring, Real.sin_add, Real.sin_sub, Real.cos_sub]; ring

/-- Quadratic polynomial `P₁(x)` in the denominator decomposition of
`sin (θ + φ - ω) * sin (θ - ω)`. -/
noncomputable def denomPolyEven (φ ω : ℝ) : Polynomial ℝ :=
  Polynomial.C (Real.cos (φ - 2 * ω)) * Polynomial.X ^ 2 -
    Polynomial.C (Real.sin (φ - ω) * Real.sin ω)

/-- Definitional unfolding of `denomPolyEven`. -/
theorem denomPolyEven_def (φ ω : ℝ) :
    denomPolyEven φ ω =
      Polynomial.C (Real.cos (φ - 2 * ω)) * Polynomial.X ^ 2 -
        Polynomial.C (Real.sin (φ - ω) * Real.sin ω) := by rfl

/-- Evaluation of `denomPolyEven`. -/
@[simp, grind =] theorem denomPolyEven_eval (φ ω x : ℝ) :
    (denomPolyEven φ ω).eval x =
      Real.cos (φ - 2 * ω) * x ^ 2 - Real.sin (φ - ω) * Real.sin ω := by
  rw [denomPolyEven_def]; simp

/-- Degree bound `(denomPolyEven φ ω).natDegree ≤ 2`. -/
theorem natDegree_denomPolyEven_le (φ ω : ℝ) : (denomPolyEven φ ω).natDegree ≤ 2 := by
  rw [denomPolyEven_def]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_C_mul_X_pow_le _ 2)
      ((Polynomial.natDegree_C _).trans_le (by norm_num)))

/-- Linear polynomial `P₂(x)` in the denominator decomposition of
`sin (θ + φ - ω) * sin (θ - ω)`. -/
noncomputable def denomPolyOdd (φ ω : ℝ) : Polynomial ℝ :=
  Polynomial.C (Real.sin (φ - 2 * ω)) * Polynomial.X

/-- Definitional unfolding of `denomPolyOdd`. -/
theorem denomPolyOdd_def (φ ω : ℝ) :
    denomPolyOdd φ ω = Polynomial.C (Real.sin (φ - 2 * ω)) * Polynomial.X := by rfl

/-- Evaluation of `denomPolyOdd`. -/
@[simp, grind =] theorem denomPolyOdd_eval (φ ω x : ℝ) :
    (denomPolyOdd φ ω).eval x = Real.sin (φ - 2 * ω) * x := by
  rw [denomPolyOdd_def]; simp

/-- Degree bound `(denomPolyOdd φ ω).natDegree ≤ 1`. -/
theorem natDegree_denomPolyOdd_le (φ ω : ℝ) : (denomPolyOdd φ ω).natDegree ≤ 1 := by
  rw [denomPolyOdd_def]
  simpa using Polynomial.natDegree_C_mul_X_pow_le (Real.sin (φ - 2 * ω)) 1

/-- Exact cosine-from-sine identity retaining the `sign (cos θ)` factor when `cos θ < 0`. -/
theorem cos_eq_sign_mul_sqrt_one_sub_sin_sq (θ : ℝ) :
    Real.cos θ =
      (if 0 ≤ Real.cos θ then (1 : ℝ) else -1) * Real.sqrt (1 - Real.sin θ ^ 2) := by
  have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [h1, Real.sqrt_sq_eq_abs]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

/-- Counterexample showing `cos θ = √(1 - sin² θ)` (`archive.tex:2093`) fails when `cos θ < 0`. -/
theorem exists_theta_cos_ne_sqrt_one_sub_sin_sq :
    ∃ θ : ℝ, Real.cos θ ≠ Real.sqrt (1 - Real.sin θ ^ 2) := by
  refine ⟨π, ?_⟩; simp; norm_num

/-- Radical polynomial decomposition of `sin (θ + φ - ω) * sin (θ - ω)`. -/
theorem sin_mul_sin_eq_denomPoly (θ φ ω : ℝ) :
    let s : ℝ := if 0 ≤ Real.cos θ then (1 : ℝ) else -1
    Real.sin (θ + φ - ω) * Real.sin (θ - ω) =
      (denomPolyEven φ ω).eval (Real.sin θ) +
        (denomPolyOdd φ ω).eval (Real.sin θ) * (s * Real.sqrt (1 - Real.sin θ ^ 2)) := by
  dsimp only
  rw [← cos_eq_sign_mul_sqrt_one_sub_sin_sq θ, denomPolyEven_eval, denomPolyOdd_eval,
    show θ + φ - ω = θ + (φ - ω) by ring, show φ - 2 * ω = (φ - ω) - ω by ring]
  have htrig : Real.sin (θ + (φ - ω)) * Real.sin (θ - ω) =
      (Real.cos (φ - ω) * Real.cos ω + Real.sin (φ - ω) * Real.sin ω) * Real.sin θ ^ 2 -
        Real.sin (φ - ω) * Real.sin ω * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
        (Real.sin (φ - ω) * Real.cos ω - Real.cos (φ - ω) * Real.sin ω) *
          Real.sin θ * Real.cos θ := by simp only [Real.sin_add, Real.sin_sub]; ring
  rw [htrig, Real.sin_sq_add_cos_sq, ← Real.cos_sub, ← Real.sin_sub]; ring

/-- Even-part numerator polynomial (`deg ≤ 2`) in the two-term area rational form. -/
noncomputable def twoTermNumerEven (c₁ c₂ φ β ω : ℝ) : Polynomial ℝ :=
  Polynomial.C (c₁ * Real.sin φ / 2) * denomPolyEven φ β -
    Polynomial.C (c₂ * Real.sin φ / 2) * denomPolyEven φ ω

/-- Definitional unfolding of `twoTermNumerEven`. -/
theorem twoTermNumerEven_def (c₁ c₂ φ β ω : ℝ) :
    twoTermNumerEven c₁ c₂ φ β ω =
      Polynomial.C (c₁ * Real.sin φ / 2) * denomPolyEven φ β -
        Polynomial.C (c₂ * Real.sin φ / 2) * denomPolyEven φ ω := by rfl

/-- Evaluation of `twoTermNumerEven`. -/
@[simp, grind =] theorem twoTermNumerEven_eval (c₁ c₂ φ β ω x : ℝ) :
    (twoTermNumerEven c₁ c₂ φ β ω).eval x =
      (c₁ * Real.sin φ / 2) * (denomPolyEven φ β).eval x -
        (c₂ * Real.sin φ / 2) * (denomPolyEven φ ω).eval x := by
  rw [twoTermNumerEven_def]; simp

/-- Degree bound `(twoTermNumerEven c₁ c₂ φ β ω).natDegree ≤ 2`. -/
theorem natDegree_twoTermNumerEven_le (c₁ c₂ φ β ω : ℝ) :
    (twoTermNumerEven c₁ c₂ φ β ω).natDegree ≤ 2 := by
  rw [twoTermNumerEven_def]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_denomPolyEven_le φ β))
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_denomPolyEven_le φ ω)))

/-- Odd-part numerator polynomial (`deg ≤ 1`) in the two-term area rational form. -/
noncomputable def twoTermNumerOdd (c₁ c₂ φ β ω : ℝ) : Polynomial ℝ :=
  Polynomial.C (c₁ * Real.sin φ / 2) * denomPolyOdd φ β -
    Polynomial.C (c₂ * Real.sin φ / 2) * denomPolyOdd φ ω

/-- Definitional unfolding of `twoTermNumerOdd`. -/
theorem twoTermNumerOdd_def (c₁ c₂ φ β ω : ℝ) :
    twoTermNumerOdd c₁ c₂ φ β ω =
      Polynomial.C (c₁ * Real.sin φ / 2) * denomPolyOdd φ β -
        Polynomial.C (c₂ * Real.sin φ / 2) * denomPolyOdd φ ω := by rfl

/-- Evaluation of `twoTermNumerOdd`. -/
@[simp, grind =] theorem twoTermNumerOdd_eval (c₁ c₂ φ β ω x : ℝ) :
    (twoTermNumerOdd c₁ c₂ φ β ω).eval x =
      (c₁ * Real.sin φ / 2) * (denomPolyOdd φ β).eval x -
        (c₂ * Real.sin φ / 2) * (denomPolyOdd φ ω).eval x := by
  rw [twoTermNumerOdd_def]; simp

/-- Degree bound `(twoTermNumerOdd c₁ c₂ φ β ω).natDegree ≤ 1`. -/
theorem natDegree_twoTermNumerOdd_le (c₁ c₂ φ β ω : ℝ) :
    (twoTermNumerOdd c₁ c₂ φ β ω).natDegree ≤ 1 := by
  rw [twoTermNumerOdd_def]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_denomPolyOdd_le φ β))
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_denomPolyOdd_le φ ω)))

/-- Explicit rational-in-`(sin θ, s * √(1 - sin² θ))` form of the two-term area function. -/
theorem two_term_area_eq_radical_rational (c₁ c₂ θ φ β ω : ℝ)
    (hω : Real.sin (θ + φ - ω) * Real.sin (θ - ω) ≠ 0)
    (hβ : Real.sin (θ + φ - β) * Real.sin (θ - β) ≠ 0) :
    let x : ℝ := Real.sin θ
    let s : ℝ := if 0 ≤ Real.cos θ then (1 : ℝ) else -1
    (c₁ * Real.sin φ) / (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        (c₂ * Real.sin φ) / (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) =
      ((twoTermNumerEven c₁ c₂ φ β ω).eval x +
          (twoTermNumerOdd c₁ c₂ φ β ω).eval x * (s * Real.sqrt (1 - x ^ 2))) /
        (((denomPolyEven φ ω).eval x +
            (denomPolyOdd φ ω).eval x * (s * Real.sqrt (1 - x ^ 2))) *
          ((denomPolyEven φ β).eval x +
            (denomPolyOdd φ β).eval x * (s * Real.sqrt (1 - x ^ 2)))) := by
  dsimp only
  have hdω := sin_mul_sin_eq_denomPoly θ φ ω; have hdβ := sin_mul_sin_eq_denomPoly θ φ β
  dsimp only at hdω hdβ
  rw [← hdω, ← hdβ, twoTermNumerEven_eval, twoTermNumerOdd_eval]
  have hnum : ((c₁ * Real.sin φ / 2) * (denomPolyEven φ β).eval (Real.sin θ) -
        (c₂ * Real.sin φ / 2) * (denomPolyEven φ ω).eval (Real.sin θ)) +
      ((c₁ * Real.sin φ / 2) * (denomPolyOdd φ β).eval (Real.sin θ) -
        (c₂ * Real.sin φ / 2) * (denomPolyOdd φ ω).eval (Real.sin θ)) *
          ((if 0 ≤ Real.cos θ then (1 : ℝ) else -1) * Real.sqrt (1 - Real.sin θ ^ 2)) =
      (c₁ * Real.sin φ / 2) * (Real.sin (θ + φ - β) * Real.sin (θ - β)) -
        (c₂ * Real.sin φ / 2) * (Real.sin (θ + φ - ω) * Real.sin (θ - ω)) := by
    rw [hdω, hdβ]; ring
  rw [hnum]
  field_simp [left_ne_zero_of_mul hω, right_ne_zero_of_mul hω,
    left_ne_zero_of_mul hβ, right_ne_zero_of_mul hβ]

/-- **Proposition `proposition:difcil_Ath` (`archive.tex:611-615`, `L2047-2119`)**:
existence of polynomials `num₁, p₁, p₃` (`deg ≤ 2`) and `num₂, p₂, p₄` (`deg ≤ 1`) representing
the two-term area function as a rational expression in `(sin θ, s * √(1 - sin² θ))`. -/
theorem proposition_difcil_Ath (c₁ c₂ φ β ω : ℝ) :
    ∃ num₁ num₂ p₁ p₂ p₃ p₄ : Polynomial ℝ,
      num₁.natDegree ≤ 2 ∧ num₂.natDegree ≤ 1 ∧
      p₁.natDegree ≤ 2 ∧ p₂.natDegree ≤ 1 ∧
      p₃.natDegree ≤ 2 ∧ p₄.natDegree ≤ 1 ∧
      ∀ θ : ℝ,
        Real.sin (θ + φ - ω) * Real.sin (θ - ω) ≠ 0 →
        Real.sin (θ + φ - β) * Real.sin (θ - β) ≠ 0 →
        let x : ℝ := Real.sin θ
        let s : ℝ := if 0 ≤ Real.cos θ then (1 : ℝ) else -1
        (c₁ * Real.sin φ) / (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
            (c₂ * Real.sin φ) / (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) =
          (num₁.eval x + num₂.eval x * (s * Real.sqrt (1 - x ^ 2))) /
            ((p₁.eval x + p₂.eval x * (s * Real.sqrt (1 - x ^ 2))) *
              (p₃.eval x + p₄.eval x * (s * Real.sqrt (1 - x ^ 2)))) :=
  ⟨twoTermNumerEven c₁ c₂ φ β ω, twoTermNumerOdd c₁ c₂ φ β ω,
    denomPolyEven φ ω, denomPolyOdd φ ω, denomPolyEven φ β, denomPolyOdd φ β,
    natDegree_twoTermNumerEven_le c₁ c₂ φ β ω, natDegree_twoTermNumerOdd_le c₁ c₂ φ β ω,
    natDegree_denomPolyEven_le φ ω, natDegree_denomPolyOdd_le φ ω,
    natDegree_denomPolyEven_le φ β, natDegree_denomPolyOdd_le φ β,
    fun θ hω hβ ↦ two_term_area_eq_radical_rational c₁ c₂ θ φ β ω hω hβ⟩

end RadicalRationalForm

end Papers.arxiv_2309_15573
