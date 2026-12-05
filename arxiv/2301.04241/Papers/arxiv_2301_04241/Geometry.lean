module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Planar Curve Geometry

This module formalizes the planar curve geometry in `EuclideanSpace ℝ (Fin 2)` needed for
bandlimited curve fitting (`arXiv:2301.04241v1`) in Lean with standard Lean axioms.

## Main declarations

* `planarPoint`, `coordX`, `coordY`, `unitVec`: Cartesian coordinates, planar points, and unit
  tangent directions in `EuclideanSpace ℝ (Fin 2)` together with linearity, norm, inner product,
  calculus, and interval-integral APIs.
* `tangentVec`, `arcLength`: the velocity vector `deriv γ t` and cumulative arc length
  `∫ τ in a..t, ‖tangentVec γ τ‖`, including monotonicity, additivity, the fundamental derivative
  identity (`hasDerivWithinAt_arcLength_derivWithin`, `hasDerivAt_arcLength`, `deriv_arcLength`),
  and closed-curve boundary speed equality (`IsClosedCurveOn`, `IsC1ClosedCurveOn`,
  `speedWithin_eq_of_isC1ClosedCurveOn`, `tangentVec_periodic_of_periodic`).
* `atan2Real`, `tangentialAngle`, `IsContinuousAngleLift`, `detrendAngle`: the principal
  `(-π, π]` tangential angle via `Complex.arg`, polar tangent decomposition, existence and
  uniqueness up to `2πℤ` of continuous angle lifts, `C¹` regularity for regular `C²` curves,
  winding-number endpoint jumps, and linear-ramp periodic detrending.
* `reconstructCurve`: curve reconstruction from speed and angle functions, coordinatewise
  identities, exact reconstruction of `C¹` curves (`reconstructCurve_tangent`), derivatives and
  higher `ContDiff` regularity, and the closed-curve integral closure equivalence
  (`reconstructCurve_closed_iff`).
* `unitCircle`, `unitCircleAngle`: concrete non-degenerate benchmark witness demonstrating
  constant speed `2π`, continuous angle lift with winding number `1`, principal-angle branch-cut
  jump, and vanishing closure integrals.

## Source correspondence

* `test131.tex` (`arXiv:2301.04241v1`), §2.1 (`sec:geometry`,
  lines 435–515): `tangentVec`, `arcLength`, `hasDerivAt_arcLength` / `deriv_arcLength`
  (`eq:sprime`, line 468), `IsC1ClosedCurveOn` / `speedWithin_eq_of_isC1ClosedCurveOn`
  (`eq:sprimecon`, line 475), `atan2Real` / `tangentialAngle` (`eq:theta`, line 484),
  `reconstructCurve` (`eq:x`, `eq:y`, lines 496–497), and `reconstructCurve_closed_iff` (`eq:cos`,
  `eq:sin`, lines 505–513).
* `test131.tex` (`arXiv:2301.04241v1`), §3.2.2 (`sec:repclosed`,
  lines 1130–1149): `detrendAngle` and `periodic_detrendAngle` for periodic detrending of lifted
  angles.
* `test131.tex` (`arXiv:2301.04241v1`), §3.3 (`sec:alg_filtering`,
  line 1156): `contDiffOn_angleLift_of_contDiff` and `contDiffOn_speed_of_contDiff` (`γ ∈ C²`
  regular implies `θ ∈ C¹` and `s' ∈ C¹`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Real RealInnerProductSpace Topology

namespace Papers.arxiv_2301_04241

/-! ### Part 1: Planar Coordinates, Unit Directions, and Calculus Helpers -/

/-- Construct a point in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` from its `x` and `y`
coordinates. -/
def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

/-- The `x`-coordinate of a point in `EuclideanSpace ℝ (Fin 2)`. -/
def coordX (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0

/-- The `y`-coordinate of a point in `EuclideanSpace ℝ (Fin 2)`. -/
def coordY (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 1

theorem planarPoint_def (x y : ℝ) : planarPoint x y = WithLp.toLp 2 ![x, y] := by rfl

theorem coordX_def (p : EuclideanSpace ℝ (Fin 2)) : coordX p = p 0 := by rfl

theorem coordY_def (p : EuclideanSpace ℝ (Fin 2)) : coordY p = p 1 := by rfl

@[simp, grind =]
theorem coordX_planarPoint (x y : ℝ) : coordX (planarPoint x y) = x := by rfl

@[simp, grind =]
theorem coordY_planarPoint (x y : ℝ) : coordY (planarPoint x y) = y := by rfl

@[simp, grind =]
theorem planarPoint_coord (p : EuclideanSpace ℝ (Fin 2)) :
    planarPoint (coordX p) (coordY p) = p := by
  ext i
  fin_cases i <;> rfl

theorem planarPoint_ext_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    p = q ↔ coordX p = coordX q ∧ coordY p = coordY q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    rw [← planarPoint_coord p, ← planarPoint_coord q, hx, hy]

theorem planarPoint_inj {x₁ y₁ x₂ y₂ : ℝ} :
    planarPoint x₁ y₁ = planarPoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp [planarPoint_ext_iff]

@[simp, grind =]
theorem coordX_zero : coordX 0 = 0 := by rfl

@[simp, grind =]
theorem coordY_zero : coordY 0 = 0 := by rfl

@[simp, grind =]
theorem coordX_add (p q : EuclideanSpace ℝ (Fin 2)) :
    coordX (p + q) = coordX p + coordX q := by rfl

@[simp, grind =]
theorem coordY_add (p q : EuclideanSpace ℝ (Fin 2)) :
    coordY (p + q) = coordY p + coordY q := by rfl

@[simp, grind =]
theorem coordX_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    coordX (p - q) = coordX p - coordX q := by rfl

@[simp, grind =]
theorem coordY_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    coordY (p - q) = coordY p - coordY q := by rfl

@[simp, grind =]
theorem coordX_neg (p : EuclideanSpace ℝ (Fin 2)) : coordX (-p) = -coordX p := by rfl

@[simp, grind =]
theorem coordY_neg (p : EuclideanSpace ℝ (Fin 2)) : coordY (-p) = -coordY p := by rfl

@[simp, grind =]
theorem coordX_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    coordX (c • p) = c * coordX p := by rfl

@[simp, grind =]
theorem coordY_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    coordY (c • p) = c * coordY p := by rfl

theorem planarPoint_zero : planarPoint 0 0 = 0 := by
  rw [planarPoint_ext_iff]; simp

theorem planarPoint_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ + planarPoint x₂ y₂ = planarPoint (x₁ + x₂) (y₁ + y₂) := by
  rw [planarPoint_ext_iff]; simp

theorem planarPoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ - planarPoint x₂ y₂ = planarPoint (x₁ - x₂) (y₁ - y₂) := by
  rw [planarPoint_ext_iff]; simp

theorem planarPoint_neg (x y : ℝ) : -planarPoint x y = planarPoint (-x) (-y) := by
  rw [planarPoint_ext_iff]; simp

theorem planarPoint_smul (c x y : ℝ) :
    c • planarPoint x y = planarPoint (c * x) (c * y) := by
  rw [planarPoint_ext_iff]; simp

theorem norm_sq_eq_coord (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = coordX p ^ 2 + coordY p ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

theorem norm_eq_coord (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ = √(coordX p ^ 2 + coordY p ^ 2) := by
  rw [← norm_sq_eq_coord, Real.sqrt_sq (norm_nonneg p)]

theorem norm_sq_planarPoint (x y : ℝ) : ‖planarPoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp [norm_sq_eq_coord]

theorem norm_planarPoint (x y : ℝ) : ‖planarPoint x y‖ = √(x ^ 2 + y ^ 2) := by
  simp [norm_eq_coord]

theorem inner_eq_coord (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = coordX p * coordX q + coordY p * coordY q := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm (q 0), mul_comm (q 1)]
  rfl

theorem inner_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (planarPoint x₁ y₁) (planarPoint x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp [inner_eq_coord]

/-- The `x`-coordinate projection as a continuous linear map. -/
def coordXCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

/-- The `y`-coordinate projection as a continuous linear map. -/
def coordYCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 1

@[simp, grind =]
theorem coordXCLM_apply (p : EuclideanSpace ℝ (Fin 2)) : coordXCLM p = coordX p := by rfl

@[simp, grind =]
theorem coordYCLM_apply (p : EuclideanSpace ℝ (Fin 2)) : coordYCLM p = coordY p := by rfl

@[continuity, fun_prop]
theorem continuous_coordX : Continuous coordX :=
  coordXCLM.continuous

@[continuity, fun_prop]
theorem continuous_coordY : Continuous coordY :=
  coordYCLM.continuous

@[continuity, fun_prop]
theorem continuous_planarPoint {α : Type*} [TopologicalSpace α] {x y : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun t ↦ planarPoint (x t) (y t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h0 : Continuous (fun p : Fin 2 → ℝ ↦ WithLp.toLp 2 p) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  refine h0.continuousAt.comp ?_
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact hx.continuousAt
  · exact hy.continuousAt

theorem hasDerivWithinAt_planarPoint_iff {x y : ℝ → ℝ} {x' y' : ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ planarPoint (x τ) (y τ)) (planarPoint x' y') s t ↔
      HasDerivWithinAt x x' s t ∧ HasDerivWithinAt y y' s t := by
  constructor
  · intro h
    exact ⟨by simpa [Function.comp_def] using coordXCLM.hasFDerivAt.comp_hasDerivWithinAt t h,
      by simpa [Function.comp_def] using coordYCLM.hasFDerivAt.comp_hasDerivWithinAt t h⟩
  · rintro ⟨hx, hy⟩
    have hsum : (fun τ ↦ planarPoint (x τ) (y τ)) =
        fun τ ↦ x τ • planarPoint 1 0 + y τ • planarPoint 0 1 := by
      ext τ i; fin_cases i <;> simp [planarPoint]
    have hpt : planarPoint x' y' = x' • planarPoint 1 0 + y' • planarPoint 0 1 := by
      rw [planarPoint_ext_iff]; simp
    rw [hsum, hpt]
    exact (hx.smul_const (planarPoint 1 0)).add (hy.smul_const (planarPoint 0 1))

theorem hasDerivAt_planarPoint_iff {x y : ℝ → ℝ} {x' y' : ℝ} {t : ℝ} :
    HasDerivAt (fun τ ↦ planarPoint (x τ) (y τ)) (planarPoint x' y') t ↔
      HasDerivAt x x' t ∧ HasDerivAt y y' t := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_planarPoint_iff]

theorem hasDerivWithinAt_planarPoint {x y : ℝ → ℝ} {x' y' : ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun τ ↦ planarPoint (x τ) (y τ)) (planarPoint x' y') s t :=
  hasDerivWithinAt_planarPoint_iff.mpr ⟨hx, hy⟩

theorem hasDerivAt_planarPoint {x y : ℝ → ℝ} {x' y' : ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun τ ↦ planarPoint (x τ) (y τ)) (planarPoint x' y') t :=
  hasDerivAt_planarPoint_iff.mpr ⟨hx, hy⟩

theorem hasDerivWithinAt_coordX {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (coordX ∘ γ) (coordX v) s t :=
  coordXCLM.hasFDerivAt.comp_hasDerivWithinAt t h

theorem hasDerivWithinAt_coordY {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (coordY ∘ γ) (coordY v) s t :=
  coordYCLM.hasFDerivAt.comp_hasDerivWithinAt t h

theorem hasDerivAt_coordX {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (coordX ∘ γ) (coordX v) t :=
  coordXCLM.hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_coordY {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (coordY ∘ γ) (coordY v) t :=
  coordYCLM.hasFDerivAt.comp_hasDerivAt t h

theorem differentiableAt_planarPoint_iff {x y : ℝ → ℝ} {t : ℝ} :
    DifferentiableAt ℝ (fun τ ↦ planarPoint (x τ) (y τ)) t ↔
      DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t := by
  rw [differentiableAt_euclidean, Fin.forall_fin_two]
  rfl

theorem differentiableOn_planarPoint_iff {x y : ℝ → ℝ} {s : Set ℝ} :
    DifferentiableOn ℝ (fun τ ↦ planarPoint (x τ) (y τ)) s ↔
      DifferentiableOn ℝ x s ∧ DifferentiableOn ℝ y s := by
  rw [differentiableOn_euclidean, Fin.forall_fin_two]
  rfl

theorem deriv_planarPoint {x y : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    deriv (fun τ ↦ planarPoint (x τ) (y τ)) t = planarPoint (deriv x t) (deriv y t) :=
  (hasDerivAt_planarPoint hx.hasDerivAt hy.hasDerivAt).deriv

theorem deriv_coordX {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (coordX ∘ γ) t = coordX (deriv γ t) :=
  (hasDerivAt_coordX hγ.hasDerivAt).deriv

theorem deriv_coordY {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (coordY ∘ γ) t = coordY (deriv γ t) :=
  (hasDerivAt_coordY hγ.hasDerivAt).deriv

theorem contDiff_iff_coord {n : ℕ∞ω} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    ContDiff ℝ n γ ↔ ContDiff ℝ n (coordX ∘ γ) ∧ ContDiff ℝ n (coordY ∘ γ) := by
  rw [contDiff_euclidean, Fin.forall_fin_two]
  rfl

theorem contDiffOn_iff_coord {n : ℕ∞ω} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} :
    ContDiffOn ℝ n γ s ↔ ContDiffOn ℝ n (coordX ∘ γ) s ∧ ContDiffOn ℝ n (coordY ∘ γ) s := by
  rw [contDiffOn_euclidean, Fin.forall_fin_two]
  rfl

theorem contDiff_planarPoint_iff {n : ℕ∞ω} {x y : ℝ → ℝ} :
    ContDiff ℝ n (fun τ ↦ planarPoint (x τ) (y τ)) ↔ ContDiff ℝ n x ∧ ContDiff ℝ n y :=
  contDiff_iff_coord

theorem contDiffOn_planarPoint_iff {n : ℕ∞ω} {x y : ℝ → ℝ} {s : Set ℝ} :
    ContDiffOn ℝ n (fun τ ↦ planarPoint (x τ) (y τ)) s ↔
      ContDiffOn ℝ n x s ∧ ContDiffOn ℝ n y s :=
  contDiffOn_iff_coord

theorem intervalIntegrable_planarPoint_iff {fx fy : ℝ → ℝ} {a b : ℝ} :
    IntervalIntegrable (fun τ ↦ planarPoint (fx τ) (fy τ)) volume a b ↔
      IntervalIntegrable fx volume a b ∧ IntervalIntegrable fy volume a b := by
  constructor
  · intro h
    exact ⟨⟨coordXCLM.integrable_comp h.1, coordXCLM.integrable_comp h.2⟩,
      ⟨coordYCLM.integrable_comp h.1, coordYCLM.integrable_comp h.2⟩⟩
  · rintro ⟨hx, hy⟩
    have hsum : (fun τ ↦ planarPoint (fx τ) (fy τ)) =
        fun τ ↦ fx τ • planarPoint 1 0 + fy τ • planarPoint 0 1 := by
      ext τ i
      fin_cases i <;> simp [planarPoint]
    rw [hsum]
    exact (hx.smul_continuousOn continuousOn_const).add
      (hy.smul_continuousOn continuousOn_const)

theorem coordX_intervalIntegral {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    coordX (∫ τ in a..b, f τ) = ∫ τ in a..b, coordX (f τ) :=
  (coordXCLM.intervalIntegral_comp_comm hf).symm

theorem coordY_intervalIntegral {f : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    coordY (∫ τ in a..b, f τ) = ∫ τ in a..b, coordY (f τ) :=
  (coordYCLM.intervalIntegral_comp_comm hf).symm

theorem intervalIntegral_planarPoint {fx fy : ℝ → ℝ} {a b : ℝ}
    (hx : IntervalIntegrable fx volume a b) (hy : IntervalIntegrable fy volume a b) :
    ∫ τ in a..b, planarPoint (fx τ) (fy τ) =
      planarPoint (∫ τ in a..b, fx τ) (∫ τ in a..b, fy τ) := by
  have hxy := intervalIntegrable_planarPoint_iff.mpr ⟨hx, hy⟩
  rw [planarPoint_ext_iff]
  simp [coordX_intervalIntegral hxy, coordY_intervalIntegral hxy]

/-- The unit vector at polar angle `θ : ℝ` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (Real.cos θ) (Real.sin θ)

theorem unitVec_def (θ : ℝ) : unitVec θ = planarPoint (Real.cos θ) (Real.sin θ) := by rfl

@[simp, grind =]
theorem coordX_unitVec (θ : ℝ) : coordX (unitVec θ) = Real.cos θ := by rfl

@[simp, grind =]
theorem coordY_unitVec (θ : ℝ) : coordY (unitVec θ) = Real.sin θ := by rfl

@[simp, grind =]
theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [unitVec_def, norm_planarPoint, Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem unitVec_ne_zero (θ : ℝ) : unitVec θ ≠ 0 := by
  intro h
  have h1 := norm_unitVec θ
  rw [h, norm_zero] at h1
  norm_num at h1

theorem unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  rw [planarPoint_ext_iff]; simp

theorem unitVec_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    unitVec (θ + 2 * Real.pi * k) = unitVec θ := by
  rw [planarPoint_ext_iff]
  simp [mul_comm (2 * Real.pi) (k : ℝ), Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem unitVec_eq_iff {θ₁ θ₂ : ℝ} :
    unitVec θ₁ = unitVec θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = 2 * Real.pi * k := by
  rw [planarPoint_ext_iff, coordX_unitVec, coordX_unitVec, coordY_unitVec, coordY_unitVec]
  constructor
  · rintro ⟨hc, hs⟩
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  · rintro ⟨k, hk⟩
    have hθ₁ : θ₁ = θ₂ + 2 * Real.pi * k := by linarith
    rw [hθ₁]
    have hu := unitVec_add_int_mul_two_pi θ₂ k
    rw [planarPoint_ext_iff] at hu
    exact hu

@[continuity, fun_prop]
theorem continuous_unitVec : Continuous unitVec :=
  continuous_planarPoint Real.continuous_cos Real.continuous_sin

@[fun_prop]
theorem contDiff_unitVec {n : ℕ∞ω} : ContDiff ℝ n unitVec :=
  contDiff_planarPoint_iff.mpr ⟨Real.contDiff_cos, Real.contDiff_sin⟩

theorem hasDerivAt_unitVec (θ : ℝ) :
    HasDerivAt unitVec (planarPoint (-Real.sin θ) (Real.cos θ)) θ :=
  hasDerivAt_planarPoint (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)

/-! ### Part 2: Tangent Vector, Arc Length, and Closed Curves -/

/-- The tangent (velocity) vector of a planar curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` at `t`. -/
def tangentVec (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  deriv γ t

theorem tangentVec_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    tangentVec γ t = deriv γ t := by rfl

theorem tangentVec_eq_planarPoint {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    tangentVec γ t = planarPoint (deriv (coordX ∘ γ) t) (deriv (coordY ∘ γ) t) := by
  rw [planarPoint_ext_iff, coordX_planarPoint, coordY_planarPoint, deriv_coordX hγ,
    deriv_coordY hγ]
  exact ⟨rfl, rfl⟩

theorem coordX_tangentVec {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    coordX (tangentVec γ t) = deriv (coordX ∘ γ) t :=
  (deriv_coordX hγ).symm

theorem coordY_tangentVec {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    coordY (tangentVec γ t) = deriv (coordY ∘ γ) t :=
  (deriv_coordY hγ).symm

theorem tangentVec_eq_derivWithin {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    tangentVec γ t = derivWithin γ (Set.Icc a b) t :=
  (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

/-- Cumulative arc length of `γ` from `a` to `t`. -/
def arcLength (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a t : ℝ) : ℝ :=
  ∫ τ in a..t, ‖tangentVec γ τ‖

theorem arcLength_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a t : ℝ) :
    arcLength γ a t = ∫ τ in a..t, ‖tangentVec γ τ‖ := by rfl

@[simp, grind =]
theorem arcLength_self (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    arcLength γ a a = 0 := by
  simp [arcLength_def]

theorem arcLength_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) {a t : ℝ} (hat : a ≤ t) :
    0 ≤ arcLength γ a t :=
  intervalIntegral.integral_nonneg hat fun _ _ ↦ norm_nonneg _

theorem arcLength_add {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b c : ℝ}
    (hab : IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖) volume a b)
    (hbc : IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖) volume b c) :
    arcLength γ a b + arcLength γ b c = arcLength γ a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

theorem arcLength_mono {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂)
    (hint₁ : IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖) volume a t₁)
    (hint₂ : IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖) volume t₁ t₂) :
    arcLength γ a t₁ ≤ arcLength γ a t₂ := by
  rw [← arcLength_add hint₁ hint₂]
  exact le_add_of_nonneg_right (arcLength_nonneg γ ht)

theorem intervalIntegrable_norm_tangentVec_of_contDiffOn
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hab : a ≤ b) :
    IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hcont : ContinuousOn (fun τ ↦ ‖derivWithin γ (Set.Icc a b) τ‖) (Set.Icc a b) :=
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).norm
    refine (hcont.intervalIntegrable_of_Icc hab).congr_uIoo ?_
    intro τ hτ
    rw [uIoo_of_le hab] at hτ
    dsimp only
    rw [tangentVec_def, derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]

theorem arcLength_eq_integral_norm_derivWithin {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    arcLength γ a t = ∫ τ in a..t, ‖derivWithin γ (Set.Icc a b) τ‖ := by
  rw [arcLength_def]
  refine intervalIntegral.integral_congr_Ioo_of_le ht.1 ?_
  intro τ hτ
  dsimp only
  rw [tangentVec_def, derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))]

theorem hasDerivWithinAt_arcLength_derivWithin {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b t : ℝ} (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (arcLength γ a) ‖derivWithin γ (Set.Icc a b) t‖ (Set.Icc a b) t := by
  let g : ℝ → ℝ := fun τ ↦ ‖derivWithin γ (Set.Icc a b) τ‖
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
  have hg_int : IntervalIntegrable g volume a t :=
    (hg_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Set.Icc a b] t) volume :=
    hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc a b)
    (t := Set.Icc a b) hg_int hmeas (hg_cont t ht)
  refine hftc.congr (fun u hu ↦ arcLength_eq_integral_norm_derivWithin hu) ?_
  exact arcLength_eq_integral_norm_derivWithin ht

theorem hasDerivWithinAt_arcLength {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b t : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (ht : t ∈ Set.Icc a b)
    (hdiff : DifferentiableAt ℝ γ t) :
    HasDerivWithinAt (arcLength γ a) ‖tangentVec γ t‖ (Set.Icc a b) t := by
  have h := hasDerivWithinAt_arcLength_derivWithin hab hγ ht
  rwa [hdiff.derivWithin ((uniqueDiffOn_Icc hab) t ht)] at h

theorem hasDerivAt_arcLength_of_mem_Ioo {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b t : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (arcLength γ a) ‖tangentVec γ t‖ t := by
  have hdiff : DifferentiableAt ℝ γ t :=
    ((hγ t (Ioo_subset_Icc_self ht)).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hd := hasDerivWithinAt_arcLength (ht.1.trans ht.2) hγ (Ioo_subset_Icc_self ht) hdiff
  exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem hasDerivAt_arcLength {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 1 γ) (a t : ℝ) :
    HasDerivAt (arcLength γ a) ‖tangentVec γ t‖ t := by
  have hcont : Continuous (fun τ ↦ ‖tangentVec γ τ‖) :=
    (hγ.continuous_deriv le_rfl).norm
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable a t) (hcont.stronglyMeasurableAtFilter volume _) hcont.continuousAt
  change HasDerivAt (fun u ↦ ∫ x in a..u, ‖tangentVec γ x‖) ‖tangentVec γ t‖ t
  exact hftc

theorem deriv_arcLength {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 1 γ) (a t : ℝ) :
    deriv (arcLength γ a) t = ‖tangentVec γ t‖ :=
  (hasDerivAt_arcLength hγ a t).deriv

/-- A planar curve `γ` is closed on `[a, b]` when its endpoints coincide. -/
def IsClosedCurveOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  γ a = γ b

theorem isClosedCurveOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsClosedCurveOn γ a b ↔ γ a = γ b := Iff.rfl

/-- A `C¹` closed planar curve on `[a, b]` has `C¹` regularity on `[a, b]`, matching endpoints,
and matching one-sided tangent vectors at `a` and `b`. -/
def IsC1ClosedCurveOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  ContDiffOn ℝ 1 γ (Set.Icc a b) ∧ γ a = γ b ∧
    derivWithin γ (Set.Icc a b) a = derivWithin γ (Set.Icc a b) b

theorem isC1ClosedCurveOn_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IsC1ClosedCurveOn γ a b ↔
      ContDiffOn ℝ 1 γ (Set.Icc a b) ∧ γ a = γ b ∧
        derivWithin γ (Set.Icc a b) a = derivWithin γ (Set.Icc a b) b := Iff.rfl

theorem IsC1ClosedCurveOn.isClosedCurveOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h : IsC1ClosedCurveOn γ a b) : IsClosedCurveOn γ a b :=
  h.2.1

theorem speedWithin_eq_of_isC1ClosedCurveOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h : IsC1ClosedCurveOn γ a b) :
    ‖derivWithin γ (Set.Icc a b) b‖ = ‖derivWithin γ (Set.Icc a b) a‖ := by
  rw [h.2.2]

theorem derivWithin_arcLength_eq_of_isC1ClosedCurveOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (hab : a < b) (h : IsC1ClosedCurveOn γ a b) :
    derivWithin (arcLength γ a) (Set.Icc a b) b =
      derivWithin (arcLength γ a) (Set.Icc a b) a := by
  have ha := (hasDerivWithinAt_arcLength_derivWithin hab h.1 (left_mem_Icc.mpr hab.le)).derivWithin
    ((uniqueDiffOn_Icc hab) a (left_mem_Icc.mpr hab.le))
  have hb := (hasDerivWithinAt_arcLength_derivWithin hab h.1 (right_mem_Icc.mpr hab.le)).derivWithin
    ((uniqueDiffOn_Icc hab) b (right_mem_Icc.mpr hab.le))
  rw [ha, hb, speedWithin_eq_of_isC1ClosedCurveOn h]

theorem tangentVec_periodic_of_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : Differentiable ℝ γ) (hper : Function.Periodic γ L) :
    Function.Periodic (tangentVec γ) L := by
  intro t
  have hcomp : (fun x ↦ γ (x + L)) = γ := funext hper
  have hd : HasDerivAt (fun x ↦ γ (x + L)) (tangentVec γ (t + L)) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + L) 1 t := (hasDerivAt_id' t).add_const L
    convert (hγ (t + L)).hasDerivAt.scomp t hlin using 1
    · rfl
    · rw [tangentVec_def, one_smul]
  rw [hcomp] at hd
  exact hd.deriv.symm

theorem speed_periodic_of_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : Differentiable ℝ γ) (hper : Function.Periodic γ L) :
    Function.Periodic (fun t ↦ ‖tangentVec γ t‖) L := fun t ↦ by
  dsimp only
  rw [tangentVec_periodic_of_periodic hγ hper t]

theorem isC1ClosedCurveOn_of_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ L) :
    IsC1ClosedCurveOn γ 0 L := by
  refine ⟨hγ.contDiffOn, (hper 0).symm.trans (by simp), ?_⟩
  have hdiff := hγ.differentiable one_ne_zero
  have hu := uniqueDiffOn_Icc hL
  rw [(hdiff 0).derivWithin (hu 0 (left_mem_Icc.mpr hL.le)),
    (hdiff L).derivWithin (hu L (right_mem_Icc.mpr hL.le))]
  simpa [tangentVec_def] using (tangentVec_periodic_of_periodic hdiff hper 0).symm

/-! ### Part 3: Principal Tangential Angle (`atan2`), Angle Lifts, and Detrending -/

/-- Two-argument arctangent `atan2(y, x) ∈ (-π, π]` computed via `Complex.arg ⟨x, y⟩`. -/
def atan2Real (y x : ℝ) : ℝ :=
  Complex.arg ⟨x, y⟩

theorem atan2Real_def (y x : ℝ) : atan2Real y x = Complex.arg ⟨x, y⟩ := by rfl

theorem atan2Real_mem_Ioc (y x : ℝ) : atan2Real y x ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc ⟨x, y⟩

theorem neg_pi_lt_atan2Real (y x : ℝ) : -Real.pi < atan2Real y x :=
  (atan2Real_mem_Ioc y x).1

theorem atan2Real_le_pi (y x : ℝ) : atan2Real y x ≤ Real.pi :=
  (atan2Real_mem_Ioc y x).2

@[simp, grind =]
theorem atan2Real_zero_zero : atan2Real 0 0 = 0 :=
  Complex.arg_zero

theorem sin_atan2Real (y x : ℝ) : Real.sin (atan2Real y x) = y / √(x ^ 2 + y ^ 2) := by
  rw [atan2Real_def, Complex.sin_arg, Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]

theorem cos_atan2Real {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    Real.cos (atan2Real y x) = x / √(x ^ 2 + y ^ 2) := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h0
    rcases h with hx | hy
    · exact hx (congrArg Complex.re h0)
    · exact hy (congrArg Complex.im h0)
  rw [atan2Real_def, Complex.cos_arg hz, Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]

theorem norm_smul_unitVec_atan2Real (y x : ℝ) :
    √(x ^ 2 + y ^ 2) • unitVec (atan2Real y x) = planarPoint x y := by
  have hnorm : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
  rw [planarPoint_ext_iff, coordX_smul, coordY_smul, coordX_unitVec, coordY_unitVec,
    coordX_planarPoint, coordY_planarPoint, atan2Real_def, ← hnorm]
  exact ⟨Complex.norm_mul_cos_arg ⟨x, y⟩, Complex.norm_mul_sin_arg ⟨x, y⟩⟩

theorem atan2Real_sin_cos {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    atan2Real (Real.sin θ) (Real.cos θ) = θ := by
  have h : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [atan2Real_def, h]
  exact Complex.arg_cos_add_sin_mul_I hθ

theorem atan2Real_smul_sin_cos {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    atan2Real (r * Real.sin θ) (r * Real.cos θ) = θ := by
  have h : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [atan2Real_def, h]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

theorem contDiffAt_atan2Real {n : ℕ∞ω} {y x : ℝ} (h : 0 < x ∨ y ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ atan2Real p.1 p.2) (y, x) := by
  have hmem : (⟨x, y⟩ : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact h
  let toC : ℝ × ℝ →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
      ((Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have htoC : ∀ p : ℝ × ℝ, toC p = ⟨p.2, p.1⟩ := fun p ↦ by
    apply Complex.ext <;> simp [toC]
  have heq : (fun p : ℝ × ℝ ↦ atan2Real p.1 p.2) = fun p ↦ Complex.arg (toC p) := by
    ext p; rw [atan2Real_def, htoC]
  rw [heq]
  have harg : ContDiffAt ℝ n Complex.arg (toC (y, x)) := by
    rw [htoC]; exact Complex.contDiffAt_arg hmem
  exact harg.comp (y, x) toC.contDiff.contDiffAt

/-- Principal tangential angle `θ(t) = atan2(y'(t), x'(t)) ∈ (-π, π]` of a planar curve `γ`. -/
def tangentialAngle (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  atan2Real (coordY (tangentVec γ t)) (coordX (tangentVec γ t))

theorem tangentialAngle_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    tangentialAngle γ t = atan2Real (coordY (tangentVec γ t)) (coordX (tangentVec γ t)) := by rfl

theorem tangentialAngle_mem_Ioc (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    tangentialAngle γ t ∈ Set.Ioc (-Real.pi) Real.pi :=
  atan2Real_mem_Ioc _ _

theorem tangentVec_eq_norm_smul_unitVec (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖tangentVec γ t‖ • unitVec (tangentialAngle γ t) = tangentVec γ t := by
  rw [norm_eq_coord, tangentialAngle_def, norm_smul_unitVec_atan2Real, planarPoint_coord]

/-- Predicate asserting that `θ` is a continuous angle lift of the tangent field of `γ`
on `[a, b]`. -/
def IsContinuousAngleLift (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Set.Icc a b) ∧
    ∀ t ∈ Set.Icc a b, ‖tangentVec γ t‖ • unitVec (θ t) = tangentVec γ t

theorem isContinuousAngleLift_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (θ : ℝ → ℝ) :
    IsContinuousAngleLift γ a b θ ↔
      ContinuousOn θ (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, ‖tangentVec γ t‖ • unitVec (θ t) = tangentVec γ t := Iff.rfl

theorem exists_int_angleLift_eq_tangentialAngle {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b t : ℝ} {θ : ℝ → ℝ} (hθ : IsContinuousAngleLift γ a b θ)
    (ht : t ∈ Set.Icc a b) (hne : tangentVec γ t ≠ 0) :
    ∃ k : ℤ, θ t = tangentialAngle γ t + 2 * Real.pi * k := by
  have h1 := hθ.2 t ht
  have h2 := tangentVec_eq_norm_smul_unitVec γ t
  have hn : ‖tangentVec γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hu : unitVec (θ t) = unitVec (tangentialAngle γ t) :=
    smul_right_injective (EuclideanSpace ℝ (Fin 2)) hn (h1.trans h2.symm)
  obtain ⟨k, hk⟩ := unitVec_eq_iff.mp hu
  exact ⟨k, by linarith⟩

/-- An integer-valued continuous function on `[a, b]` is constant. -/
private theorem eq_const_of_continuousOn_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hint : ∀ t ∈ Set.Icc a b, ∃ k : ℤ, f t = k) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  intro t ht
  by_contra hne
  obtain ⟨ka, hka⟩ := hint a (left_mem_Icc.mpr hab)
  obtain ⟨kt, hkt⟩ := hint t ht
  have hka_ne : ka ≠ kt := fun heq ↦ hne (by rw [hkt, hka, heq])
  rcases lt_or_gt_of_ne hka_ne with hlt | hgt
  · have hmem : (ka : ℝ) + 1 / 2 ∈ Set.Icc (f a) (f t) := by
      have h1 : (ka + 1 : ℤ) ≤ kt := by omega
      have h2 : (ka : ℝ) + 1 ≤ kt := by exact_mod_cast h1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, hfc⟩ :=
      intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2)) hmem
    obtain ⟨kc, hkc⟩ := hint c ⟨hc.1, hc.2.trans ht.2⟩
    have heq : (2 * kc : ℤ) = 2 * ka + 1 := by
      have : (2 * (kc : ℝ)) = 2 * (ka : ℝ) + 1 := by linarith
      exact_mod_cast this
    omega
  · have hmem : (kt : ℝ) + 1 / 2 ∈ Set.Icc (f t) (f a) := by
      have h1 : (kt + 1 : ℤ) ≤ ka := by omega
      have h2 : (kt : ℝ) + 1 ≤ ka := by exact_mod_cast h1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, hfc⟩ :=
      intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2)) hmem
    obtain ⟨kc, hkc⟩ := hint c ⟨hc.1, hc.2.trans ht.2⟩
    have heq : (2 * kc : ℤ) = 2 * kt + 1 := by
      have : (2 * (kc : ℝ)) = 2 * (kt : ℝ) + 1 := by linarith
      exact_mod_cast this
    omega

/-- Uniqueness up to `2πℤ` of a continuous angle lift on `[a, b]` for a regular curve. -/
theorem angleLift_sub_eq_const_two_pi {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {θ₁ θ₂ : ℝ → ℝ} (hab : a ≤ b)
    (h₁ : IsContinuousAngleLift γ a b θ₁) (h₂ : IsContinuousAngleLift γ a b θ₂)
    (hreg : ∀ t ∈ Set.Icc a b, tangentVec γ t ≠ 0) :
    ∃ k : ℤ, ∀ t ∈ Set.Icc a b, θ₁ t = θ₂ t + 2 * Real.pi * k := by
  have hu : ∀ t ∈ Set.Icc a b, ∃ k : ℤ, (θ₁ t - θ₂ t) / (2 * Real.pi) = k := by
    intro t ht
    have hn : ‖tangentVec γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t ht)
    have hueq : unitVec (θ₁ t) = unitVec (θ₂ t) :=
      smul_right_injective (EuclideanSpace ℝ (Fin 2)) hn ((h₁.2 t ht).trans (h₂.2 t ht).symm)
    obtain ⟨k, hk⟩ := unitVec_eq_iff.mp hueq
    exact ⟨k, by rw [hk, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']⟩
  have hcont : ContinuousOn (fun t ↦ (θ₁ t - θ₂ t) / (2 * Real.pi)) (Set.Icc a b) :=
    (h₁.1.sub h₂.1).div_const _
  obtain ⟨k, hk⟩ := hu a (left_mem_Icc.mpr hab)
  refine ⟨k, fun t ht ↦ ?_⟩
  have hconst := eq_const_of_continuousOn_int hab hcont hu t ht
  rw [hk] at hconst
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [div_eq_iff h2pi] at hconst
  linarith

/-- Existence of a continuous angle lift on `[a, b]` (`a ≤ b`) for any continuous nonvanishing
planar vector field `v`. -/
theorem exists_continuousOn_angleLift_of_vectorField {v : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (hab : a ≤ b) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hv_ne : ∀ t ∈ Set.Icc a b, v t ≠ 0) :
    ∃ θ : ℝ → ℝ,
      ContinuousOn θ (Set.Icc a b) ∧
        θ a = atan2Real (coordY (v a)) (coordX (v a)) ∧
        ∀ t ∈ Set.Icc a b, ‖v t‖ • unitVec (θ t) = v t := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨fun _ ↦ atan2Real (coordY (v a)) (coordX (v a)), continuousOn_const, rfl, ?_⟩
    intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    rw [norm_eq_coord, norm_smul_unitVec_atan2Real, planarPoint_coord]
  · let g : ℝ → ℂ := fun t ↦ ⟨coordX (v t) / ‖v t‖, coordY (v t) / ‖v t‖⟩
    have hg_cont : ContinuousOn g (Set.Icc a b) := by
      have hx : ContinuousOn (fun t ↦ ((coordX (v t) / ‖v t‖ : ℝ) : ℂ)) (Set.Icc a b) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuous_coordX.comp_continuousOn hv_cont).div hv_cont.norm fun t ht ↦
            norm_ne_zero_iff.mpr (hv_ne t ht))
      have hy : ContinuousOn (fun t ↦ ((coordY (v t) / ‖v t‖ : ℝ) : ℂ)) (Set.Icc a b) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuous_coordY.comp_continuousOn hv_cont).div hv_cont.norm fun t ht ↦
            norm_ne_zero_iff.mpr (hv_ne t ht))
      have heq : g = fun t ↦ ((coordX (v t) / ‖v t‖ : ℝ) : ℂ) +
          ((coordY (v t) / ‖v t‖ : ℝ) : ℂ) * Complex.I := by
        ext t; apply Complex.ext <;> simp [g]
      rw [heq]
      exact hx.add (hy.mul continuousOn_const)
    have hg_unit : ∀ t ∈ Set.Icc a b, ‖g t‖ = 1 := fun t ht ↦ by
      have hn : ‖v t‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne t ht)
      rw [Complex.norm_def, Complex.normSq_apply]
      dsimp only [g]
      have hsq : coordX (v t) ^ 2 + coordY (v t) ^ 2 = ‖v t‖ ^ 2 := (norm_sq_eq_coord (v t)).symm
      have hsum : coordX (v t) / ‖v t‖ * (coordX (v t) / ‖v t‖) +
          coordY (v t) / ‖v t‖ * (coordY (v t) / ‖v t‖) = 1 := by
        field_simp [hn]
        linarith
      rw [hsum, Real.sqrt_one]
    have hg_uc : UniformContinuousOn g (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
    rw [Metric.uniformContinuousOn_iff] at hg_uc
    obtain ⟨δ, hδ, hδ_uc⟩ := hg_uc 1 one_pos
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, Nat.cast_zero] at hN
      have : 0 < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ
      linarith
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hbaN : (b - a) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNr]; rw [div_lt_iff₀ hδ] at hN; linarith
    let s : ℕ → ℝ → ℝ := fun k t ↦ a + ((k : ℝ) / (N : ℝ)) * (t - a)
    have hs_mem : ∀ k ≤ N, ∀ t ∈ Set.Icc a b, s k t ∈ Set.Icc a b := fun k hk t ht ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hNr.le
      have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hk)
      refine ⟨by dsimp only [s]; nlinarith [ht.1], ?_⟩
      dsimp only [s]
      have h1 : ((k : ℝ) / N) * (t - a) ≤ 1 * (b - a) :=
        mul_le_mul hk1 (sub_le_sub_right ht.2 a) (sub_nonneg.mpr ht.1) zero_le_one
      linarith
    let ratio : ℕ → ℝ → ℂ := fun k t ↦ starRingEnd ℂ (g (s k t)) * g (s (k + 1) t)
    have hratio_slit : ∀ k < N, ∀ t ∈ Set.Icc a b, ratio k t ∈ Complex.slitPlane := by
      intro k hk t ht
      have hdist : dist (s (k + 1) t) (s k t) < δ := by
        have heq : s (k + 1) t - s k t = (t - a) / N := by
          dsimp only [s]; push_cast; field_simp [hNr.ne']; ring
        rw [Real.dist_eq, heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hNr.le)]
        exact (div_le_div_of_nonneg_right (sub_le_sub_right ht.2 a) hNr.le).trans_lt hbaN
      have hgn : ‖g (s (k + 1) t) - g (s k t)‖ < 1 := by
        rw [← dist_eq_norm]
        exact hδ_uc _ (hs_mem (k + 1) hk t ht) _ (hs_mem k hk.le t ht) hdist
      have hunit : ‖g (s k t)‖ = 1 := hg_unit _ (hs_mem k hk.le t ht)
      have hcm : starRingEnd ℂ (g (s k t)) * g (s k t) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
      have hfac : ratio k t - 1 = starRingEnd ℂ (g (s k t)) * (g (s (k + 1) t) - g (s k t)) := by
        dsimp only [ratio]; rw [mul_sub, hcm]
      have hnorm_sub : ‖ratio k t - 1‖ < 1 := by
        rw [hfac, norm_mul, RCLike.norm_conj, hunit, one_mul]; exact hgn
      have hre : 0 < (ratio k t).re := by
        have h1 : |(ratio k t - 1).re| ≤ ‖ratio k t - 1‖ := Complex.abs_re_le_norm _
        have h2 : (ratio k t - 1).re = (ratio k t).re - 1 := by simp
        rw [h2] at h1
        linarith [(abs_lt.mp (h1.trans_lt hnorm_sub)).1]
      exact Or.inl hre
    let θ₀ : ℝ := atan2Real (coordY (v a)) (coordX (v a))
    let θ : ℝ → ℝ := fun t ↦ θ₀ + ∑ k ∈ Finset.range N, Complex.arg (ratio k t)
    refine ⟨θ, ?_, ?_, ?_⟩
    · have hterm : ∀ k < N, ContinuousOn (fun t ↦ Complex.arg (ratio k t)) (Set.Icc a b) := by
        intro k hk
        have hs1 : Continuous (s k) :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        have hs2 : Continuous (s (k + 1)) :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        have hrc : ContinuousOn (ratio k) (Set.Icc a b) :=
          (Complex.continuous_conj.comp_continuousOn
            (hg_cont.comp hs1.continuousOn fun t ht ↦ hs_mem k hk.le t ht)).mul
            (hg_cont.comp hs2.continuousOn fun t ht ↦ hs_mem (k + 1) hk t ht)
        intro t ht
        exact (Complex.continuousAt_arg (hratio_slit k hk t ht)).comp_continuousWithinAt (hrc t ht)
      have hsum : ∀ m ≤ N,
          ContinuousOn (fun t ↦ ∑ k ∈ Finset.range m, Complex.arg (ratio k t)) (Set.Icc a b) := by
        intro m hm
        induction m with
        | zero => simpa using continuousOn_const (c := (0 : ℝ)) (s := Set.Icc a b)
        | succ m ih =>
          have heq : (fun t ↦ ∑ k ∈ Finset.range (m + 1), Complex.arg (ratio k t)) =
              fun t ↦ (∑ k ∈ Finset.range m, Complex.arg (ratio k t)) +
                Complex.arg (ratio m t) := funext fun t ↦ Finset.sum_range_succ _ m
          rw [heq]
          exact (ih (Nat.le_of_succ_le hm)).add (hterm m hm)
      exact continuousOn_const.add (hsum N le_rfl)
    · dsimp only [θ]
      have hs0 : ∀ k, s k a = a := fun k ↦ by simp [s]
      have hsum0 : ∑ k ∈ Finset.range N, Complex.arg (ratio k a) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have ha_unit : ‖g a‖ = 1 := hg_unit a (left_mem_Icc.mpr hlt.le)
        have hcm : starRingEnd ℂ (g a) * g a = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_unit]; norm_num
        simp [ratio, hs0, hcm]
      rw [hsum0, add_zero]
    · intro t ht
      have hn : ‖(⟨coordX (v a), coordY (v a)⟩ : ℂ)‖ = ‖v a‖ := by
        rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, norm_eq_coord]
      have hexp0 : Complex.exp (Complex.I * (θ₀ : ℂ)) = g a := by
        have harg : Complex.exp (Complex.I * (θ₀ : ℂ)) =
            (⟨coordX (v a), coordY (v a)⟩ : ℂ) / (‖v a‖ : ℂ) := by
          have hmul := Complex.norm_mul_exp_arg_mul_I ⟨coordX (v a), coordY (v a)⟩
          rw [hn, mul_comm ((Complex.arg ⟨coordX (v a), coordY (v a)⟩ : ℂ))] at hmul
          have hn0 : (‖v a‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv_ne a (left_mem_Icc.mpr hlt.le)))
          rw [eq_div_iff hn0, mul_comm]
          exact hmul
        rw [harg]
        apply Complex.ext
        · simp [g]
        · simp [g]
      have hratio_exp : ∀ k < N,
          Complex.exp (Complex.I * (Complex.arg (ratio k t) : ℂ)) = ratio k t := fun k hk ↦ by
        have hru : ‖ratio k t‖ = 1 := by
          dsimp only [ratio]
          rw [norm_mul, RCLike.norm_conj, hg_unit _ (hs_mem k hk.le t ht),
            hg_unit _ (hs_mem (k + 1) hk t ht), mul_one]
        have h := Complex.norm_mul_exp_arg_mul_I (ratio k t)
        rw [hru, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h
      have htel : ∀ m ≤ N, (∏ k ∈ Finset.range m, ratio k t) =
          starRingEnd ℂ (g a) * g (s m t) := by
        intro m hm
        induction m with
        | zero =>
          have hs0 : s 0 t = a := by simp [s]
          rw [Finset.prod_range_zero, hs0]
          have ha_unit : ‖g a‖ = 1 := hg_unit a (left_mem_Icc.mpr hlt.le)
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_unit]; norm_num
        | succ m ih =>
          rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]
          dsimp only [ratio]
          have hmu : ‖g (s m t)‖ = 1 := hg_unit _ (hs_mem m (Nat.le_of_succ_le hm) t ht)
          have hcm : g (s m t) * starRingEnd ℂ (g (s m t)) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hmu]; norm_num
          calc starRingEnd ℂ (g a) * g (s m t) *
                (starRingEnd ℂ (g (s m t)) * g (s (m + 1) t))
              = starRingEnd ℂ (g a) * (g (s m t) * starRingEnd ℂ (g (s m t))) *
                  g (s (m + 1) t) := by ring
            _ = starRingEnd ℂ (g a) * g (s (m + 1) t) := by rw [hcm, mul_one]
      have hNs : s N t = t := by dsimp only [s]; rw [div_self hNr.ne', one_mul, add_sub_cancel]
      have hexp_θ : Complex.exp (Complex.I * (θ t : ℂ)) = g t := by
        dsimp only [θ]
        push_cast
        rw [mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum]
        have hprod : ∏ k ∈ Finset.range N, Complex.exp (Complex.I * (Complex.arg (ratio k t) : ℂ)) =
            ∏ k ∈ Finset.range N, ratio k t :=
          Finset.prod_congr rfl fun k hk ↦ hratio_exp k (Finset.mem_range.mp hk)
        rw [hprod, htel N le_rfl, hNs, hexp0]
        have ha_unit : ‖g a‖ = 1 := hg_unit a (left_mem_Icc.mpr hlt.le)
        have hcm : g a * starRingEnd ℂ (g a) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_unit]; norm_num
        calc g a * (starRingEnd ℂ (g a) * g t) = (g a * starRingEnd ℂ (g a)) * g t := by ring
          _ = g t := by rw [hcm, one_mul]
      have hre := congrArg Complex.re hexp_θ
      have him := congrArg Complex.im hexp_θ
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        at hre him
      have hcos : Real.cos (θ t) = coordX (v t) / ‖v t‖ := by
        simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, g] using hre
      have hsin : Real.sin (θ t) = coordY (v t) / ‖v t‖ := by
        simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, g] using him
      have hn' : ‖v t‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne t ht)
      rw [planarPoint_ext_iff, coordX_smul, coordY_smul, coordX_unitVec, coordY_unitVec,
        hcos, hsin, mul_div_cancel₀ _ hn', mul_div_cancel₀ _ hn']
      exact ⟨rfl, rfl⟩

/-- Existence of a continuous angle lift on `[a, b]` (`a ≤ b`) for a regular `C¹` curve. -/
theorem exists_isContinuousAngleLift {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn (tangentVec γ) (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, tangentVec γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsContinuousAngleLift γ a b θ ∧ θ a = tangentialAngle γ a := by
  obtain ⟨θ, hθc, hθa, hθeq⟩ := exists_continuousOn_angleLift_of_vectorField hab hcont hreg
  exact ⟨θ, ⟨hθc, hθeq⟩, hθa⟩

/-- Any continuous angle lift of a `C^k` nonvanishing vector field on `[a, b]` is `C^k`
on `[a, b]`. In particular, for a regular `C²` curve, `θ ∈ C¹`. -/
theorem contDiffOn_angleLift_of_vectorField {n : ℕ∞ω}
    {v : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {θ : ℝ → ℝ}
    (hv : ContDiffOn ℝ n v (Set.Icc a b))
    (hv_ne : ∀ t ∈ Set.Icc a b, v t ≠ 0)
    (hθ_cont : ContinuousOn θ (Set.Icc a b))
    (hθ_eq : ∀ t ∈ Set.Icc a b, ‖v t‖ • unitVec (θ t) = v t) :
    ContDiffOn ℝ n θ (Set.Icc a b) := by
  intro t₀ ht₀
  let rot : ℂ := Complex.exp (-Complex.I * (θ t₀ : ℂ))
  let u : ℝ → ℂ := fun t ↦ rot * ((coordX (v t) : ℂ) + (coordY (v t) : ℂ) * Complex.I)
  have hu_cont : ContinuousOn u (Set.Icc a b) := by
    have hv_c := hv.continuousOn
    have hx : ContinuousOn (fun t ↦ (coordX (v t) : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn (continuous_coordX.comp_continuousOn hv_c)
    have hy : ContinuousOn (fun t ↦ (coordY (v t) : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn (continuous_coordY.comp_continuousOn hv_c)
    exact continuousOn_const.mul (hx.add (hy.mul continuousOn_const))
  have hu_polar : ∀ t ∈ Set.Icc a b,
      u t = (‖v t‖ : ℂ) * Complex.exp (Complex.I * ((θ t - θ t₀ : ℝ) : ℂ)) := by
    intro t ht
    have hvt := hθ_eq t ht
    have hx : coordX (v t) = ‖v t‖ * Real.cos (θ t) := by
      have h := congrArg coordX hvt
      simpa using h.symm
    have hy : coordY (v t) = ‖v t‖ * Real.sin (θ t) := by
      have h := congrArg coordY hvt
      simpa using h.symm
    have hvc : (coordX (v t) : ℂ) + (coordY (v t) : ℂ) * Complex.I =
        (‖v t‖ : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;> simp [hx, hy]
    dsimp only [u, rot]
    rw [hvc]
    calc Complex.exp (-Complex.I * (θ t₀ : ℂ)) *
          ((‖v t‖ : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))
        = (‖v t‖ : ℂ) * (Complex.exp (-Complex.I * (θ t₀ : ℂ)) *
            Complex.exp (Complex.I * (θ t : ℂ))) := by ring
      _ = (‖v t‖ : ℂ) * Complex.exp (Complex.I * ((θ t - θ t₀ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hut₀ : u t₀ = (‖v t₀‖ : ℂ) := by
    simpa using hu_polar t₀ ht₀
  have hut₀_re : 0 < (u t₀).re := by
    rw [hut₀, Complex.ofReal_re]
    exact norm_pos_iff.mpr (hv_ne t₀ ht₀)
  have hU_re : {t : ℝ | 0 < (u t).re} ∈ 𝓝[Set.Icc a b] t₀ :=
    (hu_cont t₀ ht₀).eventually ((Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds hut₀_re)))
  have hU_ang : ∀ᶠ t in 𝓝[Set.Icc a b] t₀, |θ t - θ t₀| < Real.pi := by
    have hsub : ContinuousWithinAt (fun t ↦ θ t - θ t₀) (Set.Icc a b) t₀ :=
      (hθ_cont t₀ ht₀).sub continuousWithinAt_const
    rw [ContinuousWithinAt, sub_self] at hsub
    simpa [Real.dist_eq] using hsub.eventually (Metric.ball_mem_nhds 0 Real.pi_pos)
  have hloc : θ =ᶠ[𝓝[Set.Icc a b] t₀] fun t ↦ θ t₀ + Complex.arg (u t) := by
    filter_upwards [hU_re, hU_ang, self_mem_nhdsWithin] with t hre hang ht
    have hmem : θ t - θ t₀ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨(abs_lt.mp hang).1, (abs_lt.mp hang).2.le⟩
    have harg : Complex.arg (u t) = θ t - θ t₀ := by
      rw [hu_polar t ht, mul_comm Complex.I, Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (hv_ne t ht)) hmem
    linarith
  have hu_cd : ContDiffWithinAt ℝ n u (Set.Icc a b) t₀ := by
    let fromP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp coordXCLM + (Complex.I • Complex.ofRealCLM).comp coordYCLM
    have hfromP : ∀ w : EuclideanSpace ℝ (Fin 2),
        fromP w = (coordX w : ℂ) + (coordY w : ℂ) * Complex.I := fun w ↦ by
      apply Complex.ext <;> simp [fromP]
    have heq : u = fun t ↦ rot * fromP (v t) := by
      ext t; dsimp only [u]; rw [hfromP]
    rw [heq]
    exact contDiffWithinAt_const.mul
      (fromP.contDiff.contDiffAt.comp_contDiffWithinAt t₀ (hv t₀ ht₀))
  have hut₀_slit : u t₀ ∈ Complex.slitPlane := Or.inl hut₀_re
  have hcd : ContDiffWithinAt ℝ n (fun t ↦ θ t₀ + Complex.arg (u t)) (Set.Icc a b) t₀ :=
    contDiffWithinAt_const.add ((Complex.contDiffAt_arg hut₀_slit).comp_contDiffWithinAt t₀ hu_cd)
  exact hcd.congr_of_eventuallyEq hloc (hloc.eq_of_nhdsWithin ht₀)

/-- For a regular `C²` curve on `[a, b]` (`a < b`), the speed `‖derivWithin γ (Set.Icc a b) t‖`
is `C¹` on `[a, b]`. -/
theorem contDiffOn_speedWithin_of_contDiffOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 2 γ (Set.Icc a b))
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) t ≠ 0) :
    ContDiffOn ℝ 1 (fun t ↦ ‖derivWithin γ (Set.Icc a b) t‖) (Set.Icc a b) := by
  have hd : ContDiffOn ℝ 1 (derivWithin γ (Set.Icc a b)) (Set.Icc a b) :=
    hγ.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  exact hd.norm ℝ hreg

/-- For a regular `C²` curve on `[a, b]`, any continuous angle lift `θ` is `C¹` on `[a, b]`. -/
theorem contDiffOn_angleLift_of_contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {θ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (hreg : ∀ t ∈ Set.Icc a b, tangentVec γ t ≠ 0)
    (hθ : IsContinuousAngleLift γ a b θ) :
    ContDiffOn ℝ 1 θ (Set.Icc a b) := by
  have hd : ContDiff ℝ 1 (tangentVec γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  exact contDiffOn_angleLift_of_vectorField hd.contDiffOn hreg hθ.1 hθ.2

/-- For a regular `C²` curve on `[a, b]`, its speed `t ↦ ‖tangentVec γ t‖` is `C¹`. -/
theorem contDiffOn_speed_of_contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ t ∈ Set.Icc a b, tangentVec γ t ≠ 0) :
    ContDiffOn ℝ 1 (fun t ↦ ‖tangentVec γ t‖) (Set.Icc a b) := by
  have hd : ContDiff ℝ 1 (tangentVec γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  exact hd.contDiffOn.norm ℝ hreg

/-- Winding-number endpoint jump: if `tangentVec γ a = tangentVec γ b ≠ 0` and `θ` is an
angle lift on `[a, b]`, then `θ b - θ a = 2 * π * k` for an integer `k`. -/
theorem exists_int_sub_eq_two_pi_mul_of_closed {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} {θ : ℝ → ℝ} (hab : a ≤ b)
    (hθ : IsContinuousAngleLift γ a b θ)
    (htan : tangentVec γ a = tangentVec γ b)
    (hne : tangentVec γ a ≠ 0) :
    ∃ k : ℤ, θ b - θ a = 2 * Real.pi * k := by
  have ha := hθ.2 a (left_mem_Icc.mpr hab)
  have hb := hθ.2 b (right_mem_Icc.mpr hab)
  rw [← htan] at hb
  have hn : ‖tangentVec γ a‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hu : unitVec (θ b) = unitVec (θ a) :=
    smul_right_injective (EuclideanSpace ℝ (Fin 2)) hn (hb.trans ha.symm)
  exact unitVec_eq_iff.mp hu

/-- Linear-ramp detrending `θ̃(t) = θ(t) - ((θ b - θ a) / (b - a)) * (t - a)`. -/
def detrendAngle (θ : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  θ t - ((θ b - θ a) / (b - a)) * (t - a)

theorem detrendAngle_def (θ : ℝ → ℝ) (a b t : ℝ) :
    detrendAngle θ a b t = θ t - ((θ b - θ a) / (b - a)) * (t - a) := by rfl

@[simp, grind =]
theorem detrendAngle_left (θ : ℝ → ℝ) (a b : ℝ) :
    detrendAngle θ a b a = θ a := by
  simp [detrendAngle_def]

@[simp, grind =]
theorem detrendAngle_right (θ : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    detrendAngle θ a b b = θ a := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [detrendAngle_def, div_mul_cancel₀ _ hne]
  ring

theorem detrendAngle_endpoints_eq (θ : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    detrendAngle θ a b a = detrendAngle θ a b b := by
  rw [detrendAngle_left, detrendAngle_right θ hab]

theorem detrendAngle_add_ramp (θ : ℝ → ℝ) (a b t : ℝ) :
    detrendAngle θ a b t + ((θ b - θ a) / (b - a)) * (t - a) = θ t := by
  rw [detrendAngle_def]; ring

theorem continuousOn_detrendAngle {θ : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hθ : ContinuousOn θ s) : ContinuousOn (detrendAngle θ a b) s :=
  hθ.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))

theorem periodic_detrendAngle {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} {θ : ℝ → ℝ}
    (hL : 0 < L) (hγ : Differentiable ℝ γ) (hper : Function.Periodic γ L)
    (hreg : ∀ t, tangentVec γ t ≠ 0) (hθ_cont : Continuous θ)
    (hθ_eq : ∀ t, ‖tangentVec γ t‖ • unitVec (θ t) = tangentVec γ t) :
    Function.Periodic (detrendAngle θ 0 L) L := by
  let g : ℝ → ℝ := fun t ↦ (θ (t + L) - θ t) / (2 * Real.pi)
  have hg_cont : Continuous g :=
    (((hθ_cont.comp (continuous_id.add continuous_const)).sub hθ_cont).div_const _)
  have hg_int : ∀ t : ℝ, ∃ k : ℤ, g t = k := fun t ↦ by
    have htan : tangentVec γ (t + L) = tangentVec γ t :=
      tangentVec_periodic_of_periodic hγ hper t
    have h1 := hθ_eq (t + L)
    have h2 := hθ_eq t
    rw [htan] at h1
    have hn : ‖tangentVec γ t‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t)
    have hu : unitVec (θ (t + L)) = unitVec (θ t) :=
      smul_right_injective (EuclideanSpace ℝ (Fin 2)) hn (h1.trans h2.symm)
    obtain ⟨k, hk⟩ := unitVec_eq_iff.mp hu
    exact ⟨k, by dsimp only [g]; rw [hk, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']⟩
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact eq_const_of_continuousOn_int ht hg_cont.continuousOn (fun τ _ ↦ hg_int τ) t
        (right_mem_Icc.mpr ht)
    · have hc := eq_const_of_continuousOn_int ht hg_cont.continuousOn (fun τ _ ↦ hg_int τ) 0
        (right_mem_Icc.mpr ht)
      exact hc.symm
  have hshift : ∀ t : ℝ, θ (t + L) - θ t = θ L - θ 0 := fun t ↦ by
    have h := hg_const t
    dsimp only [g] at h
    rw [zero_add] at h
    exact (div_eq_div_iff Real.two_pi_pos.ne' Real.two_pi_pos.ne').mp h |>
      fun h' ↦ mul_right_cancel₀ Real.two_pi_pos.ne' h'
  intro t
  have htL : θ (t + L) = θ t + (θ L - θ 0) := by linarith [hshift t]
  rw [detrendAngle_def, detrendAngle_def, htL, sub_zero, sub_zero]
  have hL0 : L ≠ 0 := hL.ne'
  field_simp [hL0]
  ring

/-! ### Part 4: Curve Reconstruction and Closed-Curve Integral Closure -/

/-- Reconstruct a planar curve from its starting point `p₀`, speed function `speed`, and
tangential angle function `θ` starting at parameter `a`. -/
def reconstructCurve (p₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (speed θ : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p₀ + ∫ τ in a..t, speed τ • unitVec (θ τ)

theorem reconstructCurve_def (p₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ)
    (speed θ : ℝ → ℝ) (t : ℝ) :
    reconstructCurve p₀ a speed θ t = p₀ + ∫ τ in a..t, speed τ • unitVec (θ τ) := by rfl

@[simp, grind =]
theorem reconstructCurve_self (p₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (speed θ : ℝ → ℝ) :
    reconstructCurve p₀ a speed θ a = p₀ := by
  simp [reconstructCurve_def]

theorem coordX_reconstructCurve {p₀ : EuclideanSpace ℝ (Fin 2)} {a t : ℝ}
    {speed θ : ℝ → ℝ}
    (hx : IntervalIntegrable (fun τ ↦ speed τ * Real.cos (θ τ)) volume a t)
    (hy : IntervalIntegrable (fun τ ↦ speed τ * Real.sin (θ τ)) volume a t) :
    coordX (reconstructCurve p₀ a speed θ t) =
      coordX p₀ + ∫ τ in a..t, speed τ * Real.cos (θ τ) := by
  have heq : (fun τ ↦ speed τ • unitVec (θ τ)) =
      fun τ ↦ planarPoint (speed τ * Real.cos (θ τ)) (speed τ * Real.sin (θ τ)) := by
    ext τ i; fin_cases i <;> simp [unitVec, planarPoint]
  have hint := intervalIntegrable_planarPoint_iff.mpr ⟨hx, hy⟩
  rw [← heq] at hint
  rw [reconstructCurve_def, coordX_add, coordX_intervalIntegral hint]
  simp [unitVec]

theorem coordY_reconstructCurve {p₀ : EuclideanSpace ℝ (Fin 2)} {a t : ℝ}
    {speed θ : ℝ → ℝ}
    (hx : IntervalIntegrable (fun τ ↦ speed τ * Real.cos (θ τ)) volume a t)
    (hy : IntervalIntegrable (fun τ ↦ speed τ * Real.sin (θ τ)) volume a t) :
    coordY (reconstructCurve p₀ a speed θ t) =
      coordY p₀ + ∫ τ in a..t, speed τ * Real.sin (θ τ) := by
  have heq : (fun τ ↦ speed τ • unitVec (θ τ)) =
      fun τ ↦ planarPoint (speed τ * Real.cos (θ τ)) (speed τ * Real.sin (θ τ)) := by
    ext τ i; fin_cases i <;> simp [unitVec, planarPoint]
  have hint := intervalIntegrable_planarPoint_iff.mpr ⟨hx, hy⟩
  rw [← heq] at hint
  rw [reconstructCurve_def, coordY_add, coordY_intervalIntegral hint]
  simp [unitVec]

theorem reconstructCurve_eq_planarPoint {p₀ : EuclideanSpace ℝ (Fin 2)} {a t : ℝ}
    {speed θ : ℝ → ℝ}
    (hx : IntervalIntegrable (fun τ ↦ speed τ * Real.cos (θ τ)) volume a t)
    (hy : IntervalIntegrable (fun τ ↦ speed τ * Real.sin (θ τ)) volume a t) :
    reconstructCurve p₀ a speed θ t =
      planarPoint (coordX p₀ + ∫ τ in a..t, speed τ * Real.cos (θ τ))
        (coordY p₀ + ∫ τ in a..t, speed τ * Real.sin (θ τ)) := by
  rw [planarPoint_ext_iff, coordX_planarPoint, coordY_planarPoint]
  exact ⟨coordX_reconstructCurve hx hy, coordY_reconstructCurve hx hy⟩

/-- Fundamental reconstruction from any compatible angle lift `θ` on `[a, b]`. -/
theorem reconstructCurve_of_angleLift {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b t : ℝ}
    {θ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (ht : t ∈ Set.Icc a b)
    (hθ : ∀ τ ∈ Set.Icc a b, ‖tangentVec γ τ‖ • unitVec (θ τ) = tangentVec γ τ) :
    reconstructCurve (γ a) a (fun τ ↦ ‖tangentVec γ τ‖) θ t = γ t := by
  rw [reconstructCurve_def]
  have hint : ∫ τ in a..t, ‖tangentVec γ τ‖ • unitVec (θ τ) = ∫ τ in a..t, deriv γ τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    exact hθ τ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
  rw [hint, hftc]
  abel

/-- Fundamental reconstruction of a `C¹` curve on `[a, b]` from its speed and principal
tangential angle. -/
theorem reconstructCurve_tangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b t : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    reconstructCurve (γ a) a (fun τ ↦ ‖tangentVec γ τ‖) (tangentialAngle γ) t = γ t :=
  reconstructCurve_of_angleLift hγ ht fun τ _ ↦ tangentVec_eq_norm_smul_unitVec γ τ

/-- Global fundamental reconstruction of a `C¹` curve `γ` from its speed and principal
tangential angle. -/
theorem reconstructCurve_tangent_of_contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 1 γ) (a t : ℝ) :
    reconstructCurve (γ a) a (fun τ ↦ ‖tangentVec γ τ‖) (tangentialAngle γ) t = γ t := by
  rw [reconstructCurve_def]
  have hint : ∫ τ in a..t, ‖tangentVec γ τ‖ • unitVec (tangentialAngle γ τ) =
      ∫ τ in a..t, deriv γ τ := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact tangentVec_eq_norm_smul_unitVec γ τ
  rw [hint, intervalIntegral.integral_deriv_of_contDiffOn_uIcc hγ.contDiffOn]
  abel

theorem hasDerivAt_reconstructCurve {p₀ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    {speed θ : ℝ → ℝ} (hs : Continuous speed) (hθ : Continuous θ) (t : ℝ) :
    HasDerivAt (reconstructCurve p₀ a speed θ) (speed t • unitVec (θ t)) t := by
  have hc : Continuous (fun τ ↦ speed τ • unitVec (θ τ)) :=
    hs.smul (continuous_unitVec.comp hθ)
  have hftc := (hc.integral_hasStrictDerivAt a t).hasDerivAt
  have hconst : HasDerivAt (fun _ : ℝ ↦ p₀) 0 t := hasDerivAt_const t p₀
  convert hconst.add hftc using 1
  · rfl
  · rw [zero_add]

theorem tangentVec_reconstructCurve {p₀ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    {speed θ : ℝ → ℝ} (hs : Continuous speed) (hθ : Continuous θ) (t : ℝ) :
    tangentVec (reconstructCurve p₀ a speed θ) t = speed t • unitVec (θ t) :=
  (hasDerivAt_reconstructCurve hs hθ t).deriv

theorem norm_tangentVec_reconstructCurve {p₀ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    {speed θ : ℝ → ℝ} (hs : Continuous speed) (hθ : Continuous θ) {t : ℝ}
    (hs_nonneg : 0 ≤ speed t) :
    ‖tangentVec (reconstructCurve p₀ a speed θ) t‖ = speed t := by
  rw [tangentVec_reconstructCurve hs hθ t, norm_smul, norm_unitVec, mul_one,
    Real.norm_of_nonneg hs_nonneg]

theorem tangentialAngle_reconstructCurve {p₀ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    {speed θ : ℝ → ℝ} (hs : Continuous speed) (hθ : Continuous θ) {t : ℝ}
    (hs_pos : 0 < speed t) (hθ_mem : θ t ∈ Set.Ioc (-Real.pi) Real.pi) :
    tangentialAngle (reconstructCurve p₀ a speed θ) t = θ t := by
  rw [tangentialAngle_def, tangentVec_reconstructCurve hs hθ t, coordY_smul, coordX_smul,
    coordY_unitVec, coordX_unitVec]
  exact atan2Real_smul_sin_cos hs_pos hθ_mem

theorem contDiff_reconstructCurve_succ {p₀ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    {speed θ : ℝ → ℝ} {n : ℕ∞} (hs : ContDiff ℝ n speed) (hθ : ContDiff ℝ n θ) :
    ContDiff ℝ ((n : ℕ∞ω) + 1) (reconstructCurve p₀ a speed θ) := by
  have hc_int : ContDiff ℝ n (fun τ ↦ speed τ • unitVec (θ τ)) :=
    hs.smul (contDiff_unitVec.comp hθ)
  have hs0 : Continuous speed := hs.continuous
  have hθ0 : Continuous θ := hθ.continuous
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_reconstructCurve hs0 hθ0 t).differentiableAt, ?_, ?_⟩
  · intro hω
    exact absurd hω (WithTop.coe_ne_top)
  · have hderiv : deriv (reconstructCurve p₀ a speed θ) = fun τ ↦ speed τ • unitVec (θ τ) :=
      funext (tangentVec_reconstructCurve hs0 hθ0)
    rw [hderiv]
    exact hc_int

theorem contDiff_reconstructCurve_nat {p₀ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    {speed θ : ℝ → ℝ} {k : ℕ} (hs : ContDiff ℝ k speed) (hθ : ContDiff ℝ k θ) :
    ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (reconstructCurve p₀ a speed θ) := by
  simpa using contDiff_reconstructCurve_succ (n := (k : ℕ∞)) hs hθ

theorem contDiff_reconstructCurve_infty {p₀ : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    {speed θ : ℝ → ℝ} (hs : ContDiff ℝ ∞ speed) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (reconstructCurve p₀ a speed θ) := by
  have h := contDiff_reconstructCurve_succ (n := (⊤ : ℕ∞)) (p₀ := p₀) (a := a) hs hθ
  rwa [show ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ∞ from rfl] at h

/-- Closed-curve closure equivalence: the reconstructed curve closes on `[a, b]` if and only
if the cosine and sine velocity integrals vanish. -/
theorem reconstructCurve_closed_iff {p₀ : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {speed θ : ℝ → ℝ}
    (hx : IntervalIntegrable (fun τ ↦ speed τ * Real.cos (θ τ)) volume a b)
    (hy : IntervalIntegrable (fun τ ↦ speed τ * Real.sin (θ τ)) volume a b) :
    reconstructCurve p₀ a speed θ a = reconstructCurve p₀ a speed θ b ↔
      (∫ τ in a..b, speed τ * Real.cos (θ τ) = 0) ∧
        (∫ τ in a..b, speed τ * Real.sin (θ τ) = 0) := by
  rw [reconstructCurve_self, reconstructCurve_eq_planarPoint hx hy, planarPoint_ext_iff]
  simp [eq_comm]

theorem isClosedCurveOn_reconstructCurve_iff {p₀ : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {speed θ : ℝ → ℝ}
    (hx : IntervalIntegrable (fun τ ↦ speed τ * Real.cos (θ τ)) volume a b)
    (hy : IntervalIntegrable (fun τ ↦ speed τ * Real.sin (θ τ)) volume a b) :
    IsClosedCurveOn (reconstructCurve p₀ a speed θ) a b ↔
      (∫ τ in a..b, speed τ * Real.cos (θ τ) = 0) ∧
        (∫ τ in a..b, speed τ * Real.sin (θ τ) = 0) :=
  reconstructCurve_closed_iff hx hy

theorem isClosedCurveOn_iff_integral_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} {θ : ℝ → ℝ} (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hθ_cont : ContinuousOn θ (Set.Icc a b))
    (hθ_eq : ∀ τ ∈ Set.Icc a b, ‖tangentVec γ τ‖ • unitVec (θ τ) = tangentVec γ τ) :
    IsClosedCurveOn γ a b ↔
      (∫ τ in a..b, ‖tangentVec γ τ‖ * Real.cos (θ τ) = 0) ∧
        (∫ τ in a..b, ‖tangentVec γ τ‖ * Real.sin (θ τ) = 0) := by
  have hint_norm : IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖) volume a b :=
    intervalIntegrable_norm_tangentVec_of_contDiffOn hγ hab
  have hcos : ContinuousOn (fun τ ↦ Real.cos (θ τ)) (Set.uIcc a b) := by
    rw [uIcc_of_le hab]; exact Real.continuous_cos.comp_continuousOn hθ_cont
  have hsin : ContinuousOn (fun τ ↦ Real.sin (θ τ)) (Set.uIcc a b) := by
    rw [uIcc_of_le hab]; exact Real.continuous_sin.comp_continuousOn hθ_cont
  have hx_int : IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖ * Real.cos (θ τ)) volume a b :=
    hint_norm.mul_continuousOn hcos
  have hy_int : IntervalIntegrable (fun τ ↦ ‖tangentVec γ τ‖ * Real.sin (θ τ)) volume a b :=
    hint_norm.mul_continuousOn hsin
  have hrec_a : reconstructCurve (γ a) a (fun τ ↦ ‖tangentVec γ τ‖) θ a = γ a :=
    reconstructCurve_self _ _ _ _
  have hrec_b : reconstructCurve (γ a) a (fun τ ↦ ‖tangentVec γ τ‖) θ b = γ b :=
    reconstructCurve_of_angleLift hγ (right_mem_Icc.mpr hab) hθ_eq
  rw [isClosedCurveOn_def, ← hrec_a, ← hrec_b, reconstructCurve_closed_iff hx_int hy_int]

/-! ### Part 5: Non-Degenerate Benchmark Example (Unit Circle) -/

/-- The standard unit circle parametrized on `[0, 1]`. -/
def unitCircle (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))

/-- The continuous tangential angle lift for `unitCircle`: `θ(t) = 2πt + π/2`. -/
def unitCircleAngle (t : ℝ) : ℝ :=
  2 * Real.pi * t + Real.pi / 2

theorem unitCircle_def (t : ℝ) :
    unitCircle t = planarPoint (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) := by rfl

theorem unitCircleAngle_def (t : ℝ) :
    unitCircleAngle t = 2 * Real.pi * t + Real.pi / 2 := by rfl

@[fun_prop]
theorem contDiff_unitCircle : ContDiff ℝ ∞ unitCircle := by
  have heq : unitCircle = fun t ↦ planarPoint (Real.cos (2 * Real.pi * t))
      (Real.sin (2 * Real.pi * t)) := by rfl
  rw [heq, contDiff_planarPoint_iff]
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * Real.pi * t) := contDiff_const.mul contDiff_id
  exact ⟨Real.contDiff_cos.comp hlin, Real.contDiff_sin.comp hlin⟩

theorem periodic_unitCircle : Function.Periodic unitCircle 1 := fun t ↦ by
  rw [unitCircle_def, unitCircle_def, planarPoint_ext_iff]
  simp [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem isClosedCurveOn_unitCircle : IsClosedCurveOn unitCircle 0 1 := by
  simpa [isClosedCurveOn_def] using (periodic_unitCircle 0).symm

theorem isC1ClosedCurveOn_unitCircle : IsC1ClosedCurveOn unitCircle 0 1 :=
  isC1ClosedCurveOn_of_periodic zero_lt_one (contDiff_unitCircle.of_le (by simp))
    periodic_unitCircle

theorem tangentVec_unitCircle (t : ℝ) :
    tangentVec unitCircle t = (2 * Real.pi) • unitVec (unitCircleAngle t) := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * τ) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hc := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
  have hs := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
  have hd : HasDerivAt unitCircle
      (planarPoint (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t :=
    hasDerivAt_planarPoint hc hs
  rw [tangentVec_def, hd.deriv, planarPoint_ext_iff]
  simp only [coordX_planarPoint, coordY_planarPoint, coordX_smul, coordY_smul,
    coordX_unitVec, coordY_unitVec, unitCircleAngle_def,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  constructor <;> ring

theorem norm_tangentVec_unitCircle (t : ℝ) : ‖tangentVec unitCircle t‖ = 2 * Real.pi := by
  rw [tangentVec_unitCircle t, norm_smul, norm_unitVec, mul_one,
    Real.norm_of_nonneg Real.two_pi_pos.le]

theorem arcLength_unitCircle (t : ℝ) : arcLength unitCircle 0 t = 2 * Real.pi * t := by
  simp [arcLength_def, norm_tangentVec_unitCircle, sub_zero]
  ring

theorem isContinuousAngleLift_unitCircle :
    IsContinuousAngleLift unitCircle 0 1 unitCircleAngle := by
  refine ⟨?_, ?_⟩
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  · intro t _
    rw [norm_tangentVec_unitCircle, tangentVec_unitCircle]

theorem unitCircle_winding_jump :
    unitCircleAngle 1 - unitCircleAngle 0 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by
  simp [unitCircleAngle_def]

theorem unitCircle_branch_cut_jump :
    tangentialAngle unitCircle (1 / 4) = Real.pi ∧
      tangentialAngle unitCircle (3 / 8) = -(3 * Real.pi / 4) := by
  have h1 : unitCircleAngle (1 / 4) = Real.pi := by
    rw [unitCircleAngle_def]; ring
  have h2 : unitCircleAngle (3 / 8) = -(3 * Real.pi / 4) + 2 * Real.pi := by
    rw [unitCircleAngle_def]; ring
  constructor
  · rw [tangentialAngle_def, tangentVec_unitCircle, h1, coordY_smul, coordX_smul,
      coordY_unitVec, coordX_unitVec]
    exact atan2Real_smul_sin_cos Real.two_pi_pos ⟨by linarith [Real.pi_pos], le_rfl⟩
  · rw [tangentialAngle_def, tangentVec_unitCircle, h2, unitVec_add_two_pi,
      coordY_smul, coordX_smul, coordY_unitVec, coordX_unitVec]
    exact atan2Real_smul_sin_cos Real.two_pi_pos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem unitCircle_closure_integrals :
    (∫ τ in (0 : ℝ)..1, ‖tangentVec unitCircle τ‖ * Real.cos (unitCircleAngle τ) = 0) ∧
      (∫ τ in (0 : ℝ)..1, ‖tangentVec unitCircle τ‖ * Real.sin (unitCircleAngle τ) = 0) := by
  rw [← isClosedCurveOn_iff_integral_eq_zero zero_le_one
    (contDiff_unitCircle.of_le (by simp)).contDiffOn
    isContinuousAngleLift_unitCircle.1
    (fun τ hτ ↦ isContinuousAngleLift_unitCircle.2 τ hτ)]
  exact isClosedCurveOn_unitCircle

end Papers.arxiv_2301_04241
